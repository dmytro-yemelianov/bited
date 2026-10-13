//! Byte diff and apply workflows (ADR 0023). `diff` runs the verified job pipeline
//! under one coordinator ledger, then applies its own patch with the verified
//! applier and requires the target, digests included, before the lifecycle commits.
//! `apply` checks the source and payload digests before applying and the target
//! digest after. Both return a `Committed` token that only `publish` consumes
//! (ADR 0022). The host supplies the artifact identity and the destination identity,
//! and the lifecycle binds the commit to them.

use vdiff_check::encoding;
use vdiff_check::plan::validate;
use vdiff_check::vdp1::apply_patch;
use vdiff_contracts::coordinator::{CoordinatorError, JobRef};
use vdiff_contracts::diff::DiffError;
use vdiff_contracts::encoding::{DigestProvider, EncodeError};
use vdiff_contracts::fuel::FuelError;
use vdiff_contracts::initialization::InitOutcome;
use vdiff_contracts::plan::{PlanError, PlanOutcome, PolicyId};
use vdiff_contracts::slicing::DiffOutcome;
use vdiff_contracts::span::Span;
use vdiff_contracts::vdp1::{Limits, PatchError};
use vdiff_contracts::workspace::{StorageError, WorkspaceLimits};
use vdiff_kernel::lifecycle::{admit, step, Error as LifecycleError, Event, State};

use crate::sha256::Sha256;
use crate::{JobCoordinator, WorkspaceFailure};

const HEADER: usize = 144;
const JOB: JobRef = JobRef {
    job: 1,
    request: 1,
    generation: 1,
};
const GRANT: usize = 4096;

/// Caller quotas and the job's budget. Every quota is inclusive. The reference table
/// holds `(n + 1) * (m + 1)` cells for inputs of lengths `n` and `m`, so `max_cells`
/// is the effective bound on the pair of input sizes.
#[derive(Clone, Copy)]
pub struct Policy {
    pub max_input: usize,
    pub max_patch: usize,
    pub max_cells: usize,
    pub max_spans: usize,
    pub max_bytes: usize,
    pub total_fuel: usize,
    pub cleanup_fuel: usize,
}

impl Policy {
    /// The standard CLI policy. The cell quota of 4 Mi bounds the quadratic reference
    /// table: two inputs of about 2 KiB each reach it, so `max_input` is the ceiling
    /// and the cell quota is the effective bound.
    pub const fn standard() -> Self {
        Self {
            max_input: 1 << 16,
            max_patch: 1 << 20,
            max_cells: 1 << 22,
            max_spans: 1 << 16,
            max_bytes: 1 << 26,
            total_fuel: 1 << 32,
            cleanup_fuel: 1 << 22,
        }
    }

    fn workspace(&self) -> WorkspaceLimits {
        WorkspaceLimits {
            cells: self.max_cells,
            spans: self.max_spans,
            bytes: self.max_bytes,
        }
    }
}

/// Which file a size refusal concerns.
#[derive(Clone, Copy)]
pub enum Input {
    Source,
    Target,
    Patch,
}

/// Every refusal names the step that failed. None of them yields a committed value.
pub enum WorkflowError {
    TooLarge(Input),
    Truncated,
    Workspace(WorkspaceFailure),
    Diff(DiffError),
    Check(PlanError),
    Encode(EncodeError),
    Patch(PatchError),
    Stalled,
    SourceDigest,
    PayloadDigest,
    TargetDigest,
    Rejected,
    Lifecycle(LifecycleError),
}

impl WorkflowError {
    /// A one-line description for the caller's messages. It names the failed step.
    pub fn describe(&self) -> &'static str {
        match self {
            WorkflowError::TooLarge(Input::Source) => "source exceeds the input limit",
            WorkflowError::TooLarge(Input::Target) => "target exceeds the input limit",
            WorkflowError::TooLarge(Input::Patch) => "patch exceeds the patch limit",
            WorkflowError::Truncated => "patch is truncated",
            WorkflowError::Workspace(failure) => workspace_description(failure),
            WorkflowError::Diff(_) => "reference diff refused the inputs",
            WorkflowError::Check(_) => "checking refused the spans",
            WorkflowError::Encode(_) => "encoding refused the plan",
            WorkflowError::Patch(_) => "patch failed to decode or apply",
            WorkflowError::Stalled => "a phase made no progress",
            WorkflowError::SourceDigest => "source digest does not match the patch",
            WorkflowError::PayloadDigest => "payload digest does not match the patch",
            WorkflowError::TargetDigest => "target digest does not match the patch",
            WorkflowError::Rejected => "final validation rejected the artifact",
            WorkflowError::Lifecycle(_) => "lifecycle refused the transition",
        }
    }
}

fn workspace_description(failure: &WorkspaceFailure) -> &'static str {
    match failure {
        WorkspaceFailure::Admission(StorageError::SizeOverflow) => {
            "reference workspace size is not representable"
        }
        WorkspaceFailure::Admission(_) => {
            "reference workspace exceeds the policy quota (cells, spans or bytes)"
        }
        WorkspaceFailure::Allocation => "workspace allocation failed",
        WorkspaceFailure::Initialization => "workspace initialization failed",
        WorkspaceFailure::InputLengths => "input lengths do not fit the workspace",
        WorkspaceFailure::Engine(_) => "reference engine refused the inputs",
        WorkspaceFailure::Plan(_) => "plan refused the spans",
        WorkspaceFailure::Fuel(_) => "job budget refused a reservation",
        WorkspaceFailure::CleanupPhase => "cleanup phase refused the step",
        WorkspaceFailure::CleanupIncomplete => "cleanup did not complete",
        WorkspaceFailure::Encode(_) => "encoding refused the plan",
        WorkspaceFailure::Coordinator(_) => "coordinator refused the transition",
    }
}

/// A committed artifact: its bytes and the lifecycle that committed them. Only this
/// module creates one, and `publish` consumes it, so it publishes at most once.
pub struct Committed {
    bytes: Vec<u8>,
    lifecycle: State,
}

impl Committed {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn lifecycle(&self) -> &State {
        &self.lifecycle
    }

    pub(crate) fn into_parts(self) -> (Vec<u8>, State) {
        (self.bytes, self.lifecycle)
    }
}

/// Diffs `source` to `target` and returns the VDP1 patch, committed under `identity`
/// for `destination`. The patch is applied again with the verified applier, and the
/// result, digests included, must be the target before the lifecycle commits.
pub fn diff(
    source: &[u8],
    target: &[u8],
    policy: &Policy,
    identity: usize,
    destination: usize,
) -> Result<Committed, WorkflowError> {
    if source.len() > policy.max_input {
        return Err(WorkflowError::TooLarge(Input::Source));
    }
    if target.len() > policy.max_input {
        return Err(WorkflowError::TooLarge(Input::Target));
    }
    let (n, m) = (source.len(), target.len());
    // The cleaning phase clears every cell through the pool, so the pool is at least the
    // table, whatever the policy's cleanup quota says. An overflowing table is refused as
    // the storage admission refuses it, before any admission runs.
    let table =
        (n + 1)
            .checked_mul(m + 1)
            .ok_or(WorkflowError::Workspace(WorkspaceFailure::Admission(
                StorageError::SizeOverflow,
            )))?;
    let cleanup = policy.cleanup_fuel.max(table);
    let mut job = JobCoordinator::admit(JOB, n, m, policy.workspace(), policy.total_fuel, cleanup)
        .map_err(WorkflowError::Workspace)?;
    initialize(&mut job)?;
    job.enter_diffing().map_err(WorkflowError::Workspace)?;
    let spans = diff_spans(&mut job, source, target)?;
    let sized = encoding::storage(
        &validate(source, target, &spans, PolicyId::Unspecified).map_err(WorkflowError::Check)?,
        Limits {
            source: n,
            target: m,
            operations: spans.len(),
            payload: usize::MAX,
        },
    )
    .map_err(WorkflowError::Encode)?;
    let limits = Limits {
        source: n,
        target: m,
        operations: spans.len(),
        payload: sized.payload,
    };
    let mut out = vec![0u8; sized.total];
    encode_into(&mut job, source, target, &spans, limits, &mut out)?;
    let source_digest = digest_of(&mut job, source)?;
    let target_digest = digest_of(&mut job, target)?;
    let payload_digest = digest_of(&mut job, &out[HEADER..sized.total])?;
    let plan =
        validate(source, target, &spans, PolicyId::Unspecified).map_err(WorkflowError::Check)?;
    job.finalize(
        &plan,
        sized.payload,
        &mut out,
        &[source_digest, target_digest, payload_digest],
    )
    .map_err(WorkflowError::Workspace)?;
    let replay = apply(source, &out, policy, identity, destination)
        .map(|applied| applied.bytes() == target)
        .unwrap_or(false);
    clean_reference(&mut job)?;
    let lifecycle = commit_lifecycle(identity, destination, sized.total, out.len(), replay)?;
    Ok(Committed {
        bytes: out,
        lifecycle,
    })
}

/// Applies a VDP1 patch to `source` and returns the target, committed under
/// `identity` for `destination`. The source and payload digests are checked before
/// the verified applier runs, and the target digest after it, as the lifecycle's
/// final validation.
pub fn apply(
    source: &[u8],
    patch: &[u8],
    policy: &Policy,
    identity: usize,
    destination: usize,
) -> Result<Committed, WorkflowError> {
    if source.len() > policy.max_input {
        return Err(WorkflowError::TooLarge(Input::Source));
    }
    if patch.len() > policy.max_patch {
        return Err(WorkflowError::TooLarge(Input::Patch));
    }
    if patch.len() < HEADER {
        return Err(WorkflowError::Truncated);
    }
    let target_length = header_usize(patch, 24, Input::Target)?;
    if target_length > policy.max_input {
        return Err(WorkflowError::TooLarge(Input::Target));
    }
    let operations = header_usize(patch, 32, Input::Patch)?;
    let payload_length = header_usize(patch, 40, Input::Patch)?;
    if payload_length > patch.len() - HEADER {
        return Err(WorkflowError::Truncated);
    }
    if Sha256.digest(source)[..] != patch[48..80] {
        return Err(WorkflowError::SourceDigest);
    }
    if Sha256.digest(&patch[HEADER..HEADER + payload_length])[..] != patch[112..144] {
        return Err(WorkflowError::PayloadDigest);
    }
    let limits = Limits {
        source: source.len(),
        target: target_length,
        operations,
        payload: payload_length,
    };
    let mut out = vec![0u8; target_length];
    let written = apply_patch(source, patch, &mut out, limits).map_err(WorkflowError::Patch)?;
    if written != target_length {
        return Err(WorkflowError::Truncated);
    }
    let target_ok = Sha256.digest(&out)[..] == patch[80..112];
    let lifecycle = commit_lifecycle(identity, destination, target_length, out.len(), target_ok)
        .map_err(|error| match error {
            WorkflowError::Rejected => WorkflowError::TargetDigest,
            other => other,
        })?;
    Ok(Committed {
        bytes: out,
        lifecycle,
    })
}

fn header_usize(patch: &[u8], at: usize, which: Input) -> Result<usize, WorkflowError> {
    if patch.len() < at + 8 {
        return Err(WorkflowError::Truncated);
    }
    let mut bytes = [0u8; 8];
    bytes.copy_from_slice(&patch[at..at + 8]);
    usize::try_from(u64::from_le_bytes(bytes)).map_err(|_| WorkflowError::TooLarge(which))
}

/// The cleaning phase: the reference table is cleared through the cleanup pool, one
/// charge per cell, before the job finishes (ADR 0024).
fn clean_reference(job: &mut JobCoordinator) -> Result<(), WorkflowError> {
    let mut cleaning = job.clean_reference().map_err(WorkflowError::Workspace)?;
    while cleaning.scrubbed() < cleaning.len() {
        let (report, next) = cleaning.advance(usize::MAX);
        cleaning = next;
        if report.map_err(WorkflowError::Workspace)? == 0 {
            return Err(WorkflowError::Stalled);
        }
    }
    cleaning
        .finish()
        .map_err(|(error, _)| WorkflowError::Workspace(error))
}

/// Preparation: initializes the admitted workspace to completion, in grants.
fn initialize(job: &mut JobCoordinator) -> Result<(), WorkflowError> {
    loop {
        let report = job.initialize(GRANT).map_err(WorkflowError::Workspace)?;
        match report.outcome {
            InitOutcome::Yield => {}
            InitOutcome::Complete => return Ok(()),
            InitOutcome::Failed => {
                return Err(WorkflowError::Workspace(WorkspaceFailure::Initialization))
            }
        }
        if report.work_used == 0 {
            return Err(WorkflowError::Stalled);
        }
    }
}

/// Runs the diff phase to completion and returns the checked spans. The checking
/// phase reads the candidate, and its plan is copied out before the job moves on.
fn diff_spans(
    job: &mut JobCoordinator,
    source: &[u8],
    target: &[u8],
) -> Result<Vec<Span>, WorkflowError> {
    let mut execution = job
        .start_diffing(source, target)
        .map_err(WorkflowError::Workspace)?;
    loop {
        let (report, next) = execution.advance(GRANT);
        execution = next;
        let report = report.map_err(WorkflowError::Workspace)?;
        match report.outcome {
            DiffOutcome::Yield => {}
            DiffOutcome::Complete(_) => break,
            DiffOutcome::Failed(error) => return Err(WorkflowError::Diff(error)),
        }
    }
    let candidate = execution.into_candidate().ok_or(WorkflowError::Stalled)?;
    let mut checking = candidate
        .begin_checking()
        .map_err(WorkflowError::Workspace)?;
    loop {
        let (report, next) = checking.advance(GRANT);
        checking = next;
        let report = report.map_err(WorkflowError::Workspace)?;
        match report.outcome {
            PlanOutcome::Yield => {}
            PlanOutcome::Complete => break,
            PlanOutcome::Failed(error) => return Err(WorkflowError::Check(error)),
        }
    }
    match checking.into_plan() {
        Some(Ok(plan)) => Ok(plan.spans().to_vec()),
        Some(Err(error)) => Err(WorkflowError::Workspace(error)),
        None => Err(WorkflowError::Stalled),
    }
}

/// Stages the payload into `out` as one encoding phase, to completion. Each advance
/// requests the whole remaining budget; the ledger still charges only the work done.
fn encode_into(
    job: &mut JobCoordinator,
    source: &[u8],
    target: &[u8],
    spans: &[Span],
    limits: Limits,
    out: &mut [u8],
) -> Result<(), WorkflowError> {
    let plan =
        validate(source, target, spans, PolicyId::Unspecified).map_err(WorkflowError::Check)?;
    let mut session = job
        .start_encoding(plan, limits, out)
        .map_err(WorkflowError::Workspace)?;
    loop {
        let (report, next) = session.advance(usize::MAX);
        session = next;
        let report = report.map_err(WorkflowError::Workspace)?;
        if report.done {
            break;
        }
        if report.work_used == 0 {
            return Err(WorkflowError::Stalled);
        }
    }
    match session.into_staged() {
        Some(Ok(_)) => Ok(()),
        Some(Err(error)) => Err(WorkflowError::Workspace(error)),
        None => Err(WorkflowError::Stalled),
    }
}

/// One streaming digest, fed in a single scan under the encoding phase.
fn digest_of(job: &mut JobCoordinator, bytes: &[u8]) -> Result<[u8; 32], WorkflowError> {
    let digest = job
        .start_digest(&Sha256, bytes)
        .map_err(WorkflowError::Workspace)?;
    let (report, digest) = digest.advance(usize::MAX);
    report.map_err(WorkflowError::Workspace)?;
    match digest.into_digest() {
        Some(Ok(value)) => Ok(value),
        Some(Err(error)) => Err(WorkflowError::Workspace(error)),
        None => Err(WorkflowError::Stalled),
    }
}

/// Admits the identity with the expected length, seals the bytes actually produced,
/// validates with the computed check, authorizes the destination and commits. A
/// failed validation ends in `Rejected`, which is terminal.
fn commit_lifecycle(
    identity: usize,
    destination: usize,
    expected: usize,
    sealed_len: usize,
    ok: bool,
) -> Result<State, WorkflowError> {
    let admitted = admit(identity, expected);
    let sealed = step(&admitted, Event::Seal(sealed_len)).map_err(WorkflowError::Lifecycle)?;
    let validated = step(&sealed, Event::Validate(ok)).map_err(WorkflowError::Lifecycle)?;
    if !ok {
        return Err(WorkflowError::Rejected);
    }
    let authorized =
        step(&validated, Event::Authorize(destination)).map_err(WorkflowError::Lifecycle)?;
    step(&authorized, Event::Commit(identity, destination)).map_err(WorkflowError::Lifecycle)
}

/// Whether a refusal is the job's budget running out, as opposed to a size or a
/// structural refusal.
pub fn is_budget_refusal(error: &WorkflowError) -> bool {
    matches!(
        error,
        WorkflowError::Workspace(WorkspaceFailure::Fuel(FuelError::Exhausted))
            | WorkflowError::Workspace(WorkspaceFailure::Coordinator(CoordinatorError::Fuel(
                FuelError::Exhausted
            )))
    )
}
