//! Byte diff and apply workflows (ADR 0023). `diff` runs the verified job pipeline
//! under one coordinator ledger, then applies its own patch with the verified
//! applier and requires the target, digests included, before the lifecycle commits.
//! `apply` checks the source and payload digests before applying and the target
//! digest after. Both return a `Committed` token that only `publish` consumes
//! (ADR 0022). The host supplies the artifact identity and the destination identity,
//! and the lifecycle binds the commit to them.

use vdiff_check::encoding;
use vdiff_check::plan::validate;
use vdiff_check::vdp1;
use vdiff_contracts::coordinator::{CoordinatorError, JobRef};
use vdiff_contracts::diff::DiffError;
use vdiff_contracts::encoding::EncodeError;
use vdiff_contracts::fuel::FuelError;
use vdiff_contracts::initialization::InitOutcome;
use vdiff_contracts::plan::{PlanError, PlanOutcome, PolicyId};
use vdiff_contracts::slicing::DiffOutcome;
use vdiff_contracts::span::{Kind, Span};
use vdiff_contracts::vdp1::{Event as PatchEvent, Limits, PatchError};
use vdiff_contracts::workspace::{StorageError, WorkspaceLimits};
use vdiff_kernel::lifecycle::{admit, step, Error as LifecycleError, Event, State};
use vdiff_kernel::{coordinator, fuel};

use crate::sha256::Sha256;
use crate::{JobCoordinator, StreamingDigest, WorkspaceFailure};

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
    let mut job = admit_for(source.len(), target.len(), policy)?;
    let (out, replay) = run_with_cleanup(&mut job, source, target, policy)?;
    // `out` was sized to the staged total, so its length is the committed size.
    let lifecycle = commit_lifecycle(identity, destination, out.len(), out.len(), replay)?;
    Ok(Committed {
        bytes: out,
        lifecycle,
    })
}

/// Admits the job for inputs of lengths `n` and `m`. The cleaning phase clears every cell
/// through the pool, so the pool is at least the table, whatever the policy's cleanup quota
/// says. An overflowing table is refused as the storage admission refuses it, before any
/// admission runs.
fn admit_for(n: usize, m: usize, policy: &Policy) -> Result<JobCoordinator, WorkflowError> {
    let table =
        (n + 1)
            .checked_mul(m + 1)
            .ok_or(WorkflowError::Workspace(WorkspaceFailure::Admission(
                StorageError::SizeOverflow,
            )))?;
    let cleanup = policy.cleanup_fuel.max(table);
    JobCoordinator::admit(JOB, n, m, policy.workspace(), policy.total_fuel, cleanup)
        .map_err(WorkflowError::Workspace)
}

/// Runs the job, then clears the reference table on every exit once admitted (ADR 0024),
/// refused runs included. A refusal from the run takes precedence over a failed clean; the
/// job commits only when both succeed.
fn run_with_cleanup(
    job: &mut JobCoordinator,
    source: &[u8],
    target: &[u8],
    policy: &Policy,
) -> Result<(Vec<u8>, bool), WorkflowError> {
    let run = run_admitted(job, source, target, policy);
    let cleaned = clean_reference(job);
    let outcome = run?;
    cleaned?;
    Ok(outcome)
}

/// The DP run through the replay gate. Returns the staged patch and whether the replay
/// reproduced the target. The caller owns the cleanup.
fn run_admitted(
    job: &mut JobCoordinator,
    source: &[u8],
    target: &[u8],
    policy: &Policy,
) -> Result<(Vec<u8>, bool), WorkflowError> {
    let (n, m) = (source.len(), target.len());
    initialize(job)?;
    job.enter_diffing().map_err(WorkflowError::Workspace)?;
    let spans = diff_spans(job, source, target)?;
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
    if sized.total > policy.max_patch {
        return Err(WorkflowError::TooLarge(Input::Patch));
    }
    let limits = Limits {
        source: n,
        target: m,
        operations: spans.len(),
        payload: sized.payload,
    };
    let mut out = vec![0u8; sized.total];
    encode_into(job, source, target, &spans, limits, &mut out)?;
    let source_digest = digest_of(job, source)?;
    let target_digest = digest_of(job, target)?;
    let payload_digest = digest_of(job, &out[HEADER..sized.total])?;
    let plan =
        validate(source, target, &spans, PolicyId::Unspecified).map_err(WorkflowError::Check)?;
    job.finalize(
        &plan,
        sized.payload,
        &mut out,
        &[source_digest, target_digest, payload_digest],
    )
    .map_err(WorkflowError::Workspace)?;
    let replay = replay_matches(job, source, target, &out, policy)?;
    Ok((out, replay))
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
    let mut ledger = fuel::new_ledger(policy.total_fuel, policy.cleanup_fuel)
        .map_err(|error| WorkflowError::Workspace(WorkspaceFailure::Fuel(error)))?;
    let out = apply_bytes(&mut ledger, source, patch, policy)?;
    let lifecycle = commit_lifecycle(identity, destination, out.len(), out.len(), true)?;
    Ok(Committed {
        bytes: out,
        lifecycle,
    })
}

/// Native work is reserved before each bounded operation and settled afterwards.
/// Units are one hashed,
/// initialized, decoded or copied byte, one event, and one digest/decoder finish.
/// This reuses the proved ledger without exposing or replenishing the job's pool.
trait WorkBudget {
    fn reserve(&mut self, units: usize) -> Result<(), WorkflowError>;
    fn settle(&mut self, units: usize) -> Result<(), WorkflowError>;

    fn perform<T>(&mut self, units: usize, work: impl FnOnce() -> T) -> Result<T, WorkflowError> {
        if units == 0 {
            return Ok(work());
        }
        self.reserve(units)?;
        let result = work();
        self.settle(units)?;
        Ok(result)
    }
}

impl WorkBudget for fuel::Ledger {
    fn reserve(&mut self, units: usize) -> Result<(), WorkflowError> {
        fuel::reserve(self, units, units)
            .map(|_| ())
            .map_err(|error| WorkflowError::Workspace(WorkspaceFailure::Fuel(error)))
    }

    fn settle(&mut self, units: usize) -> Result<(), WorkflowError> {
        fuel::settle(self, units)
            .map_err(|error| WorkflowError::Workspace(WorkspaceFailure::Fuel(error)))
    }
}

impl WorkBudget for JobCoordinator {
    fn reserve(&mut self, units: usize) -> Result<(), WorkflowError> {
        if let Some(error) = self.budget_fault {
            return Err(WorkflowError::Workspace(WorkspaceFailure::Coordinator(
                error,
            )));
        }
        if !matches!(
            self.snapshot().phase,
            vdiff_contracts::coordinator::Phase::Encoding
        ) {
            return Err(WorkflowError::Workspace(WorkspaceFailure::Coordinator(
                CoordinatorError::Phase,
            )));
        }
        coordinator::reserve(&mut self.coordinator, self.job, units, units)
            .map(|_| ())
            .map_err(|error| WorkflowError::Workspace(WorkspaceFailure::Coordinator(error)))
    }

    fn settle(&mut self, units: usize) -> Result<(), WorkflowError> {
        coordinator::settle(&mut self.coordinator, self.job, units).map_err(|error| {
            self.budget_fault = Some(error);
            WorkflowError::Workspace(WorkspaceFailure::Coordinator(error))
        })
    }
}

fn budget_digest(budget: &mut impl WorkBudget, bytes: &[u8]) -> Result<[u8; 32], WorkflowError> {
    let mut state = Sha256.begin();
    for chunk in bytes.chunks(GRANT) {
        budget.perform(chunk.len(), || Sha256.update(&mut state, chunk))?;
    }
    budget.perform(1, || Sha256.finish(state))
}

/// Returns validated bytes without creating another job, ledger or commit token.
fn apply_bytes(
    budget: &mut impl WorkBudget,
    source: &[u8],
    patch: &[u8],
    policy: &Policy,
) -> Result<Vec<u8>, WorkflowError> {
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
    if budget_digest(budget, source)?[..] != patch[48..80] {
        return Err(WorkflowError::SourceDigest);
    }
    if budget_digest(budget, &patch[HEADER..HEADER + payload_length])?[..] != patch[112..144] {
        return Err(WorkflowError::PayloadDigest);
    }
    let limits = Limits {
        source: source.len(),
        target: target_length,
        operations,
        payload: payload_length,
    };
    if target_length > 0 {
        budget.reserve(target_length)?;
    }
    let mut out = Vec::new();
    if out.try_reserve_exact(target_length).is_err() {
        if target_length > 0 {
            budget.settle(0)?;
        }
        return Err(WorkflowError::Workspace(WorkspaceFailure::Allocation));
    }
    out.resize(target_length, 0);
    if target_length > 0 {
        budget.settle(target_length)?;
    }
    let mut stream = vdp1::stream(limits);
    let mut applier = vdp1::applier();
    // One byte per decoder step accounts for the inspected byte even on errors;
    // literal events are consequently bounded to one byte as well.
    for byte in patch.chunks(1) {
        let (_, event) = budget
            .perform(1, || vdp1::stream_next(&mut stream, byte))?
            .map_err(|error| WorkflowError::Patch(PatchError::Decode(error)))?;
        if let Some(event) = event {
            let copied = match event {
                PatchEvent::Span(Span {
                    kind: Kind::Keep,
                    len,
                })
                | PatchEvent::Literal { len, .. } => len,
                _ => 0,
            };
            // The decoder has admitted each KEEP length against native slices;
            // literal events contain one byte, so adding the event unit fits.
            budget
                .perform(1 + copied, || {
                    vdp1::apply_event(
                        &mut applier,
                        stream.decoder(),
                        source,
                        &mut out,
                        byte,
                        event,
                    )
                })?
                .map_err(|error| WorkflowError::Patch(PatchError::Apply(error)))?;
        }
    }
    budget
        .perform(1, || vdp1::stream_finish(&stream))?
        .map_err(|error| WorkflowError::Patch(PatchError::Decode(error)))?;
    let written = vdp1::written(&applier);
    if written != target_length {
        return Err(WorkflowError::Truncated);
    }
    let target_ok = budget_digest(budget, &out)?[..] == patch[80..112];
    if !target_ok {
        return Err(WorkflowError::TargetDigest);
    }
    Ok(out)
}

/// Re-applies the staged patch and compares it with the target. Workspace failures, budget
/// refusals included, are not validation results and propagate; any other refusal means the
/// patch does not reproduce the target.
fn replay_matches(
    budget: &mut impl WorkBudget,
    source: &[u8],
    target: &[u8],
    patch: &[u8],
    policy: &Policy,
) -> Result<bool, WorkflowError> {
    match apply_bytes(budget, source, patch, policy) {
        Ok(applied) => {
            for (actual, expected) in applied.iter().zip(target) {
                if !budget.perform(1, || actual == expected)? {
                    return Ok(false);
                }
            }
            Ok(applied.len() == target.len())
        }
        Err(error @ WorkflowError::Workspace(_)) => Err(error),
        Err(_) => Ok(false),
    }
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

#[cfg(test)]
mod tests {
    use super::*;

    fn empty_patch() -> Vec<u8> {
        diff(b"", b"", &Policy::standard(), 1, 1)
            .unwrap_or_else(|_| panic!("empty patch"))
            .bytes()
            .to_vec()
    }

    #[test]
    fn allocation_failure_releases_the_initialization_reservation() {
        let mut patch = empty_patch();
        // Vec rejects this byte capacity before calling the allocator.
        let unrepresentable_capacity = isize::MAX as usize + 1;
        patch[24..32].copy_from_slice(&(unrepresentable_capacity as u64).to_le_bytes());
        let policy = Policy {
            max_input: usize::MAX,
            total_fuel: usize::MAX,
            cleanup_fuel: 0,
            ..Policy::standard()
        };
        let mut ledger = fuel::new_ledger(usize::MAX, 0).unwrap_or_else(|_| panic!("ledger"));
        assert!(matches!(
            apply_bytes(&mut ledger, b"", &patch, &policy),
            Err(WorkflowError::Workspace(WorkspaceFailure::Allocation))
        ));
        let after = fuel::snapshot(&ledger);
        // Only the source and payload hash finalizations ran.
        assert_eq!(after.computation, usize::MAX - 2);
        assert!(!after.active);
        assert_eq!(after.grant, 0);
    }

    #[test]
    fn a_decoder_error_settles_the_attempted_byte() {
        let mut patch = empty_patch();
        patch[0] ^= 1;
        let mut ledger = fuel::new_ledger(100, 0).unwrap_or_else(|_| panic!("ledger"));
        assert!(matches!(
            apply_bytes(&mut ledger, b"", &patch, &Policy::standard()),
            Err(WorkflowError::Patch(PatchError::Decode(
                vdiff_contracts::vdp1::DecodeError::BadMagic
            )))
        ));
        let after = fuel::snapshot(&ledger);
        assert_eq!(after.computation, 97); // Two hash finishes and one decoder byte.
        assert!(!after.active);
    }

    #[test]
    fn a_replay_allocation_failure_is_a_workspace_error_not_a_rejection() {
        let mut patch = empty_patch();
        // Vec rejects this byte capacity before calling the allocator.
        let unrepresentable_capacity = isize::MAX as usize + 1;
        patch[24..32].copy_from_slice(&(unrepresentable_capacity as u64).to_le_bytes());
        let policy = Policy {
            max_input: usize::MAX,
            total_fuel: usize::MAX,
            cleanup_fuel: 0,
            ..Policy::standard()
        };
        let mut ledger = fuel::new_ledger(usize::MAX, 0).unwrap_or_else(|_| panic!("ledger"));
        assert!(matches!(
            replay_matches(&mut ledger, b"", b"", &patch, &policy),
            Err(WorkflowError::Workspace(WorkspaceFailure::Allocation))
        ));
    }

    #[test]
    fn a_patch_that_does_not_reproduce_the_target_is_a_rejection() {
        let mut patch = empty_patch();
        patch[0] ^= 1;
        let mut ledger = fuel::new_ledger(100, 0).unwrap_or_else(|_| panic!("ledger"));
        assert!(matches!(
            replay_matches(&mut ledger, b"", b"", &patch, &Policy::standard()),
            Ok(false)
        ));
    }

    const SOURCE: &[u8] = b"the quick brown fox jumps over the lazy dog";
    const TARGET: &[u8] = b"the quick red fox leaps over the lazy cat";

    /// A patch-quota refusal comes after the DP run, which leaves nonzero cells. The table
    /// is still cleared before the refusal returns (ADR 0024).
    #[test]
    fn a_patch_quota_refusal_clears_the_reference_table() {
        let policy = Policy {
            max_patch: 0,
            ..Policy::standard()
        };
        let mut probe =
            admit_for(SOURCE.len(), TARGET.len(), &policy).unwrap_or_else(|_| panic!("admit"));
        assert!(matches!(
            run_admitted(&mut probe, SOURCE, TARGET, &policy),
            Err(WorkflowError::TooLarge(Input::Patch))
        ));
        assert!(
            probe.pending.table.iter().any(|cell| *cell != 0),
            "the DP run left nonzero cells, so the refusal has something to clear"
        );

        let mut job =
            admit_for(SOURCE.len(), TARGET.len(), &policy).unwrap_or_else(|_| panic!("admit"));
        assert!(matches!(
            run_with_cleanup(&mut job, SOURCE, TARGET, &policy),
            Err(WorkflowError::TooLarge(Input::Patch))
        ));
        assert!(job.pending.table.iter().all(|cell| *cell == 0));
        assert!(job.reference_clean);
    }

    /// Sweeps the computation budget across admission, initialization, the DP run and the
    /// replay. Whichever step refuses, an admitted run leaves the reference table clear, and
    /// some budgets refuse with the table still dirty, so the sweep is not vacuous.
    #[test]
    fn every_budget_refusal_clears_the_reference_table() {
        let base = Policy::standard();
        let mut dirty_refusals = 0;
        for computation in (0..=40_000).step_by(500) {
            let policy = Policy {
                total_fuel: base.cleanup_fuel + computation,
                ..base
            };
            let mut probe =
                admit_for(SOURCE.len(), TARGET.len(), &policy).unwrap_or_else(|_| panic!("admit"));
            if run_admitted(&mut probe, SOURCE, TARGET, &policy).is_err()
                && probe.pending.table.iter().any(|cell| *cell != 0)
            {
                dirty_refusals += 1;
            }

            let mut job =
                admit_for(SOURCE.len(), TARGET.len(), &policy).unwrap_or_else(|_| panic!("admit"));
            let _ = run_with_cleanup(&mut job, SOURCE, TARGET, &policy);
            assert!(
                job.pending.table.iter().all(|cell| *cell == 0),
                "budget {computation} left a dirty table"
            );
            assert!(job.reference_clean, "budget {computation}");
        }
        assert!(dirty_refusals > 0, "no budget refused with a dirty table");
    }
}
