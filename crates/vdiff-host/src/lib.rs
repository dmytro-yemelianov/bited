//! Native allocation/orchestration, outside the extracted computational core.
#![forbid(unsafe_code)]

use vdiff_check::encoding::{self, SpoolReport, SpoolState};
use vdiff_check::plan::{self, validate, CheckSession, ValidatedPlan};
use vdiff_contracts::coordinator::{CoordinatorError, CoordinatorSnapshot, JobRef, Phase};
use vdiff_contracts::diff::DiffError;
use vdiff_contracts::encoding::EncodeError;
use vdiff_contracts::fuel::{FuelError, FuelSnapshot};
use vdiff_contracts::initialization::{InitOutcome, InitReport, InitializationSink};
use vdiff_contracts::plan::{PlanError, PlanOutcome, PlanReport, PolicyId};
use vdiff_contracts::slicing::{DiffOutcome, DiffReport};
use vdiff_contracts::span::{Kind, Span};
use vdiff_contracts::workspace::{
    ReferenceStorage, StorageError, WorkspaceLayout, WorkspaceLimits,
};
use vdiff_engine::sliced;
use vdiff_kernel::cleanup::scrub;
use vdiff_kernel::digest::{self as digest_scan, Scan};
use vdiff_kernel::workspace::reference_storage;
use vdiff_kernel::{coordinator, fuel, initialization};

mod cleaning;
pub mod publish;
pub mod sha256;
pub mod workflow;

pub enum WorkspaceFailure {
    Admission(StorageError),
    Allocation,
    Initialization,
    InputLengths,
    Engine(DiffError),
    Plan(PlanError),
    Fuel(FuelError),
    CleanupPhase,
    CleanupIncomplete,
    Encode(EncodeError),
    Coordinator(CoordinatorError),
}

/// Reserved, private buffers. Only completed preparation can expose a workspace.
pub struct PendingWorkspace {
    source_len: usize,
    target_len: usize,
    storage: ReferenceStorage,
    table: Vec<usize>,
    spans: Vec<Span>,
    initialization: initialization::Initialization,
    budget_fault: Option<FuelError>,
}

/// Private initialized buffers bound to admitted input lengths.
pub struct ReferenceWorkspace {
    source_len: usize,
    target_len: usize,
    storage: ReferenceStorage,
    table: Vec<usize>,
    spans: Vec<Span>,
}

fn native_layout() -> WorkspaceLayout {
    WorkspaceLayout {
        cell_bytes: size_of::<usize>(),
        span_bytes: size_of::<Span>(),
        allocation_max: isize::MAX as usize,
    }
}

// A private seam exercises both allocator failures without exhausting memory.
trait Reserve {
    fn reserve<T>(&mut self, buffer: &mut Vec<T>, count: usize) -> Result<(), ()>;
}

struct SystemReserve;
impl Reserve for SystemReserve {
    fn reserve<T>(&mut self, buffer: &mut Vec<T>, count: usize) -> Result<(), ()> {
        buffer.try_reserve_exact(count).map_err(|_| ())
    }
}

struct BufferSink<'a> {
    table: &'a mut Vec<usize>,
    spans: &'a mut Vec<Span>,
    cells_limit: usize,
    spans_limit: usize,
}

impl InitializationSink for BufferSink<'_> {
    fn push_cell(&mut self) -> bool {
        if self.table.len() >= self.cells_limit || self.table.len() >= self.table.capacity() {
            return false;
        }
        self.table.push(0);
        true
    }

    fn push_span(&mut self) -> bool {
        if self.spans.len() >= self.spans_limit || self.spans.len() >= self.spans.capacity() {
            return false;
        }
        self.spans.push(Span {
            kind: Kind::Keep,
            len: 0,
        });
        true
    }
}

fn computation_grant(
    ledger: &mut fuel::Ledger,
    requested: usize,
) -> Result<usize, WorkspaceFailure> {
    if fuel::snapshot(ledger).cleaning {
        return Err(WorkspaceFailure::CleanupPhase);
    }
    fuel::reserve(ledger, requested, 1).map_err(WorkspaceFailure::Fuel)
}

impl PendingWorkspace {
    fn with_reserver<R: Reserve>(
        n: usize,
        m: usize,
        limits: WorkspaceLimits,
        reserve: &mut R,
    ) -> Result<Self, WorkspaceFailure> {
        let storage = reference_storage(n, m, native_layout(), limits)
            .map_err(WorkspaceFailure::Admission)?;
        let mut table = Vec::new();
        reserve
            .reserve(&mut table, storage.cells)
            .map_err(|_| WorkspaceFailure::Allocation)?;
        let mut spans = Vec::new();
        reserve
            .reserve(&mut spans, storage.spans)
            .map_err(|_| WorkspaceFailure::Allocation)?;
        Ok(Self {
            source_len: n,
            target_len: m,
            storage,
            table,
            spans,
            initialization: initialization::start(storage.cells, storage.spans),
            budget_fault: None,
        })
    }

    pub fn storage(&self) -> ReferenceStorage {
        self.storage
    }

    /// One push per unit. Both capacity and admitted request bound every push.
    pub fn initialize(&mut self, grant: usize) -> InitReport {
        if self.budget_fault.is_some() {
            return InitReport {
                work_used: 0,
                outcome: InitOutcome::Failed,
            };
        }
        let mut sink = BufferSink {
            table: &mut self.table,
            spans: &mut self.spans,
            cells_limit: self.storage.cells,
            spans_limit: self.storage.spans,
        };
        initialization::advance(&mut self.initialization, &mut sink, grant)
    }

    /// Reuse the caller's existing ledger; no budget is created or replenished.
    pub fn initialize_budgeted(
        &mut self,
        ledger: &mut fuel::Ledger,
        requested: usize,
    ) -> Result<InitReport, WorkspaceFailure> {
        if let Some(error) = self.budget_fault {
            return Err(WorkspaceFailure::Fuel(error));
        }
        let status = initialization::outcome(&self.initialization);
        if !matches!(status, InitOutcome::Yield) {
            return Ok(InitReport {
                work_used: 0,
                outcome: status,
            });
        }
        let grant = computation_grant(ledger, requested)?;
        let report = self.initialize(grant);
        if let Err(error) = fuel::settle(ledger, report.work_used) {
            self.budget_fault = Some(error);
            return Err(WorkspaceFailure::Fuel(error));
        }
        Ok(report)
    }

    /// Start the DP session once preparation is complete and the input lengths
    /// match the admitted request. The pending buffers stay owned here; the
    /// session only borrows them.
    fn start_session<'a>(
        &'a mut self,
        source: &'a [u8],
        target: &'a [u8],
    ) -> Result<sliced::Session<'a>, WorkspaceFailure> {
        if !matches!(
            initialization::outcome(&self.initialization),
            InitOutcome::Complete
        ) || self.table.len() != self.storage.cells
            || self.spans.len() != self.storage.spans
        {
            return Err(WorkspaceFailure::Initialization);
        }
        if source.len() != self.source_len || target.len() != self.target_len {
            return Err(WorkspaceFailure::InputLengths);
        }
        sliced::start(source, target, &mut self.table, &mut self.spans)
            .map_err(WorkspaceFailure::Engine)
    }

    /// An incomplete or failed preparation retains ownership for recovery.
    pub fn into_workspace(self) -> Result<ReferenceWorkspace, Self> {
        if self.budget_fault.is_some()
            || !matches!(
                initialization::outcome(&self.initialization),
                InitOutcome::Complete
            )
            || self.table.len() != self.storage.cells
            || self.spans.len() != self.storage.spans
        {
            return Err(self);
        }
        Ok(ReferenceWorkspace {
            source_len: self.source_len,
            target_len: self.target_len,
            storage: self.storage,
            table: self.table,
            spans: self.spans,
        })
    }
}

impl ReferenceWorkspace {
    /// Reserve admitted capacity without initializing it.
    pub fn reserve(
        n: usize,
        m: usize,
        limits: WorkspaceLimits,
    ) -> Result<PendingWorkspace, WorkspaceFailure> {
        PendingWorkspace::with_reserver(n, m, limits, &mut SystemReserve)
    }

    /// Synchronous low-level convenience, driven by the same initializer.
    /// A job with a cumulative ledger uses reserve/initialize_budgeted instead.
    pub fn new(n: usize, m: usize, limits: WorkspaceLimits) -> Result<Self, WorkspaceFailure> {
        Self::with_reserver(n, m, limits, &mut SystemReserve)
    }

    fn with_reserver<R: Reserve>(
        n: usize,
        m: usize,
        limits: WorkspaceLimits,
        reserve: &mut R,
    ) -> Result<Self, WorkspaceFailure> {
        let mut pending = PendingWorkspace::with_reserver(n, m, limits, reserve)?;
        loop {
            match pending.initialize(usize::MAX).outcome {
                InitOutcome::Yield => {}
                InitOutcome::Failed => return Err(WorkspaceFailure::Initialization),
                InitOutcome::Complete => {
                    return pending
                        .into_workspace()
                        .map_err(|_| WorkspaceFailure::Initialization)
                }
            }
        }
    }

    pub fn storage(&self) -> ReferenceStorage {
        self.storage
    }

    fn start<'a>(
        &'a mut self,
        source: &'a [u8],
        target: &'a [u8],
    ) -> Result<sliced::Session<'a>, WorkspaceFailure> {
        if source.len() != self.source_len || target.len() != self.target_len {
            return Err(WorkspaceFailure::InputLengths);
        }
        sliced::start(source, target, &mut self.table, &mut self.spans)
            .map_err(WorkspaceFailure::Engine)
    }

    pub fn start_budgeted<'a>(
        &'a mut self,
        source: &'a [u8],
        target: &'a [u8],
        ledger: &'a mut fuel::Ledger,
    ) -> Result<ReferenceExecution<'a>, WorkspaceFailure> {
        let budget = fuel::snapshot(ledger);
        if budget.cleaning {
            return Err(WorkspaceFailure::CleanupPhase);
        }
        if budget.active {
            return Err(WorkspaceFailure::Fuel(FuelError::ActiveGrant));
        }
        Ok(ReferenceExecution {
            session: self.start(source, target)?,
            source,
            target,
            ledger,
            latest: DiffOutcome::Yield,
            budget_fault: None,
        })
    }

    /// Synchronous compatibility path. Strict checking is not yet sliced.
    pub fn run<'a>(
        &'a mut self,
        source: &'a [u8],
        target: &'a [u8],
    ) -> Result<ValidatedPlan<'a>, WorkspaceFailure> {
        let mut session = self.start(source, target)?;
        loop {
            let (report, next) = sliced::advance(session, usize::MAX);
            session = next;
            match report.outcome {
                DiffOutcome::Yield => {}
                DiffOutcome::Failed(e) => return Err(WorkspaceFailure::Engine(e)),
                DiffOutcome::Complete(_) => break,
            }
        }
        let spans = sliced::into_output(session).ok_or(WorkspaceFailure::Initialization)?;
        validate(source, target, spans, PolicyId::DpDeleteFirstV1).map_err(WorkspaceFailure::Plan)
    }
}

/// The workspace stays with its owner; execution borrows it and the same budget.
pub struct ReferenceExecution<'a> {
    session: sliced::Session<'a>,
    source: &'a [u8],
    target: &'a [u8],
    ledger: &'a mut fuel::Ledger,
    latest: DiffOutcome,
    budget_fault: Option<FuelError>,
}

impl<'a> ReferenceExecution<'a> {
    pub fn fuel_snapshot(&self) -> FuelSnapshot {
        fuel::snapshot(self.ledger)
    }

    pub fn advance(mut self, requested: usize) -> (Result<DiffReport, WorkspaceFailure>, Self) {
        if let Some(error) = self.budget_fault {
            return (Err(WorkspaceFailure::Fuel(error)), self);
        }
        if !matches!(self.latest, DiffOutcome::Yield) {
            let report = DiffReport {
                work_used: 0,
                outcome: self.latest,
            };
            return (Ok(report), self);
        }
        let grant = match computation_grant(self.ledger, requested) {
            Ok(grant) => grant,
            Err(error) => return (Err(error), self),
        };
        let (report, session) = sliced::advance(self.session, grant);
        self.session = session;
        // Settlement precedes observing/returning completion or failure.
        match fuel::settle(self.ledger, report.work_used) {
            Ok(()) => {
                self.latest = report.outcome;
                (Ok(report), self)
            }
            Err(error) => {
                self.budget_fault = Some(error);
                (Err(WorkspaceFailure::Fuel(error)), self)
            }
        }
    }

    /// Consuming incomplete execution cancels it without exposing partial spans.
    /// The candidate carries its input binding and the existing exclusive ledger.
    pub fn into_candidate(self) -> Option<ReferenceCandidate<'a>> {
        if self.budget_fault.is_some() {
            return None;
        }
        let spans = sliced::into_output(self.session)?;
        Some(ReferenceCandidate {
            source: self.source,
            target: self.target,
            spans,
            ledger: self.ledger,
        })
    }
}

/// Candidate data, not a validated plan or publication authority.
pub struct ReferenceCandidate<'a> {
    source: &'a [u8],
    target: &'a [u8],
    spans: &'a [Span],
    ledger: &'a mut fuel::Ledger,
}

impl<'a> ReferenceCandidate<'a> {
    pub fn into_parts(self) -> (&'a [u8], &'a [u8], &'a [Span], &'a mut fuel::Ledger) {
        (self.source, self.target, self.spans, self.ledger)
    }
}

/// Native job adapter: owns the kernel coordinator and the job workspace.
/// The coordinator owns the job's only ledger; phase services reserve and
/// settle through it on every step, and no operation exposes the ledger.
pub struct JobCoordinator {
    job: JobRef,
    coordinator: coordinator::Coordinator,
    pending: PendingWorkspace,
    budget_fault: Option<CoordinatorError>,
    // Initialization writes only zeros. A DP session may dirty the table;
    // an unrelated byte scan must not authorize completion afterwards.
    reference_clean: bool,
}

impl JobCoordinator {
    pub fn admit(
        job: JobRef,
        n: usize,
        m: usize,
        limits: WorkspaceLimits,
        total: usize,
        cleanup: usize,
    ) -> Result<Self, WorkspaceFailure> {
        Self::admit_with_reserver(job, n, m, limits, total, cleanup, &mut SystemReserve)
    }

    fn admit_with_reserver<R: Reserve>(
        job: JobRef,
        n: usize,
        m: usize,
        limits: WorkspaceLimits,
        total: usize,
        cleanup: usize,
        reserve: &mut R,
    ) -> Result<Self, WorkspaceFailure> {
        // Storage and ledger are admitted before either fallible reservation;
        // a failure drops partial buffers and leaves no coordinator behind.
        let pending = PendingWorkspace::with_reserver(n, m, limits, reserve)?;
        let coordinator =
            coordinator::admit(job, total, cleanup).map_err(WorkspaceFailure::Coordinator)?;
        Ok(Self {
            job,
            coordinator,
            pending,
            budget_fault: None,
            reference_clean: true,
        })
    }

    pub fn snapshot(&self) -> CoordinatorSnapshot {
        coordinator::snapshot(&self.coordinator)
    }

    /// Preparation step: reserve, initialize and settle through the owned
    /// ledger. Terminal calls report the current outcome and charge nothing.
    pub fn initialize(&mut self, requested: usize) -> Result<InitReport, WorkspaceFailure> {
        if let Some(error) = self.budget_fault {
            return Err(WorkspaceFailure::Coordinator(error));
        }
        let status = initialization::outcome(&self.pending.initialization);
        if !matches!(status, InitOutcome::Yield) {
            return Ok(InitReport {
                work_used: 0,
                outcome: status,
            });
        }
        if !matches!(self.snapshot().phase, Phase::Preparing) {
            return Err(WorkspaceFailure::Coordinator(CoordinatorError::Phase));
        }
        let grant = coordinator::reserve(&mut self.coordinator, self.job, requested, 1)
            .map_err(WorkspaceFailure::Coordinator)?;
        let report = self.pending.initialize(grant);
        // Settlement precedes observing/returning completion or failure.
        if let Err(error) = coordinator::settle(&mut self.coordinator, self.job, report.work_used) {
            self.budget_fault = Some(error);
            return Err(WorkspaceFailure::Coordinator(error));
        }
        Ok(report)
    }

    pub fn enter_diffing(&mut self) -> Result<(), WorkspaceFailure> {
        coordinator::enter_diffing(&mut self.coordinator, self.job)
            .map_err(WorkspaceFailure::Coordinator)
    }

    pub fn enter_checking(&mut self) -> Result<(), WorkspaceFailure> {
        coordinator::enter_checking(&mut self.coordinator, self.job)
            .map_err(WorkspaceFailure::Coordinator)
    }

    pub fn enter_encoding(&mut self) -> Result<(), WorkspaceFailure> {
        coordinator::enter_encoding(&mut self.coordinator, self.job)
            .map_err(WorkspaceFailure::Coordinator)
    }

    pub fn start_cleanup(&mut self) -> Result<(), WorkspaceFailure> {
        coordinator::start_cleanup(&mut self.coordinator, self.job)
            .map_err(WorkspaceFailure::Coordinator)
    }

    /// Admits the plan against `out` as `spool` does, then enters the encoding
    /// phase. Admission errors leave the output unchanged and the phase as it was.
    pub fn start_encoding<'a, 'b>(
        &'a mut self,
        validated: ValidatedPlan<'b>,
        limits: vdiff_contracts::vdp1::Limits,
        out: &'b mut [u8],
    ) -> Result<JobEncoding<'a, 'b>, WorkspaceFailure> {
        let state =
            encoding::spool_start(&validated, limits, out).map_err(WorkspaceFailure::Encode)?;
        self.enter_encoding()?;
        Ok(JobEncoding {
            validated,
            out,
            state,
            coordinator: &mut self.coordinator,
            job: self.job,
            budget_fault: None,
        })
    }

    /// Starts a bounded digest of `input`, which the encoding phase may run before
    /// the job finishes. The coordinator must be in the encoding phase.
    pub fn start_digest<'a, 'b, D: StreamingDigest>(
        &'a mut self,
        provider: &'b D,
        input: &'b [u8],
    ) -> Result<JobDigest<'a, 'b, D>, WorkspaceFailure> {
        if !matches!(
            coordinator::snapshot(&self.coordinator).phase,
            Phase::Encoding
        ) {
            return Err(WorkspaceFailure::Coordinator(CoordinatorError::Phase));
        }
        Ok(JobDigest {
            provider,
            input,
            scan: digest_scan::start(input.len()),
            state: Some(provider.begin()),
            coordinator: &mut self.coordinator,
            job: self.job,
            budget_fault: None,
        })
    }

    /// Writes the header over the staged payload with the three digests, as one
    /// bounded unit of `FINALIZE_COST` bytes. The coordinator must be in the
    /// encoding phase. A failed write settles nothing.
    pub fn finalize(
        &mut self,
        validated: &ValidatedPlan<'_>,
        payload: usize,
        out: &mut [u8],
        digests: &[[u8; 32]; 3],
    ) -> Result<(), WorkspaceFailure> {
        if !matches!(
            coordinator::snapshot(&self.coordinator).phase,
            Phase::Encoding
        ) {
            return Err(WorkspaceFailure::Coordinator(CoordinatorError::Phase));
        }
        let cost = encoding::FINALIZE_COST;
        coordinator::reserve(&mut self.coordinator, self.job, cost, cost)
            .map_err(WorkspaceFailure::Coordinator)?;
        let written = encoding::finalize(
            validated,
            payload,
            out,
            &digests[0],
            &digests[1],
            &digests[2],
        );
        let used = if written.is_ok() { cost } else { 0 };
        coordinator::settle(&mut self.coordinator, self.job, used)
            .map_err(WorkspaceFailure::Coordinator)?;
        written.map_err(WorkspaceFailure::Encode)
    }

    /// Enters the cleaning phase, which cannot be left once entered, and borrows
    /// `buffer` for the scan. Finishing also requires a clean reference table.
    pub fn clean<'a>(
        &'a mut self,
        buffer: &'a mut [u8],
    ) -> Result<JobCleaning<'a>, WorkspaceFailure> {
        self.start_cleanup()?;
        Ok(JobCleaning {
            buffer,
            next: 0,
            coordinator: &mut self.coordinator,
            job: self.job,
            budget_fault: None,
            reference_clean: &self.reference_clean,
        })
    }

    /// Latch a worker fault. Every reservation is settled inside its own
    /// step, so no grant can be outstanding here.
    pub fn fail(&mut self) -> Result<(), WorkspaceFailure> {
        coordinator::fail(&mut self.coordinator, self.job).map_err(WorkspaceFailure::Coordinator)
    }

    /// The phase-level finish, kept for the coordinator's own tests. It does not check
    /// that a scan cleared its buffer or table, so it is not a route to `Done` for callers:
    /// the byte and table cleaning scans finish a job only after every byte or cell is zero.
    #[cfg(test)]
    fn finish(&mut self) -> Result<(), WorkspaceFailure> {
        coordinator::finish(&mut self.coordinator, self.job).map_err(WorkspaceFailure::Coordinator)
    }

    /// Checks any candidate plan under the owned ledger. The coordinator must
    /// already be in the checking phase.
    pub fn start_checking<'a>(
        &'a mut self,
        source: &'a [u8],
        target: &'a [u8],
        spans: &'a [Span],
    ) -> Result<JobChecking<'a>, WorkspaceFailure> {
        if !matches!(self.snapshot().phase, Phase::Checking) {
            return Err(WorkspaceFailure::Coordinator(CoordinatorError::Phase));
        }
        Ok(JobChecking::new(
            source,
            target,
            spans,
            &mut self.coordinator,
            self.job,
        ))
    }

    /// The DP phase execution borrows this coordinator exclusively for its
    /// lifetime, the same discipline as ReferenceExecution borrowing the
    /// caller's ledger. The workspace stays with its owner.
    pub fn start_diffing<'a>(
        &'a mut self,
        source: &'a [u8],
        target: &'a [u8],
    ) -> Result<JobExecution<'a>, WorkspaceFailure> {
        if !matches!(self.snapshot().phase, Phase::Diffing) {
            return Err(WorkspaceFailure::Coordinator(CoordinatorError::Phase));
        }
        let session = self.pending.start_session(source, target)?;
        self.reference_clean = false;
        Ok(JobExecution {
            session,
            source,
            target,
            coordinator: &mut self.coordinator,
            job: self.job,
            latest: DiffOutcome::Yield,
            budget_fault: None,
        })
    }
}

/// The DP phase execution holds the borrowed session and reserves and settles
/// through the coordinator on every advance.
pub struct JobExecution<'a> {
    session: sliced::Session<'a>,
    source: &'a [u8],
    target: &'a [u8],
    coordinator: &'a mut coordinator::Coordinator,
    job: JobRef,
    latest: DiffOutcome,
    budget_fault: Option<CoordinatorError>,
}

impl<'a> JobExecution<'a> {
    pub fn snapshot(&self) -> CoordinatorSnapshot {
        coordinator::snapshot(self.coordinator)
    }

    pub fn advance(mut self, requested: usize) -> (Result<DiffReport, WorkspaceFailure>, Self) {
        if let Some(error) = self.budget_fault {
            return (Err(WorkspaceFailure::Coordinator(error)), self);
        }
        if !matches!(self.latest, DiffOutcome::Yield) {
            let report = DiffReport {
                work_used: 0,
                outcome: self.latest,
            };
            return (Ok(report), self);
        }
        let grant = match coordinator::reserve(self.coordinator, self.job, requested, 1) {
            Ok(grant) => grant,
            Err(error) => return (Err(WorkspaceFailure::Coordinator(error)), self),
        };
        let (report, session) = sliced::advance(self.session, grant);
        self.session = session;
        // Settlement precedes observing/returning completion or failure.
        match coordinator::settle(self.coordinator, self.job, report.work_used) {
            Ok(()) => {
                self.latest = report.outcome;
                (Ok(report), self)
            }
            Err(error) => {
                self.budget_fault = Some(error);
                (Err(WorkspaceFailure::Coordinator(error)), self)
            }
        }
    }

    /// Consuming incomplete execution cancels it without exposing partial spans.
    /// The candidate carries its input binding; the ledger stays owned by the
    /// coordinator and is only borrowed here.
    pub fn into_candidate(self) -> Option<JobCandidate<'a>> {
        if self.budget_fault.is_some() {
            return None;
        }
        let spans = sliced::into_output(self.session)?;
        Some(JobCandidate {
            source: self.source,
            target: self.target,
            spans,
            coordinator: self.coordinator,
            job: self.job,
        })
    }
}

/// Candidate data, not a validated plan or publication authority. Only the
/// checking phase issues a plan, so a completed DP run must still be checked.
pub struct JobCandidate<'a> {
    source: &'a [u8],
    target: &'a [u8],
    spans: &'a [Span],
    coordinator: &'a mut coordinator::Coordinator,
    job: JobRef,
}

impl<'a> JobCandidate<'a> {
    /// Enters the checking phase through the coordinator and consumes the
    /// candidate, so its borrows end before the checking session starts.
    pub fn begin_checking(self) -> Result<JobChecking<'a>, WorkspaceFailure> {
        coordinator::enter_checking(self.coordinator, self.job)
            .map_err(WorkspaceFailure::Coordinator)?;
        Ok(JobChecking::new(
            self.source,
            self.target,
            self.spans,
            self.coordinator,
            self.job,
        ))
    }
}

impl<'a> JobCandidate<'a> {
    pub fn into_parts(
        self,
    ) -> (
        &'a [u8],
        &'a [u8],
        &'a [Span],
        &'a mut coordinator::Coordinator,
    ) {
        (self.source, self.target, self.spans, self.coordinator)
    }
}

/// The checking phase borrows the coordinator for its lifetime and reserves and
/// settles through it on every advance. The session borrows the candidate's
/// immutable inputs and spans, and only a completed session yields a plan.
pub struct JobChecking<'a> {
    session: CheckSession<'a>,
    coordinator: &'a mut coordinator::Coordinator,
    job: JobRef,
    latest: PlanOutcome,
    budget_fault: Option<CoordinatorError>,
}

impl<'a> JobChecking<'a> {
    fn new(
        source: &'a [u8],
        target: &'a [u8],
        spans: &'a [Span],
        coordinator: &'a mut coordinator::Coordinator,
        job: JobRef,
    ) -> Self {
        Self {
            session: plan::start(source, target, spans, PolicyId::DpDeleteFirstV1),
            coordinator,
            job,
            latest: PlanOutcome::Yield,
            budget_fault: None,
        }
    }

    pub fn snapshot(&self) -> CoordinatorSnapshot {
        coordinator::snapshot(self.coordinator)
    }

    /// Reserves at most `requested` units, checks them, and settles the work
    /// actually used. A terminal session charges nothing.
    pub fn advance(mut self, requested: usize) -> (Result<PlanReport, WorkspaceFailure>, Self) {
        if let Some(error) = self.budget_fault {
            return (Err(WorkspaceFailure::Coordinator(error)), self);
        }
        if !matches!(self.latest, PlanOutcome::Yield) {
            let report = PlanReport {
                work_used: 0,
                outcome: self.latest,
            };
            return (Ok(report), self);
        }
        let grant = match coordinator::reserve(self.coordinator, self.job, requested, 1) {
            Ok(grant) => grant,
            Err(error) => return (Err(WorkspaceFailure::Coordinator(error)), self),
        };
        let (report, session) = plan::advance(self.session, grant);
        self.session = session;
        // Settlement precedes observing the outcome, as in the DP phase.
        match coordinator::settle(self.coordinator, self.job, report.work_used) {
            Ok(()) => {
                self.latest = report.outcome;
                (Ok(report), self)
            }
            Err(error) => {
                self.budget_fault = Some(error);
                (Err(WorkspaceFailure::Coordinator(error)), self)
            }
        }
    }

    /// Only a completed session yields the handle. A latched budget fault is
    /// reported first. An incomplete session yields `None` and is cancelled,
    /// releasing its borrows without exposing any plan.
    pub fn into_plan(self) -> Option<Result<ValidatedPlan<'a>, WorkspaceFailure>> {
        if let Some(error) = self.budget_fault {
            return Some(Err(WorkspaceFailure::Coordinator(error)));
        }
        plan::into_plan(self.session).map(|result| result.map_err(WorkspaceFailure::Plan))
    }
}

/// The encoding phase stages one admitted plan into the job's buffer. Each
/// advance reserves a grant from the owned ledger, with the next unit's cost as
/// the minimum, and settles the bytes actually written.
pub struct JobEncoding<'a, 'b> {
    validated: ValidatedPlan<'b>,
    out: &'b mut [u8],
    state: SpoolState,
    coordinator: &'a mut coordinator::Coordinator,
    job: JobRef,
    budget_fault: Option<CoordinatorError>,
}

impl<'a, 'b> JobEncoding<'a, 'b> {
    pub fn snapshot(&self) -> CoordinatorSnapshot {
        coordinator::snapshot(self.coordinator)
    }

    /// Stages whole units within a grant of at least the next unit's cost.
    /// A finished session reserves nothing. A grant below the next unit is
    /// refused as a typed minimum error, and the session is unchanged.
    pub fn advance(mut self, requested: usize) -> (Result<SpoolReport, WorkspaceFailure>, Self) {
        if let Some(error) = self.budget_fault {
            return (Err(WorkspaceFailure::Coordinator(error)), self);
        }
        let Some(minimum) = encoding::spool_next_cost(&self.validated, self.state) else {
            let report = SpoolReport {
                work_used: 0,
                done: true,
            };
            return (Ok(report), self);
        };
        let grant = match coordinator::reserve(self.coordinator, self.job, requested, minimum) {
            Ok(grant) => grant,
            Err(error) => return (Err(WorkspaceFailure::Coordinator(error)), self),
        };
        let (report, state) = encoding::spool_advance(&self.validated, self.state, self.out, grant);
        self.state = state;
        // Settlement precedes observing the report, as in the checking phase.
        match coordinator::settle(self.coordinator, self.job, report.work_used) {
            Ok(()) => (Ok(report), self),
            Err(error) => {
                self.budget_fault = Some(error);
                (Err(WorkspaceFailure::Coordinator(error)), self)
            }
        }
    }

    /// Yields the staged buffer only from a completed session. An incomplete
    /// session yields nothing; it is released without exposing any bytes.
    pub fn into_staged(self) -> Option<Result<&'b mut [u8], WorkspaceFailure>> {
        if let Some(error) = self.budget_fault {
            return Some(Err(WorkspaceFailure::Coordinator(error)));
        }
        match encoding::spool_next_cost(&self.validated, self.state) {
            None => Some(Ok(self.out)),
            Some(_) => None,
        }
    }
}

/// A host digest that consumes its input in chunks. The core never implements it:
/// the digest is the chosen function of exactly the bytes supplied (ADR 0018).
pub trait StreamingDigest {
    type State;
    fn begin(&self) -> Self::State;
    fn update(&self, state: &mut Self::State, bytes: &[u8]);
    fn finish(&self, state: Self::State) -> [u8; 32];
}

/// Digests one input in the encoding phase. The verified scan reports each chunk
/// and its length is the work, charged to the ledger before the bytes are fed.
pub struct JobDigest<'a, 'b, D: StreamingDigest> {
    provider: &'b D,
    input: &'b [u8],
    scan: Scan,
    state: Option<D::State>,
    coordinator: &'a mut coordinator::Coordinator,
    job: JobRef,
    budget_fault: Option<CoordinatorError>,
}

impl<'a, 'b, D: StreamingDigest> JobDigest<'a, 'b, D> {
    /// Feeds at most `requested` bytes, never more than the grant it reserves, and
    /// settles the bytes actually fed. A finished scan reserves nothing.
    pub fn advance(mut self, requested: usize) -> (Result<usize, WorkspaceFailure>, Self) {
        if let Some(error) = self.budget_fault {
            return (Err(WorkspaceFailure::Coordinator(error)), self);
        }
        if digest_scan::done(self.scan) {
            return (Ok(0), self);
        }
        let grant = match coordinator::reserve(self.coordinator, self.job, requested, 1) {
            Ok(grant) => grant,
            Err(error) => return (Err(WorkspaceFailure::Coordinator(error)), self),
        };
        let at = digest_scan::offset(self.scan);
        let (chunk, scan) = digest_scan::advance(self.scan, grant);
        self.scan = scan;
        if let Some(state) = self.state.as_mut() {
            self.provider.update(state, &self.input[at..at + chunk]);
        }
        match coordinator::settle(self.coordinator, self.job, chunk) {
            Ok(()) => (Ok(chunk), self),
            Err(error) => {
                self.budget_fault = Some(error);
                (Err(WorkspaceFailure::Coordinator(error)), self)
            }
        }
    }

    /// Yields the digest only once every byte has been fed.
    pub fn into_digest(mut self) -> Option<Result<[u8; 32], WorkspaceFailure>> {
        if let Some(error) = self.budget_fault {
            return Some(Err(WorkspaceFailure::Coordinator(error)));
        }
        if !digest_scan::done(self.scan) {
            return None;
        }
        let state = self.state.take()?;
        Some(Ok(self.provider.finish(state)))
    }
}

/// The cleaning phase scrubs one job buffer, one cursor step per grant. Each
/// pass reserves from the protected cleanup pool and charges the bytes it
/// zeroed. Completion also requires the owned reference table to be clean.
pub struct JobCleaning<'a> {
    buffer: &'a mut [u8],
    next: usize,
    coordinator: &'a mut coordinator::Coordinator,
    job: JobRef,
    budget_fault: Option<CoordinatorError>,
    reference_clean: &'a bool,
}

impl<'a> JobCleaning<'a> {
    pub fn snapshot(&self) -> CoordinatorSnapshot {
        coordinator::snapshot(self.coordinator)
    }

    /// Bytes zeroed so far; the buffer is clean when this equals its length.
    pub fn scrubbed(&self) -> usize {
        self.next
    }

    /// Reserves at most `requested` bytes of cleanup work, zeroes them and
    /// settles the work actually used. A finished scan charges nothing.
    pub fn advance(mut self, requested: usize) -> (Result<usize, WorkspaceFailure>, Self) {
        if let Some(error) = self.budget_fault {
            return (Err(WorkspaceFailure::Coordinator(error)), self);
        }
        if self.next == self.buffer.len() {
            return (Ok(0), self);
        }
        let grant = match coordinator::reserve(self.coordinator, self.job, requested, 1) {
            Ok(grant) => grant,
            Err(error) => return (Err(WorkspaceFailure::Coordinator(error)), self),
        };
        let (used, next) = scrub(self.buffer, self.next, grant);
        self.next = next;
        // Settlement precedes observing the scan, as in the checking phase.
        match coordinator::settle(self.coordinator, self.job, used) {
            Ok(()) => (Ok(used), self),
            Err(error) => {
                self.budget_fault = Some(error);
                (Err(WorkspaceFailure::Coordinator(error)), self)
            }
        }
    }

    /// Leaves the cleaning phase only when the whole buffer and the owned
    /// reference table are clean. Otherwise the scan is returned unchanged.
    pub fn finish(self) -> Result<(), (WorkspaceFailure, Self)> {
        if let Some(error) = self.budget_fault {
            return Err((WorkspaceFailure::Coordinator(error), self));
        }
        if self.next < self.buffer.len() {
            return Err((WorkspaceFailure::CleanupIncomplete, self));
        }
        if !*self.reference_clean {
            return Err((WorkspaceFailure::CleanupIncomplete, self));
        }
        match coordinator::finish(self.coordinator, self.job) {
            Ok(()) => Ok(()),
            Err(error) => Err((WorkspaceFailure::Coordinator(error), self)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct FaultReserve {
        fail_at: usize,
        calls: usize,
    }
    impl Reserve for FaultReserve {
        fn reserve<T>(&mut self, buffer: &mut Vec<T>, count: usize) -> Result<(), ()> {
            self.calls += 1;
            if self.calls == self.fail_at {
                Err(())
            } else {
                SystemReserve.reserve(buffer, count)
            }
        }
    }

    fn limits() -> WorkspaceLimits {
        WorkspaceLimits {
            cells: 100,
            spans: 20,
            bytes: 4096,
        }
    }

    #[test]
    fn admission_precedes_both_allocations() {
        let mut reserve = FaultReserve {
            fail_at: 1,
            calls: 0,
        };
        for (n, m, limits) in [
            (
                2,
                2,
                WorkspaceLimits {
                    cells: 8,
                    ..limits()
                },
            ),
            (
                2,
                2,
                WorkspaceLimits {
                    spans: 3,
                    ..limits()
                },
            ),
            (
                2,
                2,
                WorkspaceLimits {
                    bytes: 1,
                    ..limits()
                },
            ),
            (usize::MAX, 0, limits()),
        ] {
            assert!(matches!(
                ReferenceWorkspace::with_reserver(n, m, limits, &mut reserve),
                Err(WorkspaceFailure::Admission(_))
            ));
            assert_eq!(reserve.calls, 0);
        }
    }

    #[test]
    fn either_allocation_can_fail_without_returning_a_workspace() {
        for fail_at in [1, 2] {
            let mut reserve = FaultReserve { fail_at, calls: 0 };
            assert!(matches!(
                ReferenceWorkspace::with_reserver(2, 2, limits(), &mut reserve),
                Err(WorkspaceFailure::Allocation)
            ));
            assert_eq!(reserve.calls, fail_at);
        }
    }

    #[test]
    fn actual_layout_exact_budget_and_reuse() {
        for (source, target) in [
            (b"".as_slice(), b"".as_slice()),
            (b"ab", b"bb"),
            (b"", b"insert"),
            (b"delete", b""),
        ] {
            let cells = (source.len() + 1) * (target.len() + 1);
            let spans = source.len() + target.len();
            let bytes = cells * size_of::<usize>() + spans * size_of::<Span>();
            let limit = WorkspaceLimits {
                cells,
                spans,
                bytes,
            };
            let mut w = ReferenceWorkspace::new(source.len(), target.len(), limit)
                .unwrap_or_else(|_| panic!("exact admission"));
            assert_eq!(
                (w.storage().cells, w.storage().spans, w.storage().bytes),
                (cells, spans, bytes)
            );
            let before = (
                w.table.as_ptr(),
                w.table.capacity(),
                w.spans.as_ptr(),
                w.spans.capacity(),
            );
            for _ in 0..2 {
                let plan = w.run(source, target).unwrap_or_else(|_| panic!("run"));
                assert_eq!(plan.source(), source);
                assert_eq!(plan.target(), target);
                assert!(matches!(plan.policy(), PolicyId::DpDeleteFirstV1));
            }
            assert_eq!(
                before,
                (
                    w.table.as_ptr(),
                    w.table.capacity(),
                    w.spans.as_ptr(),
                    w.spans.capacity()
                )
            );
            assert!(matches!(
                ReferenceWorkspace::new(
                    source.len(),
                    target.len(),
                    WorkspaceLimits {
                        bytes: bytes - 1,
                        ..limit
                    }
                ),
                Err(WorkspaceFailure::Admission(StorageError::ByteLimit))
            ));
        }
    }

    #[test]
    fn mismatched_input_lengths_preserve_buffers() {
        let mut w = ReferenceWorkspace::new(2, 2, limits()).unwrap_or_else(|_| panic!("new"));
        w.table.fill(123);
        for (source, target) in [(b"a".as_slice(), b"bb".as_slice()), (b"aa", b"b")] {
            assert!(matches!(
                w.run(source, target),
                Err(WorkspaceFailure::InputLengths)
            ));
            assert!(w.table.iter().all(|&x| x == 123));
            assert!(w.spans.iter().all(|s| s.len == 0));
        }
        assert!(w.run(b"aa", b"bb").is_ok());
    }
}

#[cfg(test)]
mod preparation_tests {
    use super::*;

    fn limits() -> WorkspaceLimits {
        WorkspaceLimits {
            cells: 100,
            spans: 20,
            bytes: 4096,
        }
    }

    fn snapshot(s: FuelSnapshot) -> (usize, usize, usize, bool, bool) {
        (s.computation, s.cleanup, s.grant, s.active, s.cleaning)
    }

    fn init_outcome(o: InitOutcome) -> u8 {
        match o {
            InitOutcome::Yield => 0,
            InitOutcome::Complete => 1,
            InitOutcome::Failed => 2,
        }
    }

    #[test]
    fn reservation_is_empty_and_every_step_initializes_exactly_one_slot() {
        let pending =
            ReferenceWorkspace::reserve(2, 2, limits()).unwrap_or_else(|_| panic!("reserve"));
        assert_eq!((pending.table.len(), pending.spans.len()), (0, 0));
        let mut pending = match pending.into_workspace() {
            Err(p) => p,
            Ok(_) => panic!("premature readiness"),
        };
        let buffers = (
            pending.table.as_ptr(),
            pending.table.capacity(),
            pending.spans.as_ptr(),
            pending.spans.capacity(),
        );
        let zero = pending.initialize(0);
        assert_eq!((zero.work_used, init_outcome(zero.outcome)), (0, 0));
        for done in 1usize..=13 {
            let report = pending.initialize(1);
            assert_eq!(report.work_used, 1);
            assert_eq!(init_outcome(report.outcome), u8::from(done == 13));
            assert_eq!(
                (pending.table.len(), pending.spans.len()),
                (done.min(9), done.saturating_sub(9))
            );
            assert!(pending.table.iter().all(|v| *v == 0));
            assert!(pending
                .spans
                .iter()
                .all(|s| s.len == 0 && matches!(s.kind, Kind::Keep)));
            assert_eq!(
                buffers,
                (
                    pending.table.as_ptr(),
                    pending.table.capacity(),
                    pending.spans.as_ptr(),
                    pending.spans.capacity()
                )
            );
        }
        let report = pending.initialize(usize::MAX);
        assert_eq!((report.work_used, init_outcome(report.outcome)), (0, 1));
        let mut ready = pending.into_workspace().unwrap_or_else(|_| panic!("ready"));
        assert!(ready.run(b"ab", b"bb").is_ok());
    }

    #[test]
    fn insufficient_physical_capacity_latches_before_any_growth() {
        for fail_cells in [true, false] {
            let mut pending =
                ReferenceWorkspace::reserve(1, 0, limits()).unwrap_or_else(|_| panic!("reserve"));
            if fail_cells {
                pending.table = Vec::new();
            } else {
                pending.spans = Vec::new();
            }
            let before = (pending.table.capacity(), pending.spans.capacity());
            let report = pending.initialize(100);
            assert_eq!(
                (report.work_used, init_outcome(report.outcome)),
                (if fail_cells { 1 } else { 3 }, 2)
            );
            assert_eq!(
                (pending.table.len(), pending.spans.len()),
                (if fail_cells { 0 } else { 2 }, 0)
            );
            let report = pending.initialize(100);
            assert_eq!((report.work_used, init_outcome(report.outcome)), (0, 2));
            assert_eq!(before, (pending.table.capacity(), pending.spans.capacity()));
            assert!(pending.into_workspace().is_err());
        }
    }

    #[test]
    fn one_ledger_covers_preparation_and_dp_without_replenishment() {
        let mut budget = fuel::new_ledger(29, 4).unwrap_or_else(|_| panic!("budget"));
        let mut pending =
            ReferenceWorkspace::reserve(2, 2, limits()).unwrap_or_else(|_| panic!("reserve"));
        let mut init_work = 0;
        for request in [0, 2, 5, 100] {
            let report = pending
                .initialize_budgeted(&mut budget, request)
                .unwrap_or_else(|_| panic!("initialize"));
            init_work += report.work_used;
            assert_eq!(
                snapshot(fuel::snapshot(&budget)),
                (25 - init_work, 4, 0, false, false)
            );
        }
        assert_eq!(init_work, 13);
        let report = pending
            .initialize_budgeted(&mut budget, usize::MAX)
            .unwrap_or_else(|_| panic!("terminal init"));
        assert_eq!((report.work_used, init_outcome(report.outcome)), (0, 1));
        let mut ready = pending.into_workspace().unwrap_or_else(|_| panic!("ready"));
        let mut execution = ready
            .start_budgeted(b"ab", b"bb", &mut budget)
            .unwrap_or_else(|_| panic!("start"));
        let mut diff_work = 0;
        for request in [0, 3, 2, 100] {
            let (report, next) = execution.advance(request);
            execution = next;
            let report = report.unwrap_or_else(|_| panic!("advance"));
            diff_work += report.work_used;
            assert_eq!(
                snapshot(execution.fuel_snapshot()),
                (12 - diff_work, 4, 0, false, false)
            );
        }
        assert_eq!(diff_work, 12);
        let (report, execution) = execution.advance(usize::MAX);
        let report = report.unwrap_or_else(|_| panic!("terminal diff"));
        assert_eq!(report.work_used, 0);
        assert!(matches!(report.outcome, DiffOutcome::Complete(3)));
        let candidate = execution
            .into_candidate()
            .unwrap_or_else(|| panic!("candidate"));
        let (source, target, spans, budget) = candidate.into_parts();
        assert_eq!((source, target), (b"ab".as_slice(), b"bb".as_slice()));
        assert!(validate(source, target, spans, PolicyId::DpDeleteFirstV1).is_ok());
        assert_eq!(snapshot(fuel::snapshot(budget)), (0, 4, 0, false, false));
        assert!(fuel::start_cleanup(budget).is_ok());
        assert_eq!(snapshot(fuel::snapshot(budget)), (0, 4, 0, false, true));
    }

    #[test]
    fn exhaustion_zero_requests_and_cleanup_preserve_pending_buffers() {
        let mut budget = fuel::new_ledger(7, 2).unwrap_or_else(|_| panic!("budget"));
        let mut pending =
            ReferenceWorkspace::reserve(2, 2, limits()).unwrap_or_else(|_| panic!("reserve"));
        let first = pending
            .initialize_budgeted(&mut budget, 2)
            .unwrap_or_else(|_| panic!("first"));
        let second = pending
            .initialize_budgeted(&mut budget, 100)
            .unwrap_or_else(|_| panic!("second"));
        assert_eq!((first.work_used, second.work_used), (2, 3));
        assert_eq!((pending.table.len(), pending.spans.len()), (5, 0));
        let before = snapshot(fuel::snapshot(&budget));
        assert!(matches!(
            pending.initialize_budgeted(&mut budget, 1),
            Err(WorkspaceFailure::Fuel(FuelError::Exhausted))
        ));
        assert_eq!(snapshot(fuel::snapshot(&budget)), before);
        let zero = pending
            .initialize_budgeted(&mut budget, 0)
            .unwrap_or_else(|_| panic!("zero"));
        assert_eq!((zero.work_used, init_outcome(zero.outcome)), (0, 0));
        assert!(fuel::start_cleanup(&mut budget).is_ok());
        assert!(matches!(
            pending.initialize_budgeted(&mut budget, 1),
            Err(WorkspaceFailure::CleanupPhase)
        ));
        assert_eq!(snapshot(fuel::snapshot(&budget)), (0, 2, 0, false, true));
        assert_eq!((pending.table.len(), pending.spans.len()), (5, 0));
        assert!(pending.into_workspace().is_err());
    }

    #[test]
    fn exhausted_diff_never_exposes_partial_candidates() {
        let mut ready = ReferenceWorkspace::new(2, 2, limits()).unwrap_or_else(|_| panic!("new"));
        let mut budget = fuel::new_ledger(2, 1).unwrap_or_else(|_| panic!("budget"));
        let execution = ready
            .start_budgeted(b"ab", b"bb", &mut budget)
            .unwrap_or_else(|_| panic!("start"));
        let (report, execution) = execution.advance(10);
        let report = report.unwrap_or_else(|_| panic!("first"));
        assert_eq!(report.work_used, 1);
        assert!(matches!(report.outcome, DiffOutcome::Yield));
        let before = snapshot(execution.fuel_snapshot());
        let (report, execution) = execution.advance(1);
        assert!(matches!(
            report,
            Err(WorkspaceFailure::Fuel(FuelError::Exhausted))
        ));
        assert_eq!(snapshot(execution.fuel_snapshot()), before);
        assert!(execution.into_candidate().is_none());
        assert_eq!(snapshot(fuel::snapshot(&budget)), (0, 1, 0, false, false));
    }

    #[test]
    fn active_or_cleanup_ledgers_cannot_start_computation() {
        let mut ready = ReferenceWorkspace::new(0, 0, limits()).unwrap_or_else(|_| panic!("new"));
        let mut budget = fuel::new_ledger(3, 1).unwrap_or_else(|_| panic!("budget"));
        assert!(fuel::reserve(&mut budget, 1, 1).is_ok());
        assert!(matches!(
            ready.start_budgeted(b"", b"", &mut budget),
            Err(WorkspaceFailure::Fuel(FuelError::ActiveGrant))
        ));
        assert!(fuel::settle(&mut budget, 0).is_ok());
        assert!(fuel::start_cleanup(&mut budget).is_ok());
        assert!(matches!(
            ready.start_budgeted(b"", b"", &mut budget),
            Err(WorkspaceFailure::CleanupPhase)
        ));
        assert_eq!(snapshot(fuel::snapshot(&budget)), (2, 1, 0, false, true));
    }

    #[test]
    fn admitted_limit_binds_before_surplus_capacity() {
        let mut pending =
            ReferenceWorkspace::reserve(1, 1, limits()).unwrap_or_else(|_| panic!("reserve"));
        assert_eq!((pending.storage().cells, pending.storage().spans), (4, 2));
        // Surplus physical capacity beyond the admitted request.
        pending.table.reserve(10);
        pending.spans.reserve(10);
        assert!(pending.table.capacity() > 4);
        assert!(pending.spans.capacity() > 2);
        let report = pending.initialize(usize::MAX);
        assert_eq!((report.work_used, init_outcome(report.outcome)), (6, 1));
        // The admitted request, not the physical capacity, bounds every push.
        assert_eq!((pending.table.len(), pending.spans.len()), (4, 2));
        let report = pending.initialize(usize::MAX);
        assert_eq!((report.work_used, init_outcome(report.outcome)), (0, 1));
        let mut ready = pending.into_workspace().unwrap_or_else(|_| panic!("ready"));
        assert!(ready.run(b"a", b"b").is_ok());
    }

    #[test]
    fn failed_preparation_report_settles_actual_work() {
        let mut budget = fuel::new_ledger(10, 2).unwrap_or_else(|_| panic!("budget"));
        let mut pending =
            ReferenceWorkspace::reserve(1, 1, limits()).unwrap_or_else(|_| panic!("reserve"));
        let first = pending
            .initialize_budgeted(&mut budget, 3)
            .unwrap_or_else(|_| panic!("first"));
        assert_eq!((first.work_used, init_outcome(first.outcome)), (3, 0));
        assert_eq!(snapshot(fuel::snapshot(&budget)), (5, 2, 0, false, false));
        // The provider rejects the next cell; the failed attempt is still charged.
        pending.table = Vec::new();
        let failed = pending
            .initialize_budgeted(&mut budget, 5)
            .unwrap_or_else(|_| panic!("failed"));
        assert_eq!((failed.work_used, init_outcome(failed.outcome)), (1, 2));
        assert_eq!(snapshot(fuel::snapshot(&budget)), (4, 2, 0, false, false));
        // Failure is latched: terminal calls charge nothing and expose no workspace.
        let again = pending
            .initialize_budgeted(&mut budget, 5)
            .unwrap_or_else(|_| panic!("again"));
        assert_eq!((again.work_used, init_outcome(again.outcome)), (0, 2));
        assert_eq!(snapshot(fuel::snapshot(&budget)), (4, 2, 0, false, false));
        assert!(pending.into_workspace().is_err());
        // The protected cleanup pool is untouched.
        assert!(fuel::start_cleanup(&mut budget).is_ok());
        assert_eq!(snapshot(fuel::snapshot(&budget)), (4, 2, 0, false, true));
    }

    #[test]
    fn failed_engine_report_settles_actual_work() {
        let mut ready = ReferenceWorkspace::new(2, 2, limits()).unwrap_or_else(|_| panic!("new"));
        // Force output-capacity failure on the first traceback transition.
        ready.spans.truncate(0);
        let mut budget = fuel::new_ledger(40, 2).unwrap_or_else(|_| panic!("budget"));
        let mut execution = ready
            .start_budgeted(b"ab", b"bb", &mut budget)
            .unwrap_or_else(|_| panic!("start"));
        let (report, next) = execution.advance(usize::MAX);
        execution = next;
        let report = report.unwrap_or_else(|_| panic!("advance"));
        // Nine cell units plus the charged failing transition.
        assert_eq!(report.work_used, 10);
        assert!(matches!(
            report.outcome,
            DiffOutcome::Failed(DiffError::OutputCapacity)
        ));
        assert_eq!(
            snapshot(execution.fuel_snapshot()),
            (28, 2, 0, false, false)
        );
        // The failed report settled; repeated terminal calls charge nothing.
        let (report, execution) = execution.advance(usize::MAX);
        let report = report.unwrap_or_else(|_| panic!("terminal"));
        assert_eq!(report.work_used, 0);
        assert!(matches!(report.outcome, DiffOutcome::Failed(_)));
        assert_eq!(
            snapshot(execution.fuel_snapshot()),
            (28, 2, 0, false, false)
        );
        assert!(execution.into_candidate().is_none());
        assert_eq!(snapshot(fuel::snapshot(&budget)), (28, 2, 0, false, false));
    }

    #[test]
    fn tampered_readiness_and_latched_faults_are_rejected() {
        let mut pending =
            ReferenceWorkspace::reserve(1, 1, limits()).unwrap_or_else(|_| panic!("reserve"));
        // A completed outcome with short buffers is not ready.
        pending.initialization = initialization::start(0, 0);
        let mut pending = match pending.into_workspace() {
            Err(p) => p,
            Ok(_) => panic!("premature readiness"),
        };
        // A latched budget fault blocks every entry point.
        pending.budget_fault = Some(FuelError::Overreported);
        let report = pending.initialize(10);
        assert_eq!((report.work_used, init_outcome(report.outcome)), (0, 2));
        let mut budget = fuel::new_ledger(5, 1).unwrap_or_else(|_| panic!("budget"));
        assert!(matches!(
            pending.initialize_budgeted(&mut budget, 1),
            Err(WorkspaceFailure::Fuel(FuelError::Overreported))
        ));
        assert_eq!(snapshot(fuel::snapshot(&budget)), (4, 1, 0, false, false));
        assert!(pending.into_workspace().is_err());
    }
}

#[cfg(test)]
mod coordinator_tests {
    use super::*;

    fn limits() -> WorkspaceLimits {
        WorkspaceLimits {
            cells: 100,
            spans: 20,
            bytes: 4096,
        }
    }

    fn job() -> JobRef {
        JobRef {
            job: 7,
            request: 3,
            generation: 1,
        }
    }

    fn fuel_view(s: FuelSnapshot) -> (usize, usize, usize, bool, bool) {
        (s.computation, s.cleanup, s.grant, s.active, s.cleaning)
    }

    fn phase_name(p: Phase) -> &'static str {
        match p {
            Phase::Preparing => "preparing",
            Phase::Diffing => "diffing",
            Phase::Checking => "checking",
            Phase::Encoding => "encoding",
            Phase::Cleaning => "cleaning",
            Phase::Done => "done",
            Phase::Failed => "failed",
        }
    }

    fn init_outcome(o: InitOutcome) -> u8 {
        match o {
            InitOutcome::Yield => 0,
            InitOutcome::Complete => 1,
            InitOutcome::Failed => 2,
        }
    }

    struct FaultReserve {
        fail_at: usize,
        calls: usize,
    }
    impl Reserve for FaultReserve {
        fn reserve<T>(&mut self, buffer: &mut Vec<T>, count: usize) -> Result<(), ()> {
            self.calls += 1;
            if self.calls == self.fail_at {
                Err(())
            } else {
                SystemReserve.reserve(buffer, count)
            }
        }
    }

    #[test]
    fn admission_binds_storage_ledger_and_job() {
        let job = job();
        let job_coord =
            JobCoordinator::admit(job, 2, 2, limits(), 29, 4).unwrap_or_else(|_| panic!("admit"));
        let s = job_coord.snapshot();
        assert_eq!((s.job.job, s.job.request, s.job.generation), (7, 3, 1));
        assert_eq!(phase_name(s.phase), "preparing");
        assert_eq!(fuel_view(s.fuel), (25, 4, 0, false, false));
        assert!(matches!(
            JobCoordinator::admit(job, 2, 2, limits(), 2, 3),
            Err(WorkspaceFailure::Coordinator(
                CoordinatorError::CleanupLimit
            ))
        ));
        // A failed reservation drops partial buffers and leaves no coordinator.
        let mut reserve = FaultReserve {
            fail_at: 1,
            calls: 0,
        };
        assert!(matches!(
            JobCoordinator::admit_with_reserver(job, 2, 2, limits(), 29, 4, &mut reserve),
            Err(WorkspaceFailure::Allocation)
        ));
        assert_eq!(reserve.calls, 1);
    }

    #[test]
    fn one_ledger_covers_preparation_and_dp_without_replenishment() {
        let job = job();
        let mut job_coord =
            JobCoordinator::admit(job, 2, 2, limits(), 29, 4).unwrap_or_else(|_| panic!("admit"));
        let mut init_work = 0;
        for request in [0, 2, 5, 100] {
            let report = job_coord
                .initialize(request)
                .unwrap_or_else(|_| panic!("initialize"));
            init_work += report.work_used;
            assert_eq!(
                fuel_view(job_coord.snapshot().fuel),
                (25 - init_work, 4, 0, false, false)
            );
        }
        assert_eq!(init_work, 13);
        let report = job_coord
            .initialize(usize::MAX)
            .unwrap_or_else(|_| panic!("terminal init"));
        assert_eq!((report.work_used, init_outcome(report.outcome)), (0, 1));
        job_coord
            .enter_diffing()
            .unwrap_or_else(|_| panic!("enter diffing"));
        assert_eq!(phase_name(job_coord.snapshot().phase), "diffing");
        let mut execution = job_coord
            .start_diffing(b"ab", b"bb")
            .unwrap_or_else(|_| panic!("start"));
        let mut diff_work = 0;
        for request in [0, 3, 2, 100] {
            let (report, next) = execution.advance(request);
            execution = next;
            let report = report.unwrap_or_else(|_| panic!("advance"));
            diff_work += report.work_used;
            assert_eq!(
                fuel_view(execution.snapshot().fuel),
                (12 - diff_work, 4, 0, false, false)
            );
        }
        assert_eq!(diff_work, 12);
        let (report, execution) = execution.advance(usize::MAX);
        let report = report.unwrap_or_else(|_| panic!("terminal diff"));
        assert_eq!(report.work_used, 0);
        assert!(matches!(report.outcome, DiffOutcome::Complete(3)));
        let candidate = execution
            .into_candidate()
            .unwrap_or_else(|| panic!("candidate"));
        let (source, target, spans, kernel) = candidate.into_parts();
        assert_eq!((source, target), (b"ab".as_slice(), b"bb".as_slice()));
        assert!(validate(source, target, spans, PolicyId::DpDeleteFirstV1).is_ok());
        assert_eq!(
            fuel_view(coordinator::snapshot(kernel).fuel),
            (0, 4, 0, false, false)
        );
        // The candidate borrow ends here; the coordinator drives the rest.
        job_coord
            .enter_checking()
            .unwrap_or_else(|_| panic!("enter checking"));
        job_coord
            .enter_encoding()
            .unwrap_or_else(|_| panic!("enter encoding"));
        job_coord
            .start_cleanup()
            .unwrap_or_else(|_| panic!("cleanup"));
        job_coord.finish().unwrap_or_else(|_| panic!("finish"));
        let s = job_coord.snapshot();
        assert_eq!(phase_name(s.phase), "done");
        assert_eq!(fuel_view(s.fuel), (0, 4, 0, false, true));
        // Done is terminal for computation.
        assert!(matches!(
            coordinator::reserve(&mut job_coord.coordinator, job, 1, 1),
            Err(CoordinatorError::Terminal)
        ));
    }

    #[test]
    fn faults_at_each_reservation_position_preserve_state() {
        let job = job();
        // Preparation reservation fault: exhaustion.
        let mut job_coord =
            JobCoordinator::admit(job, 2, 2, limits(), 7, 2).unwrap_or_else(|_| panic!("admit"));
        let first = job_coord.initialize(2).unwrap_or_else(|_| panic!("first"));
        let second = job_coord
            .initialize(100)
            .unwrap_or_else(|_| panic!("second"));
        assert_eq!((first.work_used, second.work_used), (2, 3));
        assert_eq!(
            (job_coord.pending.table.len(), job_coord.pending.spans.len()),
            (5, 0)
        );
        let before = job_coord.snapshot();
        assert!(matches!(
            job_coord.initialize(1),
            Err(WorkspaceFailure::Coordinator(CoordinatorError::Fuel(
                FuelError::Exhausted
            )))
        ));
        assert_eq!(fuel_view(job_coord.snapshot().fuel), fuel_view(before.fuel));
        assert_eq!(phase_name(job_coord.snapshot().phase), "preparing");
        // A zero grant is still outstanding and must be settled.
        let zero = job_coord.initialize(0).unwrap_or_else(|_| panic!("zero"));
        assert_eq!((zero.work_used, init_outcome(zero.outcome)), (0, 0));
        assert_eq!(
            fuel_view(job_coord.snapshot().fuel),
            (0, 2, 0, false, false)
        );
        // Cleanup stays reachable; preparation cannot burn the cleanup pool.
        job_coord
            .start_cleanup()
            .unwrap_or_else(|_| panic!("cleanup"));
        assert!(matches!(
            job_coord.initialize(1),
            Err(WorkspaceFailure::Coordinator(CoordinatorError::Phase))
        ));
        assert_eq!(fuel_view(job_coord.snapshot().fuel), (0, 2, 0, false, true));
        assert_eq!(
            (job_coord.pending.table.len(), job_coord.pending.spans.len()),
            (5, 0)
        );
    }

    #[test]
    fn exhausted_diff_never_exposes_partial_candidates() {
        let job = job();
        let mut job_coord =
            JobCoordinator::admit(job, 2, 2, limits(), 16, 1).unwrap_or_else(|_| panic!("admit"));
        // Preparation: 13 units, leaving 2 for the DP session.
        let report = job_coord
            .initialize(usize::MAX)
            .unwrap_or_else(|_| panic!("prepare"));
        assert_eq!((report.work_used, init_outcome(report.outcome)), (13, 1));
        job_coord
            .enter_diffing()
            .unwrap_or_else(|_| panic!("enter diffing"));
        let mut execution = job_coord
            .start_diffing(b"ab", b"bb")
            .unwrap_or_else(|_| panic!("start"));
        let (report, next) = execution.advance(10);
        execution = next;
        let report = report.unwrap_or_else(|_| panic!("first"));
        assert_eq!(report.work_used, 2);
        assert!(matches!(report.outcome, DiffOutcome::Yield));
        let before = execution.snapshot();
        let (report, execution) = execution.advance(1);
        assert!(matches!(
            report,
            Err(WorkspaceFailure::Coordinator(CoordinatorError::Fuel(
                FuelError::Exhausted
            )))
        ));
        assert_eq!(fuel_view(execution.snapshot().fuel), fuel_view(before.fuel));
        assert!(execution.into_candidate().is_none());
        assert_eq!(
            fuel_view(job_coord.snapshot().fuel),
            (0, 1, 0, false, false)
        );
    }

    #[test]
    fn failed_preparation_settles_actual_work_and_cleanup_stays_reachable() {
        let job = job();
        let mut job_coord =
            JobCoordinator::admit(job, 1, 1, limits(), 10, 2).unwrap_or_else(|_| panic!("admit"));
        let first = job_coord.initialize(3).unwrap_or_else(|_| panic!("first"));
        assert_eq!((first.work_used, init_outcome(first.outcome)), (3, 0));
        assert_eq!(
            fuel_view(job_coord.snapshot().fuel),
            (5, 2, 0, false, false)
        );
        // The provider rejects the next cell; the failed attempt is still charged.
        job_coord.pending.table = Vec::new();
        let failed = job_coord.initialize(5).unwrap_or_else(|_| panic!("failed"));
        assert_eq!((failed.work_used, init_outcome(failed.outcome)), (1, 2));
        assert_eq!(
            fuel_view(job_coord.snapshot().fuel),
            (4, 2, 0, false, false)
        );
        // Failure is latched: terminal calls charge nothing.
        let again = job_coord.initialize(5).unwrap_or_else(|_| panic!("again"));
        assert_eq!((again.work_used, init_outcome(again.outcome)), (0, 2));
        assert_eq!(
            fuel_view(job_coord.snapshot().fuel),
            (4, 2, 0, false, false)
        );
        // The worker fault latches Failed; cleanup remains reachable.
        job_coord.fail().unwrap_or_else(|_| panic!("fail"));
        assert_eq!(phase_name(job_coord.snapshot().phase), "failed");
        let blocked = job_coord
            .initialize(1)
            .unwrap_or_else(|_| panic!("blocked"));
        assert_eq!((blocked.work_used, init_outcome(blocked.outcome)), (0, 2));
        job_coord
            .start_cleanup()
            .unwrap_or_else(|_| panic!("cleanup"));
        job_coord.finish().unwrap_or_else(|_| panic!("finish"));
        assert_eq!(phase_name(job_coord.snapshot().phase), "done");
        assert_eq!(fuel_view(job_coord.snapshot().fuel), (4, 2, 0, false, true));
    }

    #[test]
    fn correlation_and_phase_errors_preserve_the_coordinator() {
        let job = job();
        let stranger = JobRef {
            job: 7,
            request: 3,
            generation: 2,
        };
        let mut job_coord =
            JobCoordinator::admit(job, 2, 2, limits(), 29, 4).unwrap_or_else(|_| panic!("admit"));
        // Correlation is checked identity only.
        let before = job_coord.snapshot();
        assert!(matches!(
            coordinator::reserve(&mut job_coord.coordinator, stranger, 1, 1),
            Err(CoordinatorError::Correlation)
        ));
        assert!(matches!(
            coordinator::enter_diffing(&mut job_coord.coordinator, stranger),
            Err(CoordinatorError::Correlation)
        ));
        assert_eq!(fuel_view(job_coord.snapshot().fuel), fuel_view(before.fuel));
        // Phase order is fixed.
        assert!(matches!(
            job_coord.enter_checking(),
            Err(WorkspaceFailure::Coordinator(CoordinatorError::Phase))
        ));
        assert!(matches!(
            job_coord.finish(),
            Err(WorkspaceFailure::Coordinator(CoordinatorError::Phase))
        ));
        // The DP session requires the Diffing phase.
        assert!(matches!(
            job_coord.start_diffing(b"ab", b"bb"),
            Err(WorkspaceFailure::Coordinator(CoordinatorError::Phase))
        ));
        job_coord
            .enter_diffing()
            .unwrap_or_else(|_| panic!("enter diffing"));
        // Preparation cannot continue outside the Preparing phase.
        assert!(matches!(
            job_coord.initialize(1),
            Err(WorkspaceFailure::Coordinator(CoordinatorError::Phase))
        ));
        assert_eq!(
            fuel_view(job_coord.snapshot().fuel),
            (25, 4, 0, false, false)
        );
        // A completed preparation still binds the admitted input lengths.
        let mut ready =
            JobCoordinator::admit(job, 2, 2, limits(), 29, 4).unwrap_or_else(|_| panic!("admit"));
        let report = ready
            .initialize(usize::MAX)
            .unwrap_or_else(|_| panic!("prepare"));
        assert_eq!((report.work_used, init_outcome(report.outcome)), (13, 1));
        ready
            .enter_diffing()
            .unwrap_or_else(|_| panic!("enter diffing"));
        assert!(matches!(
            ready.start_diffing(b"a", b"bb"),
            Err(WorkspaceFailure::InputLengths)
        ));
        assert!(ready.start_diffing(b"ab", b"bb").is_ok());
    }

    #[test]
    fn checking_composes_with_dp_under_one_ledger() {
        let job = job();
        let mut job_coord =
            JobCoordinator::admit(job, 2, 2, limits(), 34, 4).unwrap_or_else(|_| panic!("admit"));
        let init = job_coord
            .initialize(usize::MAX)
            .unwrap_or_else(|_| panic!("initialize"));
        assert_eq!(init.work_used, 13);
        job_coord
            .enter_diffing()
            .unwrap_or_else(|_| panic!("enter diffing"));
        let execution = job_coord
            .start_diffing(b"ab", b"bb")
            .unwrap_or_else(|_| panic!("start"));
        let (report, execution) = execution.advance(usize::MAX);
        let report = report.unwrap_or_else(|_| panic!("diff"));
        assert_eq!(report.work_used, 12);
        let candidate = execution
            .into_candidate()
            .unwrap_or_else(|| panic!("candidate"));
        // The DP outcome alone is not a plan: checking must run under the same ledger.
        let checking = candidate
            .begin_checking()
            .unwrap_or_else(|_| panic!("begin checking"));
        assert_eq!(phase_name(checking.snapshot().phase), "checking");
        let (report, checking) = checking.advance(2);
        let report = report.unwrap_or_else(|_| panic!("first check"));
        assert_eq!(report.work_used, 2);
        assert!(matches!(report.outcome, PlanOutcome::Yield));
        let (report, checking) = checking.advance(3);
        let report = report.unwrap_or_else(|_| panic!("second check"));
        assert_eq!(report.work_used, 3);
        assert!(matches!(report.outcome, PlanOutcome::Complete));
        assert_eq!(fuel_view(checking.snapshot().fuel), (0, 4, 0, false, false));
        let (report, checking) = checking.advance(100);
        let report = report.unwrap_or_else(|_| panic!("terminal check"));
        assert_eq!(report.work_used, 0);
        let plan = match checking.into_plan() {
            Some(Ok(plan)) => plan,
            _ => panic!("completed checking yields the plan"),
        };
        assert_eq!(
            (plan.source(), plan.target()),
            (b"ab".as_slice(), b"bb".as_slice())
        );
        assert!(matches!(plan.policy(), PolicyId::DpDeleteFirstV1));
    }

    #[test]
    fn rejected_plan_reports_its_typed_error_after_its_work() {
        let job = job();
        let mut job_coord =
            JobCoordinator::admit(job, 2, 2, limits(), 10, 2).unwrap_or_else(|_| panic!("admit"));
        job_coord
            .enter_diffing()
            .unwrap_or_else(|_| panic!("enter diffing"));
        job_coord
            .enter_checking()
            .unwrap_or_else(|_| panic!("enter checking"));
        let spans = [Span {
            kind: Kind::Keep,
            len: 2,
        }];
        let checking = job_coord
            .start_checking(b"ab", b"bb", &spans)
            .unwrap_or_else(|_| panic!("start checking"));
        let (report, checking) = checking.advance(usize::MAX);
        let report = report.unwrap_or_else(|_| panic!("advance"));
        // One inspection and one mismatching byte, then the latched failure.
        assert_eq!(report.work_used, 2);
        assert!(matches!(
            report.outcome,
            PlanOutcome::Failed(PlanError::UnequalKeep)
        ));
        assert_eq!(fuel_view(checking.snapshot().fuel), (6, 2, 0, false, false));
        assert!(matches!(
            checking.into_plan(),
            Some(Err(WorkspaceFailure::Plan(PlanError::UnequalKeep)))
        ));
    }

    #[test]
    fn checking_exhaustion_is_typed_and_yields_no_plan() {
        let job = job();
        let mut job_coord =
            JobCoordinator::admit(job, 2, 2, limits(), 3, 0).unwrap_or_else(|_| panic!("admit"));
        job_coord
            .enter_diffing()
            .unwrap_or_else(|_| panic!("enter diffing"));
        job_coord
            .enter_checking()
            .unwrap_or_else(|_| panic!("enter checking"));
        let spans = [
            Span {
                kind: Kind::Delete,
                len: 1,
            },
            Span {
                kind: Kind::Keep,
                len: 1,
            },
            Span {
                kind: Kind::Insert,
                len: 1,
            },
        ];
        let checking = job_coord
            .start_checking(b"ab", b"bb", &spans)
            .unwrap_or_else(|_| panic!("start checking"));
        let (report, checking) = checking.advance(usize::MAX);
        let report = report.unwrap_or_else(|_| panic!("first grant"));
        assert_eq!(report.work_used, 3);
        assert!(matches!(report.outcome, PlanOutcome::Yield));
        assert_eq!(fuel_view(checking.snapshot().fuel), (0, 0, 0, false, false));
        let (report, checking) = checking.advance(usize::MAX);
        assert!(matches!(
            report,
            Err(WorkspaceFailure::Coordinator(CoordinatorError::Fuel(
                FuelError::Exhausted
            )))
        ));
        assert_eq!(fuel_view(checking.snapshot().fuel), (0, 0, 0, false, false));
        assert!(checking.into_plan().is_none());
    }

    #[test]
    fn checking_requires_its_phase() {
        let job = job();
        let mut job_coord =
            JobCoordinator::admit(job, 2, 2, limits(), 10, 2).unwrap_or_else(|_| panic!("admit"));
        let spans: &[Span] = &[];
        assert!(matches!(
            job_coord.start_checking(b"", b"", spans),
            Err(WorkspaceFailure::Coordinator(CoordinatorError::Phase))
        ));
        job_coord
            .enter_diffing()
            .unwrap_or_else(|_| panic!("enter diffing"));
        assert!(matches!(
            job_coord.start_checking(b"", b"", spans),
            Err(WorkspaceFailure::Coordinator(CoordinatorError::Phase))
        ));
    }
    #[test]
    fn cleanup_scan_zeroes_the_buffer_and_charges_only_the_bytes_used() {
        let job = job();
        let mut job_coord =
            JobCoordinator::admit(job, 2, 2, limits(), 29, 4).unwrap_or_else(|_| panic!("admit"));
        let mut buffer = vec![0xa5u8; 3];
        let cleaning = job_coord
            .clean(&mut buffer)
            .unwrap_or_else(|_| panic!("clean"));
        assert_eq!(fuel_view(cleaning.snapshot().fuel), (25, 4, 0, false, true));
        // A grant larger than the bytes remaining is charged only those bytes.
        let (r, cleaning) = cleaning.advance(100);
        assert_eq!(r.ok(), Some(3));
        assert_eq!(cleaning.scrubbed(), 3);
        assert_eq!(fuel_view(cleaning.snapshot().fuel), (25, 1, 0, false, true));
        // A finished scan charges nothing.
        let (r, cleaning) = cleaning.advance(5);
        assert_eq!(r.ok(), Some(0));
        assert_eq!(fuel_view(cleaning.snapshot().fuel), (25, 1, 0, false, true));
        assert!(cleaning.finish().is_ok());
        assert_eq!(buffer, vec![0u8; 3]);
        assert_eq!(phase_name(job_coord.snapshot().phase), "done");
        // The cleaning flag is irreversible; the cleanup pool keeps its balance.
        assert_eq!(
            fuel_view(job_coord.snapshot().fuel),
            (25, 1, 0, false, true)
        );
    }

    #[test]
    fn incomplete_cleanup_refuses_finish_and_resumes() {
        let job = job();
        let mut job_coord =
            JobCoordinator::admit(job, 2, 2, limits(), 29, 4).unwrap_or_else(|_| panic!("admit"));
        let mut buffer = vec![1u8; 3];
        let cleaning = job_coord
            .clean(&mut buffer)
            .unwrap_or_else(|_| panic!("clean"));
        let (r, cleaning) = cleaning.advance(1);
        assert_eq!(r.ok(), Some(1));
        let cleaning = match cleaning.finish() {
            Err((WorkspaceFailure::CleanupIncomplete, cleaning)) => cleaning,
            _ => panic!("an incomplete scan must not finish"),
        };
        let (r, cleaning) = cleaning.advance(2);
        assert_eq!(r.ok(), Some(2));
        assert!(cleaning.finish().is_ok());
        assert_eq!(buffer, vec![0u8; 3]);
        assert_eq!(phase_name(job_coord.snapshot().phase), "done");
    }

    #[test]
    fn exhausted_cleanup_pool_is_typed_and_keeps_the_cursor() {
        let job = job();
        let mut job_coord =
            JobCoordinator::admit(job, 2, 2, limits(), 29, 4).unwrap_or_else(|_| panic!("admit"));
        let mut buffer = vec![7u8; 10];
        let cleaning = job_coord
            .clean(&mut buffer)
            .unwrap_or_else(|_| panic!("clean"));
        let (r, cleaning) = cleaning.advance(10);
        assert_eq!(r.ok(), Some(4));
        let (r, cleaning) = cleaning.advance(1);
        assert!(matches!(
            r,
            Err(WorkspaceFailure::Coordinator(CoordinatorError::Fuel(
                FuelError::Exhausted
            )))
        ));
        assert_eq!(cleaning.scrubbed(), 4);
        assert!(matches!(
            cleaning.finish(),
            Err((WorkspaceFailure::CleanupIncomplete, _))
        ));
        assert_eq!(buffer[..4], [0u8; 4]);
        assert_eq!(buffer[4..], [7u8; 6]);
        assert_eq!(phase_name(job_coord.snapshot().phase), "cleaning");
    }
    /// The mixed plan of the bounded spool tests: four spans, one wide count.
    fn encoding_fixture() -> (Vec<u8>, Vec<u8>, Vec<Span>, vdiff_contracts::vdp1::Limits) {
        let source = vec![0x31; 514];
        let mut target = vec![0x31; 257];
        target.extend((0..256).map(|i| i as u8));
        target.extend([0x31; 257]);
        target.extend([0xff, 0x00]);
        let spans = vec![
            Span {
                kind: Kind::Keep,
                len: 257,
            },
            Span {
                kind: Kind::Insert,
                len: 256,
            },
            Span {
                kind: Kind::Keep,
                len: 257,
            },
            Span {
                kind: Kind::Insert,
                len: 2,
            },
        ];
        let limits = vdiff_contracts::vdp1::Limits {
            source: 514,
            target: 772,
            operations: 4,
            payload: 294,
        };
        (source, target, spans, limits)
    }

    #[test]
    fn encoding_stages_the_closed_spool_bytes_under_one_ledger() {
        let (source, target, spans, plimits) = encoding_fixture();
        let validated = validate(&source, &target, &spans, PolicyId::Unspecified)
            .unwrap_or_else(|_| panic!("valid plan"));
        let mut reference = vec![0x56; 600];
        let sizes = vdiff_check::encoding::spool(&validated, plimits, &mut reference)
            .unwrap_or_else(|_| panic!("closed spool"));
        let mut job_coord = JobCoordinator::admit(job(), 2, 2, limits(), 1000, 100)
            .unwrap_or_else(|_| panic!("admit"));
        job_coord
            .enter_diffing()
            .unwrap_or_else(|_| panic!("diffing"));
        job_coord
            .enter_checking()
            .unwrap_or_else(|_| panic!("checking"));
        let mut out = vec![0x56; 600];
        let mut session = job_coord
            .start_encoding(validated, plimits, &mut out)
            .unwrap_or_else(|_| panic!("start"));
        assert_eq!(phase_name(session.snapshot().phase), "encoding");
        let grants = [144, 265, 9, 300, 1000];
        let mut total = 0;
        let mut k = 0;
        loop {
            assert!(k < 1000, "a grant pattern must finish");
            let requested = grants[k % grants.len()];
            k += 1;
            let (result, next) = session.advance(requested);
            session = next;
            match result {
                Ok(report) => {
                    assert!(report.work_used <= requested, "work within grant");
                    total += report.work_used;
                    if report.done {
                        break;
                    }
                }
                // A grant below the next unit waits for a larger request.
                Err(WorkspaceFailure::Coordinator(CoordinatorError::Fuel(
                    FuelError::BelowMinimum,
                ))) => {}
                Err(_) => panic!("unexpected encoding failure"),
            }
        }
        assert_eq!(total, sizes.total, "work equals the staged bytes");
        assert_eq!(
            fuel_view(session.snapshot().fuel),
            (900 - sizes.total, 100, 0, false, false)
        );
        let staged = match session.into_staged() {
            Some(Ok(buffer)) => buffer,
            _ => panic!("a completed session yields the staged buffer"),
        };
        assert_eq!(staged, &reference[..]);
    }

    #[test]
    fn encoding_refuses_a_grant_below_the_next_unit_and_keeps_its_state() {
        let (source, target, spans, plimits) = encoding_fixture();
        let validated = validate(&source, &target, &spans, PolicyId::Unspecified)
            .unwrap_or_else(|_| panic!("valid plan"));
        let mut job_coord = JobCoordinator::admit(job(), 2, 2, limits(), 1000, 100)
            .unwrap_or_else(|_| panic!("admit"));
        job_coord
            .enter_diffing()
            .unwrap_or_else(|_| panic!("diffing"));
        job_coord
            .enter_checking()
            .unwrap_or_else(|_| panic!("checking"));
        let mut out = vec![0x56; 600];
        let session = job_coord
            .start_encoding(validated, plimits, &mut out)
            .unwrap_or_else(|_| panic!("start"));
        let before = fuel_view(session.snapshot().fuel);
        let (result, session) = session.advance(143);
        assert!(matches!(
            result,
            Err(WorkspaceFailure::Coordinator(CoordinatorError::Fuel(
                FuelError::BelowMinimum
            )))
        ));
        assert_eq!(fuel_view(session.snapshot().fuel), before);
        drop(session);
        assert_eq!(out, vec![0x56; 600]);
    }

    #[test]
    fn encoding_exhaustion_is_typed_and_writes_nothing() {
        let (source, target, spans, plimits) = encoding_fixture();
        let validated = validate(&source, &target, &spans, PolicyId::Unspecified)
            .unwrap_or_else(|_| panic!("valid plan"));
        // The computation pool holds 50 bytes, below the 144-byte header unit.
        let mut job_coord = JobCoordinator::admit(job(), 2, 2, limits(), 100, 50)
            .unwrap_or_else(|_| panic!("admit"));
        job_coord
            .enter_diffing()
            .unwrap_or_else(|_| panic!("diffing"));
        job_coord
            .enter_checking()
            .unwrap_or_else(|_| panic!("checking"));
        let mut out = vec![0x56; 600];
        let session = job_coord
            .start_encoding(validated, plimits, &mut out)
            .unwrap_or_else(|_| panic!("start"));
        let (result, session) = session.advance(600);
        assert!(matches!(
            result,
            Err(WorkspaceFailure::Coordinator(CoordinatorError::Fuel(
                FuelError::Exhausted
            )))
        ));
        assert!(session.into_staged().is_none());
        assert_eq!(out, vec![0x56; 600]);
    }

    #[test]
    fn encoding_start_requires_its_phase_and_admits_nothing_on_error() {
        let (source, target, spans, plimits) = encoding_fixture();
        let validated = validate(&source, &target, &spans, PolicyId::Unspecified)
            .unwrap_or_else(|_| panic!("valid plan"));
        let mut job_coord = JobCoordinator::admit(job(), 2, 2, limits(), 1000, 100)
            .unwrap_or_else(|_| panic!("admit"));
        let mut out = vec![0x56; 600];
        assert!(matches!(
            job_coord.start_encoding(validated, plimits, &mut out),
            Err(WorkspaceFailure::Coordinator(CoordinatorError::Phase))
        ));
        assert_eq!(out, vec![0x56; 600]);
        assert_eq!(phase_name(job_coord.snapshot().phase), "preparing");
    }
    /// A test provider that records the bytes and the chunk lengths it is fed. Its
    /// digest depends on the bytes alone, so it is the same whatever the chunking.
    struct RecordingDigest;
    impl StreamingDigest for RecordingDigest {
        type State = (Vec<u8>, Vec<usize>);
        fn begin(&self) -> Self::State {
            (Vec::new(), Vec::new())
        }
        fn update(&self, state: &mut Self::State, bytes: &[u8]) {
            state.0.extend_from_slice(bytes);
            state.1.push(bytes.len());
        }
        fn finish(&self, state: Self::State) -> [u8; 32] {
            let mut out = [0u8; 32];
            out[..8].copy_from_slice(&(state.0.len() as u64).to_le_bytes());
            let checksum = state.0.iter().enumerate().fold(0u64, |acc, (i, b)| {
                acc.wrapping_add((i as u64 + 1) * *b as u64)
            });
            out[8..16].copy_from_slice(&checksum.to_le_bytes());
            out
        }
    }

    fn expected_digest(bytes: &[u8]) -> [u8; 32] {
        RecordingDigest.finish((bytes.to_vec(), vec![bytes.len()]))
    }

    /// Digests `input` through the encoding phase in grants of `grants`, and
    /// checks that the provider saw each byte once, in order, within each grant.
    fn digest_through(job_coord: &mut JobCoordinator, input: &[u8], grants: &[usize]) -> [u8; 32] {
        let mut digest = job_coord
            .start_digest(&RecordingDigest, input)
            .unwrap_or_else(|_| panic!("digest"));
        let mut k = 0;
        loop {
            assert!(k < 1000, "a grant pattern must finish");
            let requested = grants[k % grants.len()];
            k += 1;
            let (result, next) = digest.advance(requested);
            digest = next;
            match result {
                Ok(fed) => assert!(fed <= requested, "fed within the grant"),
                Err(_) => panic!("digest advance"),
            }
            if fed_all(&digest) {
                break;
            }
        }
        match digest.into_digest() {
            Some(Ok(value)) => value,
            _ => panic!("a finished digest yields its value"),
        }
    }

    fn fed_all<D: StreamingDigest>(digest: &JobDigest<'_, '_, D>) -> bool {
        digest_scan::done(digest.scan)
    }

    #[test]
    fn digest_feeds_each_input_once_in_order_under_one_ledger() {
        let (source, target, spans, plimits) = encoding_fixture();
        let validated = validate(&source, &target, &spans, PolicyId::Unspecified)
            .unwrap_or_else(|_| panic!("valid plan"));
        let mut job_coord = JobCoordinator::admit(job(), 2, 2, limits(), 5000, 100)
            .unwrap_or_else(|_| panic!("admit"));
        job_coord
            .enter_diffing()
            .unwrap_or_else(|_| panic!("diffing"));
        job_coord
            .enter_checking()
            .unwrap_or_else(|_| panic!("checking"));
        let mut out = vec![0x56; 600];
        let session = job_coord
            .start_encoding(validated, plimits, &mut out)
            .unwrap_or_else(|_| panic!("start"));
        let (report, session) = session.advance(1000);
        assert!(report.is_ok());
        let _ = session;
        let source_digest = digest_through(&mut job_coord, &source, &[7, 64, 1000]);
        assert_eq!(source_digest, expected_digest(&source));
        let target_digest = digest_through(&mut job_coord, &target, &[1, 300]);
        assert_eq!(target_digest, expected_digest(&target));
    }

    #[test]
    fn digest_requires_its_phase() {
        let mut job_coord = JobCoordinator::admit(job(), 2, 2, limits(), 1000, 100)
            .unwrap_or_else(|_| panic!("admit"));
        assert!(matches!(
            job_coord.start_digest(&RecordingDigest, b"abc"),
            Err(WorkspaceFailure::Coordinator(CoordinatorError::Phase))
        ));
    }
    /// The validated plan of the encoding fixture, admitted against the same spans.
    fn validated_plan<'a>(
        source: &'a [u8],
        target: &'a [u8],
        spans: &'a [Span],
    ) -> ValidatedPlan<'a> {
        validate(source, target, spans, PolicyId::Unspecified)
            .unwrap_or_else(|_| panic!("valid plan"))
    }

    /// The digest provider of the closed `encode`, computing the same values as the
    /// streaming test provider over whole slices.
    struct ExpectedDigest;
    impl vdiff_contracts::encoding::DigestProvider for ExpectedDigest {
        fn digest(&self, bytes: &[u8]) -> [u8; 32] {
            expected_digest(bytes)
        }
    }

    #[test]
    fn bounded_encoding_matches_the_closed_encode_end_to_end() {
        let (source, target, spans, plimits) = encoding_fixture();
        let mut reference = vec![0x56; 600];
        let encoded = vdiff_check::encoding::encode(
            &validated_plan(&source, &target, &spans),
            plimits,
            &mut reference,
            &ExpectedDigest,
        )
        .unwrap_or_else(|_| panic!("closed encode"));
        let payload = encoded.storage.payload;
        let total = encoded.storage.total;

        let mut job_coord = JobCoordinator::admit(job(), 2, 2, limits(), 5000, 100)
            .unwrap_or_else(|_| panic!("admit"));
        job_coord
            .enter_diffing()
            .unwrap_or_else(|_| panic!("diffing"));
        job_coord
            .enter_checking()
            .unwrap_or_else(|_| panic!("checking"));
        let mut out = vec![0x56; 600];
        let mut session = job_coord
            .start_encoding(validated_plan(&source, &target, &spans), plimits, &mut out)
            .unwrap_or_else(|_| panic!("start"));
        let mut k = 0;
        loop {
            assert!(k < 1000, "a grant pattern must finish");
            let (result, next) = session.advance([144, 265, 9, 300, 1000][k % 5]);
            session = next;
            k += 1;
            match result {
                Ok(report) if report.done => break,
                Ok(_)
                | Err(WorkspaceFailure::Coordinator(CoordinatorError::Fuel(
                    FuelError::BelowMinimum,
                ))) => {}
                Err(_) => panic!("unexpected encoding failure"),
            }
        }
        let staged = match session.into_staged() {
            Some(Ok(buffer)) => buffer,
            _ => panic!("a completed session yields the staged buffer"),
        };
        let payload_digest = digest_through(&mut job_coord, &staged[144..total], &[64, 1000]);
        let source_digest = digest_through(&mut job_coord, &source, &[7, 1000]);
        let target_digest = digest_through(&mut job_coord, &target, &[1, 300]);
        job_coord
            .finalize(
                &validated_plan(&source, &target, &spans),
                payload,
                staged,
                &[source_digest, target_digest, payload_digest],
            )
            .unwrap_or_else(|_| panic!("finalize"));
        assert_eq!(staged, &reference[..]);
    }
}
