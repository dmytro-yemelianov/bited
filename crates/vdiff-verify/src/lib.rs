//! Extraction roots only; production crates never depend on this crate.
#![no_std]
#![forbid(unsafe_code)]

pub mod roots {
    use vdiff_check::{
        encoding::{SpoolReport, SpoolState},
        plan::{CheckSession, ValidatedPlan},
        vdp1::{Applier, Decoder, Stream},
    };
    use vdiff_contracts::{
        diff::DiffError,
        encoding::{DigestProvider, EncodeError, Encoded},
        patch::{ApplyError, PatchProgram},
        plan::{PlanError, PlanReport, PolicyId},
        span::{NormalizeError, Span},
        vdp1::{DecodeError, Event, Limits, PatchError},
    };

    pub fn apply(
        source: &[u8],
        program: PatchProgram<'_>,
        out: &mut [u8],
    ) -> Result<usize, ApplyError> {
        vdiff_check::apply(source, program, out)
    }
    pub fn normalize(spans: &mut [Span]) -> Result<usize, NormalizeError> {
        vdiff_check::normalize(spans)
    }
    pub fn diff(
        source: &[u8],
        target: &[u8],
        table: &mut [usize],
        out: &mut [Span],
    ) -> Result<usize, DiffError> {
        vdiff_engine::diff(source, target, table, out)
    }
    pub fn validate<'a>(
        source: &'a [u8],
        target: &'a [u8],
        spans: &'a [Span],
        policy: PolicyId,
    ) -> Result<ValidatedPlan<'a>, PlanError> {
        vdiff_check::plan::validate(source, target, spans, policy)
    }
    pub fn check_start<'a>(
        source: &'a [u8],
        target: &'a [u8],
        spans: &'a [Span],
        policy: PolicyId,
    ) -> CheckSession<'a> {
        vdiff_check::plan::start(source, target, spans, policy)
    }
    pub fn check_advance<'a>(
        session: CheckSession<'a>,
        grant: usize,
    ) -> (PlanReport, CheckSession<'a>) {
        vdiff_check::plan::advance(session, grant)
    }
    pub fn check_into_plan<'a>(
        session: CheckSession<'a>,
    ) -> Option<Result<ValidatedPlan<'a>, PlanError>> {
        vdiff_check::plan::into_plan(session)
    }
    pub fn finalize(
        validated: &ValidatedPlan<'_>,
        payload: usize,
        out: &mut [u8],
        source_digest: &[u8; 32],
        target_digest: &[u8; 32],
        payload_digest: &[u8; 32],
    ) -> Result<(), EncodeError> {
        vdiff_check::encoding::finalize(
            validated,
            payload,
            out,
            source_digest,
            target_digest,
            payload_digest,
        )
    }
    pub fn spool_start(
        validated: &ValidatedPlan<'_>,
        limits: Limits,
        out: &[u8],
    ) -> Result<SpoolState, EncodeError> {
        vdiff_check::encoding::spool_start(validated, limits, out)
    }
    pub fn spool_advance(
        validated: &ValidatedPlan<'_>,
        state: SpoolState,
        out: &mut [u8],
        grant: usize,
    ) -> (SpoolReport, SpoolState) {
        vdiff_check::encoding::spool_advance(validated, state, out, grant)
    }
    pub fn spool_next_cost(validated: &ValidatedPlan<'_>, state: SpoolState) -> Option<usize> {
        vdiff_check::encoding::spool_next_cost(validated, state)
    }
    pub fn encode<D: DigestProvider>(
        validated: &ValidatedPlan<'_>,
        limits: Limits,
        out: &mut [u8],
        provider: &D,
    ) -> Result<Encoded, EncodeError> {
        vdiff_check::encoding::encode(validated, limits, out, provider)
    }
    pub fn header_bytes(d: &Decoder) -> [u8; 144] {
        vdiff_check::vdp1::header_bytes(d)
    }
    pub fn stream(limits: Limits) -> Stream {
        vdiff_check::vdp1::stream(limits)
    }
    pub fn stream_next(
        s: &mut Stream,
        chunk: &[u8],
    ) -> Result<(usize, Option<Event>), DecodeError> {
        vdiff_check::vdp1::stream_next(s, chunk)
    }
    pub fn stream_finish(s: &Stream) -> Result<(), DecodeError> {
        vdiff_check::vdp1::stream_finish(s)
    }
    pub fn scrub_cells(cells: &mut [usize], next: usize, grant: usize) -> (usize, usize) {
        vdiff_kernel::cleanup_cells::scrub_cells(cells, next, grant)
    }
    pub fn scrub(buf: &mut [u8], next: usize, grant: usize) -> (usize, usize) {
        vdiff_kernel::cleanup::scrub(buf, next, grant)
    }
    pub fn digest_start(total: usize) -> vdiff_kernel::digest::Scan {
        vdiff_kernel::digest::start(total)
    }
    pub fn digest_advance(
        s: vdiff_kernel::digest::Scan,
        grant: usize,
    ) -> (usize, vdiff_kernel::digest::Scan) {
        vdiff_kernel::digest::advance(s, grant)
    }
    pub fn written(a: &Applier) -> usize {
        vdiff_check::vdp1::written(a)
    }
    pub fn apply_patch(
        source: &[u8],
        patch: &[u8],
        out: &mut [u8],
        limits: Limits,
    ) -> Result<usize, PatchError> {
        vdiff_check::vdp1::apply_patch(source, patch, out, limits)
    }
    pub fn reference_cells(
        n: usize,
        m: usize,
        max_cells: usize,
    ) -> Result<usize, vdiff_contracts::workspace::WorkspaceError> {
        vdiff_kernel::admission::reference_cells(n, m, max_cells)
    }
    pub fn reference_storage(
        n: usize,
        m: usize,
        layout: vdiff_contracts::workspace::WorkspaceLayout,
        limits: vdiff_contracts::workspace::WorkspaceLimits,
    ) -> Result<
        vdiff_contracts::workspace::ReferenceStorage,
        vdiff_contracts::workspace::StorageError,
    > {
        vdiff_kernel::workspace::reference_storage(n, m, layout, limits)
    }

    pub fn fuel_new_ledger(
        total: usize,
        cleanup: usize,
    ) -> Result<vdiff_kernel::fuel::Ledger, vdiff_contracts::fuel::FuelError> {
        vdiff_kernel::fuel::new_ledger(total, cleanup)
    }
    pub fn fuel_reserve(
        ledger: &mut vdiff_kernel::fuel::Ledger,
        requested: usize,
        minimum: usize,
    ) -> Result<usize, vdiff_contracts::fuel::FuelError> {
        vdiff_kernel::fuel::reserve(ledger, requested, minimum)
    }
    pub fn fuel_settle(
        ledger: &mut vdiff_kernel::fuel::Ledger,
        used: usize,
    ) -> Result<(), vdiff_contracts::fuel::FuelError> {
        vdiff_kernel::fuel::settle(ledger, used)
    }
    pub fn fuel_start_cleanup(
        ledger: &mut vdiff_kernel::fuel::Ledger,
    ) -> Result<(), vdiff_contracts::fuel::FuelError> {
        vdiff_kernel::fuel::start_cleanup(ledger)
    }
    pub fn fuel_snapshot(
        ledger: &vdiff_kernel::fuel::Ledger,
    ) -> vdiff_contracts::fuel::FuelSnapshot {
        vdiff_kernel::fuel::snapshot(ledger)
    }

    pub fn lifecycle_admit(identity: usize, expected: usize) -> vdiff_kernel::lifecycle::State {
        vdiff_kernel::lifecycle::admit(identity, expected)
    }
    pub fn lifecycle_issue(
        issuer: vdiff_kernel::lifecycle::Issuer,
    ) -> Result<(usize, vdiff_kernel::lifecycle::Issuer), vdiff_kernel::lifecycle::Error> {
        vdiff_kernel::lifecycle::issue(issuer)
    }
    pub fn lifecycle_step(
        state: &vdiff_kernel::lifecycle::State,
        event: vdiff_kernel::lifecycle::Event,
    ) -> Result<vdiff_kernel::lifecycle::State, vdiff_kernel::lifecycle::Error> {
        vdiff_kernel::lifecycle::step(state, event)
    }

    pub fn coordinator_admit(
        job: vdiff_contracts::coordinator::JobRef,
        total: usize,
        cleanup: usize,
    ) -> Result<
        vdiff_kernel::coordinator::Coordinator,
        vdiff_contracts::coordinator::CoordinatorError,
    > {
        vdiff_kernel::coordinator::admit(job, total, cleanup)
    }
    pub fn coordinator_reserve(
        c: &mut vdiff_kernel::coordinator::Coordinator,
        who: vdiff_contracts::coordinator::JobRef,
        requested: usize,
        minimum: usize,
    ) -> Result<usize, vdiff_contracts::coordinator::CoordinatorError> {
        vdiff_kernel::coordinator::reserve(c, who, requested, minimum)
    }
    pub fn coordinator_settle(
        c: &mut vdiff_kernel::coordinator::Coordinator,
        who: vdiff_contracts::coordinator::JobRef,
        used: usize,
    ) -> Result<(), vdiff_contracts::coordinator::CoordinatorError> {
        vdiff_kernel::coordinator::settle(c, who, used)
    }
    pub fn coordinator_enter_diffing(
        c: &mut vdiff_kernel::coordinator::Coordinator,
        who: vdiff_contracts::coordinator::JobRef,
    ) -> Result<(), vdiff_contracts::coordinator::CoordinatorError> {
        vdiff_kernel::coordinator::enter_diffing(c, who)
    }
    pub fn coordinator_enter_checking(
        c: &mut vdiff_kernel::coordinator::Coordinator,
        who: vdiff_contracts::coordinator::JobRef,
    ) -> Result<(), vdiff_contracts::coordinator::CoordinatorError> {
        vdiff_kernel::coordinator::enter_checking(c, who)
    }
    pub fn coordinator_enter_encoding(
        c: &mut vdiff_kernel::coordinator::Coordinator,
        who: vdiff_contracts::coordinator::JobRef,
    ) -> Result<(), vdiff_contracts::coordinator::CoordinatorError> {
        vdiff_kernel::coordinator::enter_encoding(c, who)
    }
    pub fn coordinator_start_cleanup(
        c: &mut vdiff_kernel::coordinator::Coordinator,
        who: vdiff_contracts::coordinator::JobRef,
    ) -> Result<(), vdiff_contracts::coordinator::CoordinatorError> {
        vdiff_kernel::coordinator::start_cleanup(c, who)
    }
    pub fn coordinator_fail(
        c: &mut vdiff_kernel::coordinator::Coordinator,
        who: vdiff_contracts::coordinator::JobRef,
    ) -> Result<(), vdiff_contracts::coordinator::CoordinatorError> {
        vdiff_kernel::coordinator::fail(c, who)
    }
    pub fn coordinator_finish(
        c: &mut vdiff_kernel::coordinator::Coordinator,
        who: vdiff_contracts::coordinator::JobRef,
    ) -> Result<(), vdiff_contracts::coordinator::CoordinatorError> {
        vdiff_kernel::coordinator::finish(c, who)
    }
    pub fn coordinator_snapshot(
        c: &vdiff_kernel::coordinator::Coordinator,
    ) -> vdiff_contracts::coordinator::CoordinatorSnapshot {
        vdiff_kernel::coordinator::snapshot(c)
    }

    pub fn diff_start<'a>(
        source: &'a [u8],
        target: &'a [u8],
        table: &'a mut [usize],
        out: &'a mut [Span],
    ) -> Result<vdiff_engine::sliced::Session<'a>, DiffError> {
        vdiff_engine::sliced::start(source, target, table, out)
    }
    pub fn diff_advance(
        session: vdiff_engine::sliced::Session<'_>,
        grant: usize,
    ) -> (
        vdiff_contracts::slicing::DiffReport,
        vdiff_engine::sliced::Session<'_>,
    ) {
        vdiff_engine::sliced::advance(session, grant)
    }
    pub fn diff_output(session: vdiff_engine::sliced::Session<'_>) -> Option<&[Span]> {
        vdiff_engine::sliced::into_output(session)
    }
    pub fn initialization_start(
        cells: usize,
        spans: usize,
    ) -> vdiff_kernel::initialization::Initialization {
        vdiff_kernel::initialization::start(cells, spans)
    }
    pub fn initialization_advance<S: vdiff_contracts::initialization::InitializationSink>(
        state: &mut vdiff_kernel::initialization::Initialization,
        sink: &mut S,
        grant: usize,
    ) -> vdiff_contracts::initialization::InitReport {
        vdiff_kernel::initialization::advance(state, sink, grant)
    }
}
