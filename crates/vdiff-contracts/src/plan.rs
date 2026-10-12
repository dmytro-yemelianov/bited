//! Strict input-bound plan validation. Acceptance proves reconstruction only.

/// A caller-supplied policy label, not evidence that the solver was run.
#[derive(Clone, Copy)]
pub enum PolicyId {
    Unspecified,
    DpDeleteFirstV1,
}

/// The pinned reference traceback policy; metadata stays outside VDP1 bytes.
pub const DP_DELETE_FIRST_V1: &str = "dp-delete-first-v1";

#[derive(Clone, Copy)]
pub enum PlanError {
    ZeroLength,
    AdjacentKind,
    SourceOverrun,
    TargetOverrun,
    UnequalKeep,
    SourceRemainder,
    TargetRemainder,
}

/// Typed outcome of one bounded checking call. `Yield` means the grant ran out
/// before the session reached a terminal state.
#[derive(Clone, Copy)]
pub enum PlanOutcome {
    Yield,
    Complete,
    Failed(PlanError),
}

/// Work charged by one bounded checking call, and the outcome it reached.
#[derive(Clone, Copy)]
pub struct PlanReport {
    pub work_used: usize,
    pub outcome: PlanOutcome,
}
