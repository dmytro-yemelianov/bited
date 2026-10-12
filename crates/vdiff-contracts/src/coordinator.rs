//! Job correlation identity, lifecycle phases and read-only coordinator views.

use crate::fuel::{FuelError, FuelSnapshot};

/// Correlation triple binding one coordinator to one job request.
#[derive(Clone, Copy)]
pub struct JobRef {
    pub job: usize,
    pub request: usize,
    pub generation: usize,
}

/// Fixed job lifecycle. Computation phases advance in order; Cleaning is the
/// protected exit; Done and Failed are terminal for computation.
#[derive(Clone, Copy)]
pub enum Phase {
    Preparing,
    Diffing,
    Checking,
    Encoding,
    Cleaning,
    Done,
    Failed,
}

/// Typed transition failures. Every error preserves the entire coordinator.
#[derive(Clone, Copy)]
pub enum CoordinatorError {
    CleanupLimit,
    Correlation,
    Terminal,
    Phase,
    Fuel(FuelError),
}

/// Read-only observation of job identity, phase and fuel balances.
#[derive(Clone, Copy)]
pub struct CoordinatorSnapshot {
    pub job: JobRef,
    pub phase: Phase,
    pub fuel: FuelSnapshot,
}

/// Phase equality without PartialEq, shared by kernel and host code.
pub fn phase_eq(a: Phase, b: Phase) -> bool {
    match a {
        Phase::Preparing => matches!(b, Phase::Preparing),
        Phase::Diffing => matches!(b, Phase::Diffing),
        Phase::Checking => matches!(b, Phase::Checking),
        Phase::Encoding => matches!(b, Phase::Encoding),
        Phase::Cleaning => matches!(b, Phase::Cleaning),
        Phase::Done => matches!(b, Phase::Done),
        Phase::Failed => matches!(b, Phase::Failed),
    }
}

/// Computation phases draw on the computation pool; the rest do not.
pub fn computation_phase(p: Phase) -> bool {
    matches!(
        p,
        Phase::Preparing | Phase::Diffing | Phase::Checking | Phase::Encoding
    )
}
