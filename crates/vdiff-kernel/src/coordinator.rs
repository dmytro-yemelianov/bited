//! Job-wide coordination: one owned ledger and a fixed phase machine per job.
//! The coordinator is admitted once per job and owns its only ledger for the
//! job's whole life; the ledger is never swapped, reset or replenished.

use vdiff_contracts::coordinator::{
    computation_phase, phase_eq, CoordinatorError, CoordinatorSnapshot, JobRef, Phase,
};
use vdiff_contracts::fuel::FuelError;

use crate::fuel::{self, Ledger};

/// Private fields and no Clone/Copy prevent safe callers duplicating live state.
pub struct Coordinator {
    job: JobRef,
    ledger: Ledger,
    phase: Phase,
}

fn correlated(c: &Coordinator, who: JobRef) -> bool {
    c.job.job == who.job && c.job.request == who.request && c.job.generation == who.generation
}

fn active(c: &Coordinator) -> bool {
    fuel::snapshot(&c.ledger).active
}

/// Admission binds the correlation triple and the total/cleanup split and
/// creates the ledger. A failed admission leaves no coordinator behind.
pub fn admit(job: JobRef, total: usize, cleanup: usize) -> Result<Coordinator, CoordinatorError> {
    match fuel::new_ledger(total, cleanup) {
        Ok(ledger) => Ok(Coordinator {
            job,
            ledger,
            phase: Phase::Preparing,
        }),
        Err(FuelError::CleanupLimit) => Err(CoordinatorError::CleanupLimit),
        Err(e) => Err(CoordinatorError::Fuel(e)),
    }
}

/// Dispatch is ledger delegation with correlation and terminal checks.
/// Available in every nonterminal phase; draws on the pool the ledger selected.
pub fn reserve(
    c: &mut Coordinator,
    who: JobRef,
    requested: usize,
    minimum: usize,
) -> Result<usize, CoordinatorError> {
    if !correlated(c, who) {
        return Err(CoordinatorError::Correlation);
    }
    if phase_eq(c.phase, Phase::Done) || phase_eq(c.phase, Phase::Failed) {
        return Err(CoordinatorError::Terminal);
    }
    match fuel::reserve(&mut c.ledger, requested, minimum) {
        Ok(grant) => Ok(grant),
        Err(e) => Err(CoordinatorError::Fuel(e)),
    }
}

/// Charge actual work. An overreport preserves the outstanding grant.
pub fn settle(c: &mut Coordinator, who: JobRef, used: usize) -> Result<(), CoordinatorError> {
    if !correlated(c, who) {
        return Err(CoordinatorError::Correlation);
    }
    match fuel::settle(&mut c.ledger, used) {
        Ok(()) => Ok(()),
        Err(e) => Err(CoordinatorError::Fuel(e)),
    }
}

/// Computation phases advance in order. A reservation blocks phase changes.
fn enter(
    c: &mut Coordinator,
    who: JobRef,
    prev: Phase,
    dst: Phase,
) -> Result<(), CoordinatorError> {
    if !correlated(c, who) {
        return Err(CoordinatorError::Correlation);
    }
    if !phase_eq(c.phase, prev) {
        return Err(CoordinatorError::Phase);
    }
    if active(c) {
        return Err(CoordinatorError::Fuel(FuelError::ActiveGrant));
    }
    c.phase = dst;
    Ok(())
}

pub fn enter_diffing(c: &mut Coordinator, who: JobRef) -> Result<(), CoordinatorError> {
    enter(c, who, Phase::Preparing, Phase::Diffing)
}

pub fn enter_checking(c: &mut Coordinator, who: JobRef) -> Result<(), CoordinatorError> {
    enter(c, who, Phase::Diffing, Phase::Checking)
}

pub fn enter_encoding(c: &mut Coordinator, who: JobRef) -> Result<(), CoordinatorError> {
    enter(c, who, Phase::Checking, Phase::Encoding)
}

/// Irreversible and reachable from every computation phase and from a latched
/// failure: the protected cleanup pool is the job's exit.
pub fn start_cleanup(c: &mut Coordinator, who: JobRef) -> Result<(), CoordinatorError> {
    if !correlated(c, who) {
        return Err(CoordinatorError::Correlation);
    }
    if phase_eq(c.phase, Phase::Done) {
        return Err(CoordinatorError::Terminal);
    }
    match fuel::start_cleanup(&mut c.ledger) {
        Ok(()) => {
            c.phase = Phase::Cleaning;
            Ok(())
        }
        Err(e) => Err(CoordinatorError::Fuel(e)),
    }
}

/// A worker fault latches Failed; computation reservations are rejected and
/// cleanup remains reachable. Idempotent once latched.
pub fn fail(c: &mut Coordinator, who: JobRef) -> Result<(), CoordinatorError> {
    if !correlated(c, who) {
        return Err(CoordinatorError::Correlation);
    }
    if !computation_phase(c.phase) && !phase_eq(c.phase, Phase::Failed) {
        return Err(CoordinatorError::Phase);
    }
    if active(c) {
        return Err(CoordinatorError::Fuel(FuelError::ActiveGrant));
    }
    c.phase = Phase::Failed;
    Ok(())
}

/// End the job in terminal Done. Only reachable from Cleaning.
pub fn finish(c: &mut Coordinator, who: JobRef) -> Result<(), CoordinatorError> {
    if !correlated(c, who) {
        return Err(CoordinatorError::Correlation);
    }
    if !phase_eq(c.phase, Phase::Cleaning) {
        return Err(CoordinatorError::Phase);
    }
    if active(c) {
        return Err(CoordinatorError::Fuel(FuelError::ActiveGrant));
    }
    c.phase = Phase::Done;
    Ok(())
}

/// The ledger never leaves the coordinator: queries expose a read-only snapshot.
pub fn snapshot(c: &Coordinator) -> CoordinatorSnapshot {
    CoordinatorSnapshot {
        job: c.job,
        phase: c.phase,
        fuel: fuel::snapshot(&c.ledger),
    }
}
