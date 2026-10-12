//! One cumulative job allowance and a separate protected cleanup pool.
//! Dispatch/settlement are constant-work accounting, not service work units.

use vdiff_contracts::fuel::{FuelError, FuelSnapshot};

/// The coordinator owns one ledger per job. No operation replenishes either pool.
/// Private fields and no Clone/Copy prevent safe callers duplicating live state.
pub struct Ledger {
    computation: usize,
    cleanup: usize,
    grant: usize,
    active: bool,
    cleaning: bool,
}

pub fn new_ledger(total: usize, cleanup: usize) -> Result<Ledger, FuelError> {
    if cleanup > total {
        return Err(FuelError::CleanupLimit);
    }
    Ok(Ledger {
        computation: total - cleanup,
        cleanup,
        grant: 0,
        active: false,
        cleaning: false,
    })
}

fn balance(ledger: &Ledger) -> usize {
    if ledger.cleaning {
        ledger.cleanup
    } else {
        ledger.computation
    }
}

/// Reserve at most requested fuel. Positive requests must fund useful progress.
/// A zero grant is still outstanding and must be settled before another call.
pub fn reserve(ledger: &mut Ledger, requested: usize, minimum: usize) -> Result<usize, FuelError> {
    if ledger.active {
        return Err(FuelError::ActiveGrant);
    }
    if minimum == 0 {
        return Err(FuelError::ZeroMinimum);
    }
    if requested == 0 {
        ledger.grant = 0;
        ledger.active = true;
        return Ok(0);
    }
    let remaining = balance(ledger);
    if remaining < minimum {
        return Err(FuelError::Exhausted);
    }
    if requested < minimum {
        return Err(FuelError::BelowMinimum);
    }
    let grant = if requested < remaining {
        requested
    } else {
        remaining
    };
    ledger.grant = grant;
    ledger.active = true;
    Ok(grant)
}

/// Charge actual work and release the unused reservation before handling the
/// slice outcome. An overreport preserves the outstanding grant for fault handling.
pub fn settle(ledger: &mut Ledger, used: usize) -> Result<(), FuelError> {
    if !ledger.active {
        return Err(FuelError::NoGrant);
    }
    if used > ledger.grant {
        return Err(FuelError::Overreported);
    }
    if ledger.cleaning {
        ledger.cleanup -= used;
    } else {
        ledger.computation -= used;
    }
    ledger.grant = 0;
    ledger.active = false;
    Ok(())
}

/// Irreversible and idempotent after settlement; unused computation stays inert.
pub fn start_cleanup(ledger: &mut Ledger) -> Result<(), FuelError> {
    if ledger.active {
        return Err(FuelError::ActiveGrant);
    }
    ledger.cleaning = true;
    Ok(())
}

pub fn snapshot(ledger: &Ledger) -> FuelSnapshot {
    FuelSnapshot {
        computation: ledger.computation,
        cleanup: ledger.cleanup,
        grant: ledger.grant,
        active: ledger.active,
        cleaning: ledger.cleaning,
    }
}
