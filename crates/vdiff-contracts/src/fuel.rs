//! Cumulative work accounting errors and read-only observations.

#[derive(Clone, Copy)]
pub enum FuelError {
    CleanupLimit,
    ActiveGrant,
    ZeroMinimum,
    Exhausted,
    BelowMinimum,
    NoGrant,
    Overreported,
}

/// Balances include an outstanding grant; they are not additional spendable fuel.
#[derive(Clone, Copy)]
pub struct FuelSnapshot {
    pub computation: usize,
    pub cleanup: usize,
    pub grant: usize,
    pub active: bool,
    pub cleaning: bool,
}
