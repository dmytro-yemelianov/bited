//! One-element native preparation operations. No callback may initialize a range.

/// Host contract: normally return after at most one initialization in previously
/// reserved capacity. False reports rejection; native providers preserve both
/// buffers on rejection. Provider state/termination are an explicit boundary.
pub trait InitializationSink {
    fn push_cell(&mut self) -> bool;
    fn push_span(&mut self) -> bool;
}

#[derive(Clone, Copy)]
pub enum InitOutcome {
    Yield,
    Complete,
    Failed,
}

#[derive(Clone, Copy)]
pub struct InitReport {
    pub work_used: usize,
    pub outcome: InitOutcome,
}
