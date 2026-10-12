use crate::diff::DiffError;

#[derive(Clone, Copy)]
pub enum DiffOutcome {
    Yield,
    Complete(usize),
    Failed(DiffError),
}

#[derive(Clone, Copy)]
pub struct DiffReport {
    pub work_used: usize,
    pub outcome: DiffOutcome,
}
