//! M0 in-memory patch program. All indices are native-width; wire conversion is M1.

#[derive(Clone, Copy)]
pub enum Op {
    Keep(usize),
    Delete(usize),
    Insert { offset: usize, len: usize },
}

/// Operations and their literal pool together form a self-contained program.
pub struct PatchProgram<'a> {
    pub operations: &'a [Op],
    pub literals: &'a [u8],
}

#[derive(Clone, Copy)]
pub enum ApplyError {
    ZeroLength,
    SourceRange,
    LiteralRange,
    OutputCapacity,
    IncompleteSource,
}
