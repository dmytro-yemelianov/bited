//! M1c reference diff errors.

#[derive(Clone, Copy)]
pub enum DiffError {
    /// The distance table needs more cells than the workspace provides,
    /// including when the count does not fit in `usize`.
    Workspace,
    /// The canonical script has more spans than the output provides.
    OutputCapacity,
}
