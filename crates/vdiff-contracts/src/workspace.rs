//! Reference-table admission errors. Limits are in cells, not bytes.

#[derive(Clone, Copy)]
pub enum WorkspaceError {
    SizeOverflow,
    CellLimit,
}
