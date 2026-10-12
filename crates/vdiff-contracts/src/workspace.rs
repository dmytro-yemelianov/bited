//! Reference-table admission errors. Limits are in cells, not bytes.

#[derive(Clone, Copy)]
pub enum WorkspaceError {
    SizeOverflow,
    CellLimit,
}

/// Combined reference-table and worst-case span storage admission.
#[derive(Clone, Copy)]
pub enum StorageError {
    SizeOverflow,
    CellLimit,
    SpanLimit,
    AllocationLimit,
    ByteLimit,
}

/// Host-supplied element sizes and maximum bytes in each allocation.
#[derive(Clone, Copy)]
pub struct WorkspaceLayout {
    pub cell_bytes: usize,
    pub span_bytes: usize,
    pub allocation_max: usize,
}

/// Independent inclusive quotas for requested reference-workspace storage.
#[derive(Clone, Copy)]
pub struct WorkspaceLimits {
    pub cells: usize,
    pub spans: usize,
    pub bytes: usize,
}

/// Exact requests, not a reservation or an allocation guarantee.
#[derive(Clone, Copy)]
pub struct ReferenceStorage {
    pub cells: usize,
    pub spans: usize,
    pub bytes: usize,
}
