use crate::admission::reference_cells;
use vdiff_contracts::workspace::{
    ReferenceStorage, StorageError, WorkspaceError, WorkspaceLayout, WorkspaceLimits,
};

/// Exact element storage with representation overflow before allocation bounds.
pub fn buffer_bytes(
    count: usize,
    size: usize,
    allocation_max: usize,
) -> Result<usize, StorageError> {
    if size != 0 && count > usize::MAX / size {
        return Err(StorageError::SizeOverflow);
    }
    let bytes = count * size;
    if bytes > allocation_max {
        return Err(StorageError::AllocationLimit);
    }
    Ok(bytes)
}

/// Admit both reference buffers before allocation. Input snapshots, encoded
/// output, allocator overhead and fuel are outside this storage request.
pub fn reference_storage(
    n: usize,
    m: usize,
    layout: WorkspaceLayout,
    limits: WorkspaceLimits,
) -> Result<ReferenceStorage, StorageError> {
    let cells = match reference_cells(n, m, limits.cells) {
        Ok(cells) => cells,
        Err(WorkspaceError::SizeOverflow) => return Err(StorageError::SizeOverflow),
        Err(WorkspaceError::CellLimit) => return Err(StorageError::CellLimit),
    };
    if n > usize::MAX - m {
        return Err(StorageError::SizeOverflow);
    }
    let spans = n + m;
    if spans > limits.spans {
        return Err(StorageError::SpanLimit);
    }
    let table_bytes = buffer_bytes(cells, layout.cell_bytes, layout.allocation_max)?;
    let span_bytes = buffer_bytes(spans, layout.span_bytes, layout.allocation_max)?;
    if table_bytes > usize::MAX - span_bytes {
        return Err(StorageError::SizeOverflow);
    }
    let bytes = table_bytes + span_bytes;
    if bytes > limits.bytes {
        return Err(StorageError::ByteLimit);
    }
    Ok(ReferenceStorage {
        cells,
        spans,
        bytes,
    })
}
