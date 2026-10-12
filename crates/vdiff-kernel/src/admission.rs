use vdiff_contracts::workspace::WorkspaceError;

/// Exact reference-DP table count, checked before a caller allocates it.
/// `SizeOverflow` precedes the inclusive `max_cells` policy limit.
/// This pure request is not a reservation or allocation guarantee; byte sizes,
/// other buffers, and cumulative work require separate admission.
pub fn reference_cells(n: usize, m: usize, max_cells: usize) -> Result<usize, WorkspaceError> {
    if n == usize::MAX || m == usize::MAX {
        return Err(WorkspaceError::SizeOverflow);
    }
    let rows = n + 1;
    let width = m + 1;
    if rows > usize::MAX / width {
        return Err(WorkspaceError::SizeOverflow);
    }
    let count = rows * width;
    if count > max_cells {
        return Err(WorkspaceError::CellLimit);
    }
    Ok(count)
}
