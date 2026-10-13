//! Bounded cleanup scan over reference-table cells (ADR 0024). It is the scan of
//! `cleanup::scrub` over words: one cell per unit, zeroed from the cursor, so the
//! reference table derived from both inputs can be cleared through the cleanup pool.

/// Zeroes at most `grant` cells of `cells` from the cursor `next`, one cell per
/// unit. Returns the work used and the new cursor. Cells before the cursor are zero
/// and the rest are unchanged. A cursor at or past the end does no work.
pub fn scrub_cells(cells: &mut [usize], next: usize, grant: usize) -> (usize, usize) {
    let mut i = next;
    let mut used = 0;
    while i < cells.len() && used < grant {
        cells[i] = 0;
        i += 1;
        used += 1;
    }
    (used, i)
}
