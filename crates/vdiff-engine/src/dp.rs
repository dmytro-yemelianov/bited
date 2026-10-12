//! M1c reference diff: the insertion/deletion dynamic program over bytes with
//! the `dp-delete-first-v1` traceback (specification section 7.1).
//!
//! The table holds suffix distances: cell `i * (m + 1) + j` is the distance
//! from `source[i..]` to `target[j..]`, where `m` is the target length. Loops
//! carry the start of row `i` instead of multiplying.

use vdiff_contracts::diff::DiffError;
use vdiff_contracts::span::{same_kind, Kind, Span};

/// Table cells needed for inputs of lengths `n` and `m`: `(n + 1) * (m + 1)`.
/// A caller checks its configured cell limit against this count before
/// allocating the table.
pub fn cells(n: usize, m: usize) -> Result<usize, DiffError> {
    if n == usize::MAX || m == usize::MAX {
        return Err(DiffError::Workspace);
    }
    let rows = n + 1;
    let width = m + 1;
    if rows > usize::MAX / width {
        return Err(DiffError::Workspace);
    }
    Ok(rows * width)
}

/// The distance from `source[i..]` to `target[j..]`, given the cells of the
/// rows below `i` and of row `i` right of `j`. Row `i` starts at index `row`.
pub(crate) fn cell(
    source: &[u8],
    target: &[u8],
    table: &[usize],
    i: usize,
    j: usize,
    row: usize,
) -> usize {
    let width = target.len() + 1;
    if i == source.len() {
        return target.len() - j;
    }
    if j == target.len() {
        return source.len() - i;
    }
    let below = row + width;
    if source[i] == target[j] {
        return table[below + j + 1];
    }
    let delete = table[below + j];
    let insert = table[row + j + 1];
    if delete <= insert {
        delete + 1
    } else {
        insert + 1
    }
}

/// Fills row `i`, which starts at index `row`, from right to left.
fn fill_row(source: &[u8], target: &[u8], table: &mut [usize], i: usize, row: usize) {
    let mut j = target.len() + 1;
    while j > 0 {
        j -= 1;
        let d = cell(source, target, table, i, j, row);
        table[row + j] = d;
    }
}

/// Fills the rows from the bottom up; `size` is the number of table cells.
fn fill(source: &[u8], target: &[u8], table: &mut [usize], size: usize) {
    let width = target.len() + 1;
    let mut i = source.len() + 1;
    let mut row = size;
    while i > 0 {
        i -= 1;
        row -= width;
        fill_row(source, target, table, i, row);
    }
}

/// The `dp-delete-first-v1` transition at `(i, j)`, which is not the end:
/// keep equal bytes, otherwise take the successor with the smaller distance,
/// preferring deletion on equal distance. Row `i` starts at index `row`.
pub(crate) fn choose(
    source: &[u8],
    target: &[u8],
    table: &[usize],
    i: usize,
    j: usize,
    row: usize,
) -> Kind {
    let width = target.len() + 1;
    if i == source.len() {
        return Kind::Insert;
    }
    if j == target.len() {
        return Kind::Delete;
    }
    if source[i] == target[j] {
        return Kind::Keep;
    }
    let below = row + width;
    if table[below + j] <= table[row + j + 1] {
        Kind::Delete
    } else {
        Kind::Insert
    }
}

/// The cursors and row start after one transition.
pub(crate) fn advance(
    i: usize,
    j: usize,
    row: usize,
    width: usize,
    kind: Kind,
) -> (usize, usize, usize) {
    match kind {
        Kind::Keep => (i + 1, j + 1, row + width),
        Kind::Delete => (i + 1, j, row + width),
        Kind::Insert => (i, j + 1, row),
    }
}

/// Appends one transition to the spans `out[..k]`, extending the last span
/// when the kind repeats. The caller guarantees `k <= out.len()`.
pub(crate) fn push(out: &mut [Span], k: usize, kind: Kind) -> Result<usize, DiffError> {
    if k > 0 && same_kind(out[k - 1].kind, kind) {
        let len = out[k - 1].len;
        out[k - 1] = Span { kind, len: len + 1 };
        return Ok(k);
    }
    if k == out.len() {
        return Err(DiffError::OutputCapacity);
    }
    out[k] = Span { kind, len: 1 };
    Ok(k + 1)
}

/// Follows the policy from `(0, 0)` to the end, writing canonical spans.
fn trace(
    source: &[u8],
    target: &[u8],
    table: &[usize],
    out: &mut [Span],
) -> Result<usize, DiffError> {
    let width = target.len() + 1;
    let mut i = 0;
    let mut j = 0;
    let mut row = 0;
    let mut k = 0;
    while i < source.len() || j < target.len() {
        let kind = choose(source, target, table, i, j, row);
        match push(out, k, kind) {
            Ok(next) => k = next,
            Err(e) => return Err(e),
        }
        let (next_i, next_j, next_row) = advance(i, j, row, width, kind);
        i = next_i;
        j = next_j;
        row = next_row;
    }
    Ok(k)
}

/// The `dp-delete-first-v1` minimum insertion/deletion script from `source`
/// to `target`, as canonical spans in `out[..k]` for the returned `k`.
/// INSERT spans take their bytes from `target` in order.
///
/// `table` is caller-provided workspace of at least `cells(n, m)` entries;
/// its contents afterwards are unspecified. A table too small returns
/// `Workspace` before any work. `OutputCapacity` means the script has more
/// spans than `out`; `n + m` spans always suffice. On error `out` may hold
/// partial spans. Success leaves `out[k..]` unchanged.
pub fn diff(
    source: &[u8],
    target: &[u8],
    table: &mut [usize],
    out: &mut [Span],
) -> Result<usize, DiffError> {
    let size = match cells(source.len(), target.len()) {
        Ok(size) => size,
        Err(e) => return Err(e),
    };
    if table.len() < size {
        return Err(DiffError::Workspace);
    }
    fill(source, target, table, size);
    trace(source, target, table, out)
}
