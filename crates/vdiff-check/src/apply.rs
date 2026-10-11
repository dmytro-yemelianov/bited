use vdiff_contracts::patch::{ApplyError, Op, PatchProgram};

/// Subtraction before comparison avoids overflowing the end index.
pub fn fits(start: usize, count: usize, limit: usize) -> bool {
    start <= limit && count <= limit - start
}

/// Called only after both complete ranges have been checked.
pub(crate) fn copy_bytes(input: &[u8], start: usize, count: usize, out: &mut [u8], dest: usize) {
    let mut i = 0;
    while i < count {
        out[dest + i] = input[start + i];
        i += 1;
    }
}

fn apply_op(
    source: &[u8],
    literals: &[u8],
    op: Op,
    s: usize,
    d: usize,
    out: &mut [u8],
) -> Result<(usize, usize), ApplyError> {
    match op {
        Op::Keep(n) => {
            if n == 0 {
                return Err(ApplyError::ZeroLength);
            }
            if !fits(s, n, source.len()) {
                return Err(ApplyError::SourceRange);
            }
            if !fits(d, n, out.len()) {
                return Err(ApplyError::OutputCapacity);
            }
            copy_bytes(source, s, n, out, d);
            Ok((s + n, d + n))
        }
        Op::Delete(n) => {
            if n == 0 {
                return Err(ApplyError::ZeroLength);
            }
            if !fits(s, n, source.len()) {
                return Err(ApplyError::SourceRange);
            }
            Ok((s + n, d))
        }
        Op::Insert { offset, len } => {
            if len == 0 {
                return Err(ApplyError::ZeroLength);
            }
            if !fits(offset, len, literals.len()) {
                return Err(ApplyError::LiteralRange);
            }
            if !fits(d, len, out.len()) {
                return Err(ApplyError::OutputCapacity);
            }
            copy_bytes(literals, offset, len, out, d);
            Ok((s, d + len))
        }
    }
}

/// Applies a byte program to private staging storage.
///
/// Success returns the meaningful prefix length and preserves the remaining
/// buffer. Error leaves an unspecified partially written staging buffer.
/// Error precedence: zero length, input range, output capacity, then (after
/// all operations) incomplete source. Inputs are immutable and never retained.
pub fn apply(
    source: &[u8],
    program: PatchProgram<'_>,
    out: &mut [u8],
) -> Result<usize, ApplyError> {
    let mut s = 0;
    let mut d = 0;
    let mut i = 0;
    while i < program.operations.len() {
        match apply_op(source, program.literals, program.operations[i], s, d, out) {
            Ok((next_s, next_d)) => {
                s = next_s;
                d = next_d;
            }
            Err(e) => return Err(e),
        }
        i += 1;
    }
    if s != source.len() {
        return Err(ApplyError::IncompleteSource);
    }
    Ok(d)
}
