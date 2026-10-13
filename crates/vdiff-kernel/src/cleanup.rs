//! Bounded cleanup scan: zero a job buffer in accounted units (ADR 0016).

/// Zeroes at most `grant` bytes of `buf` from the cursor `next`, one byte per
/// unit. Returns the work used and the new cursor. Bytes before the cursor are
/// zero and the rest are unchanged. A cursor at or past the end does no work.
pub fn scrub(buf: &mut [u8], next: usize, grant: usize) -> (usize, usize) {
    let mut i = next;
    let mut used = 0;
    while i < buf.len() && used < grant {
        buf[i] = 0;
        i += 1;
        used += 1;
    }
    (used, i)
}
