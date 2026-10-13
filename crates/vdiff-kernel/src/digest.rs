//! Bounded digest scan: the cursor over an input's bytes (ADR 0018). The kernel
//! never touches bytes; the host feeds each reported chunk to its provider.

/// Position of a bounded scan over `total` bytes.
#[derive(Clone, Copy)]
pub struct Scan {
    total: usize,
    offset: usize,
}

pub fn start(total: usize) -> Scan {
    Scan { total, offset: 0 }
}

/// Bytes already reported; the next chunk starts here.
pub fn offset(s: Scan) -> usize {
    s.offset
}

pub fn done(s: Scan) -> bool {
    s.offset == s.total
}

/// Reports the next chunk, at most `grant` bytes and never past the end. Returns
/// the chunk length, which is the work, and the new scan.
pub fn advance(s: Scan, grant: usize) -> (usize, Scan) {
    let remaining = s.total - s.offset;
    let chunk = if grant < remaining { grant } else { remaining };
    (
        chunk,
        Scan {
            total: s.total,
            offset: s.offset + chunk,
        },
    )
}
