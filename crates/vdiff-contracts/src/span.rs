//! M1a cursor-based operation spans. Inserted bytes are read in order from a
//! separate literal stream, as in VDP1 ADD data and diff-plan target spans.

#[derive(Clone, Copy)]
pub enum Kind {
    Keep,
    Delete,
    Insert,
}

/// KEEP and DELETE consume `len` source bytes; INSERT emits the next `len`
/// literal bytes.
#[derive(Clone, Copy)]
pub struct Span {
    pub kind: Kind,
    pub len: usize,
}

#[derive(Clone, Copy)]
pub enum NormalizeError {
    ZeroLength,
    LengthOverflow,
}

/// Equality shared by checking and engine code.
pub fn same_kind(a: Kind, b: Kind) -> bool {
    match a {
        Kind::Keep => matches!(b, Kind::Keep),
        Kind::Delete => matches!(b, Kind::Delete),
        Kind::Insert => matches!(b, Kind::Insert),
    }
}
