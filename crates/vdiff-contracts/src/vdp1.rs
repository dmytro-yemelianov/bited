//! M1b VDP1 version 1 (specification section 8) decoder types.

use crate::span::{Kind, Span};

/// Caller quotas; header declarations cannot override them.
#[derive(Clone, Copy)]
pub struct Limits {
    pub source: usize,
    pub target: usize,
    pub operations: usize,
    pub payload: usize,
}

/// Declared header lengths. The digest fields are bytes 48..144 of the
/// header, available from the decoder.
#[derive(Clone, Copy)]
pub struct Header {
    pub source_length: u64,
    pub target_length: u64,
    pub operations: u64,
    pub payload_length: u64,
}

#[derive(Clone, Copy)]
pub enum DecodeError {
    BadMagic,
    UnsupportedVersion,
    UnsupportedFlags,
    UnsupportedDigest,
    ReservedNonzero,
    LimitExceeded,
    PayloadOverrun,
    OperationCount,
    UnknownOpcode,
    AdjacentKind,
    ZeroLength,
    SourceOverrun,
    TargetOverrun,
    Truncated,
    SourceLength,
    TargetLength,
}

/// One decoded item. `Literal` is a range of the chunk passed to `next`.
#[derive(Clone, Copy)]
pub enum Event {
    Header(Header),
    Span(Span),
    Literal { start: usize, len: usize },
}

#[derive(Clone, Copy)]
pub enum Phase {
    Opcode,
    Length {
        kind: Kind,
        bytes: [u8; 8],
        count: usize,
    },
    Literal {
        remaining: u64,
    },
}
