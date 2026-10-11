//! Bounded VDP1 encoding storage. This metadata is not an admission token.

#[derive(Clone, Copy)]
pub struct Storage {
    pub payload: usize,
    pub total: usize,
}

#[derive(Clone, Copy)]
pub enum EncodeError {
    SourceLimit,
    TargetLimit,
    OperationLimit,
    SizeOverflow,
    PayloadLimit,
    OutputCapacity,
}
