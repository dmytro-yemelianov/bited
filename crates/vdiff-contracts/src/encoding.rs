//! Bounded VDP1 encoding storage. This metadata is not an admission token.

use crate::plan::PolicyId;

/// Host assumption: normal return is SHA-256 of exactly the supplied bytes.
/// The verified encoder binds the arguments and copies all 32 returned bytes;
/// provider termination and cryptographic correctness are outside the core.
pub trait DigestProvider {
    fn digest(&self, bytes: &[u8]) -> [u8; 32];
}

/// Detached metadata for a completed encoding. Policy is the caller's label,
/// not solver provenance, optimality evidence, or publication authorization.
#[derive(Clone, Copy)]
pub struct Encoded {
    pub storage: Storage,
    pub policy: PolicyId,
}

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
