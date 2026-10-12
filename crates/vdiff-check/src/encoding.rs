// Allocation-free storage admission for encoding an input-bound plan.

use crate::apply::copy_bytes;
use crate::plan::ValidatedPlan;
use vdiff_contracts::encoding::{DigestProvider, EncodeError, Encoded, Storage};
use vdiff_contracts::span::{Kind, Span};
use vdiff_contracts::vdp1::{Header, Limits};

fn framed_size(spans: &[Span]) -> Result<usize, EncodeError> {
    let mut size = 144;
    let mut i = 0;
    while i < spans.len() {
        if size > usize::MAX - 9 {
            return Err(EncodeError::SizeOverflow);
        }
        size += 9;
        let span = spans[i];
        if let Kind::Insert = span.kind {
            if span.len > usize::MAX - size {
                return Err(EncodeError::SizeOverflow);
            }
            size += span.len;
        }
        i += 1;
    }
    Ok(size)
}

/// Exact payload and complete VDP1 document sizes, before allocating staging.
/// Errors: source, target, operation quota, native overflow, then payload quota.
/// The result does not authorize encoding different inputs or a smaller buffer.
pub fn storage(validated: &ValidatedPlan<'_>, limits: Limits) -> Result<Storage, EncodeError> {
    if validated.source().len() > limits.source {
        return Err(EncodeError::SourceLimit);
    }
    if validated.target().len() > limits.target {
        return Err(EncodeError::TargetLimit);
    }
    if validated.spans().len() > limits.operations {
        return Err(EncodeError::OperationLimit);
    }
    let total = framed_size(validated.spans())?;
    let payload = total - 144;
    if payload > limits.payload {
        return Err(EncodeError::PayloadLimit);
    }
    Ok(Storage { payload, total })
}

/// Recheck storage admission against the capacity of the intended staging.
/// This writes nothing and creates no finalized patch or digest claim.
pub fn preflight(
    validated: &ValidatedPlan<'_>,
    limits: Limits,
    capacity: usize,
) -> Result<Storage, EncodeError> {
    let sizes = storage(validated, limits)?;
    if sizes.total > capacity {
        return Err(EncodeError::OutputCapacity);
    }
    Ok(sizes)
}

// The caller has admitted the complete eight-byte output range.
fn write_u64(out: &mut [u8], dest: usize, mut value: u64) {
    let mut i = 0;
    while i < 8 {
        out[dest + i] = (value % 256) as u8;
        value /= 256;
        i += 1;
    }
}

fn opcode(kind: Kind) -> u8 {
    match kind {
        Kind::Keep => 0,
        Kind::Delete => 1,
        Kind::Insert => 2,
    }
}

// Validated target coverage and preflight admit every range before this call.
fn write_span(target: &[u8], span: Span, t: usize, out: &mut [u8], dest: usize) -> (usize, usize) {
    out[dest] = opcode(span.kind);
    write_u64(out, dest + 1, span.len as u64);
    let next = dest + 9;
    match span.kind {
        Kind::Keep => (t + span.len, next),
        Kind::Delete => (t, next),
        Kind::Insert => {
            copy_bytes(target, t, span.len, out, next);
            (t + span.len, next + span.len)
        }
    }
}

fn write_payload(target: &[u8], spans: &[Span], out: &mut [u8]) {
    let mut t = 0;
    let mut dest = 144;
    let mut i = 0;
    while i < spans.len() {
        (t, dest) = write_span(target, spans[i], t, out, dest);
        i += 1;
    }
}

/// Stage an exact VDP1 payload from this bound plan without allocating literals.
/// Admission errors leave the entire buffer unchanged. Success clears the
/// 144-byte header, writes the payload, and preserves bytes after `total`.
/// Staging has invalid magic until separate header/digest finalization.
pub fn spool(
    validated: &ValidatedPlan<'_>,
    limits: Limits,
    out: &mut [u8],
) -> Result<Storage, EncodeError> {
    let sizes = preflight(validated, limits, out.len())?;
    copy_bytes(&[0; 144], 0, 144, out, 0);
    write_payload(validated.target(), validated.spans(), out);
    Ok(sizes)
}

// The complete header range has already been admitted by spool.
fn write_header(
    out: &mut [u8],
    header: Header,
    source_digest: &[u8; 32],
    target_digest: &[u8; 32],
    payload_digest: &[u8; 32],
) {
    copy_bytes(
        &[86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0],
        0,
        16,
        out,
        0,
    );
    write_u64(out, 16, header.source_length);
    write_u64(out, 24, header.target_length);
    write_u64(out, 32, header.operations);
    write_u64(out, 40, header.payload_length);
    copy_bytes(source_digest, 0, 32, out, 48);
    copy_bytes(target_digest, 0, 32, out, 80);
    copy_bytes(payload_digest, 0, 32, out, 112);
}

/// Encode a complete VDP1 document into caller-owned staging.
/// Admission errors preserve the whole buffer and never call the provider.
/// Success preserves bytes after `storage.total` and returns detached policy
/// metadata. A provider panic/nontermination does not finalize the staging.
pub fn encode<D: DigestProvider>(
    validated: &ValidatedPlan<'_>,
    limits: Limits,
    out: &mut [u8],
    provider: &D,
) -> Result<Encoded, EncodeError> {
    let sizes = spool(validated, limits, out)?;
    let source_digest = provider.digest(validated.source());
    let target_digest = provider.digest(validated.target());
    let payload_digest = provider.digest(&out[144..sizes.total]);
    let header = Header {
        source_length: validated.source().len() as u64,
        target_length: validated.target().len() as u64,
        operations: validated.spans().len() as u64,
        payload_length: sizes.payload as u64,
    };
    write_header(out, header, &source_digest, &target_digest, &payload_digest);
    Ok(Encoded {
        storage: sizes,
        policy: validated.policy(),
    })
}
