// Allocation-free storage admission for encoding an input-bound plan.

use crate::plan::ValidatedPlan;
use vdiff_contracts::encoding::{EncodeError, Storage};
use vdiff_contracts::span::{Kind, Span};
use vdiff_contracts::vdp1::Limits;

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
