use bited::{Cursor, DecodeError, DecodeErrorKind as Kind, DecodePolicy};
use bited_mvck_parsers::*;

#[path = "support/manual.rs"]
mod manual;
#[path = "support/oracle.rs"]
mod oracle;
use oracle::{frame as oracle_frame, record as oracle_record};

fn check(input: &[u8], offset: usize, limit: u64, policy: DecodePolicy) {
    let mut cursor = Cursor::new(input);
    cursor.take(offset).unwrap();
    let original = cursor;
    let mut position = offset;
    let expected = oracle_frame(input, &mut position, limit, policy);
    let mut manual_position = offset;
    assert_eq!(
        manual::frame(input, &mut manual_position, limit, policy),
        expected
    );
    assert_eq!(manual_position, position);
    let actual = read_frame(&mut cursor, limit, policy);
    assert_eq!(actual, expected);
    assert_eq!(cursor.position(), position);
    if let Ok(frame) = actual {
        assert_eq!(
            frame.payload.as_ptr(),
            input[offset + frame.header_len..].as_ptr()
        );
        assert_eq!(cursor.remaining_bytes(), &input[position..]);
    } else {
        assert_eq!(cursor, original);
    }
    let mut cursor = original;
    position = offset;
    let expected = oracle_record(input, &mut position, limit, policy);
    manual_position = offset;
    assert_eq!(
        manual::record(input, &mut manual_position, limit, policy),
        expected
    );
    assert_eq!(manual_position, position);
    let actual = read_record(&mut cursor, limit, policy);
    assert_eq!(actual, expected);
    assert_eq!(cursor.position(), position);
    if let Ok(record) = actual {
        assert_eq!(
            record.frame.payload.as_ptr(),
            input[offset + 1 + record.frame.header_len..].as_ptr()
        );
    } else {
        assert_eq!(cursor, original);
    }
}

#[test]
fn adjacent_borrowed_frames_and_transactional_record_retry() {
    let input = [99, 3, 10, 20, 30, 0, 42, 0x80, 0, 77];
    let mut cursor = Cursor::new(&input);
    cursor.take(1).unwrap();
    let frame = read_frame(&mut cursor, 3, DecodePolicy::Canonical).unwrap();
    assert_eq!(frame.payload, &[10, 20, 30]);
    assert_eq!(frame.payload.as_ptr(), input[2..].as_ptr());
    assert!(read_frame(&mut cursor, 0, DecodePolicy::Canonical)
        .unwrap()
        .payload
        .is_empty());
    let before = cursor;
    assert_eq!(
        read_record(&mut cursor, 0, DecodePolicy::Canonical),
        Err(RecordError {
            offset: 6,
            kind: RecordErrorKind::Frame(FrameError {
                offset: 7,
                kind: FrameErrorKind::Length(DecodeError {
                    kind: Kind::NonCanonical,
                    consumed: 2
                })
            })
        })
    );
    assert_eq!(cursor, before);
    let record = read_record(&mut cursor, 0, DecodePolicy::BoundedNonCanonical).unwrap();
    assert_eq!(record.tag, 42);
    assert!(!record.frame.canonical_length);
    assert_eq!(record.frame.header_len, 2);
    assert_eq!(cursor.remaining_bytes(), &[77]);
}

#[test]
fn errors_precedence_all_last_bytes_and_nonzero_offsets() {
    let limits = [0, 127, 128, u32::MAX as u64, u64::MAX];
    for last in 0..=255u8 {
        let mut bytes = [0x80; 13];
        bytes[0] = 99;
        bytes[10] = last;
        for length in [0, 1, 2, 9, 10, 11, 13] {
            for offset in 0..=length.min(2) {
                for limit in limits {
                    for policy in [DecodePolicy::Canonical, DecodePolicy::BoundedNonCanonical] {
                        check(&bytes[..length], offset, limit, policy);
                    }
                }
            }
        }
    }
    // Above usize::MAX on the 32-bit execution target: limit takes precedence.
    let input = [0x80, 0x80, 0x80, 0x80, 0x10]; // 2^32
    let mut cursor = Cursor::new(&input);
    assert!(matches!(
        read_frame(&mut cursor, 0, DecodePolicy::Canonical),
        Err(FrameError {
            kind: FrameErrorKind::LimitExceeded { .. },
            ..
        })
    ));
    let error = read_frame(&mut cursor, u64::MAX, DecodePolicy::Canonical).unwrap_err();
    if usize::BITS == 32 {
        assert_eq!(
            error.kind,
            FrameErrorKind::LengthNotRepresentable { length: 1u64 << 32 }
        );
    } else {
        assert_eq!(
            error.kind,
            FrameErrorKind::TruncatedPayload {
                declared: 1u64 << 32,
                available: 0
            }
        );
    }
    assert_eq!(cursor.position(), 0);
}

fn random(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

#[test]
fn independent_differential_sequences() {
    let mut rng = 0x6d76_636b_7061_7273;
    for _ in 0..2000 {
        let mut input = [0u8; 96];
        for byte in &mut input {
            *byte = random(&mut rng) as u8;
        }
        let length = random(&mut rng) as usize % 97;
        let input = &input[..length];
        let mut cursor = Cursor::new(input);
        let mut position = 0;
        for _ in 0..64 {
            let policy = if random(&mut rng) & 1 == 0 {
                DecodePolicy::Canonical
            } else {
                DecodePolicy::BoundedNonCanonical
            };
            let limit = match random(&mut rng) % 4 {
                0 => 0,
                1 => 16,
                2 => 128,
                _ => u64::MAX,
            };
            match random(&mut rng) % 3 {
                0 => assert_eq!(
                    read_frame(&mut cursor, limit, policy),
                    oracle_frame(input, &mut position, limit, policy)
                ),
                1 => assert_eq!(
                    read_record(&mut cursor, limit, policy),
                    oracle_record(input, &mut position, limit, policy)
                ),
                _ => {
                    let count = random(&mut rng) as usize % (input.len() - position + 1);
                    cursor.take(count).unwrap();
                    position += count;
                }
            }
            assert_eq!(cursor.position(), position);
            assert_eq!(cursor.remaining_bytes(), &input[position..]);
        }
    }
}
