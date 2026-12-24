#![no_main]
use bited::{Cursor, DecodePolicy};
use bited_mvck_parsers::{read_frame, read_record};
use libfuzzer_sys::fuzz_target;

#[path = "../../experiments/mvck/parsers/tests/support/oracle.rs"]
mod oracle;

fuzz_target!(|input: &[u8]| {
    for policy in [DecodePolicy::Canonical, DecodePolicy::BoundedNonCanonical] {
        let mut cursor = Cursor::new(input);
        let mut position = 0;
        for step in 0..32 {
            let command = input.get(step).copied().unwrap_or(step as u8);
            let limit = match command % 4 {
                0 => 0,
                1 => 16,
                2 => 128,
                _ => u64::MAX,
            };
            let before = cursor;
            match command % 3 {
                0 => {
                    let actual = read_frame(&mut cursor, limit, policy);
                    assert_eq!(actual, oracle::frame(input, &mut position, limit, policy));
                    if actual.is_err() {
                        assert_eq!(cursor, before);
                    }
                }
                1 => {
                    let actual = read_record(&mut cursor, limit, policy);
                    assert_eq!(actual, oracle::record(input, &mut position, limit, policy));
                    if actual.is_err() {
                        assert_eq!(cursor, before);
                    }
                }
                _ => {
                    let count = command as usize % (cursor.remaining() + 1);
                    cursor.take(count).unwrap();
                    position += count;
                }
            }
            assert_eq!(cursor.position(), position);
            assert_eq!(cursor.remaining_bytes(), &input[position..]);
        }
    }
});
