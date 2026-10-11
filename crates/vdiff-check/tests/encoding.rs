use vdiff_check::{encoding, plan, plan::validate};
use vdiff_contracts::encoding::{EncodeError, Storage};
use vdiff_contracts::plan::PolicyId;
use vdiff_contracts::span::{Kind, Span};
use vdiff_contracts::vdp1::Limits;

fn hex(s: &str) -> Vec<u8> {
    if s == "-" {
        return vec![];
    }
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn spans(s: &str) -> Vec<Span> {
    if s == "-" {
        return vec![];
    }
    s.split(',')
        .map(|op| {
            let (kind, len) = op.split_once(':').unwrap();
            Span {
                kind: match kind {
                    "K" => Kind::Keep,
                    "D" => Kind::Delete,
                    "I" => Kind::Insert,
                    _ => panic!("unknown fixture kind"),
                },
                len: len.parse().unwrap(),
            }
        })
        .collect()
}

fn check(result: Result<Storage, EncodeError>, expected: &str, payload: usize, total: usize) {
    match result {
        Ok(s) => {
            assert_eq!(expected, "ok");
            assert_eq!(s.payload, payload);
            assert_eq!(s.total, total);
        }
        Err(e) => assert_eq!(
            match e {
                EncodeError::SourceLimit => "sourceLimit",
                EncodeError::TargetLimit => "targetLimit",
                EncodeError::OperationLimit => "operationLimit",
                EncodeError::SizeOverflow => "sizeOverflow",
                EncodeError::PayloadLimit => "payloadLimit",
                EncodeError::OutputCapacity => "outputCapacity",
            },
            expected
        ),
    }
}

#[test]
fn shared_storage_admission() {
    for line in include_str!("../../../conformance/encoding.tsv").lines() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let row: Vec<_> = line.split('\t').collect();
        assert_eq!(row.len(), 10);
        let plan_row: Vec<_> = include_str!("../../../conformance/plan.tsv")
            .lines()
            .find(|l| l.split('\t').next() == Some(row[1]))
            .unwrap()
            .split('\t')
            .collect();
        let (source, target, spans) = (hex(plan_row[1]), hex(plan_row[2]), spans(plan_row[3]));
        assert_eq!(plan_row[4], "ok");
        let payload: usize = row[8].parse().unwrap();
        let total: usize = row[9].parse().unwrap();
        // Pinned wire bytes, not a second copy of the implementation's fold.
        assert_eq!(payload, hex(plan_row[6]).len(), "{}", row[0]);
        assert_eq!(total, 144 + payload);
        for policy in [PolicyId::Unspecified, PolicyId::DpDeleteFirstV1] {
            let plan = validate(&source, &target, &spans, policy)
                .unwrap_or_else(|_| panic!("invalid fixture"));
            let limits = Limits {
                source: row[2].parse().unwrap(),
                target: row[3].parse().unwrap(),
                operations: row[4].parse().unwrap(),
                payload: row[5].parse().unwrap(),
            };
            check(
                encoding::storage(&plan, limits),
                if row[7] == "outputCapacity" {
                    "ok"
                } else {
                    row[7]
                },
                payload,
                total,
            );
            check(
                encoding::preflight(&plan, limits, row[6].parse().unwrap()),
                row[7],
                payload,
                total,
            );
        }
    }
}

// Compile the same source inside this integration-test module to exercise its
// private arithmetic with hostile counts, without exposing an unchecked API
// or adding conditional compilation to the extracted library.
#[allow(dead_code)]
mod arithmetic_boundaries {
    include!("../src/encoding.rs");

    #[test]
    fn native_overflow_boundaries() {
        // Exercise impossible-to-allocate sizes through the private size fold.
        // u128 arithmetic is independent of the native checked-add algorithm.
        let counts = [
            0,
            1,
            8,
            9,
            usize::MAX - 162,
            usize::MAX - 154,
            usize::MAX - 153,
            usize::MAX - 152,
            usize::MAX - 9,
            usize::MAX,
        ];
        for first in [Kind::Keep, Kind::Delete, Kind::Insert] {
            for second in [Kind::Keep, Kind::Delete, Kind::Insert] {
                for n in counts {
                    for m in counts {
                        let spans = [
                            Span {
                                kind: first,
                                len: n,
                            },
                            Span {
                                kind: second,
                                len: m,
                            },
                        ];
                        for slice in [&spans[..0], &spans[..1], &spans[..2]] {
                            let exact = 144u128
                                + 9 * slice.len() as u128
                                + slice
                                    .iter()
                                    .filter(|s| matches!(s.kind, Kind::Insert))
                                    .map(|s| s.len as u128)
                                    .sum::<u128>();
                            match framed_size(slice) {
                                Ok(actual) => assert_eq!(actual as u128, exact),
                                Err(EncodeError::SizeOverflow) => {
                                    assert!(exact > usize::MAX as u128)
                                }
                                Err(_) => panic!("wrong sizing error"),
                            }
                        }
                    }
                }
            }
        }
    }
}
