use vdiff_check::{encoding, plan, plan::validate};
use vdiff_contracts::encoding::{DigestProvider, EncodeError, Storage};
use vdiff_contracts::plan::PolicyId;
use vdiff_contracts::span::{Kind, Span};
use vdiff_contracts::vdp1::Limits;

#[allow(dead_code)]
#[path = "../src/apply.rs"]
mod apply;

// Deliberately noncryptographic. Recording catches equal-length input swaps
// that the simple, shared length-digest fixtures alone cannot distinguish.
#[derive(Default)]
struct RecordingDigest(std::cell::RefCell<Vec<Vec<u8>>>);

impl DigestProvider for RecordingDigest {
    fn digest(&self, bytes: &[u8]) -> [u8; 32] {
        self.0.borrow_mut().push(bytes.to_vec());
        [bytes.len() as u8; 32]
    }
}

/// Returns the three digests in the order `encode` requests them: the source,
/// the target, then the staged payload.
struct InOrder(std::cell::Cell<usize>, [[u8; 32]; 3]);

impl DigestProvider for InOrder {
    fn digest(&self, _bytes: &[u8]) -> [u8; 32] {
        let i = self.0.get();
        self.0.set(i + 1);
        self.1[i]
    }
}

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
            let mut out = vec![0xa5; row[6].parse().unwrap()];
            let before = out.clone();
            check(
                encoding::spool(&plan, limits, &mut out),
                row[7],
                payload,
                total,
            );
            if row[7] == "ok" {
                assert_eq!(&out[..144], &[0; 144], "{} header", row[0]);
                assert_eq!(&out[144..total], hex(plan_row[6]), "{} payload", row[0]);
                assert_eq!(&out[total..], &before[total..], "{} suffix", row[0]);
            } else {
                assert_eq!(out, before, "{} error atomicity", row[0]);
            }
            out.copy_from_slice(&before);
            let provider = RecordingDigest::default();
            let encoded = encoding::encode(&plan, limits, &mut out, &provider);
            let sizes = encoded.map(|result| {
                assert!(matches!(
                    (result.policy, policy),
                    (PolicyId::Unspecified, PolicyId::Unspecified)
                        | (PolicyId::DpDeleteFirstV1, PolicyId::DpDeleteFirstV1)
                ));
                result.storage
            });
            check(sizes, row[7], payload, total);
            if row[7] == "ok" {
                let pinned = include_str!("../../../conformance/finalized.tsv")
                    .lines()
                    .find_map(|line| line.split_once('\t').filter(|(name, _)| *name == row[0]))
                    .unwrap()
                    .1;
                assert_eq!(&out[..total], hex(pinned), "{} finalized bytes", row[0]);
                assert_eq!(
                    &out[total..],
                    &before[total..],
                    "{} finalized suffix",
                    row[0]
                );
                assert_eq!(
                    *provider.0.borrow(),
                    vec![source.clone(), target.clone(), hex(plan_row[6])]
                );
                let mut reconstructed = vec![0xa5; target.len() + 3];
                let n = vdiff_check::vdp1::apply_patch(
                    &source,
                    &out[..total],
                    &mut reconstructed,
                    limits,
                )
                .unwrap_or_else(|_| panic!("{} finalized decoder rejection", row[0]));
                assert_eq!(n, target.len());
                assert_eq!(&reconstructed[..n], target);
                assert_eq!(&reconstructed[n..], &[0xa5; 3]);
            } else {
                assert_eq!(out, before, "{} encode error atomicity", row[0]);
                assert!(
                    provider.0.borrow().is_empty(),
                    "{} provider called before admission",
                    row[0]
                );
            }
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
    fn header_preserves_every_digest_byte_and_full_width_length() {
        let source_digest = std::array::from_fn(|i| i as u8);
        let target_digest = std::array::from_fn(|i| (255 - i) as u8);
        let payload_digest = std::array::from_fn(|i| (3 * i + 64) as u8);
        let header = Header {
            source_length: 0x0123456789abcdef,
            target_length: 0xfedcba9876543210,
            operations: u64::MAX,
            payload_length: 0,
        };
        let mut out = [0xa5; 151];
        write_header(
            &mut out,
            header,
            &source_digest,
            &target_digest,
            &payload_digest,
        );
        assert_eq!(&out[..16], b"VDPATCH\0\x01\0\0\0\x01\0\0\0");
        for (offset, value) in [
            (16, header.source_length),
            (24, header.target_length),
            (32, header.operations),
            (40, header.payload_length),
        ] {
            assert_eq!(&out[offset..offset + 8], value.to_le_bytes());
        }
        assert_eq!(&out[48..80], source_digest);
        assert_eq!(&out[80..112], target_digest);
        assert_eq!(&out[112..144], payload_digest);
        assert_eq!(&out[144..], &[0xa5; 7]);
    }

    #[test]
    fn all_u64_bytes_and_output_boundaries() {
        for value in [0, 1, 255, 256, 65535, 65536, 0x0123456789abcdef, u64::MAX] {
            for dest in [0, 1, 7] {
                let mut out = [0xa5; 17];
                write_u64(&mut out, dest, value);
                assert_eq!(&out[..dest], vec![0xa5; dest]);
                assert_eq!(&out[dest..dest + 8], &value.to_le_bytes());
                assert_eq!(&out[dest + 8..], vec![0xa5; 17 - dest - 8]);
            }
        }
    }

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

#[test]
fn spool_tracks_target_across_multiple_insertions_and_wide_counts() {
    let source = vec![0x31; 514];
    let mut target = vec![0x31; 257];
    target.extend((0..256).map(|i| i as u8));
    target.extend([0x31; 257]);
    target.extend([0xff, 0x00]);
    let spans = [
        Span {
            kind: Kind::Keep,
            len: 257,
        },
        Span {
            kind: Kind::Insert,
            len: 256,
        },
        Span {
            kind: Kind::Keep,
            len: 257,
        },
        Span {
            kind: Kind::Insert,
            len: 2,
        },
    ];
    let validated = validate(&source, &target, &spans, PolicyId::Unspecified)
        .unwrap_or_else(|_| panic!("valid mixed plan"));
    // Independent pinned framing, including little-endian carries at 256.
    let mut expected = hex("000101000000000000020001000000000000");
    expected.extend(0..=255);
    expected.extend(hex("000101000000000000020200000000000000ff00"));
    let limits = Limits {
        source: 514,
        target: 772,
        operations: 4,
        payload: 294,
    };
    let mut out = vec![0x56; 144 + expected.len() + 13];
    let sizes =
        encoding::spool(&validated, limits, &mut out).unwrap_or_else(|_| panic!("admitted spool"));
    assert_eq!(sizes.payload, expected.len());
    assert_eq!(&out[..144], &[0; 144]);
    assert_eq!(&out[144..sizes.total], expected);
    assert_eq!(&out[sizes.total..], &[0x56; 13]);
    // Reusing a buffer must invalidate the old header again.
    out[..144].fill(0xff);
    assert!(encoding::spool(&validated, limits, &mut out).is_ok());
    assert_eq!(&out[..144], &[0; 144]);

    let provider = RecordingDigest::default();
    let encoded = encoding::encode(&validated, limits, &mut out, &provider)
        .unwrap_or_else(|_| panic!("admitted encode"));
    assert_eq!(encoded.storage.total, sizes.total);
    assert_eq!(*provider.0.borrow(), vec![source, target, expected.clone()]);
    assert_eq!(&out[144..sizes.total], expected);
    assert_eq!(&out[sizes.total..], &[0x56; 13]);
    for (offset, value) in [(16, 514u64), (24, 772), (32, 4), (40, 294)] {
        assert_eq!(&out[offset..offset + 8], &value.to_le_bytes());
    }
    assert_eq!(&out[48..80], &[2; 32]);
    assert_eq!(&out[80..112], &[4; 32]);
    assert_eq!(&out[112..144], &[38; 32]);
}

#[test]
fn provider_panic_leaves_invalid_staging() {
    struct PanicAt(std::cell::Cell<usize>);
    impl DigestProvider for PanicAt {
        fn digest(&self, bytes: &[u8]) -> [u8; 32] {
            assert!(self.0.get() > 0, "provider failure");
            self.0.set(self.0.get() - 1);
            [bytes.len() as u8; 32]
        }
    }
    let spans = [Span {
        kind: Kind::Insert,
        len: 2,
    }];
    let validated = validate(&[], &[0, 255], &spans, PolicyId::Unspecified)
        .unwrap_or_else(|_| panic!("valid insert"));
    let limits = Limits {
        source: 0,
        target: 2,
        operations: 1,
        payload: 11,
    };
    for call in 0..3 {
        let mut out = [0xff; 160];
        let provider = PanicAt(std::cell::Cell::new(call));
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            encoding::encode(&validated, limits, &mut out, &provider)
        }));
        assert!(result.is_err());
        assert_eq!(&out[..144], &[0; 144]);
        assert_eq!(&out[155..], &[0xff; 5]);
    }
}

/// The mixed plan of `spool_tracks_target_across_multiple_insertions_and_wide_counts`.
fn mixed_plan() -> (Vec<u8>, Vec<u8>, Vec<Span>, Limits) {
    let source = vec![0x31; 514];
    let mut target = vec![0x31; 257];
    target.extend((0..256).map(|i| i as u8));
    target.extend([0x31; 257]);
    target.extend([0xff, 0x00]);
    let spans = vec![
        Span {
            kind: Kind::Keep,
            len: 257,
        },
        Span {
            kind: Kind::Insert,
            len: 256,
        },
        Span {
            kind: Kind::Keep,
            len: 257,
        },
        Span {
            kind: Kind::Insert,
            len: 2,
        },
    ];
    let limits = Limits {
        source: 514,
        target: 772,
        operations: 4,
        payload: 294,
    };
    (source, target, spans, limits)
}

/// Every grant partition stages the same bytes as `spool`. Each advance does at
/// most its grant, reports the bytes it wrote, and a unit that does not fit
/// waits for a grant at least its cost.
#[test]
fn bounded_spool_matches_spool_under_every_grant_partition() {
    let (source, target, spans, limits) = mixed_plan();
    let validated = validate(&source, &target, &spans, PolicyId::Unspecified)
        .unwrap_or_else(|_| panic!("valid mixed plan"));
    let mut reference = vec![0x56; 500];
    let sizes = encoding::spool(&validated, limits, &mut reference)
        .unwrap_or_else(|_| panic!("admitted spool"));
    // The 256-byte INSERT costs 265, so every pattern must offer a grant that large.
    for pattern in [
        &[265][..],
        &[9, 300][..],
        &[1000][..],
        &[300, 9, 9][..],
        &[143, 300, 1][..],
        &[144, 265][..],
    ] {
        let mut out = vec![0x56; 500];
        let mut state = encoding::spool_start(&validated, limits, &out)
            .unwrap_or_else(|_| panic!("admitted session"));
        let mut total = 0;
        let mut k = 0;
        loop {
            assert!(k < 10_000, "a grant pattern must make progress");
            let grant = pattern[k % pattern.len()];
            k += 1;
            let (report, next) = encoding::spool_advance(&validated, state, &mut out, grant);
            assert!(report.work_used <= grant, "work within grant");
            let cost = encoding::spool_next_cost(&validated, next);
            if report.work_used == 0 && !report.done {
                assert!(
                    cost.unwrap_or(0) > grant,
                    "a unit waits only for a larger grant"
                );
            }
            total += report.work_used;
            state = next;
            if report.done {
                break;
            }
        }
        assert_eq!(
            total, sizes.total,
            "work equals the staged bytes {pattern:?}"
        );
        assert_eq!(encoding::spool_next_cost(&validated, state), None);
        assert_eq!(out, reference, "pattern {pattern:?}");
    }
}

#[test]
fn zero_grant_and_undersized_grant_write_nothing() {
    let (source, target, spans, limits) = mixed_plan();
    let validated = validate(&source, &target, &spans, PolicyId::Unspecified)
        .unwrap_or_else(|_| panic!("valid mixed plan"));
    let mut out = vec![0x56; 500];
    let state = encoding::spool_start(&validated, limits, &out)
        .unwrap_or_else(|_| panic!("admitted session"));
    let (report, state) = encoding::spool_advance(&validated, state, &mut out, 0);
    assert!(report.work_used == 0 && !report.done);
    let (report, state) = encoding::spool_advance(&validated, state, &mut out, 143);
    assert!(report.work_used == 0 && !report.done);
    assert_eq!(encoding::spool_next_cost(&validated, state), Some(144));
    assert_eq!(out, vec![0x56; 500]);
}

/// Finalizing over a staged payload writes the closed encoder's header, so the
/// bounded path equals `encode` byte for byte. A short output is refused and keeps
/// every byte, and a buffer of exactly the header's length is accepted.
#[test]
fn finalize_writes_the_closed_header_and_refuses_short_output() {
    let (source, target, spans, limits) = mixed_plan();
    let validated = validate(&source, &target, &spans, PolicyId::Unspecified)
        .unwrap_or_else(|_| panic!("valid mixed plan"));
    let digests = [[0x11; 32], [0x22; 32], [0x33; 32]];
    let mut closed = vec![0x56; 500];
    encoding::encode(
        &validated,
        limits,
        &mut closed,
        &InOrder(std::cell::Cell::new(0), digests),
    )
    .unwrap_or_else(|_| panic!("admitted encode"));
    let mut bounded = vec![0x56; 500];
    let sizes = encoding::spool(&validated, limits, &mut bounded)
        .unwrap_or_else(|_| panic!("admitted spool"));
    encoding::finalize(
        &validated,
        sizes.payload,
        &mut bounded,
        &digests[0],
        &digests[1],
        &digests[2],
    )
    .unwrap_or_else(|_| panic!("finalize with room"));
    assert_eq!(bounded, closed, "finalize equals the closed encoder");

    let mut short = bounded[..143].to_vec();
    let before = short.clone();
    assert!(matches!(
        encoding::finalize(
            &validated,
            sizes.payload,
            &mut short,
            &digests[0],
            &digests[1],
            &digests[2]
        ),
        Err(EncodeError::OutputCapacity)
    ));
    assert_eq!(short, before, "a refused finalize changes no byte");

    let mut exact = vec![0x56; 144];
    encoding::finalize(
        &validated,
        sizes.payload,
        &mut exact,
        &digests[0],
        &digests[1],
        &digests[2],
    )
    .unwrap_or_else(|_| panic!("exact header room"));
    assert_eq!(
        exact,
        closed[..144],
        "the header alone is the closed header"
    );
}
