use vdiff_check::apply;
use vdiff_contracts::patch::{ApplyError, Op, PatchProgram};

fn bytes(s: &str) -> Vec<u8> {
    if s == "-" {
        return vec![];
    }
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn error(e: ApplyError) -> &'static str {
    match e {
        ApplyError::ZeroLength => "zeroLength",
        ApplyError::SourceRange => "sourceRange",
        ApplyError::LiteralRange => "literalRange",
        ApplyError::OutputCapacity => "outputCapacity",
        ApplyError::IncompleteSource => "incompleteSource",
    }
}

#[test]
fn shared_fixtures() {
    for line in include_str!("../../../conformance/apply.tsv").lines() {
        if line.starts_with('#') || line.is_empty() {
            continue;
        }
        let f: Vec<_> = line.split_whitespace().collect();
        assert_eq!(f.len(), 7);
        let source = bytes(f[1]);
        let literals = bytes(f[2]);
        let operations: Vec<_> = if f[3] == "-" {
            vec![]
        } else {
            f[3].split(',')
                .map(|o| {
                    let p: Vec<_> = o.split(':').collect();
                    match p[0] {
                        "K" => Op::Keep(p[1].parse().unwrap()),
                        "D" => Op::Delete(p[1].parse().unwrap()),
                        "I" => Op::Insert {
                            offset: p[1].parse().unwrap(),
                            len: p[2].parse().unwrap(),
                        },
                        _ => panic!("unknown fixture op"),
                    }
                })
                .collect()
        };
        let mut out = vec![0xcc; f[4].parse().unwrap()];
        let result = apply(
            &source,
            PatchProgram {
                operations: &operations,
                literals: &literals,
            },
            &mut out,
        );
        match result {
            Ok(n) => {
                assert_eq!(f[5], "ok", "{}", f[0]);
                assert_eq!(&out[..n], bytes(f[6]), "{}", f[0]);
                assert!(out[n..].iter().all(|b| *b == 0xcc), "{} frame", f[0]);
            }
            Err(e) => assert_eq!(error(e), f[5], "{}", f[0]),
        }
    }
}

#[test]
fn range_boundaries() {
    use vdiff_check::apply::fits;
    assert!(fits(usize::MAX, 0, usize::MAX));
    assert!(!fits(usize::MAX, 1, usize::MAX));
    assert!(!fits(1, usize::MAX, usize::MAX));
    assert!(!fits(2, 0, 1));
}
