use vdiff_contracts::workspace::WorkspaceError;
use vdiff_kernel::admission::reference_cells;

fn outcome(n: usize, m: usize, limit: usize) -> Result<usize, &'static str> {
    reference_cells(n, m, limit).map_err(|e| match e {
        WorkspaceError::SizeOverflow => "sizeOverflow",
        WorkspaceError::CellLimit => "cellLimit",
    })
}

fn number(s: &str) -> usize {
    if s == "MAX" {
        usize::MAX
    } else if let Some(offset) = s.strip_prefix("MAX-") {
        usize::MAX - offset.parse::<usize>().unwrap()
    } else {
        s.parse().unwrap()
    }
}

#[test]
fn shared_admission_cases() {
    for line in include_str!("../../../conformance/admission.tsv").lines() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<_> = line.split_whitespace().collect();
        assert_eq!(fields.len(), 6);
        let expected = if fields[4] == "ok" {
            Ok(number(fields[5]))
        } else {
            Err(fields[4])
        };
        assert_eq!(
            outcome(number(fields[1]), number(fields[2]), number(fields[3])),
            expected,
            "{}",
            fields[0]
        );
    }
}

// Independent wider arithmetic, including the 2^128 case on a 64-bit target.
fn oracle(n: usize, m: usize, limit: usize) -> Result<usize, &'static str> {
    match (n as u128 + 1).checked_mul(m as u128 + 1) {
        None => Err("sizeOverflow"),
        Some(count) if count > usize::MAX as u128 => Err("sizeOverflow"),
        Some(count) if count > limit as u128 => Err("cellLimit"),
        Some(count) => Ok(count as usize),
    }
}

#[test]
fn arithmetic_and_quota_oracle() {
    let lengths = [
        0,
        1,
        2,
        3,
        15,
        255,
        usize::MAX / 4,
        usize::MAX / 2,
        usize::MAX / 2 + 1,
        usize::MAX - 2,
        usize::MAX - 1,
        usize::MAX,
    ];
    let limits = [0, 1, 2, 8, 16, usize::MAX / 2, usize::MAX - 1, usize::MAX];
    for n in lengths {
        for m in lengths {
            for limit in limits {
                assert_eq!(
                    outcome(n, m, limit),
                    oracle(n, m, limit),
                    "{n}, {m}, {limit}"
                );
            }
        }
    }
    for n in 0..64 {
        for m in 0..64 {
            let count = (n + 1) * (m + 1);
            for limit in [0, count - 1, count, count + 1] {
                assert_eq!(
                    outcome(n, m, limit),
                    oracle(n, m, limit),
                    "{n}, {m}, {limit}"
                );
            }
        }
    }
}
