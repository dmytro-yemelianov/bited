//! `vdiff`: byte diff and apply over files (ADR 0023).
//!
//! vdiff diff <source> <target> <patch>
//! vdiff apply <source> <patch> <target>
//!
//! Inputs are read within the policy's limits. The output is published without
//! overwriting: an existing destination is refused and left as it is.

use std::fs::File;
use std::io::Read;
use std::path::Path;
use std::process::ExitCode;

use vdiff_host::publish::{publish, Publication, PublishError, StdStorage};
use vdiff_host::workflow::{apply, diff, Committed, Policy, WorkflowError};

const USAGE: &str =
    "usage: vdiff diff <source> <target> <patch>\n       vdiff apply <source> <patch> <target>";

/// Exit codes: 0 written; 1 refused by a policy limit or a workflow step; 2 usage or I/O error;
/// 3 destination already exists; 4 written but not fully confirmed; 5 not written
/// and not confirmed.
fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let policy = Policy::standard();
    let result = match args.first().map(String::as_str) {
        Some("diff") if args.len() == 4 => run_diff(&args[1], &args[2], &args[3], &policy),
        Some("apply") if args.len() == 4 => run_apply(&args[1], &args[2], &args[3], &policy),
        _ => Err((2, USAGE.to_string())),
    };
    match result {
        Ok(code) => ExitCode::from(code),
        Err((code, message)) => {
            eprintln!("vdiff: {message}");
            ExitCode::from(code)
        }
    }
}

type Failure = (u8, String);

fn run_diff(source: &str, target: &str, patch: &str, policy: &Policy) -> Result<u8, Failure> {
    let source_bytes = read_bounded(source, policy.max_input, "source")?;
    let target_bytes = read_bounded(target, policy.max_input, "target")?;
    let committed = diff(&source_bytes, &target_bytes, policy).map_err(refusal)?;
    write_output(patch, &committed)
}

fn run_apply(source: &str, patch: &str, target: &str, policy: &Policy) -> Result<u8, Failure> {
    let source_bytes = read_bounded(source, policy.max_input, "source")?;
    let patch_bytes = read_bounded(patch, policy.max_patch, "patch")?;
    let committed = apply(&source_bytes, &patch_bytes, policy).map_err(refusal)?;
    write_output(target, &committed)
}

fn refusal(error: WorkflowError) -> Failure {
    (1, error.describe().to_string())
}

/// Reads at most `max` bytes, and refuses a file that is larger.
fn read_bounded(path: &str, max: usize, role: &str) -> Result<Vec<u8>, Failure> {
    let file = File::open(path).map_err(|e| (2, format!("cannot open {role} {path}: {e}")))?;
    let mut bytes = Vec::new();
    file.take(max as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| (2, format!("cannot read {role} {path}: {e}")))?;
    if bytes.len() > max {
        return Err((1, format!("{role} {path} exceeds {max} bytes")));
    }
    Ok(bytes)
}

fn write_output(path: &str, committed: &Committed) -> Result<u8, Failure> {
    let outcome = publish(
        &mut StdStorage,
        Path::new(path),
        &committed.lifecycle,
        &committed.bytes,
    )
    .map_err(|error| match error {
        PublishError::NotCommitted => (1, "lifecycle is not committed".to_string()),
        PublishError::NoFileName => (2, format!("output {path} has no file name")),
    })?;
    match outcome {
        Publication::Published => {
            println!("wrote {path}");
            Ok(0)
        }
        Publication::PublishedNotDurable => Err((
            4,
            format!("wrote {path}, but the directory sync failed; it may not survive a crash"),
        )),
        Publication::PublishedWithStage => Err((
            4,
            format!("wrote {path}, but a staged file beside it could not be removed"),
        )),
        Publication::Exists => Err((3, format!("{path} already exists; nothing was written"))),
        Publication::StagingFailed => Err((
            5,
            format!("could not stage output beside {path}; nothing was written"),
        )),
        Publication::Ambiguous => Err((
            5,
            format!("could not confirm whether {path} was written; check it before retrying"),
        )),
    }
}
