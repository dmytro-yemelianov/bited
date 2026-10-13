//! `vdiff`: byte diff and apply over files (ADR 0023).
//!
//! vdiff diff <source> <target> <patch>
//! vdiff apply <source> <patch> <target>
//!
//! Inputs are read within the policy's limits. The output is published without
//! overwriting: an existing destination is refused and left as it is. Each run takes
//! one artifact identity from a fresh issuer, so identities are not reused within a
//! run; they are not persisted across runs.

use std::ffi::{OsStr, OsString};
use std::fs::File;
use std::io::Read;
use std::path::Path;
use std::process::ExitCode;

use vdiff_host::publish::{publish, Publication, PublishError, StdStorage};
use vdiff_host::workflow::{apply, diff, Committed, Policy, WorkflowError};
use vdiff_kernel::lifecycle::{issue, issuer};

/// The single destination identity this CLI authorizes for its output file.
const DESTINATION: usize = 1;

const USAGE: &str =
    "usage: vdiff diff <source> <target> <patch>\n       vdiff apply <source> <patch> <target>";

/// Exit codes: 0 written; 1 refused by a policy limit or a workflow step; 2 usage or
/// I/O error; 3 destination already exists; 4 written but not fully confirmed; 5 not
/// written and not confirmed.
fn main() -> ExitCode {
    let args: Vec<OsString> = std::env::args_os().skip(1).collect();
    let policy = Policy::standard();
    let result = match args.first().and_then(|a| a.to_str()) {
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

/// The identity for this run's artifact, from a fresh issuer.
fn run_identity() -> Result<usize, Failure> {
    issue(issuer(0, usize::MAX))
        .map(|(identity, _)| identity)
        .map_err(|_| (2, "no artifact identity is available".to_string()))
}

fn run_diff(source: &OsStr, target: &OsStr, patch: &OsStr, policy: &Policy) -> Result<u8, Failure> {
    let source_bytes = read_bounded(source, policy.max_input, "source")?;
    let target_bytes = read_bounded(target, policy.max_input, "target")?;
    let identity = run_identity()?;
    let committed =
        diff(&source_bytes, &target_bytes, policy, identity, DESTINATION).map_err(refusal)?;
    write_output(Path::new(patch), committed)
}

fn run_apply(
    source: &OsStr,
    patch: &OsStr,
    target: &OsStr,
    policy: &Policy,
) -> Result<u8, Failure> {
    let source_bytes = read_bounded(source, policy.max_input, "source")?;
    let patch_bytes = read_bounded(patch, policy.max_patch, "patch")?;
    let identity = run_identity()?;
    let committed =
        apply(&source_bytes, &patch_bytes, policy, identity, DESTINATION).map_err(refusal)?;
    write_output(Path::new(target), committed)
}

fn refusal(error: WorkflowError) -> Failure {
    (1, error.describe().to_string())
}

/// Reads at most `max` bytes, and refuses a file that is larger.
fn read_bounded(path: &OsStr, max: usize, role: &str) -> Result<Vec<u8>, Failure> {
    let shown = Path::new(path).display();
    let file = File::open(path).map_err(|e| (2, format!("cannot open {role} {shown}: {e}")))?;
    let mut bytes = Vec::new();
    file.take(max as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| (2, format!("cannot read {role} {shown}: {e}")))?;
    if bytes.len() > max {
        return Err((1, format!("{role} {shown} exceeds {max} bytes")));
    }
    Ok(bytes)
}

fn write_output(path: &Path, committed: Committed) -> Result<u8, Failure> {
    let shown = path.display();
    let outcome =
        publish(&mut StdStorage, path, committed, DESTINATION).map_err(|error| match error {
            PublishError::Binding => (1, "commit does not authorize this destination".to_string()),
            PublishError::NoFileName => (2, format!("output {shown} has no file name")),
            PublishError::NameTooLong => {
                (2, format!("output {shown} has a name too long to stage"))
            }
        })?;
    match outcome {
        Publication::Published => {
            println!("wrote {shown}");
            Ok(0)
        }
        Publication::PublishedNotDurable => Err((
            4,
            format!("wrote {shown}, but the directory sync failed; it may not survive a crash"),
        )),
        Publication::PublishedWithStage => Err((
            4,
            format!("wrote {shown}, but a staged file beside it could not be removed"),
        )),
        Publication::Exists => Err((3, format!("{shown} already exists; nothing was written"))),
        Publication::StagingFailed => Err((
            5,
            format!("could not stage output beside {shown}; nothing was written"),
        )),
        Publication::Ambiguous => Err((
            5,
            format!("could not confirm whether {shown} was written; check it before retrying"),
        )),
    }
}
