//! End-to-end checks of the `vdiff` binary on real files (ADR 0023). Each case
//! runs the built binary, checks its exit code, and checks what it did or did not write.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const SOURCE: &[u8] = b"the quick brown fox jumps over the lazy dog";
const TARGET: &[u8] = b"the quick red fox leaps over the lazy cat";

struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Self {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir =
            std::env::temp_dir().join(format!("vdiff-cli-{name}-{}-{nanos}", std::process::id()));
        fs::create_dir_all(&dir).unwrap_or_else(|_| panic!("scratch directory"));
        Scratch(dir)
    }

    fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run(subcommand: &str, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_vdiff"))
        .arg(subcommand)
        .args(args)
        .output()
        .unwrap_or_else(|_| panic!("run vdiff"))
}

fn code(output: &Output) -> i32 {
    output.status.code().unwrap_or(-1)
}

#[test]
fn diff_then_apply_writes_the_target_and_refuses_to_overwrite() {
    let dir = Scratch::new("round");
    let (source, target, patch, out) = (
        dir.path("src"),
        dir.path("tgt"),
        dir.path("patch"),
        dir.path("out"),
    );
    fs::write(&source, SOURCE).unwrap_or_else(|_| panic!("write"));
    fs::write(&target, TARGET).unwrap_or_else(|_| panic!("write"));
    let made = run("diff", &[p(&source), p(&target), p(&patch)]);
    assert_eq!(
        code(&made),
        0,
        "diff: {}",
        String::from_utf8_lossy(&made.stderr)
    );
    let applied = run("apply", &[p(&source), p(&patch), p(&out)]);
    assert_eq!(
        code(&applied),
        0,
        "apply: {}",
        String::from_utf8_lossy(&applied.stderr)
    );
    assert_eq!(fs::read(&out).unwrap_or_default(), TARGET);
    let again = run("apply", &[p(&source), p(&patch), p(&out)]);
    assert_eq!(code(&again), 3, "an existing destination is refused");
    assert_eq!(
        fs::read(&out).unwrap_or_default(),
        TARGET,
        "the file is unchanged"
    );
}

#[test]
fn a_wrong_source_is_refused_and_nothing_is_written() {
    let dir = Scratch::new("wrong");
    let (source, target, patch, out) = (
        dir.path("src"),
        dir.path("tgt"),
        dir.path("patch"),
        dir.path("out"),
    );
    fs::write(&source, SOURCE).unwrap_or_else(|_| panic!("write"));
    fs::write(&target, TARGET).unwrap_or_else(|_| panic!("write"));
    assert_eq!(code(&run("diff", &[p(&source), p(&target), p(&patch)])), 0);
    fs::write(&source, b"some other source").unwrap_or_else(|_| panic!("write"));
    let refused = run("apply", &[p(&source), p(&patch), p(&out)]);
    assert_eq!(code(&refused), 1);
    assert!(!out.exists(), "no output file is created");
}

#[test]
fn a_truncated_patch_is_refused_and_nothing_is_written() {
    let dir = Scratch::new("truncated");
    let (source, target, patch, out) = (
        dir.path("src"),
        dir.path("tgt"),
        dir.path("patch"),
        dir.path("out"),
    );
    fs::write(&source, SOURCE).unwrap_or_else(|_| panic!("write"));
    fs::write(&target, TARGET).unwrap_or_else(|_| panic!("write"));
    assert_eq!(code(&run("diff", &[p(&source), p(&target), p(&patch)])), 0);
    let bytes = fs::read(&patch).unwrap_or_default();
    fs::write(&patch, &bytes[..bytes.len() - 3]).unwrap_or_else(|_| panic!("write"));
    assert_eq!(code(&run("apply", &[p(&source), p(&patch), p(&out)])), 1);
    assert!(!out.exists());
}

#[test]
fn an_oversized_input_is_refused_by_the_policy() {
    let dir = Scratch::new("oversize");
    let (source, target, patch) = (dir.path("src"), dir.path("tgt"), dir.path("patch"));
    fs::write(&source, vec![b'a'; (1 << 16) + 1]).unwrap_or_else(|_| panic!("write"));
    fs::write(&target, b"b").unwrap_or_else(|_| panic!("write"));
    let refused = run("diff", &[p(&source), p(&target), p(&patch)]);
    assert_eq!(code(&refused), 1);
    assert!(!patch.exists());
}

#[test]
fn missing_files_and_bad_usage_exit_with_the_io_code() {
    let dir = Scratch::new("usage");
    let missing = dir.path("missing");
    assert_eq!(
        code(&run(
            "diff",
            &[p(&missing), p(&missing), p(&dir.path("patch"))]
        )),
        2
    );
    assert_eq!(code(&run("frobnicate", &[])), 2);
    assert_eq!(code(&run("diff", &[])), 2);
}

/// A bare output name is written into the working directory and reports a durable
/// publication, exit 0, rather than a false directory-sync failure.
#[test]
fn a_bare_output_name_is_published_durably() {
    let dir = Scratch::new("bare");
    fs::write(dir.path("src"), SOURCE).unwrap_or_else(|_| panic!("write"));
    fs::write(dir.path("tgt"), TARGET).unwrap_or_else(|_| panic!("write"));
    let made = Command::new(env!("CARGO_BIN_EXE_vdiff"))
        .current_dir(&dir.0)
        .args(["diff", "src", "tgt", "patch.vdp"])
        .output()
        .unwrap_or_else(|_| panic!("run vdiff"));
    assert_eq!(
        code(&made),
        0,
        "diff: {}",
        String::from_utf8_lossy(&made.stderr)
    );
    assert!(dir.path("patch.vdp").is_file());
}

/// A non-UTF-8 argument is a usage or I/O error with its code, not a panic.
#[test]
fn a_non_utf8_argument_exits_without_panicking() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;
    let dir = Scratch::new("bytes");
    let bad = OsStr::from_bytes(b"p\xff");
    let output = Command::new(env!("CARGO_BIN_EXE_vdiff"))
        .arg("diff")
        .arg(bad)
        .arg(bad)
        .arg(dir.path("out"))
        .output()
        .unwrap_or_else(|_| panic!("run vdiff"));
    assert_eq!(code(&output), 2);
    assert!(!String::from_utf8_lossy(&output.stderr).contains("panicked"));
}

fn p(path: &Path) -> &str {
    path.to_str().unwrap_or_else(|| panic!("utf-8 path"))
}
