use std::{
    env,
    path::Path,
    process::{Command, ExitCode},
};
fn main() -> ExitCode {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let status = Command::new("python3")
        .arg(root.join("tools/verify.py"))
        .args(env::args().skip(1))
        .current_dir(root)
        .status();
    match status {
        Ok(s) if s.success() => ExitCode::SUCCESS,
        _ => ExitCode::FAILURE,
    }
}
