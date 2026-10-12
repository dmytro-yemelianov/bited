"""Recheck the workspace host fault-mutation anchors after the preparation host
rewrite. Uses the exact anchors and commands from mutations.workspace_mutations."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path.cwd()
sys.path.insert(0, str(root / "tools"))
import verify
from mutations import snapshot

# A unique destination prevents accidental overwrite of an earlier run.
work = root / ".work" / ("workspace-host-recheck-" + datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ"))
work.mkdir(parents=True)
dest = work / "tree"
dest.mkdir()
logs = work / "logs"
logs.mkdir()
before = verify.input_hashes()
snapshot(root, dest)
records = []
print(f"Recheck directory: {work}", flush=True)


def command(name, args, expected, marker=None):
    if any(record["name"] == name for record in records):
        raise RuntimeError("duplicate step " + name)
    result = subprocess.run(args, cwd=dest, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    output = result.stdout.replace(str(dest), "$DISPOSABLE").replace(str(root), "$WORKSPACE")
    (logs / (name + ".log")).write_text(output)
    if (result.returncode == 0) != expected:
        raise RuntimeError(f"{name}: unexpected exit {result.returncode}; see {logs}")
    markers = (marker,) if isinstance(marker, str) else marker
    if markers and not any(m in output for m in markers):
        raise RuntimeError(f"{name}: missing expected failure marker; see {logs}")
    records.append({"name": name, "command": args, "exit_code": result.returncode,
                    "expected_success": expected,
                    "log_sha256": hashlib.sha256(output.encode()).hexdigest()})
    (work / "steps.json").write_text(json.dumps(records, indent=2) + "\n")
    print(name + ": " + ("passed" if expected else "rejected as required"), flush=True)


command("clean-control-tests", ["python3", "tools/verify.py", "test"], True)
host = dest / "crates/vdiff-host/src/lib.rs"
original_host = host.read_text()
native_cases = [("workspace-host-admission", "reference_storage(n, m, native_layout(), limits)",
                 "reference_storage(n, m, native_layout(), WorkspaceLimits { cells: usize::MAX, spans: usize::MAX, bytes: usize::MAX })")]
for buffer, field in [("table", "cells"), ("spans", "spans")]:
    old = f".reserve(&mut {buffer}, storage.{field})\n            .map_err(|_| WorkspaceFailure::Allocation)?;"
    new = f".reserve(&mut {buffer}, storage.{field})\n            .unwrap_or(());"
    native_cases.append(("workspace-host-" + buffer + "-failure", old, new))
try:
    for name, old, new in native_cases:
        if original_host.count(old) != 1:
            raise RuntimeError(f"mutation anchor {name} is ambiguous or missing")
        host.write_text(original_host.replace(old, new))
        command(name + "-format", ["cargo", "fmt", "--all"], True)
        command(name + "-tests", ["python3", "tools/verify.py", "test"], False,
                "panicked at crates/vdiff-host/src/lib.rs")
finally:
    host.write_text(original_host)
command("restored-tests", ["python3", "tools/verify.py", "test"], True)
if before != verify.input_hashes():
    raise RuntimeError("source inputs changed during recheck")
report = {
    "milestone": "M1e", "slice": "workspace host fault-mutation anchor recheck after the preparation host rewrite",
    "milestone_closed": False, "independent_review": "pending",
    "generated_utc": datetime.now(timezone.utc).isoformat(),
    "inputs_sha256": before, "steps": records,
    "pending_obligations": verify.PENDING_OBLIGATIONS,
}
(work / "result.json").write_text(json.dumps(report, indent=2) + "\n")
print(f"All {len(records)} steps passed; {work / 'result.json'}", flush=True)
