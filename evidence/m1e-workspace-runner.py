"""Run focused workspace evidence from the repository root; preserve every log."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path.cwd()
sys.path.insert(0, str(root / "tools"))
import verify
from mutations import admission_mutations, extraction_boundary_mutations, workspace_mutations, snapshot

# A unique destination prevents accidental overwrite of an earlier run.
work = root / ".work" / ("m1e-workspace-" + datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ"))
work.mkdir(parents=True)
dest = work / "tree"
dest.mkdir()
logs = work / "logs"
logs.mkdir()
before = verify.input_hashes()
snapshot(root, dest)
records = []
print(f"Evidence directory: {work}", flush=True)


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


command("clean-control-verify", ["python3", "tools/verify.py", "verify"], True)
extraction_boundary_mutations(dest, command)
admission_mutations(dest, command)
workspace_mutations(dest, command)
command("restored-verify", ["python3", "tools/verify.py", "verify"], True)
if before != verify.input_hashes():
    raise RuntimeError("source inputs changed during focused evidence")
report = {
    "milestone": "M1e", "slice": "reference workspace bytes and native allocation",
    "milestone_closed": False, "independent_review": "pending",
    "generated_utc": datetime.now(timezone.utc).isoformat(),
    "inputs_sha256": before, "steps": records,
    "pending_obligations": verify.PENDING_OBLIGATIONS,
}
(work / "result.json").write_text(json.dumps(report, indent=2) + "\n")
print(f"All {len(records)} steps passed; {work / 'result.json'}", flush=True)
