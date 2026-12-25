# Offline executor rehearsal

Study records named below live in `verification/mvck/study/`. They are kept private
and are not distributed with this repository or its packages; commands that read
them need a private copy at that path.

The qualification record (`runner-qualification-v2.json`)
records a successful synthetic container-command rehearsal. Four fresh containers
received their individual frozen A–D preview packets. Three additional disposable
containers exercised timeout, output overflow and workspace exhaustion. No held-out
task was opened, no participant developed a component, and no external model was
called. Shell-command wall times are setup diagnostics, not engineering-cost data.

## Frozen command profile

The profile (`runner-policy.json`) pins a cached Linux
arm64 Debian image by its complete immutable identifier. The runner refuses a
mutable tag or another image. Image ID, repository-digest metadata, platform,
volumes and environment are checked before use; publisher signatures are not
independently attested.

| Boundary | Configured and checked behavior |
|---|---|
| Files | Read-only root; bounded per-container tmpfs; no requested host bind or persistent-volume mounts |
| Privilege | UID/GID 10001, all capabilities dropped, no-new-privileges, default seccomp observed |
| Network | `none`; private loopback only; Docker socket absent and external route probe rejected |
| Resources | 128 MiB memory, no extra swap, 0.5 CPU, 32 PIDs |
| Writable space | 16 MiB `/workspace`, 8 MiB noexec `/tmp`; no workspace sharing |
| Commands | 5-second command deadline and 20-second summed command wall-time allowance |
| Output | 64 KiB per command and 128 KiB cumulative captured output |
| Teardown | Timeout/output overflow closes the exec client and force-removes the entire container; unconfirmed cleanup is an error |

Docker's [resource and privilege controls](https://docs.docker.com/engine/containers/run/)
and [none network driver](https://docs.docker.com/engine/network/drivers/none/)
define the relevant options. The rehearsal checks both container configuration and
kernel-reported controls, then tests host/repository canaries, cross-worker files,
socket access, network routing, root writes, output/deadline handling and tmpfs
exhaustion. Tmpfs is temporary storage with a size bound; it is not a secure-erasure
claim. See [Docker's tmpfs documentation](https://docs.docker.com/engine/storage/tmpfs/).

The controller uses a private empty Docker configuration and a pinned local Unix
socket. Its Docker access must remain outside workers: the daemon can grant host
access through mounts and is a privileged part of the [execution TCB](https://docs.docker.com/engine/security/).
Prepared archives are integrity-checked and regenerated as regular entries before
delivery. Worker commands are argv lists with a Docker option terminator; no host
shell interprets them.

## Reproduce without a model API

From the repository root, with the pinned image already cached and the local
Docker daemon running:

```sh
python3 scripts/test_mvck_runner.py
python3 scripts/test_mvck_pilot.py
python3 scripts/check-mvck-runner --output verification/reports/runner-rehearsal-new.json
python3 scripts/mvck-pilot assess
```

The image is never pulled. Report paths must be new. Only containers carrying a
fresh controller-generated ownership label are created or removed; user containers
and images are not cleaned globally. Raw records are in the
passed rehearsal (`runner-rehearsal-v2.json`).

The first failed attempt (`runner-rehearsal-attempt-1.json`)
and its source snapshots are retained. Force-removal could wait on a backpressured
exec stream. Reaping that client before container removal fixed the tested failure;
a dedicated regression test preserves the ordering. The
original static review (`runner-review.json`) also rejected
a mutable image selector. The patched review (`runner-review-v2.json`)
binds acceptance to the exact replacement source hashes.
The probe addendum (`runner-review-v3.json`) also corrects
shell short-circuiting: the symlink assertion now gates success, and a known-readable
target must fail the same probe in every worker. Earlier report/source versions
are retained so this coverage correction is visible.

## What remains unqualified

This bare Linux image has no Rust/Lean toolchains. It cannot execute the frozen
`aarch64-apple-darwin` formal profile or establish cross-target refinement.
`supported_formal_targets` is therefore empty. A future execution backend needs
matching toolchains and source/model evidence before running that formal gate.

This runner does not supply an AI agent or restricted AI-tool broker. API identity,
usage metering, equal budgets, task acceptance and trial-wide analysis rules remain
unconfigured. `executor.isolation_verified` and participant authorization stay false.
The active assessor explicitly rejects promotion of this rehearsal into formal or
AI execution eligibility, even if general boolean flags are changed.

Summed command time excludes idle intervals and background CPU between commands.
The configured init sleep is a cleanup backstop, not a tamperproof whole-trial
watchdog. Future trials need independent whole-lifetime accounting and a host-side
watchdog. Docker/controller availability, the VM/Linux kernel, runtime and immutable
image remain trusted; finite probes are not a proof against container escapes.
