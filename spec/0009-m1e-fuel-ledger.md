# M1e cumulative fuel ledger

Status: implementation slice; M1e remains open.

## Decision

Introduce a pure, allocation-free `vdiff-kernel::fuel::Ledger`. Admission splits
the caller's total fuel into computation and a protected cleanup allowance.
Cleanup greater than total is rejected. Fields are private, and the Rust ledger
is neither `Copy` nor `Clone`. It is accounting state, not a job capability;
the later coordinator must own exactly one ledger for each admitted job.

Only one grant may be outstanding. `reserve(requested, minimum)` records a grant
at most the request and the selected remaining allowance. A reservation blocks
another dispatch and phase changes until settled. Balances include the pending
reservation; they are not additional spendable fuel. `settle(work_used)` charges
the actual report and releases the unused part in the same transition, before
the coordinator processes Yield, Complete or a typed failure. Overreporting is
rejected without releasing the grant. On a worker fault the coordinator can
settle the full grant conservatively before cleanup; it must not redispatch a
worker while an earlier invocation can still execute.

`start_cleanup` is irreversible and idempotent when no grant is active. It never
transfers unused computation fuel into cleanup. Subsequent reservations draw
only on the cleanup pool. No operation replenishes either pool. Cleanup needs
both fuel and physical capacity reserved by job admission; this ledger proves
only the fuel part. The sum of both balances decreases by exactly `work_used`
on successful settlement and stays unchanged on every other transition.

For a nonterminal operation the service supplies a positive minimum useful
grant. A zero request reserves zero and permits a no-progress return, including
when the remaining allowance is exhausted; that grant must still be settled.
For positive requests, exhausted allowance takes precedence over a request
below the minimum. A positive successful reservation always meets the minimum.
There is no repeated positive no-progress dispatch when cumulative fuel cannot
fund that minimum. Already determined terminal outcomes need no dispatch.

Error precedence:

- admission: `CleanupLimit`;
- reserve: `ActiveGrant`, `ZeroMinimum`, zero-request success, `Exhausted`,
  `BelowMinimum`, success;
- settle: `NoGrant`, `Overreported`, success;
- start cleanup: `ActiveGrant`, success.

Every error preserves the entire ledger. Queries expose a read-only snapshot.
All these operations take constant work with no input-dependent scans. They
are dispatch accounting overhead, distinct from service work units. Later
service ADRs must name and prove the bounded units for initialization, each DP
cell, traceback, checking, encoding, digest scans and charged cleanup; the
existing synchronous engine and host do not acquire a slicing guarantee here.

## Acceptance

Define an independent Nat ledger and transition contract before Rust. Prove
admission, state validity preservation, exact charging, monotonic cumulative
balances, cleanup isolation and useful positive grants. Refine every extracted
operation, including precise errors and unchanged state. Bind the claims in
Statements/Contract and the proof map. Share transition fixtures between Rust
and Lean, exercise repeated dispatch/settlement and machine-boundary budgets,
and require semantic mutation failures for overspending, cleanup leakage,
unused-fuel charging, duplicate grants and minimum/exhaustion boundaries.

The remaining goal is recorded in HANDOVER: sliced services and partition
equivalence, job-wide storage, decoder latching, lifecycle/capabilities,
cancellation/single-use commit, native publication/CLI, full evidence and
independent review. This ledger slice does not close any of those obligations.
