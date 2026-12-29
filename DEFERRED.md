# Deferred reasons for external propagators

When an external propagator knows a literal is implied, building its
explanation can be more expensive than finding the literal. This opt-in
mode lets Kissat enqueue the literal and ask for the explanation if a
conflict or a failed assumption reaches it. The public callback table
is unchanged. There are no additional dependencies.

## Use

```c
#include "kissat.h"

void connect (kissat *s, const kissat_external_propagator *callbacks,
              int variables) {
  kissat_set_option (s, "incremental", 1);
  kissat_connect_external_propagator (s, callbacks);
#ifdef KISSAT_HAS_DEFERRED_REASONS
  kissat_set_deferred_reasons (s, 1);
#endif
  for (int v = 1; v <= variables; ++v)
    kissat_add_observed_var (s, v);
}
```

Call this before the first solve on an initialized solver. Supply the
usual non-lazy callbacks, including `propagate` and
`add_reason_clause_lit`. Every new connection starts in eager mode.
The separate `is_lazy` flag means model checking only and disables
propagation. Use a matching header and library.

* Return an implied, unassigned, observed literal from `propagate`.
  Before returning, save enough information to reconstruct its clause
  from that trail prefix. A reason may be requested before the
  assignment notification, later in this or another solve, or never.
  Several implications can be outstanding at once.
* On `add_reason_clause_lit(state, x)` return the next signed external
  literal of the reason for `x`, then zero. Each request reads one
  complete clause. Look up the signed implication, since requests can
  arrive in a different order from proposals. Keep the saved reason
  available until the assignment is undone. Overwrite it on a fresh
  propagation of that variable.
* The clause must contain `x`. Every other literal must have been false
  when `x` was proposed. The clause must follow from permanent
  constraints. Any temporary conditions belong in the clause as
  negated premises. Include any assumption on which the implication
  depends, even if it is currently active. Learned consequences
  can survive a disconnect.
* Changing the mode, adding an observed variable or disconnecting can
  backtrack the solver. Removing or resetting observations while a
  reason is pending backtracks to the root too. Keep callbacks and their
  state alive until disconnection returns. Backtrack callbacks can also
  occur between solves. The callback restrictions in [kissat.h](src/kissat.h)
  still apply. Do not let exceptions cross the C interface.

For instance, take implications `1 → 5`, `1 → -2`, `-2 → 3`,
`(1 ∧ 3) → -4` in that order. Assumptions `1` and `4` conflict.
An explanation can start with `-4`, then `3`, then `-2`. Their reason
streams are `-3 -4 -1 0`, `2 3 0`, `-2 -1 0`. The branch to `5` is
irrelevant to this core. [The API test](test/deferred.cpp) runs the
example.

## What the solver checks

An open observed implication above the root is assigned at the current
level without opening a decision frame. `kissat_is_decision` returns
zero for it. Root and contradictory proposals take the existing
immediate path. Already true proposals need no new reason.

Before analysis, the solver visits assignments reachable backwards from
the conflict or the failed assumption. The traversal includes earlier
levels used by minimization and shrinking. It stops early if no deferred
assignment remains. It can therefore ask for more reasons than a
particular first-UIP derivation ultimately uses. It saves clause
references across allocations because the clause arena can move.
Each reachable assignment is visited at most once per traversal.
The work is linear in the visited assignments and scanned reason
literals, plus the time spent in callbacks and adding clauses.

When reading a delayed clause, the solver checks the signed implication,
active or fixed premises, falsity, non-root trail positions and levels.
It ignores duplicates and removes false root literals. If no premise
is on the assigned level, it adds the negation of the decision on that
level. This is sound because `C` implies `C ∨ ¬d`. The extra literal
is false under the recorded decision and keeps the reason unit at that
level. This choice can give a larger failed-assumption core.

The client is responsible for entailment. A structural check cannot
prove a theory lemma. If a delayed reason fails validation, the current
and subsequent solves return `0`. Read diagnostics and release that
solver. Normal interruption can also return `0`.

## Counters and tests

Call `kissat_get_deferred_statistics(s, &stats)` outside callbacks with
a `kissat_deferred_statistics` object. Counters accumulate over the
solver's lifetime. `pending` measures current assignments. At any point
`enqueued = materialized + discarded + pending`. `weakened` counts
guarded clauses, `closures` counts traversals, `visited` counts
assignments examined and `invalid` counts detected malformed delayed
reasons. Eager requests are outside these counters.

```sh
cmake -S . -B build-api -DBUILD_TESTING=ON -DCMAKE_BUILD_TYPE=Release
cmake --build build-api
ctest --test-dir build-api -R 'deferred|retained' --output-on-failure
```

The [truth-table test](test/deferred-exhaustive.cpp) checks models and
failed cores before and after incremental insertion. The [stress
test](test/propagator.cpp) takes a round count and `--deferred`. Its
[external propagator](test/theory.h) saves per-variable explanations.
For the protocol and related designs see [IPASIR-UP](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SAT.2023.8)
and [CaDiCaL's external propagation implementation](https://github.com/arminbiere/cadical/blob/rel-3.0.1/src/external_propagate.cpp).
