# Batch emission and cache-hit state preservation

[SeaM/InitialWords/BatchEmit.lean](../SeaM/InitialWords/BatchEmit.lean) is the
state-threading substrate for recursive scalar emission. It extends the
[common read interface](InitialWordsReadEmit.md); it is not itself a recursive
scalar translator.

`Job` packages a width, source array, selected request and token schedule.
`Output` packages the emitted expression with its width and source array.
`Observation` retains the width with its bitvector, allowing one batch to mix
read widths. `emitMany` processes jobs in order. `BatchValid` checks each
schedule in the state produced by all preceding jobs.

The contracts are:

- `emitMany_shape`: final state validity and table extension; every output
  remains live and registered in the final state.
- `emitMany_records_mono`: all prior registration memberships survive.
- `emitMany_eval`: every output, evaluated under the final table, agrees with
  its request's target semantics.
- `emitMany_encode` and `emitMany_replay`: the per-request directional
  conditions lift to the whole batch. No alignment premise is added to encode.

`TokenCached` means an allocated token and a present array/token memo entry.
`Request.Cached` requires that condition for every word the request will access.
`emitRead_cached_state` and `emitMany_cached_state` prove equality of the entire
input/output state under those conditions, including table, memo and records.
They establish structural state preservation only; `ScheduleValid` separately
justifies the meanings of reused tokens. An allocated token with the wrong
meaning may still leave state unchanged, so Cached must never replace that
semantic condition. These theorems do not synthesize a schedule or claim that
an arbitrary fresh schedule is idempotent.

Examples give a valid three-request batch with different widths and arrays,
prove final liveness/registration, check its values, instantiate encode for
arbitrary byte memories, and prove that repeating its cached requests leaves
the whole state unchanged. This does not prove source DAG nodes are translated
once: that requires a separate memo design.

Whole-state equality here means the Lean table/memo/records state. It does not
cover production m_parts, LinearForms memos, statistics or recorded --words-check
reads. A masked request whose words all hit can still extend m_parts in C++.
