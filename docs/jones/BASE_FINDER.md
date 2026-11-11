# Constructed Jones level-zero finder

`MonoidProduct/Jones/BaseFinder.lean` implements the level-zero first/last
eligible-active search used by `jones.tex`, Lemma `lem:cappedfinder`, and the
checked minimum primitive in `lem:search`.

## What is constructed

`localFinder` starts with the proved native `SuccessorSearch.minimum` trial,
which physically verifies any returned position. It repeats independently,
retains all histories, and keeps the earliest returned logical index.

`finder` runs this construction on a fixed public physical list, forward for
first and reversed for last. `Preparation.pullback` places every query-factor
block at its original physical coordinate. `eligibleFinder` constructs the
strictly increasing list itself from an arbitrary finite eligible set. Empty
sets return NONE immediately. The retained-history and physical Gram-factor
construction is explicit; this module does not assert a new native circuit
compiler for adaptive repetitions or coordinate pullbacks.

No finder correctness, success probability, or cost estimate is assumed.
They are proved from the existing native minimum search and exact composition
laws:

- Error is at most `(1/6561)^(t+1)` for the true canonical first/last result.
- Every positive-probability emitted address is eligible and genuinely active,
  including erroneous nonextremal results.
- If all eligible addresses are inactive, NONE has probability exactly one.
  Active addresses outside eligibility do not cause a returned eligible pivot.
- The all-input retained-history cost is at most
  `(t+1) * 4718593 * sqrt(|E|)`, and hence the same expression with `|P|` when
  `E` is a subset of the public base `P`. The constant comes from the
  deterministic cap of each native checked-minimum trial.
- `finder_gram_data` supplies positive semidefinite query/label kernels with
  exact original-physical-coordinate filters, normalized label masses, and
  both query loads at most twice the preceding cost.
- `eligibleCanonical_some_iff` characterizes the exact physical extremum in
  the eligible set. `eligibleFinder_unique` proves success on an isolated
  active eligible address without a separate finder-correctness hypothesis.

`HookLetter width = Option (Fin (width-1))` is the symbolic hook--identity
alphabet: NONE is identity, SOME i denotes the hook at adjacent positions
`i+1,i+2`. `hookFinder` specializes activity to `Option.isSome`, and its
verified-support theorem guarantees a returned letter is nonidentity.

## Precise remaining dependencies

This is the level-zero finder, not a higher-level Jones hull finder.

1. Interpret symbolic hook letters as concrete `Diagram width`, once
   Diagram-valued stacking and its laws are available. Prove the base-event
   identification with nonidentity singleton hooks.
2. Define the concrete higher event family and establish endpoint order,
   restriction locality, consecutive-child representation, and bridge tests.
   In particular, the first child of a crossing event must either cross the
   cut or be the rightmost eligible lower event wholly on its left.
3. Construct lower quotient-product routines with their actual physical-query
   caps and correctness guarantees. These support prefix/suffix bisection and
   derivative-record recovery; they are not supplied by the present finder.
4. Build the higher-level crossing list and successor routine on the entire
   start-plus-one capped window. Prove the list has at most the event level's
   number of candidates and that all emitted/recovery spans satisfy guards.
5. Prove the resulting recursive finder cost/error sums and its total local
   validity witnesses before instantiating the higher source sampler.

The cut-boundary regression retains an eligible level-zero pivot exactly at
`m` in the wholly-left search. The corresponding half-open internal detector
base must not silently replace this eligibility set.

## Focused verification

Pinned Lean 4.35.0-rc2 on the Mac Studio:

- `lake build MonoidProduct.Jones.BaseFinder`: passed, 3,453 jobs, no warnings
  from the new module.
- Ten headline theorem axiom inspections: exactly `propext`,
  `Classical.choice`, and `Quot.sound`.
- Six regression examples passed: sparse physical first and last addresses,
  the eligible cut boundary, noneligible active letters, zero-query empty
  eligibility, and actual isolated-source success.
- No placeholders or new axioms occur in the module.

Root export, permanent regression/axiom integration, and the full project
build are performed separately by the integration pass.
