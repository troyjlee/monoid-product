# Adaptive-separator square-root bound: completed formalization

Date: 2026-11-07. Source: `~/TEX/POSET/constant.tex`, Section 3.5,
Theorem 3.9 (`thm:infix-sqrt`), Lemmas 3.10–3.11
(`lem:infix-purify`, `lem:infix-separator`), and `cor:AB`.

## Status and entry points

**The unconditional O(√n) quantum query upper bounds for clean infix,
A₂¹, and B₂¹ are proved in Lean. All local separator, validity,
preparation, and recursive-factor hypotheses have been discharged.**

The entry point is `MonoidProduct/Infix/SquareRootUpperBound.lean`.
Names below are in the namespace `MonoidProduct.Infix`:

- `concrete_separator_bounds`: all four local estimates for the actual
  finite separator, with threshold 128, raw budget constant 10¹⁰, and
  validity/progress probabilities at least 1/4.
- `hasDual_inf_sqrt n`: a clean-infix dual of cost `A * sqrt n`, where
  `A = infixSqrtConstant = 16040000000002`.
- `hasDual_wordProd_rees_sqrt`, `rees_qQuery_sqrt`: the corresponding
  bounds for every fixed finite Rees monoid.
- `A2_qQuery_sqrt n`, `B2_qQuery_sqrt n`: native one-third-error quantum
  query upper bounds, for every length including zero.
- `A2_qQuery_isBigO_sqrt`, `B2_qQuery_isBigO_sqrt`: explicit Lean
  `Asymptotics.IsBigO` statements at `Filter.atTop`.
- `A2_qQuery_sqrt_sandwich`, `B2_qQuery_sqrt_sandwich`: the new upper
  bounds combined with the already formalized `(7/1376) * sqrt n` lower
  bounds. These give matching square-root order.

The final theorems have no separator-existence, recursion, or infix-bound
premise. The generic `_of_infix`, `_of_separatorData`, and
`_of_preparations` interfaces remain available as reusable intermediate
lemmas, and the final module instantiates them.

There are no added axioms or `sorry` proofs. Headline axiom regression
checks require exactly `propext`, `Classical.choice`, and `Quot.sound`.

## Explicit constants

Constants are deliberately loose; the asymptotic order, rather than their
optimization, is the objective.

- Marked-count threshold: `M = 128`.
- Balanced-child fraction: `9/10`.
- Raw probability-weighted preparation/validity budget:
  `2*T(x) + sum_p Pr[p|x]*S_p <= 10^10 * sqrt(n/(m+1))`.
- Validity and unconditional valid-progress mass: `delta = g = 1/4`.
- Purified preparation multiplier: `C0 = 4*10^10`.
- Potential: `K(m) = A - B/sqrt(m+1)`, with
  `B = 16000000000001` and `A = 16040000000002`.
- Product upper coefficients:
  `8192*(49+8*A)` for A₂¹ and `8192*(49+16*A)` for B₂¹.

The exact bounds hold for all natural lengths. The recursive construction
handles length zero with an explicit empty vector family; operational
separator procedures themselves are constructed only when `n > 0`.

## Proof architecture

### Native physical search and finite adaptive preparations

`VerifiedSearch.lean` constructs Grover trials, fixed-repetition stages,
and a finite logarithmic cutoff. It proves actual outcome laws, verified
returns, exact uniformity, a deterministic square-root cap, an
input-dependent stopped expectation, and a polynomial failure tail.
`VerifiedSearchAlphabet.lean` and `VerifiedSearchIndexed.lean` implement
physical-symbol predicate lookup, including position-dependent exclusions,
with an exact two-query overhead.

`CappedQuery.lean` extracts the exact query Gram telescope directly from
native complex `QAlg` states and physical oracles. States are realified
**before** purification, preserving their Gram real parts and output laws.
The two factor loads are twice the non-idle query mass.

`CappedQueryStopped.lean` constructs finite retained histories for stopped
independent trials, with the actual first-success law and the recurrence
`cost = current_cap + failure_probability * continuation_cost`.
`CappedQueryAdaptive.lean` adds outcome-dependent continuation, relabeling,
terminal outputs, and finite classical randomness. `CappedQueryRestriction`
transports preparations to physical coordinate subsets.

These are finite vector/factor constructions built from actual native
quantum primitives. The composite separator is represented as a certified
`Preparation`, not asserted to be a fixed-budget `QAlg` whose query count
magically equals its stopped expectation. Its Gram factors yield the final
adversary dual; the existing uniform dual-extraction theorem then supplies
the final native bounded-error quantum algorithm.

### Exact low-count solver and distinct-mark enumeration

`LowTerminal.lean` defines a finite scan that stops at a clean PAIR or the
M-th two, while remembering the last pending two. It proves the exact prefix
invariant, at most `2M` state changes, exact ZERO validity, and a valid
terminal output whenever `m < M`.

`LowPreparation.lean` applies the existing bounded-change dual theorem and
uniform quantum extraction to that scan. Its correct-output probability is
at least 15/16, and classical output relabeling rules out SPLIT on every
execution, including erroneous runs. Both preparation and weighted
validity costs are bounded by constants depending only on M times √n.

`MarkedEnumeration.lean` binds actual verified searches while excluding
previously returned twos. It proves distinctness, exact support, size and
remaining-count invariants, stopped costs, and failure tails. The threshold
failure estimate includes `m = M`; below M, reaching M marks has exactly
zero probability. The no-return flag means a search failed, not that
unrecorded marks were certified absent.

### Successor windows and balanced progress

`SuccessorSearch.lean` derives the minimum marked position from an
independent one-change scan dual. Amplification and a final physical
symbol query give a verified minimum primitive with error at most 1/6561.
This invocation of dual extraction is independent of the infix theorem,
so the proof is not circular.

`SuccessorWindowBounds.lean` and `SuccessorWindows.lean` implement growing
physical windows and prove their finite geometric cost/reward bounds.
Incorrect checked minimum candidates are included in the expected returned
pair-length charge. Empty windows cannot return a false marked candidate.

`SeparatorRanks.lean` orders the marked positions and defines the true
first later nonzero, with artificial endpoint n when absent. It proves
that outgoing intervals from distinct marked pivots are disjoint and their
distances sum to at most n. At least half the marked positions have central
rank. Their true successor gives either a clean PAIR or a valid SPLIT whose
two child counts are each at most `9m/10`.

`ConcreteSeparator.lean` assembles enumeration, low-count fallback, fresh
uniform pivot search, successor windows, and one exact physical query for
PAIR/SPLIT classification. It proves the actual low/high mixture law,
central-pivot correctness, and exact absence of small-count SPLIT outputs.
`ConcreteSeparatorProgress.lean` proves valid mass and valid-progress mass
at least 1/4. `SeparatorBudget.lean` and `ConcreteSeparatorCost.lean` prove
the complete input-dependent, probability-weighted budget.

### Validity, purification, and the exact recursive dual

`SeparatorValidity.lean` supplies total Boolean duals for every exact
validity predicate: ZERO by the bounded-change scan; PAIR by an interval
all-symbol test; SPLIT by a one-coordinate test; FAIL by a constant test.
PAIR cost depends on its actual physical width, rather than the full word.

`Purification.lean` proves the positive semidefinite entrywise geometric
kernel `1/(1-B(x,y))` and its finite-dimensional realization. The theorem
`purify_labels` gives exact normalized valid-label factors, preserving the
original distribution conditioned on validity and charging the actual
probability-weighted verifier cost. This is an entrywise inverse, not a
matrix inverse. Complex real parts are never taken after the quotient.

`SeparatorPreparation.lean` instantiates all preparation and validity Gram
hypotheses from the operational construction and exact validity duals,
then constructs `SeparatorGramData`. No query-semantic bridge is assumed.

`SeparatorChildren.lean` constructs the child vectors explicitly. Negative
inputs use both strict children with quarter-power physical-length scales;
positive inputs select the leftmost positive child with reciprocal scale.
It proves the filtered constraints, exact loads, zero-length handling,
and child-profile bounds. `SeparatorAssembly.lean` proves the exact
preparation-plus-continuation Gram composition.

`SeparatorProfile.lean` proves the quantitative profile gap and closure.
`SeparatorRecursion.lean` performs strong induction on physical length,
constructing the complete one-family witnesses and their input-dependent
loads. `SquareRootUpperBound.lean` supplies the concrete local data and
exports the unconditional dual and native query bounds.

### Product reduction

`SquareRootReduction.lean` reuses the checked two-letter Rees encoding,
with exact coding factor √3, and the explicit-zero/first/last scans of
cost `8√n`. Arbitrary identity positions are supported. The final module
discharges its clean-infix premise at length `2*n`.

## Correspondence choices

The formalized proof uses two proved simplifications of the source's
separator implementation:

1. A single uniform marked pivot replaces a fixed-size median sample.
   Only fixed positive progress probability is needed; the central-rank
   lemmas give sufficient mass without a median concentration argument.
2. A bounded-change terminal scan replaces the low-count enumeration/gap
   tests. Its exact invariant and `2M` change bound give the same fixed-M
   square-root cost and the required exact labels.

Both variants preserve the source's purification, physical-length child
scaling, input-sensitive profile, and final dual-to-query strategy. Lean
checks the variants' full estimates rather than assuming their equivalence.

## Verification

- `lake build` completed successfully: 3,907 jobs, including the default
  library target and all headline axiom guards.
- `python3 scripts/export-monoid.py --check-only` passed: 328 modules,
  no forbidden patterns, all imports resolved.
- `git diff --check` passed.
- The addition contains 32 Lean modules. Twenty-eight new headline guards
  supplement the initial fifteen core and conditional-interface guards.
- Independent audits checked physical-oracle simulation, stopped histories,
  complex-to-real conversion, error-weighted verification, threshold and
  empty-input cases, rank/gap conventions, child factors, and noncircularity.

The earlier unconditional √n·λ(n) results remain unchanged and available;
the new square-root results are stronger additional endpoints.
