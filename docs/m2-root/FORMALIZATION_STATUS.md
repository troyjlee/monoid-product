# M₂ square-root formalization

The unconditional O(√n) bounded-error quantum query upper bound for the full
product of arbitrary M₂ elements is proved in
`MonoidProduct/Dyck/M2/RootUpperBound.lean`.
There is no remaining separator, detector, witness-finder, validity,
purification, recursion, or query-extraction premise in the final theorems.

## Public endpoints

All names below are in namespace `MonoidProduct.M2`.

- `exists_rootSeparatorGramData`: actual purified local separator data, with
  the all-input query and validity budget already discharged.
- `exists_hasDual_boundary_sqrt`: a uniform square-root dual for all sixteen
  boundary-conditioned predicates.
- `hasDual_lazyZero_sqrt`: a uniform square-root dual for the lazy physical
  alphabet `{I,+,−}`.
- `product_hasDual_sqrt`: the exact dual for full product over arbitrary
  elements of `DyckNF 2`, the fifteen-element height-two transition monoid.
- `product_queryCounts`: an attained native quantum algorithm, error at most
  1/16, and a literal worst-case cap
  `8192 * (1 + 144 * lazySqrtConstant) * sqrt(n)` physical queries.
- `product_qQuery_sqrt`: the corresponding one-third-error complexity bound.
- `product_qQuery_isBigO_sqrt`: the unconditional asymptotic O(√n) statement.

These include length zero. `lazySqrtConstant` is a fixed positive real
coefficient selected from the proved uniform construction, independent of
input and length. Constants throughout the proof are deliberately loose.
The result concerns queries, not efficient circuit synthesis, workspace,
gate complexity, or zero-error computation.

## Source correspondence

The main research source is `m2_stratified_root_upper_candidate.md`, with
`m2_stratified_root_refinement_error_physical.md` and the bounded-potential
target `m2_root_upgrade_target.md`. Their original status language is retained;
the Lean result does not assert publication, novelty, or an external audit.

Source SHA-256 values:

- Candidate: `51f31a4274351c962399da9ee856b9354d891a25c69d097566eaa7931d5697e2`.
- Refinement: `59b9b407ba7849a8fdcbf5848203aaef36e37e051d72d43bd9e4559534383566`.
- Transfer target: `f9fa6affa77a0a298f7eefd6eb86c712bc4dab5ef3c4a11a3a104c4ca11765ce`.

The development preserves the correction requiring signed reset labels:
`RESET(i,j,sign)` fixes the rank-one map on every shared valid label.
Unsigned endpoints alone are not used for boundary continuation.

## Proof map

Paths in this section are relative to `MonoidProduct/Dyck/M2/`.

1. `Algebra`, `AlgebraWalk`, and `LazyReduction` prove the local four-letter
   code, singleton-context product recovery, and constant physical-query
   overhead. The nine contextual tests determine the entire partial map.
2. `ResetGeometry*` and `BoundaryFamily*` prove the exact
   signed-reset OR identity, physical child embeddings, reset-count decrease,
   and cancellation of public reciprocal child scales.
3. `EligibleGeometry*`, `EligibleLow*`, and `Eligible*Preparation*`
   construct actual eligible-active separator preparations, total low-count
   tests, and all-input probability-weighted validity factors.
4. `InputwiseExactification` proves the pointwise conversion from a finite
   bounded-error preparation to exact Boolean Gram factors. It charges the
   given preparation's expected active-query work, rather than choosing a
   separate worst-case algorithm for each input.
5. `EligibleRecursion*`, `EligibleWindowPreparation`, and
   `EligibleFamilyConcrete.exists_volumeSensitiveFamily` complete the
   asymmetric negative-volume / positive-multiplicity dual. The latter is an
   unconditional theorem, not an assumed separator interface.
6. `EligibleThreshold*`, `EligiblePromiseDetector*`, and `StratifiedDetectorStage`
   extract actual finite native promise detectors, including capped behavior
   outside the promise and physical simulation costs.
7. `StratifiedMask*`, `StratifiedPhysical*`, `StratifiedDensity`, and
   `StratifiedCountBounds` prove one-per-block sampling, reset expectation,
   outgoing-volume expectation, density, isolation, and count concentration.
8. `FirstNo*` and `StratifiedScale*` implement the actual finite first-NO
   schedule. `stratifiedScalePreparation_good` proves success at least 9/10
   for a scale between fixed factors of any positive reset count.
   `stratifiedScalePreparation_cost_envelope` charges every execution path.
9. `EligibleFinder*` implements a shrinking physical finder with an explicit
   crossing check, authenticated eligible endpoints, actual successor search,
   depth-dependent amplification, and exact signed-output semantics.
   `eligibleFinder_work_bound` includes erroneous paths and every returned
   pair's verification span. `stratifiedEligibleFinder_work_sqrt_div` averages
   that bound over all fresh masks, without conditioning on isolation or a
   volume-good event.
10. `PhysicalPadding`, `ResetPadding`, `CentralPhysicalResets`, and
    `StratifiedIsolation*` prove padding simulation, central reset ranks,
    unpadding, and the constant-probability fresh-mask isolation step.
11. `ResetTerminal*`, `RootResetPreparation`, and `IsolatedResetPreparation` give
    the complete actual final preparation. Its valid-and-progress probability
    is at least 1/8,000,000 on every input, including reset-free inputs.
12. `ResetOutputValidity` supplies exact total validity Grams for every reset,
    terminal, and failure label. `RootResetBudget` proves the uniform bound
    `C sqrt(n) (m+1)^(-1/8)` on twice the expected physical query cost plus
    the probability-weighted validity cost of **all** outputs.
13. `RootResetGram` applies exact inputwise validity purification. The
    resulting finite PSD data have normalized valid support, the exact
    filtered Gram identity, the required budget, and sufficient progress.
14. `ProfileEnvelope` and `BoundaryRecursion` close strong induction on
    physical length using a bounded potential and concrete physical child
    factors. `RootUpperBound` inserts the proved local data, transports the
    lazy result to full arbitrary-letter product, and invokes native
    adversary extraction for the final algorithm.

## Proved implementation variants

The formalization makes several quantitative simplifications, all proved:

- A Chebyshev lower-tail estimate suffices instead of a Chernoff bound.
  Its inverse-density tail is summable along the dyadic schedule, including
  the weighted cost of erroneously early stops.
- Known-identity padding uses `(n / b + 1) * b`, so a divisible length may
  receive one extra whole block. Exact reset sets and ranks are preserved;
  the length and physical oracle-simulation costs are charged.
- The preparation is bounded by the weaker but sufficient envelope
  `(m+1)^(-1/8)`. Direct bounded-potential lemmas close the root induction,
  without needing an analytic integral of a monotone envelope.
- For finder work, `sqrt(min(length, volume))` is bounded by the fourth root
  of their product. Two finite Cauchy–Schwarz bounds and the mean-volume
  estimate give the unconditional fresh-mask average, avoiding a logarithmic
  split of the depth sum.

The retained-history preparations are finite and have exact inputwise
expected-active-query Gram accounting. The final native extraction supplies
its fixed worst-case query cap. The proof does not equate a variable-stopping
expected-cost preparation with a fixed-time coherent oracle, and does not
claim a separate tight deterministic cap for every intermediate preparation.

## Verification

The root module exports the complete M₂ development. Headline declarations
are checked in `MonoidProductChecks.lean`; the permitted proof axioms are only
`propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, `admit`, or custom
axiom is used in the M₂ development. Intermediate conditional construction
lemmas remain available as reusable APIs; their premises are instantiated in
`RootUpperBound` and are not assumptions of the final result.

Repository checks:

```
lake build
python3 scripts/export-monoid.py --check-only
git diff --check
```

The final integrated build passed, including all 25 new M₂ headline axiom
guards. The export check passed for all 542 published modules, and
`git diff --check` passed. Existing style/deprecation warnings do not affect
kernel checking. The three preserved source hashes above were reverified.
