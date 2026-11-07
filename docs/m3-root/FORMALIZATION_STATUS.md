# M₃ square-root formalization: complete

The unconditional O(√n) full-product quantum query upper bound for M₃ is
proved in `MonoidProduct/Dyck/M3/RootQuery.lean`. It applies to arbitrary
letters of the 31-element monoid `DyckNF 3`, not only atomic words or zero
testing. For every length n, including zero, a finite native quantum circuit
returns the complete ordered product with probability at least 2/3 and has
a fixed, input-independent query count at most C√n for one uniform C>0.

All event-semantic, eligible-dual, sampler, validity, probability, and
recursive-preparation obligations are discharged. The source's provisional
arbitrary-eligibility E₁ base is proved rather than assumed. The final
headlines use only `propext`, `Classical.choice`, and `Quot.sound`; there are
no new axioms or `sorry` proofs. The completed M₂ theorem is unchanged.

## Final theorem map and scope

In namespace `MonoidProduct.M3`, `Dyck/M3/RootQuery.lean` exports:

- `exists_nativeProduct_sqrt`: actual finite native circuits, correctness
  with error at most 1/3 on every input, and a deterministic C√n query cap.
- `product_hasDual_sqrt`: one exact full-product dual with a uniform
  square-root load bound.
- `product_qQuery_sqrt`: the pointwise C√n bound for native quantum query
  complexity at error 1/3, for every n.

`FixedHeight/M3RootPreparation.lean` proves
`MonoidProduct.FixedHeight.exists_m3SeparatorGramData` for every positive
physical length. Its actual sampler supplies all local data required by
boundary recursion. The empty input is included in the final product
endpoints and requires zero queries.

This is a quantum query-complexity result, with finite native algorithms.
It does not supply a gate-efficient implementation or bound workspace,
classical compilation time, or total gate count. This module specializes to fixed
height three. The separate [general-height development](../mk-root/FORMALIZATION_STATUS.md)
now proves the unconditional `2^{O(k³)} sqrt(n)` bound.

## Proved components

- `Dyck/FixedHeight/EligibleBase*` constructs one exact physical-query E₁
  dual for arbitrary eligible starts E⊆P, retaining noneligible blockers.
  Its negative load is bounded by K√(k+V₀), and its positive load by
  K√(bk)/√r₁. The two bounds belong to the same dual. This discharges
  the provisional eligible-first-event base in the source, not merely
  the weaker full M₂ product theorem.
- `EligibleBaseDetector*` compiles actual native finite promise circuits
  and descending dyadic schedules. All large-count positives are promised
  without a volume restriction; only zero-event negatives need V₀≤W.
  Circuit caps also apply off promise. The shared hierarchy count and
  volume bridges are proved in `EventBaseVolume` and `EligibleBaseDetectorEvents`.
- `Events`, `EventGeometry`, `EventCrossing`, `EventVolume`, `EventSplit`,
  and `EventEnd` prove recursive physical event geometry, exact restriction,
  crossing multiplicity, V_q≤(q+2)L, volume subadditivity, and exact target
  conservation/source decrease for split and END labels.
- `EventSemantics*` proves that physical M₂ zero is exactly containment of
  a level-two event; endpoint-minimal M₂-zero hulls are exactly those events;
  their M₃ maps are the signed singletons 0→3 or 3→0. Event-free pieces
  lift uniquely from nonzero M₂ products to M₃. These are universal Lean
  theorems, not finite experimental tests or assumed event-oracle semantics.
- `Algebra`, `AtomicEncoding`, and `ProductRecovery` prove exact rank-one
  boundary factorization, actual fixed-width atomic encodings, and recovery
  of arbitrary M₃ products from sixteen singleton-context tests.
- `PointwisePurification` constructs exact finite Gram factors with cost
  D(x)/p(x), and proves that good mass is normalized by the same p(x).
  Thus progress is funded by D/g, without an extra reciprocal probability.
- `PowerProfiles` and `MultiplicityProfiles` prove arbitrary-exponent
  positive and negative continuation savings, including zero child weights.
- `VolumeMixture` constructs actual finite retained-history mixtures of
  public volume guesses and proves their unconditional branch laws and costs.

## Newly completed operational components

- `CarrierThinning*` constructs actual independent public-list masks and proves
  inherited spacing, unconditioned count/volume expectations, central unique
  isolation, and volume-tail subtraction for arbitrary eligible subsets.
- `CarrierDetectorStage*` and `CarrierScalePreparation*` construct the real
  native-backed finite first-NO scale estimator. Its all-input work has a
  reciprocal-eighth-power source-count envelope with only a public-scale
  logarithm. Good-scale probability, the strong false-EMPTY tail, and the
  true-empty branch are proved; positive promises never restrict volume.
- `EligibleBaseFinder*` builds the actual capped physical shrinking finder.
  Canonical soundness/completeness, measured success, all-input cost, and
  validity loads for erroneous output pairs are all proved. At scale one its
  canonical output is the earliest physical reset.
- `EventOneSearch` gives an actual root-cost canonical first level-one event
  search. `EventSuccessorWindow` proves that the correct next event fits the
  public volume cap when searching after the source START, preserving hull
  overlap; a true last event reaches the actual physical endpoint.
- `EventSemanticsQueries` supplies unconditional native root-span validity
  circuits for level-two hulls, consecutive pairs and END labels, using the
  already proved M₂ product. `EventSemanticsBoundary` connects valid signed
  hulls and strict child-count decreases to the final M₃ boundary recursion.
- `PreparationChargeTools` proves exact all-history adaptive raw-charge
  accounting. `EligibleLiftMeasured` extracts physical Gram matrices from an
  actual measured preparation; its remaining validity and funding obligations
  are explicit, rather than assumed Gram normalization or query semantics.

- `EligibleOneSampler*` now constructs the complete scale-selected fresh
  source isolation and true-successor procedure, its exact original-carrier
  total validity factors, and all-input expected query plus verification
  charges. False EMPTY output has its actual first-NO probability.
- `EligibleOneVolumeMixture*` and `EligibleOneDenseFallback*` build the actual
  public-budget mixture and dense fallback with unchanged eligibility.
  `EligibleOneAugmentedCharge.augmentedSampler_funded_positive` proves
  both profile-funding bounds on this same preparation for every input with
  positive source count. No volume promise or raw-query-cost hypothesis
  remains in that theorem. The source-zero case is also proved in `EligibleOneAugmentedZeroFunding`,
  with the original EMPTY verifier normalized once.
- `EligibleLiftRawData.emptyCarrier` constructs exact pure-EMPTY, zero-load
  raw data when the public local carrier is empty, including reversed windows.

## Unconditional E₂ and physical recursive assembly

`EligibleLiftChildren*` constructs actual finite child factors with public
carrier scales and positive multiplicity coefficients. `EligibleLiftRecursion*`
closes the well-founded physical-length/eligibility recursion from local
preparation data and proves both asymmetric bounds on the same family.
Its raw-data adapter uses pointwise purification with the same validity
normalization in cost and good mass. `EligibleLiftDetector*` extracts actual
native promise circuits from such a family. `EligibleTwoRawConstruction` now discharges every local sampler funding
premise, including zero source count and empty carrier.
`exists_eligibleTwoFamily` is unconditional: one physical dual has negative
load K b^(1/4) (log₂ b + 1)² √(k+U₂) and positive load
K (log₂ b + 1)² √(bk) / r₂^(1/8). `EligibleTwoNative` extracts actual native
promise circuits with all-input caps. No assumed dual, preparation or cost
contract remains in these E₂ theorems.

`Dyck/M3/BoundaryFamily*` and `BoundaryRecursion` construct actual finite
child vectors and prove square-root boundary and zero-testing duals from
local separator Gram data. `exists_m3SeparatorGramData` in
`M3RootPreparation` now discharges that local premise using the actual
sampler. `ProductRecovery`
and `M3/NativeProduct` transfer the resulting lazy-zero bound to arbitrary
M₃ letters and extract finite native circuits. Their conditional helper
theorems remain available, but no such premise remains in `M3/RootQuery`.

## Completed operational M₃ sampler and terminal

- `EligibleTwoFinderPhysical*` and `EligibleTwoFinderSupport` construct the
  actual capped level-two physical finder. Canonical soundness/completeness,
  measured success, an all-input fourth-root cap, and the physical span bound
  for every supported output are proved. The finder uses arbitrary eligible
  starts and retains noneligible blockers.
- `EligibleTwoPhysicalStage*`, `EligibleTwoScalePreparation`,
  `EligibleTwoScaleAccuracy`, and `EligibleTwoScaleRoot` construct the actual
  finite E₂ scale estimator. On a dense host its expected cost is bounded by
  C√L times the reciprocal-1/32-power source-count envelope. Useful nonzero
  stops have mass at least 4/5. `EligibleTwoStopWeights` bounds the actual
  probability-weighted logarithmic cap sum, including erroneous early stops.
- `EventTwoSearch*` constructs an unconditional root-cost canonical first
  level-two event search using the completed M₂ full-product algorithm.
  Cached first-zero-prefix and last-zero-suffix searches query shrinking
  physical blocks with depth-dependent errors. No M₃ product oracle is used.
- `M3BoundedTerminal*` constructs the fixed-count full-product evaluator and
  its exact total validity dual. Enumeration continues after each event's
  START, preserving overlap. Nonzero M₂ pieces lift to M₃. For every fixed
  cutoff M, the procedure has C_M√L cost and returns the correct M₃ product
  with probability at least 15/16 whenever the level-two count is below M.
- `M3FinalSampler*` constructs the actual finite measured sampler, retaining
  scale and fresh-mask histories. A nonzero scale uses a fresh mask with
  factor 1024·2^i and public volume multiplier 2^30. Only the first NO invokes
  the bounded-count terminal; exhaustion is failure.
- `M3FinalValidity` constructs total exact physical-query validity factors
  for signed singleton hulls and bounded-count product terminals, including
  erroneous reported outputs. `M3FinalSamplerSupport` bounds every supported
  hull's physical span by the public finder cap without a success assumption.
- `M3FinalSamplerProgress` proves that centrally ranked true hulls leave at
  most three quarters of the parent event count in either strict physical
  child. `M3FinalSamplerProbability.m3FinalConcreteSampler_good` proves
  measured mass at least 1/5,000,000 for simultaneous exact validity and
  recursive progress on every nonempty host with the stated public
  parameters and volume allowance. Zero-event inputs have mass at least
  9/10. These are probabilities of the actual preparation, not sampler
  hypotheses.

## Final unconditional assembly

`M3FinalHullCost`, `M3FinalHullScale`, and `M3RawCost` bound the same
preparation's all-input query plus total-validity charge by C√n times the
reciprocal-1/32-power event-count envelope. Erroneous early stops, false
hulls, and false terminal reports are included in this accounting.
`M3MeasuredSeparator` constructs exact physical-query Gram factors by
validity purification. `M3RootPreparation` instantiates the proved charge,
validity, and progress bounds with cutoff 512 and useful mass 1/5,000,000.
`M3/RootQuery` closes boundary recursion and full-product extraction without
any semantic, probability, oracle, dual, or preparation-existence premise.

## Source and verification

The transferred source is
`fixed_height_partial_translations_conditional_proof.tex`, 411 lines and
34594 bytes, SHA-256
`6661217ebe7902ead5fb52d3483b5b079a4b87663e62338abc450b65cc316fc3`.
Its original conditional status language is preserved. The subsequent paper
proof in `constant.tex`, Section 5.6, includes the arbitrary-eligibility base
but does not assert that the all-height theorem is already formalized.

Verified checks:

- The full project build passed all 9817 jobs, including the umbrella
  `MonoidProduct` library and `MonoidProductChecks`. The earlier focused
  `Dyck/M3/RootQuery` build also passed (9404 jobs).
- All seven final charge, probability, separator, and product headlines
  passed the standard-axiom audit. A separate final-sampler audit checks 24
  headlines. All use only `propext`, `Classical.choice`, and `Quot.sound`
  (some intermediate results need fewer).
- The export check passed: 731 modules, 164701 lines, no forbidden patterns,
  and all imports resolved.
- Permanent scale, finder, sampler, and final-assembly axiom guards pass
  in `MonoidProductChecks`. `git diff --check` also passes.

The development targets Lean 4.35.0-rc2 and the repository's pinned dependencies.
