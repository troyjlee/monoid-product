# Colored-inversion and stock formalization status

The unconditional colored-inversion square-root adversary theorem is proved:
`MonoidProduct.ColoredInversion.hasDual_CIP_sqrt` in
`Stock/ColoredRecursion.lean`. All local algorithmic, combinatorial, stochastic,
purification and recursive-factor obligations have been discharged.

Native decision extraction is proved in `Stock/ColoredQuantumUpperBound.lean`:
`CIP_queryCounts`, `CIP_qQuery_sqrt`, and `CIP_qQuery_isBigO_sqrt`.
The unconditional exact stock theorem is also proved in
`Stock/OptimizationRoot.lean`: `Optimization.exactStock_queryCounts` returns
an actual native algorithm computing the exact maximum gain and a canonical
strict attaining pair, for every length at least two, with error at most 1/16
and an absolute `C sqrt(n)` worst-case query cap. `exactStock_qQuery_le` is the
one-third-error complexity corollary; `exactStockOutput_attained` and
`gain_le_exactStockOutput` establish exact output semantics. There is no
remaining CIP, Chan, optimizer, or oracle premise beyond the stated finite
full-value query model. The optional-no-trade endpoints
`optionalStock_queryCounts` and `optionalStock_qQuery_le` use the identical
cap by free output postprocessing. Exact/optional Big-O wrappers are also
proved. `Stock/ColoredWitness.lean` proves the unconditional native witness
upper bound as well, including physical verification on every error branch.

## Source

The 612-line manuscript `colored_inversion_stock_root_proof.tex` is the
November 7, 2026 audited proof candidate. SHA-256:
`3739c75a307a6f0a3194f1e8226f07e00f432605c986b41bb6e66a43a312e879`.
The identical TeX and its compiled 13-page PDF are also in `~/TEX/POSET`.

## Complete colored-inversion decision construction

- `ColoredDefs`, `ColoredGeometry*`: full-value colored records, chronological
  inversion, order-insensitive compatibility, actual interval subwords,
  maximal compatible-prefix radii, canonical bands, exact guarded-erasure OR,
  restriction monotonicity, and potential loss at most `2d sqrt(L)`.
- `ColoredExtrema*`, `ColoredSummary*`, `ColoredPartialSummary*`: native
  indexed extrema, physical authentication, honest cached summaries, and
  one-sided incompatibility certificates.
- `ColoredCachedPrefix*`, `ColoredPrefixGrowth*`, `ColoredPrefixEndpoint`,
  `ColoredLeft*`, `ColoredFinishBand*`, `ColoredPrimary*`: actual finite
  two-sided band preparation, correctness probability at least 97/100,
  all-error structural support, expected cost at most `2720000 C Phi/L`,
  and expected verifier scale at most `320 Phi/L`.
- `RadiusSchedule`, `RadiusMoments`, `RadiusPreparation`, `RadiusCost`,
  `RadiusSample`: actual upward-compatible-radius sampler with one-sided
  support, small upward bias, controlled second moment, and expected
  physical-query cost proportional to the potential per child position.
- `StochasticWeights`, `StochasticContinuation`, `ColoredAuxiliary*`:
  reciprocal-weight inequalities at beta=epsilon=1/10000 and theta=99/100,
  and the actual physical child preparations satisfying all moment premises.
- `ColoredValidity*`, `ColoredAugmentedPreparation`: exact Boolean validity
  duals, augmented preparation, unchanged primary validity, and a complete
  inputwise preparation-plus-weighted-verification budget, including invalid
  erasure proposals.
- `ColoredPurification`: actual PSD query and label Grams, exact valid support,
  normalized state, inputwise cost, and preservation of each fixed primary
  outcome's original auxiliary sample distribution.
- `ColoredChildren`, `ColoredContinuation*`: concrete physically embedded
  finite child vectors, primary-only positive-child selection, exact shared
  stochastic-weight cancellation, and uniform expected profile saving,
  including empty children.
- `ColoredFamilyConstruction`, `ColoredRecursion`: read-all base family and
  strong induction on physical length, with profile
  `B (10000 sqrt(L) - Phi/L)`. One exact dual is built before native extraction.

The constants are explicit, absolute, and deliberately very loose. No
alphabet-size, magnitude, or precision factor occurs. Intermediate finite
preparations carry expected active-query/Gram-load bounds; the final native
`QueryCounts` theorem supplies a literal fixed worst-case query cap. These
notions are not conflated.

## Correspondence and harmless implementation changes

- Positions are zero-based and intervals are half-open.
- The average-band estimate uses constant 2 rather than 3/2; the same induction
  closes after increasing its absolute coefficient.
- Left extension is implemented by a synthetic word containing the tentative
  right block followed by reversed left records. Error-path span and radius
  estimates are proved for both exact and overshooting right boundaries.
- Auxiliary sampling is also allowed on a lone surviving child; the large-band
  cost bound pays for it, while the continuation uses weight one.
- Validity purification is the finite PSD geometric-kernel realization of the
  source's tensor-series construction. It changes the primary distribution,
  which is harmless because the saving is uniform over valid primary labels.
- Witness extraction retains one canonical divide-and-conquer transcript,
  applies exact adaptive dual composition, extracts a native algorithm once,
  and adds two physical verification queries. This is an equivalent alternative
  to the source's depth-dependent amplification procedure.
- The stock virtual-record reduction charges constant physical-query overhead
  rather than incorrectly asserting one physical XOR query per virtual record.

## Complete exact-stock optimization

The actual finite Chan program, native crossover/threshold primitives, strict
record expectation, depth-dependent error schedule, ideal first-error
coupling, global hard query cap, arbitrary-length padding, nonpositive-adjacent
preprocessing, lexicographic tie-breaking, and exact candidate validity are
implemented in `Chan*` and `Optimization*`. The reusable optimizer specialization has an explicit `FiniteCIPBound`
premise. `OptimizationRoot.finiteCIPBound_coloredSqrtConstant` supplies it
from `hasDual_CIP_sqrt`, so neither final exact-stock theorem has this premise.
The exact gain and pair are retained through a lexicographic power-of-two
tie-break, then exact-output validity purification and native extraction.

The optional variant returns no trade whenever the strict optimum is
nonpositive and retains the exact positive pair otherwise. Its gain is
proved to be `max(0,OPT)`, with the same native query cap. Explicit
`exactStock_qQuery_isBigO_sqrt` and `optionalStock_qQuery_isBigO_sqrt` quantify
over any fixed finite input alphabet and any coordinate-dependent price
family, zero-extending the complexity at lengths below two.

## Complete colored-inversion witness extraction

`ColoredWitnessDefs`, `ColoredWitnessSemantics`, and `ColoredWitnessDual`
construct a canonical balanced recursive transcript and its exact dual.
Descriptors are retained during adaptive composition, so no recursive
postprocessing factor appears. Its decoder returns `none` exactly when no
inversion exists; every canonical pair has real ordered physical indices.

`ColoredWitnessNative` extracts a fixed-query native algorithm and then
physically re-queries the proposed pair with two additional queries.
`ColoredWitness.witness_queryCounts` and `witness_qQuery_le` give the final
absolute square-root bounds. `exists_oneSidedWitnessAlgorithm` additionally
proves that negative inputs return `none` with probability one, positive
inputs return a pair with probability at least 15/16, and every emitted pair
is a genuine inversion, even on erroneous branches. The empty input uses
zero queries. No witness or authenticity premise remains.

## Exact statement and scope

The input is a finite alphabet of complete oracle records. The stock endpoint
allows any finite physical input alphabet `S` and any fixed known coordinate
map `value : Fin n → S → P`, where `P` is a linearly ordered additive
commutative group. Thus arbitrary finite-precision integers or rationals, and
finite sets of exactly represented real values, are covered uniformly. No
bound on the value range is a theorem hypothesis.

For every `n ≥ 2`, the strict output contains a `Trade n`, whose type requires
its buy index to be strictly earlier than its sell index. The attainment and
upper-bound theorems prove that its reported gain is exactly the maximum over
all such pairs, including when every possible gain is nonpositive. The native
algorithm returns this exact specified output with bounded error, not with
zero error. The displayed query cap is worst-case and independent of input
values. No efficient gate-count or bit-query bound is claimed.

## Verification

The final integrated `lake build` passes (9501 jobs), including root imports
and guarded headline axioms for colored-inversion decision, verified witness,
exact stock, and optional-no-trade native query endpoints. An explicit build
of every `MonoidProduct/Stock/*.lean` module also passes (9183 jobs).
`python3 scripts/export-monoid.py --check-only` passes (415 modules), and
`git diff --check` is clean.
The unconditional dual, full recursive profile construction, concrete
purification, augmented cost, exact validity, actual sample moments, and
concrete continuation expectation were individually axiom-audited. All use
only `propext`, `Classical.choice`, and `Quot.sound`. The exact-stock native
query endpoint and its attainment/optimality semantics independently passed
the same audit. No new axioms or `sorry`
proofs occur. The native witness, exact absence/attainment semantics, and unconditional
verified-pair guarantees passed the same audit. Root imports and headline
checks include all final endpoints. All requested upper-bound prerequisites
are discharged, and no proof or integration blocker remains. Previously completed A2/B2
square-root theorems are unchanged.

A separate read-only semantic audit confirmed the finite full-value scope,
alphabet-independent constants, actual fixed-query native cap, negative and
zero-profit cases, n=2, ties, empty value alphabets, empty children, and absence
of circular endpoint imports. No semantic issue was found.
