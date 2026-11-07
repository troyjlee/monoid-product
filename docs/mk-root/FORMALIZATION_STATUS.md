# General Mₖ cubic-exponential root bound: complete

The unconditional full-product quantum query upper bound
`2^{O(k³)} sqrt(n)` is proved in
`MonoidProduct/Dyck/FixedHeight/RootQuery.lean`.
The bound applies to arbitrary letters of the full monoid `DyckNF k`,
not just generator words, zero testing, or promised inputs.

There is one universal natural constant C such that, for every k≥1 and
length n, a finite native quantum circuit returns the complete ordered
product with probability at least 2/3 and has a fixed, input-independent
query count at most `2^(C*k³) sqrt(n)`. The shifted bound
`2^(C*(k+1)³) sqrt(n)` includes k=0. Both include n=0 exactly.

All physical event, eligible-dual, finder, sampler, total-validity,
probability, and recursive-continuation obligations are discharged.
The final theorem has no physical-cost, oracle, sampler-existence or
analytic hypothesis. It uses only `propext`, `Classical.choice`, and
`Quot.sound`; there are no new axioms or sorry proofs.

## Public theorem map

All names below are in namespace `MonoidProduct.FixedHeight`.

- `exists_nativeProduct_exp_cubic_positive`: the literal positive-height
  `2^(C*k³) sqrt(n)` native circuit theorem.
- `exists_nativeProduct_exp_cubic`: the all-height shifted version.
- `product_qQuery_exp_cubic`: the pointwise native query-complexity bound.
- `product_qQuery_isBigO_sqrt`: the square-root corollary at each fixed height.
- `exists_heightData_exp_cubic`: the constructed simultaneous physical
  products, native blocks and same-dual eligible witnesses with cubic budget.
- `exists_heightData_all`: the unconditional simultaneous induction with its
  explicit finite coefficient recurrence.

`GeneralBoundary.NativeProductCircuit` contains an actual finite `QAlg`,
its finite workspace, and a natural query count. `Correct (1/3)` quantifies
over every original word. These are deterministic worst-case query caps,
not expected runtimes of the intermediate measured preparations.

## Constructed proof chain

1. **Unconditional base and public tiers.** `GeneralEligibleBase` constructs
   arbitrary-eligibility E₁ with both oriented bounds from one exact dual.
   `GeneralProductBases` obtains physical M₀/M₁ from the already completed,
   unconditional fixed M₂ theorem. This is a height-independent base, not
   a higher-height oracle in the induction. `GeneralCarrierTiers` proves
   restriction and realized thinning for the explicit horizon classes
   `G(h,t)=16*4^(h-t)` and `D(h,t)=16+2*(h-t)` at exactly the scale bB.

2. **General physical events and native finders.** `GeneralEvent*` proves
   zero/event equivalence, minimal hull semantics, signed rank-one maps,
   interval restriction and local validity. `GeneralEventSearch*` constructs
   cached first-zero-prefix and last-zero-suffix searches from lower products.
   `GeneralFinder*` builds and proves canonical first/rightmost finders,
   crossing lists, all-input caps and supported-output span bounds.
   Higher successors begin after START, preserving overlapping hulls.

3. **Actual finite sampler.** `GeneralSamplerStage*`, `GeneralSamplerScale*`,
   `GeneralSamplerIsolation*` and `GeneralSamplerPivot*` implement physical
   public-list masks, native promise detectors, first-NO scale estimation
   and fresh isolated pivots. The proof uses proved second-moment/Chebyshev
   stopping tails; no Chernoff bound or hidden rank oracle is assumed.
   `GeneralSamplerFinish*` appends physical successors and proves all-count
   progress of at least 1/10,000,000, including every erroneous history.

4. **One dual, including empty sources.** `GeneralSamplerCost*` proves the
   actual expected-query and probability-weighted total-validity ledger.
   `GeneralSamplerMixture*`, `GeneralSamplerDense*` and
   `GeneralSamplerAugmentedRaw*` construct one sparse/dense preparation,
   keeping eligibility and the original EMPTY verifier unchanged.
   False EMPTY outputs are charged with their actual probability; on a
   source-zero input its probability cancels the same useful-mass denominator.
   `GeneralAugmented.RawInputs.exists_rawData` supplies all raw fields,
   including empty carriers, without any charge or success premise.

5. **Acyclic induction and full product.** `GeneralEligibleLiftFactory`
   performs exact purification and child continuation. `GeneralProductTransferRoot`
   constructs the next full product using only retained lower data, with an
   actual bounded-event terminal at fixed cutoff 512, exact signed hull
   validity, and boundary-conditioned continuation. `GeneralHeightInduction`
   retains every lower E and M object and closes the complete induction.
   `GeneralPhysicalProductNative` transfers to arbitrary monoid letters and
   extracts finite native circuits, including both zero-length and zero-height
   cases. The formal atomic encoding has width `3*k+1`.

## Quantitative accounting

The formal exponent schedules are
`theta_t=1/2-2^(-t)`, `delta_t=2*4^(-t)` and
`p_t=2*t-2`, for t≥1. The actual sampler count profile retains
`epsilon_t=4^(-t)/2` after absorbing its explicit count logarithms.
The product and eligible constructions are linear in the previous common
coefficient H; no step silently squares H or divides by useful mass twice.

`GeneralHeightCoefficientFinal.heightStepCoefficient_actual_dyadic` proves
that the actual implemented step multiplier is at most
`2^(18496*(h+(t+1)²))`. This includes physical detector/finder costs,
spacing, dense fallback, original validity, potential progress, bounded
terminals, output reconstruction and native blocks. It is not an assumed
scalar recurrence. Summing the quadratic step exponents gives cubic growth.
`GeneralHeightIterateBound` pays the horizon-dependent base exponent only
once. Native extraction adds at most `2^(3*k+24)` and preserves cubic growth.

The number 18496 is a generous per-step bound, not the final universal C.
The final C also absorbs the absolute established base coefficient and
encoding/extraction overhead. No practical numerical prefactor or optimal
height dependence is claimed.

## Validation and scope

- Complete `lake build`: 9973 jobs, including permanent axiom guards.
- Thirty-five new headline guards: only the three permitted classical axioms.
- Library export/import-boundary check: 887 modules, no forbidden references.
- `git diff --check`: clean.
- No commits, release changes, or alterations to the existing M₂/M₃ proofs.

The build retains non-failing style/deprecation warnings. The result concerns
quantum queries, not gate efficiency, workspace bounds, classical synthesis,
a matching lower bound in k, or optimal constants.

The quantitative source is preserved verbatim as
`m_fixed_height_exp_cubic_quantitative_reconstruction.md`, SHA-256
`1e4c2a4753801e7d23e1972fa72b68cd17235582de84c814b3ed4a30f712345f`.
That source explicitly stated conditional analytic interfaces. The Lean
endpoint above discharges them through the actual physical constructions;
it does not import the paper assertion as an axiom.
