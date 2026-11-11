# Exponential-width tropical products: formalization status

Started November 8, 2026 against the candidate section
`sec:unitriangular-candidate` in `constant.tex`. This is a partial formalization,
not a Lean proof of the `O(C^k sqrt(n))` query theorem. The existing tropical
matrix/product/path definitions are reused. No new axioms or unfinished proof
placeholders are introduced.

## Proved components

- `Tropical/PurePaths.lean` defines pure letters as genuinely unitriangular
  matrices with missing skip edges. It proves that finite-weight paths have
  only stays and single-state advances, that reversed-endpoint pure paths meet
  at a time layer, and that an optimum of an existing finite product has this
  geometry, and gives the exact product supremum over nearest-neighbor paths.
  This is the geometric premise of `lem:ut-antimonge`, not the full
  weighted tail-swapping inequality.
- `Tropical/AdjacentSaturation.lean` proves the finite-real cancellation in
  `eq:ut-self-cross` from the two explicitly stated inequalities. Given weak
  self-saturation at every coordinate, any positive ordered cross exists if
  and only if a positive adjacent cross exists. No finiteness or cardinality
  assumption on the coordinate type is needed. The three-block counterexample
  without self-saturation is proved too. The full matrix-product identity in
  `eq:ut-neighbor-identity` still needs deletion and saturation lemmas.
- `Tropical/NeighborPotential.lean` proves the exact graph-path split/erasure
  identity, Young's neighbor inequality, each directional summed charge, the
  universal factor-three total weighted-load bound, and its average-load
  consequence. It proves the auxiliary first-moment identity and second-moment
  inequality. Neighbor mass is paid explicitly; no pointwise bound by the
  pivot mass is asserted. The first-moment identity is algebraic; normalization
  is proved when the masses sum to the host mass; that equality must still
  come from the actual block partition.
- `Tropical/ExponentialCoefficient.lean` proves explicit scalar recurrence
  envelopes. For the manuscript's recurrence from width three, with `K >= 0`,
  `D = max 16 (C 3)` and `A = max 4 (2*K)` give
  `C(k+3) <= D*A^k`. Polynomial and square-root dimension factors can be
  absorbed into an enlarged exponential base. The recurrence is an explicit
  hypothesis, not a proved property of a query algorithm.
- `Tropical/BatchedCoefficient.lean` proves the binomial squared-sum identity,
  the Cauchy–Schwarz bound, and the distance-indexed estimate
  `sum_{r=1}^d A^(r+1)*sqrt(choose(d-1,r-1)) <=
   A^2*sqrt(d)*sqrt(1+A^2)^(d-1)` for `d >= 1`.
  It does not yet identify these combinatorial terms with a composed quantum
  maximum-finding algorithm or prove the final sum over matrix entries.

## Remaining obligations, in dependency order

1. Swap weighted pure-path tails at their proved intersection and derive the
   anti-Monge inequality, including missing entries and diagonal endpoints.
2. Prove the widest switching bound, its monotonicity under interval extension,
   finiteness of required proper entries, and simultaneous contextual deletion.
   Connect the proved scalar adjacent reduction to actual block products.
3. Construct the fixed original dyadic hull family, gaps, capped products,
   canonical payloads, shared labels, and containing-block/neighbor locators.
4. Instantiate and prove the reciprocal-weight hidden vertex-and-neighbor OR
   induction with physical clean factors and all inputwise promise/source
   conditions. The numerical potential estimates alone do not supply it.
5. Supply the width-three clean full-output base, fixed-arity optimization,
   canonical recovery, total validation, and joint-output cleanup; derive the
   universal width recurrence from these constructions.
6. Formalize full-letter state-path grouping, canonical full-record maximum
   composition on overlapping physical query positions, joint output, and
   bounded-error conversion with a literal worst-case query cap.
7. Complete the all-entry coefficient sum and connect the existing lower-bound
   infrastructure to the precise finite-alphabet/full-record formulation.

No gate-efficiency or polynomial-width claim is made. Kernel checks of the
components must not be reported as verification of the full candidate bound.
