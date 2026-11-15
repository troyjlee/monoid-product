# Concrete planar Jones multiplication

`Diagram.stack d e : Diagram n` now stacks arbitrary concrete diagrams and
returns a proved planar pairing. Matching closure, noncrossing closure, and
both identity equations are theorems, not assumptions. Associativity remains
open, so no `Monoid` instance is declared yet.

## Adjacent gluing preserves noncrossing

`MonoidProduct/Jones/Noncrossing.lean` treats connectivity as an equivalence
relation on an ordered boundary. `NoncrossingOn S R` states that distinct
connectivity blocks cannot interlace among the live vertices in `S`.
`Merge R a b` joins only the blocks containing `a` and `b`.

- `merge_equivalence` proves that this operation remains an equivalence
  relation; it uses no axioms.
- `gap_congr` proves interval separation: a block disjoint from a connected
  interval cannot move into or out of that interval.
- `merge_noncrossing` proves that joining the blocks of two adjacent live
  boundary vertices preserves noncrossing. A separating interval cannot lie
  between adjacent vertices unless its block is itself joined.
- Restriction to a smaller live boundary preserves the same property.

The statement permits earlier deleted vertices and internal cyclic
components. It does not assume that the two blocks being joined are distinct.

## Applying the surgery to concrete diagrams

`MonoidProduct/Jones/StackPlanarity.lean` puts the entire cyclic boundary of
`d` before that of `e`. It then glues the matching middle columns in increasing
physical column order.

At stage `k`, the last remaining vertex of the first middle row and the first
remaining vertex of the second middle row are adjacent in the live boundary.
Their connectivity blocks are merged and those two vertices are removed from
the live set. Induction proves noncrossing throughout this finite process.

Explicit path projection and lifting show that the final relation on external
endpoints is exactly the three-row stack connectivity already defined in
`Stacking.lean`. This comparison is proved in both directions. Combining it
with the exact matching characterization in `StackMatching.lean` gives:

- `Diagram.stackBoundaryMate_noncrossing`: the extracted mate map satisfies
  the original cyclic-boundary noncrossing field of `Diagram`.
- `Diagram.stack`: a genuine `Diagram n`-valued product constructed from that
  mate map and its proved involution, fixed-point-free, and noncrossing laws.
- `Diagram.stack_identity_right` and `Diagram.stack_identity_left`: the
  vertical identity acts as an identity on actual diagrams.
- `Diagram.stack_connected_iff`: product-diagram connectivity equals exactly
  the original glued-graph connectivity.
- `Diagram.eq_of_connected_iff`: two diagrams with the same row-labelled
  connectivity are equal. This is useful for the next associativity proof.

The mate extraction remains noncomputable. No complexity claim for computing
the multiplication table, graph paths, or quantum circuits is made here.

## Regression coverage

`StackPlanarityChecks.lean` strengthens the previous loop-erasure regression:
stacking the width-two diagram with one cup in each row now equals that same
concrete diagram. The internal closed loop contributes no scalar. The checks
also cover the empty boundary, both identity equations, and rank zero in the
closed-loop example.

## Later results and remaining obligations

Associativity and the monoid instance, rank inequalities and parity, and
combined outer cup insertion/contraction with both local derivative cases
are now proved in later modules, as are general inflation multiplication and
the arbitrary nonempty-word factorization (`Jones/InflationProduct`).
Connecting these diagram identities to the event hierarchy and the final Jones
query construction remains open. See `FORMALIZATION_STATUS.md` for current scope.

## Verification

Verified on 2026-11-08 with pinned Lean 4.35.0-rc2:

- `lake build MonoidProduct.Jones.Noncrossing MonoidProduct.Jones.StackPlanarity
  MonoidProduct.Jones.StackPlanarityChecks` passes (3,099 jobs), without new
  warnings.
- Ten permanent axiom guards pass. `merge_equivalence` uses no axioms; the
  other nine permit only `propext`, `Classical.choice`, and `Quot.sound`.
- No placeholders or new axiom declarations occur in these modules.

Root exports and aggregate-check integration are coordinated separately.
