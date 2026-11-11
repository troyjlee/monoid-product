# Matching closure of arbitrary Jones stacking

This extends the concrete stacking milestone. Every external component now
has exactly two vertices, for arbitrary input diagrams. Planarity remains
open; no Jones multiplication or monoid law is claimed yet.

## General finite alternating-path theorem

`MonoidProduct/Jones/AlternatingMatching.lean` works on any finite type with
involutions `s` and `t`. The string involution `s` has no fixed points; the
fixed points of the gluing involution `t` are the external endpoints.
Connectivity is the equivalence closure of edges of both colors. Parallel
edges are retained as distinct colors, and internal cyclic components are
allowed.

For an external point `x`, the proof studies `f = s ∘ t`.

1. Injectivity on a finite type gives a positive minimal orbit period `p`.
2. Each involution reverses the alternating orbit. The identities
   `f^k(t(f^k(x))) = t(x)` and its `s` analogue are proved by induction.
3. If `p` were odd, its reflected midpoint would be fixed by `s`, contrary
   to the fixed-point-free hypothesis. Hence `period_even` proves `p = 2k`.
4. The `t`-fixed points of this orbit have indices `0` and `k`, and these
   points are distinct. A graph path from `x` stays in the alternating orbit.
5. `existsUnique_boundary_partner` therefore proves a unique distinct
   external endpoint in the component of every external endpoint.

This resolves the finite termination issue without assuming the glued graph
is acyclic. Internal cycles cannot absorb a path started at an external point.

## Connection to the concrete Jones stack

`MonoidProduct/Jones/StackMatching.lean` doubles the middle row so that every
endpoint belongs to exactly one input diagram. Its two involutions are:

- `stringSwap`: the actual partner map of the appropriate input diagram;
- `glueSwap`: exchange the two copies of each middle vertex, fixing exactly
  the top row of the first diagram and bottom row of the second.

Explicit graph-path projections and lifts prove that this doubled graph has
exactly the outer connectivity of `Stacking.lean`. Consequently:

- `existsUnique_stacked_partner` proves unique distinct partners for every
  outer endpoint of every concrete stack.
- `stackMate` extracts the actual physical-row mate map.
- `stackMate_no_fixed` and `stackMate_involutive` prove it is a matching.
- `stacked_iff_eq_or_stackMate` proves it represents exactly the original
  stacked connectivity, rather than a chosen approximation.
- `stackBoundaryMate` converts it to the existing `Fin (2*n)` boundary model.
  Its involution and fixed-point-free laws are proved.
- Both identity laws recover the original mate map, in row-labelled and
  cyclic-boundary forms.

The extraction is noncomputable. The results are mathematical constructions;
no efficient graph algorithm or quantum query implementation is claimed.

## Remaining constructive obligation

To construct `Diagram n`-valued multiplication, prove the following missing
noncrossing property for `m = stackBoundaryMate d e`:

For all cyclic boundary vertices `a` and `b`, if `a < b < m(a)`, then
`a < m(b) < m(a)`.

The matching proof deliberately never uses input noncrossing and therefore
cannot imply that property. A separate preservation argument must use the
cyclic order. A natural finite combinatorial route is to glue adjacent pairs
of middle boundary endpoints one at a time, reconnect their incident mates,
and prove that this surgery preserves noninterlacing. One must distinguish
an already-paired pair, whose removal discards a closed component, from two
different incident strings, whose remaining endpoints are reconnected.

After noncrossing closure, associativity, rectangular cup insertions, and
the cup-derivative formula remain separate obligations.

## Verification

Verified on 2026-11-08 with the repository's pinned Lean 4.35.0-rc2:

- `lake build MonoidProduct.Jones.AlternatingMatching
  MonoidProduct.Jones.StackMatching MonoidProduct.Jones.StackMatchingChecks`
  passes (3,096 jobs), with no new warnings.
- Ten permanent axiom guards permit exactly `propext`, `Classical.choice`,
  and `Quot.sound`.
- Four regression examples cover the empty boundary, absence of branching
  among outer endpoints, involutive traversal, and identity stacking.
- No placeholders or new axioms occur in these modules.

Root export and aggregate-check integration are coordinated separately.
