# Concrete stacking connectivity

`MonoidProduct/Jones/Stacking.lean` continues the concrete boundary-pairing
model in `Diagram.lean`. Its source target is `sec:jones-background` and the
stacking picture `fig:stacking` in `jones.tex`.

## Proved

- Row-labelled endpoints are in bijection with the cyclic boundary vertices.
  `Paired` reads the existing concrete partner map, and `Connected` is its
  reflexive connectivity relation. Both predicates are decidable.
- `StackVertex` has a top row, one shared middle row, and a bottom row.
  `StackEdge` consists exactly of strings of the first and second diagram,
  embedded in their appropriate rows. `StackConnected` is the equivalence
  closure of these edges, so it represents actual paths in the glued graph.
- `Stacked` restricts path connectivity to the external boundary. Internal
  components have no external endpoints and no loop scalar is retained.
- `stacked_equivalence` proves that the resulting external connectivity is
  an equivalence relation.
- `stacked_upper_cup` and `stacked_lower_cup` prove survival of external cups.
  `stacked_through` concatenates through strings sharing a middle endpoint.
- `stacked_identity_right` and `stacked_identity_left` prove both identity
  laws at the level of external connectivity. Forward implications collapse
  the identity strings and prove that every graph path maps to an original
  connection. Reverse implications explicitly lift original strings to
  paths in the graph. Thus neither implication assumes an identity law.

`StackingChecks.lean` contains six permanent headline axiom guards and a
seventh guard for `twoCups_stacked`. That concrete width-two regression
stacks the two-cup diagram with itself, producing an internal closed loop.
It proves that the external connectivity is exactly the original two cups.
Three examples additionally check the presence of the middle component,
absence of an external through string, and survival of both external cups.

## Exact limitation

This is not yet a `Diagram n`-valued multiplication. For arbitrary factors,
we have not proved that every external component has exactly two vertices,
or that its induced pairing satisfies the cyclic noncrossing condition.
Associativity of external connectivity, the general rank inequalities,
rectangular cup insertions, the cup-derivative formula, and the Jones monoid
laws remain open. No abstract structure fields are used to assume them.

The next construction should prove the two-endpoint property for the finite
degree-two glued graph, establish noncrossing closure, and extract its mate
map. Rectangular versions of the same construction are then needed for the
bridges `B_b A_c` in `lem:derivative`.

## Verification

Verified on 2026-11-08 with the pinned Lean 4.35.0-rc2:

- `lake build MonoidProduct.Jones.Stacking MonoidProduct.Jones.StackingChecks`
  passes (3,094 jobs), without new warnings.
- Six structural theorem guards use only `propext` and `Quot.sound`.
- The concrete finite loop regression additionally uses `Classical.choice`.
- No placeholders or new axiom declarations are introduced.

Root export and aggregate-check integration are coordinated separately.
