# Concrete cup insertion, contraction, and local derivative

This milestone formalizes both local bridge cases in the cup-derivative lemma
of `~/TEX/POSET/jones.tex`, using actual planar diagrams and actual stacking.
It also proves exact rank preservation by the two outer cup insertions.
The general nonempty-word factorization and iterated event theorem remain
separate obligations.

## Boundary insertion and removal

`CupInsertion.lean` explicitly inserts two adjacent boundary vertices and
pairs them. `cupSkip` embeds every old vertex in order. The mate involution,
absence of fixed points, and noncrossing condition are all proved for
`insertCup`.

`CupRemoval.lean` restricts the actual mate map to the complement of a
specified adjacent cup. It proves:

- `removeCup_insertCup` and `insertCup_removeCup`;
- injectivity of insertion;
- existence and uniqueness of contraction.

A single boundary insertion changes the square's row cut, so it does not
claim to preserve rank or to insert an upper cup by itself. For example,
inserting the only boundary pair into the empty diagram gives the one-strand
identity. The row-preserving construction below inserts one pair in each row.

## The combined outer insertion `A_a d B_b`

`CupInflation.lean` defines `inflateCups d a b : Diagram (n+2)` for
`d : Diagram n` and zero-based cup positions `a,b : Fin (n+1)`. It inserts an
upper cup at `a,a+1` and a lower cup at `b,b+1`, preserving every old connection.
The upper and lower positions are independent.

`rank_inflateCups` proves exact rank preservation. `inflateCups_paired_iff`
proves exact pairing preservation between surviving endpoints.

`CupDeflation.lean` contracts specified upper and lower cups. Both inverse
identities, exact rank preservation, and unique reconstruction are proved.
Thus the two outer insertions are not abstract assumptions about diagrams.

## Genuine one-cup diagrams

`oneCup a b` is the inflation of the vertical identity. It has rank `n` on
`n+2` strands, the specified upper and lower cups, and all remaining strings
passing through in order. `eq_oneCup_of_rank_and_cups` proves uniqueness from
its rank and named cups. `oneCup_self_eq_hook` identifies its symmetric case
with the already-defined standard hook.

## Both local bridge branches

`CupBridge.lean` proves the coincident and adjacent cases by explicit paths in
the stacked graph. Equal middle cups close an internal loop; adjacent cups
connect one exceptional through path through both cups. All other through
paths join directly. The result is exactly the one-cup diagram with the two
outer cup positions.

`CupBridgeSeparated.lean` proves the separated case. The middle cups survive
as one upper and one lower cup on the smaller strip. The indices are exactly:

- upper index: `c` when `c < b`, otherwise `c - 2`;
- lower index: `b` when `b < c`, otherwise `b - 2`.

The theorem `columnSkip_separated_commute` proves the alignment of all other
through endpoints after deleting the two separated pairs. Explicit graph
paths prove both surviving cups and every through connection. Consequently
this case loses exactly two additional through strings.

## A unified local derivative

`CupDerivative.lean` defines `cupDerivativeBridge b c : Diagram n` for middle
positions on `n+2` strands. The construction contracts the outer cups of a
product using fixed outer positions. The theorem
`contractedOneCupProduct_independent` proves that the outer choice has no
effect.

The public bridge formulas are:

- `cupDerivativeBridge_of_close`: identity when the middle positions differ
  by at most one;
- `cupDerivativeBridge_of_separated`: the explicit smaller one-cup diagram
  with the shifted indices above.

`oneCup_mul_factorization` proves the exact two-factor identity

    oneCup a b * oneCup c z = (cupDerivativeBridge b c).inflateCups a z.

`rank_oneCup_mul_eq_bridge` proves that the original product and its bridge
have the same rank. The neighboring-hook relation `h_a * h_b * h_a = h_a`
for adjacent positions follows as `hook_mul_hook_mul_of_close`.

These are concrete square-diagram realizations of the local bridge formula.
Separate rectangular objects `A_a` and `B_b` are not introduced; their
combined action and its inverse are explicit constructions.

## Checks and remaining work

`CupDerivativeChecks.lean` has 25 permanent axiom guards and 19 concrete
regressions, including the empty strip, both adjacent orientations, both
separated orientations, nonzero shifted indices, asymmetric cups, exact rank
loss, and neighboring-hook absorption. The guarded proofs use only
`propext`, `Classical.choice`, and `Quot.sound`; the index-commutation proof
does not require classical choice.

The general middle-diagram law

    inflateCups d a b * inflateCups e c z
      = inflateCups (d * cupDerivativeBridge b c * e) a z

is proved later in `Jones/InflationProduct` (`inflateCups_mul_inflateCups_bridge`),
with the arbitrary nonempty-word factorization; hook generation and distant-hook
commutation are in `Jones/HookGeneration` and `Jones/Aperiodic`. These modules
prove only its `d = e = identity` case. The iterated minimal-event correspondence
and the final Jones query-complexity theorem remain open.


## Aggregate verification

Verified on 2026-11-08 with Lean 4.35.0-rc2. Root exports and aggregate-check
integration are complete. The focused permanent-check build passes (3,110
jobs), the full build passes (10,018 jobs), the export scan passes on 932
modules, and `git diff --check` passes. No new Jones warnings or proof
placeholders occur. A separate audit of all 82 public definitions and
theorems in these seven modules finds only the permitted standard axioms.

The cumulative Jones integration now includes 266 exact axiom guards, 118
examples, and four named regression theorems across 35 production and ten
check modules. Arbitrary middle-diagram inflation multiplication and
arbitrary-word factorization are not proved in these seven modules; they are
proved in `Jones/InflationProduct`.
