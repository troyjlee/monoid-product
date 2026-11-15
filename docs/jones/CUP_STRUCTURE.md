# Cup structure, exact ranks, and quotient zero

This milestone supplies concrete prerequisites for the cup-derivative lemma
in `~/TEX/POSET/jones.tex`. It does not assume the diagram presentation or the
cup derivative as an axiom.

## Rank parity

`MonoidProduct/Jones/RankParity.lean` restricts the actual mate involution to
the upper vertices not belonging to through strings. This is a fixed-point-free
involution, so its cardinality is even. Consequently:

- `even_rank_deficit`: the width minus the rank is even.
- `rank_mod_two`: rank and width have the same remainder modulo two.
- `mod_two_le_rank`: rank is at least the width parity.
- `rank_add_two_le_of_ne_one`: every nonidentity diagram loses at least two
  through strings.

The proof counts the two ordered halves of involution pairs. It uses neither
planar classification nor hook generation.

## Concrete hooks and all rank witnesses

`MonoidProduct/Jones/CupBlocks.lean` defines `cupBlock n a k h` by a fully
specified boundary partner map. Its `2*k` columns starting at `a` carry nested
cups in both rows. All other columns are vertical through strings. The bound
`h : a + 2*k ≤ n` ensures the block is inside the rectangle.

The involution, absence of fixed points, and noncrossing conditions are all
proved for this map. `rank_cupBlock` computes its rank as `n - 2*k`.
`exists_rank_iff` establishes the exact classification of possible ranks:

    (∃ d : Diagram n, d.rank = r) ↔ r ≤ n ∧ r % 2 = n % 2.

The definition `hook n a h` specializes to a single adjacent cup in each row,
with zero-based columns `a,a+1`. The upper and lower pairings, rank `n-2`,
nonidentity, and actual stacking identity `hook * hook = hook` are proved.
More generally, every diagram with only vertical through strings is
idempotent (`mul_self_of_vertical_through`), so every cup block is idempotent.

## Finding an adjacent cup

`MonoidProduct/Jones/AdjacentCups.lean` proves that any upper cup interval
contains an adjacent upper cup. The proof shortens a nonadjacent cup using
the noncrossing condition, then applies strong induction on the interval
length. `exists_adjacent_upper_cup_of_ne_one` applies this to every
nonidentity diagram. This is a substantive local prerequisite for removing
cups; no removal operation or factorization is postulated.

## Canonical quotient zero

`MonoidProduct/Jones/RankZero.lean` defines `minimalRankDiagram n`, of rank
`n % 2`, using an explicit cup block. Therefore `rankIdeal_nonempty_iff`
characterizes nonempty rank ideals exactly by `n % 2 ≤ p`.

Under `[Fact (n % 2 ≤ p)]`, the existing `RankQuotient n p` gains a
`MonoidWithZero` instance. Zero is the class of that fixed minimum-rank
diagram. Multiplication and one remain those of the existing quotient.
Under the additional `[Fact (p < n)]`, it also gains `Nontrivial`.

`rankProjection_eq_zero_iff` proves that a concrete diagram projects to zero
exactly when its rank is at most `p`. `rankProjection_prod_eq_zero_iff` proves
the same semantics for a projected physical word. Thus the quotient now
has the absorbing-zero structure needed by the generic zero-product search
lemmas, with no existential ideal witness left to supply.

No zero instance is installed for an empty ideal. In particular, the
rank-zero ideal in odd width is empty. At width zero the nonempty quotient
is trivial, correctly allowing zero to equal one.

## Verification and remaining scope

`CupStructureChecks.lean` has eighteen permanent axiom guards, plus
regressions for odd/even width, forbidden parity, hook idempotence, empty
ideals, a proper quotient's zero laws, and the width-zero trivial quotient.
Only `propext`, `Classical.choice`, and `Quot.sound` occur in the checked proofs.
A separate audit of all 33 public declarations finds the same permitted axioms.

Verified on 2026-11-08 with Lean 4.35.0-rc2: the focused check build passes
(3,108 jobs), with no new Jones warnings or proof placeholders. Root exports
and aggregate-check integration are complete. The full build, export scan,
and `git diff --check` pass; see `FORMALIZATION_STATUS.md` for the current
cumulative verification, including subsequent quotient modules.

The later modules described in `CUP_DERIVATIVE.md` now construct the combined
outer cup action and contraction, asymmetric one-cup diagrams, both local
bridge identities, exact outer rank preservation, and neighboring-hook
absorption. The general inflation multiplication law, arbitrary-word
factorization, distant-hook commutation, and generation are proved in
`Jones/InflationProduct`, `HookGeneration`, and `Aperiodic`; the final
query-complexity theorem remains open. Separate rectangular objects `A_a` and
`B_b` are not introduced; their combined action is explicit.
