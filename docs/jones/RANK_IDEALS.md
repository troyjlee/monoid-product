# Rank monotonicity and concrete rank quotients

The two rank inequalities from `sec:jones-background` are now proved for the
actual Jones multiplication:

- `rank_mul_le_left`: `rank(d * e) ≤ rank(d)`;
- `rank_mul_le_right`: `rank(d * e) ≤ rank(e)`.

The proofs do not assume a rank-compatible multiplication operation.

## Through endpoints and surviving cups

`MonoidProduct/Jones/Rank.lean` defines the actual lower through endpoints and
proves that their cardinality equals the existing upper-through rank. The
bijection follows each string's concrete partner map and uses involutivity.

`paired_upper_mul` and `paired_lower_mul` strengthen the earlier connectivity
facts: every upper cup of the left factor and every lower cup of the right
factor survives as precisely the same paired endpoints in the product.
Thus the product's upper through endpoints form a subset of those of its
left factor, and its lower through endpoints form a subset of those of its
right factor. Taking finite cardinalities proves both rank inequalities.

Further consequences include:

- a minimum-of-factor-ranks bound;
- rank monotonicity under arbitrary left/right context;
- bounds for positive powers and concatenated words;
- product rank bounded by the rank of every individual input letter;
- full rank exactly for the identity;
- a product equals the identity exactly when both factors are identities.

The last statement does not by itself prove aperiodicity or rule out every
nontrivial subgroup at nonidentity idempotents.

## Actual two-sided rank ideals

`MonoidProduct/Jones/RankIdeals.lean` constructs `rankIdeal p`, whose membership
is the decidable condition `rank(d) ≤ p`.

Mathlib's `SemigroupIdeal` stores left absorption; the module separately
proves right absorption, sandwich absorption, and closure of any word
containing an ideal member. The ideal chain is monotone in the threshold.
`rankIdeal_eq_top_iff` proves it is the whole monoid exactly when `n ≤ p`,
so properness is exactly `p < n` and the identity lies outside every proper
rank ideal.

## Concrete collapse congruence and finite quotient

`rankCongruence p` is a proved multiplication congruence with relation

`d = e` or both `rank(d) ≤ p` and `rank(e) ≤ p`.

Its actual quotient monoid is `RankQuotient n p`, with surjective monoid map
`rankProjection p`. The quotient is finite because concrete diagrams are
finite. Theorems prove the exact quotient-equality relation, separation of
every outside-ideal diagram, and equality of all actual ideal-member classes.
The class of an ideal member absorbs multiplication by every quotient element
on both sides. For a proper ideal this class is distinct from one.

The quotient is defined even if the ideal is empty; no zero element is
invented in that case. An actual ideal member is therefore an explicit
hypothesis when proving an absorbing class or nontriviality of a proper
quotient. The later `RankZero` and `CupBlocks` modules now supply the
canonical `MonoidWithZero` interface and witnesses for every nonempty
threshold; see `CUP_STRUCTURE.md`.

## Nontrivial regression

`RankChecks.lean` includes two explicit width-four hooks, each of rank two,
with cups at disjoint column pairs. A path in their actual stacked graph
proves their product has rank zero. This is a strict rank loss, not merely
an identity or idempotent check.

The example also verifies that the product can enter the rank-zero ideal
while neither input letter belongs to it. At threshold two the two hooks
are identified by the quotient; at threshold zero their classes remain
distinct. Further examples cover width zero, proper-ideal identity exclusion,
and nontriviality of the concrete width-four rank-two quotient.

## Remaining work

Rank parity, all rank-level witnesses, and the general adjacent-hook family
are proved by the later cup-structure modules, not by this rank module alone.
Combined cup insertion/contraction and both local derivative branches are
now proved in later modules. General inflation multiplication, arbitrary-word
factorization, distant-hook commutation and generation remain open. No Jones quantum query
bound is claimed by these modules.

## Verification

Verified on 2026-11-08 with pinned Lean 4.35.0-rc2:

- `lake build MonoidProduct.Jones.Rank MonoidProduct.Jones.RankIdeals
  MonoidProduct.Jones.RankChecks` passes (3,104 jobs), without new warnings.
- Fifteen permanent axiom guards pass and allow only `propext`,
  `Classical.choice`, and `Quot.sound`.
- The strict rank-loss proof and all rank-ideal/quotient regressions pass.
- No placeholders or new axioms occur in these modules.

Root exports and aggregate-check integration are complete. The full build
and export scan pass; see `FORMALIZATION_STATUS.md` for the current cumulative
verification. A separate audit of all 42 public rank theorems and constructors
finds only permitted standard axioms. The worker's original fifteen permanent
rank guards remain unchanged.
