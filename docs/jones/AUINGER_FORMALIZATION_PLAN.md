# Lean formalization plan for Auinger generation

Prove `MonoidProduct.BlockTriangular.AuingerGeneration`: every finite aperiodic
monoid is a homomorphic image of a submonoid of a finite direct product of the
repository's concrete Jones monoids. Follow Auinger's proof through labelled
diagrams and wreath products with the two-state reset monoid. Prove the stronger
single-factor conclusion first:

```lean
-- Target signature, with the existing namespaces opened.
theorem exists_divides_jones (M : Type)
    [Monoid M] [Finite M] [IsAperiodicMonoid M] :
    ∃ n : ℕ, Divides M (Diagram n)
```

A product indexed by `PUnit` then gives exactly the existing `AuingerGeneration`
statement. The intended deliverable is a proof with only `propext`,
`Classical.choice`, and `Quot.sound`, and no remaining representation hypotheses.

## Source and proof outline

Source: K. Auinger, NSAC 2013 slides, local file
`/Users/troylee/TEX/POSET/auinger.pdf`, also available
[from the conference](https://dmistari.pmf.uns.ac.rs/nsac2013/slides/auinger.pdf).
Page numbers below count PDF pages from one, including incremental overlays.
The associated [journal paper](https://doi.org/10.1515/form.2011.146) is
*Forum Mathematicum* 26 (2014), 1–24.

The proof uses these statements, where `≺` denotes division and `L` is the
labelled product:

- Pages 20–25: `J_n × J_m` embeds in `J_(n+m)`, so finite products can be absorbed
  into a single Jones monoid.
- Pages 53–54: `S ≺ J_n` implies `S ≀ ([2], U₂) ≺ J_(5(n+2))`; iterate this
  operation and use the aperiodic Krohn–Rhodes theorem.
- Pages 63 and 71: multiplication follows paths in stacked diagrams, multiplying
  their labels in traversal order; traversing an arc backwards replaces its
  label by its involution. The illustrated label is `a * b * star c`.
- Page 77: `J_n L J_m` embeds in `J_((n+2)m)`, and
  `S ≺ T` implies `S ≀ ([2], U₂) ≺ T L J_5` when `T` has an involution.

The slides state the last two constructions but do not supply their endpoint
maps, the five-strand subsemigroup, or its quotient map. Reconstructing these
explicitly, or extracting them from the full paper, is a substantive first
milestone. Their exact definitions should be settled before implementing the
dependent proofs. The module design below is a proposed Lean realization.

The dependency chain is:

```text
existing aperiodic Krohn–Rhodes theorem
    M ≺ resetCascade k
                         labelled path multiplication
                         /                          \
                 five-strand reset gadget       Jones cabling
                         \                          /
                         S ≺ J_n ⇒ ResetWreath S ≺ J_(5(n+2))
                                      |
                         resetCascade (k+1) ≃ ResetWreath (resetCascade k)
                                      |
                         induction: resetCascade k ≺ J_(width k)
                                      |
                         M ≺ J_(width k)
                                      |
                         AuingerGeneration
```

## Existing Lean components to reuse

Paths in this table are relative to `MonoidProduct/`.

| Component | Existing declaration or module | Role |
| --- | --- | --- |
| Concrete Jones monoid | `Jones/Diagram.lean`, `StackMatching.lean`, `StackPlanarity.lean`, `StackAssociativity.lean` | Actual noncrossing boundary matchings, stack multiplication, unit, associativity, and finiteness |
| Alternating paths | `Jones/AlternatingMatching.lean` | Unique boundary partner in a finite graph of string and gluing edges |
| Reflection | `Jones/Flip.lean`: `Diagram.flip`, `flip_flip`, `flip_one`, `flip_paired_iff` | Geometric involution; the multiplication reversal lemma is still needed |
| Aperiodicity | `Jones/Aperiodic.lean`: `Diagram.isAperiodicMonoid` | The converse inclusion is already proved |
| Division | `Tropical/Block/RootClosure.lean`: `Divides`, `Divides.trans`, `of_injective`, `of_surjective` | `Divides S T` means a surjective unital homomorphism from a submonoid of `T` onto `S` |
| Reset cascades | `KrohnRhodes/Cascade.lean`: `IsCascadeMap`, `resetCascade` | Bit `i` is kept or reset according to the old bits below `i` |
| Transformation wreath products | `KrohnRhodes/Wreath.lean`: `wreath` | Existing composition convention and transformation representation |
| Aperiodic decomposition | `KrohnRhodes/Main.lean`: `krohnRhodes_aperiodic` | `∃ k, Divides M (resetCascade k)` |
| Reduction to cascades | `Tropical/Block/RootAuinger.lean`: `auingerGeneration_iff_resetCascadeJones` | Existing connection to the requested endpoint |
| One-bit base case | `divides_resetCascade_one_jones` in `RootAuinger.lean` | `Divides (resetCascade 1) (Diagram 3)` |

The general cascade-to-Jones division remains unproved. `AuingerGeneration` and
`ResetCascadeJones` are presently propositions naming the missing result.

## Milestone 1 Resolve conventions and concrete constructions

Write down the five-strand gadget as actual pairings of ten boundary points,
with a label on each oriented arc. Specify its admissible elements or generators,
its closure invariant, the decoder to the reset wreath product, and lifts of
every pair of coefficient labels and reset choice. Closure may require more
than three underlying diagrams; do not assume the three reset choices alone
form the whole gadget.

For cabling, specify how a labelled arc becomes a bundle of `n+2` strands, how
the `J_n` label is inserted, which extra strands recover the outer pairing, and
how the inserted diagram is recovered. Draw or enumerate the cup, cap, through
arc, and reversed-orientation cases. These are the data needed for a proof of
injectivity and multiplication preservation.

Resolve two convention issues explicitly:

1. **Action order.** The slides use transformations acting on the right. The
   repository uses `Function.End` multiplication `f * g = f ∘ g`. With this
   convention the two constant maps satisfy `c_a * c_b = c_a`. A right-action
   convention gives the opposite multiplication. Keep an explicit conversion
   through opposite monoids; do not silently identify these reset monoids.
2. **Identity preservation.** Determine whether each concrete embedding sends
   identity to the ambient identity or to a local idempotent. An injective
   `MulHom` suffices for division after adjoining the ambient identity to its
   image and extending the inverse decoder to send that identity to `1`.
   Prove this adapter if needed; the final result must use the existing unital
   `Divides`, without weakening its definition.

Acceptance: explicit endpoint and label formulae for the two constructions,
and a declared multiplication convention for every map. The two assertions on
page 77 must become proofs of these formulae, rather than fields of an assumed
representation structure.

## Milestone 2 Reflection and the reset wreath interface

Suggested modules: `Jones/FlipMul.lean`, `KrohnRhodes/ResetWreath.lean`, and
small division adapters in a new algebra helper module.

Prove

```lean
theorem flip_mul (d e : Diagram n) : (d * e).flip = e.flip * d.flip
```

by reflecting the three-row stack. Together with the existing involution laws,
this supplies Mathlib's `StarMul (Diagram n)` and a multiplicative equivalence
between `Diagram n` and its opposite. Use `StarMul`; it already packages an
involutive, multiplication-reversing operation.

Define a reset monoid `Reset` on `Bool` with exactly the identity and the two
constant maps. Define `ResetWreath S` for an arbitrary monoid `S`, with carrier
`(Bool → S) × Reset` and the repository's left-action multiplication:

```text
(a, t) * (b, u) = (fun y => a (u y) * b y, t ∘ u).
```

Prove its monoid laws and finiteness. Relate its transformation realization to
the existing `KrohnRhodes.wreath`. Prove that coefficient homomorphisms induce
wreath homomorphisms, preserving injections and surjections, and consequently

```lean
-- Proposed interface.
theorem resetWreath_divides_mono (h : Divides S T) :
    Divides (ResetWreath S) (ResetWreath T)
```

For the diagram construction, a right-action version can be defined using
opposites: `RightResetWreath S ≃* (ResetWreath Sᵐᵒᵖ)ᵐᵒᵖ`.
Prove the conversion and preservation of division under opposites once.

Split off the **lowest** bit of a cascade, since all other bits may depend on
it. Conditioning the remaining bits on its old value gives the equivalence

```lean
def resetCascade_succ_equiv (k : ℕ) :
    resetCascade (k + 1) ≃* ResetWreath (resetCascade k)
```

Prove both reconstruction and multiplication preservation; the latter uses
`a (u y) * b y`, rather than `a y * b (t y)`.

Acceptance: the zero-bit cascade is trivial; the one-bit cascade has three
elements; the two-bit cascade has 27 elements, including a non-idempotent
element. The existing regression modules cover the zero-bit and one-bit cases;
the KR audit's `Count.lean.txt` checks the two-bit enumeration. Promote the
relevant two-bit checks to permanent regressions for the new equivalence.

## Milestone 3 Labelled paths and multiplication

Suggested modules: `Jones/Labelled/Basic.lean`, `Paths.lean`, and `Stack.lean`.

Represent an oriented arc label at both endpoints, with the reverse label
determined by involution. This avoids quotienting by choices of orientation:

```lean
structure LabelledJones (S : Type) [Star S] (m : ℕ) where
  diagram : Diagram m
  label : Fin (2 * m) → S
  label_mate : ∀ v, label (diagram.mate v) = star (label v)
```

Use `[Monoid S] [StarMul S]` for multiplication and the monoid instance. Prove
extensionality and finiteness when `S` is finite. The underlying diagram of a
product is the existing concrete stack of its two diagrams.

For each outer endpoint, follow the unique path through the doubled boundary,
alternating string edges and gluing edges, and stop at the other outer
endpoint. String traversal contributes its oriented label; gluing contributes
`1`. Prove termination, agreement with `Diagram.stackMate`, and that reversing
the path reverses the label word and applies `star` to each factor.

**Use paths without backtracking, not arbitrary witnesses of `Relation.EqvGen`.**
An involution is not an inverse: `a * star a` need not be `1`. Arbitrary walks
with the same endpoints can therefore have different label products. Existing
connectivity lemmas recover the endpoints, but do not by themselves recover
the ordered labels. Expose or extend the existing alternating-path machinery
to obtain a canonical finite trace.

Prove multiplication associativity by comparing both bracketings with the
same path in a stack of three diagrams. Collapsing a subpath replaces its word
by its product; associativity of `S` preserves the total product. Show separately
that closed internal components cannot later reach the boundary and may be
discarded, including components carrying nonidentity labels. Prove the two
unit laws and the endpoint reversal law of the resulting product.

Acceptance: a `Monoid (LabelledJones S m)` built from actual labelled stacking,
with tests for cups, caps, multiple reversals, and internal loops. Recover the
slide's `a * b * star c` computation using noncommuting labels.

## Milestone 4 Expand labelled Jones diagrams into ordinary diagrams

Suggested module: `Jones/Labelled/Cabling.lean`.

Construct the endpoint map from Milestone 1 for

```text
LabelledJones (Diagram n) m  →  Diagram ((n + 2) * m).
```

Prove that its pairing has no fixed points, is involutive, and is noncrossing.
Prove that reflection of an inserted label implements the required involution.
Prove multiplication preservation by matching expanded paths with labelled
paths. Finally decode both the outer matching and each inner diagram to prove
injectivity. Connectivity alone is insufficient for the last step: distinct
labels must remain distinguishable.

Package the map as a `MonoidHom` if it preserves identity; otherwise use the
`MulHom` division adapter. The essential output is

```lean
-- Proposed interface; m = 5 is sufficient for the main theorem.
theorem labelledJones_divides_jones (n m : ℕ) :
    Divides (LabelledJones (Diagram n) m) (Diagram ((n + 2) * m))
```

The construction should be parameterized by `m`. Delivering its proof for
`m = 5` is enough to unblock Auinger generation; the general theorem need not
delay that endpoint. Check zero widths, identity labels, asymmetric labels,
and products that erase closed components.

## Milestone 5 The five-strand reset gadget

Suggested module: `Jones/Auinger/ResetGadget.lean`.

Implement the explicit submonoid or subsemigroup from Milestone 1 inside
`LabelledJones T 5`, for an involutory monoid `T`. Construct a decoder onto
`RightResetWreath T`. Prove membership of the selected generators, closure of
the admissibility invariant, independence of the decoder from a word
representation, multiplicativity, and surjectivity. A surjectivity witness must
represent arbitrary coefficient values in both reset states.

This is a **division** construction: a many-to-one quotient is permitted.
Do not replace the required quotient by an unsubstantiated embedding. Its
proposed public interface is

```lean
theorem rightResetWreath_divides_labelled
    (T : Type) [Monoid T] [StarMul T] [Finite T] :
    Divides (RightResetWreath T) (LabelledJones T 5)
```

Small enumerations of the 42 unlabelled `J_5` shapes can help check the proposed
gadget. The proof of the label equations must work for arbitrary `T`, including
noncommutative labels and a nontrivial involution. A check with trivial labels
does not establish that proof.

For `S ≺ T`, first use functoriality of the reset wreath construction, then
the gadget for `T`. **Do not require the submonoid witnessing `S ≺ T` to be
closed under involution.** Such closure is absent from ordinary division and
is unnecessary with this factorization.

Milestones 4 and 5 contain the central mathematical work omitted from the
slides. Their concrete definitions and proofs are the main uncertainty in the
implementation effort.

## Milestone 6 Close the wreath step and induct on cascades

Suggested modules: `Jones/Auinger/WreathStep.lean`, `Cascade.lean`, and
`Main.lean`.

Combine coefficient division, the reset gadget, and cabling to obtain the
right-action statement of page 77. To obtain the left-action statement for
the repository, apply the right-action result to `Sᵐᵒᵖ`, take opposites, and
use the reflection equivalence `J_nᵐᵒᵖ ≃* J_n`. This preserves the width bound
and never assumes `S ≃* Sᵐᵒᵖ`.

The resulting public interface should be

```lean
theorem resetWreath_divides_jones
    {S : Type} [Monoid S] [Finite S] {n : ℕ}
    (h : Divides S (Diagram n)) :
    Divides (ResetWreath S) (Diagram (5 * (n + 2)))
```

Use `resetCascade_succ_equiv` to specialize this to

```text
resetCascade k ≺ J_n  ⇒  resetCascade (k+1) ≺ J_(5(n+2)).
```

Induction now gives a single Jones divisor for every cascade. Use the existing
one-bit base case for the sharper explicit widths

```text
width 0 = 0
width 1 = 3
width (k+2) = 5 * (width (k+1) + 2).
```

Thus the first positive widths are `3, 25, 135, 685`. These are bounds in the
number of cascade bits. A bound in `Nat.card M` additionally needs quantitative
control of the existing Krohn–Rhodes decomposition; it does not follow from
its current existential statement alone.

Compose `M ≺ resetCascade k` from `krohnRhodes_aperiodic` with the cascade
division to prove `exists_divides_jones`. Use a singleton product to prove a
new theorem whose type is the existing `AuingerGeneration`. Also discharge
`ResetCascadeJones` and retain its established equivalence.

As an optional later lemma, horizontal juxtaposition gives
`Diagram n × Diagram m →* Diagram (n+m)` injectively and absorbs any finite
product. This is useful for reproducing the pseudovariety presentation on
pages 20–25, but is not required for the singleton-product endpoint above.

## Implementation order and completion checks

1. Settle the concrete gadget, cabling, action order, and identity behaviour.
2. Prove reflection under multiplication, opposite-division adapters, reset
   wreath functoriality, and the cascade successor equivalence.
3. Prove labelled path evaluation and labelled stacking laws.
4. Prove cabling and the reset-gadget quotient against those laws.
5. Prove the wreath step, cascade induction, and the existing generation
   statement; connect the new theorems to the existing conditional consumers.

Keep new algebra modules in `MonoidProduct.*`. Reuse the existing `Divides`
and `Diagram` definitions; reorganizing their current import hierarchy is
not a prerequisite. Update the root imports, axiom guards,
`docs/monoid-product/PAPER_CORRESPONDENCE.md`, and Jones status documentation
as each milestone actually lands.

The final assembly was checked separately on 2026-11-16 with the pinned
Lean 4.35.0-rc2. In a scratch file, induction from an explicitly supplied
cascade extension lemma, composition with `krohnRhodes_aperiodic`, and the
`PUnit` product adapter prove the following conditional interface:

```lean
theorem generation_of_step
    (step : ∀ k n : ℕ, Divides (resetCascade k) (Diagram n) →
      Divides (resetCascade (k + 1)) (Diagram (5 * (n + 2)))) :
    AuingerGeneration
```

Its axiom output is exactly `propext`, `Classical.choice`, and `Quot.sound`.
This verifies the final integration; the supplied `step` remains the result
to construct through the milestones above.

Meaningful regressions should detect reversed multiplication, cancellation of
backtracking labels, loss of asymmetric labels under cabling, wrongly retained
internal loops, and a decoder that misses one of the two coefficient values.
Use concrete noncommuting Jones diagrams as labels as well as trivial labels.
Check the zero-bit and one-bit cases and one two-bit division produced by the
inductive construction.

For the final proof, run the affected module builds and the repository checks:

```sh
LEAN_NUM_THREADS=1 lake build MonoidProduct MonoidProductChecks
python3 scripts/export-monoid.py --check-only
git diff --check
```

Inspect the elaborated types and `#print axioms` of the final generation,
cabling, gadget, and wreath-step theorems. Completion requires an inhabitant of
the existing `AuingerGeneration`, with no `sorry`, new axioms, or residual
gadget/cabling assumptions. Proving Auinger generation removes that input
from its downstream applications; the separate `JonesSqrtBound` input still
requires the Jones quantum algorithm.
