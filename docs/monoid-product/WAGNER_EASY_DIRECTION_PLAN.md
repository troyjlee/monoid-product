# Lean plan for the easy direction of Wagner's theorem

Prepared on 2026-11-01 against `MonoidProduct` commit `756b53d`, Lean
`v4.35.0-rc2`, and pinned Mathlib commit
`065356127b1dc0016f66b7283ce0ce2c4055aa55`.

Prove that every finite graph satisfying the existing `IsPlanar` definition
has neither a `K₅` minor nor a `K₃,₃` minor, using the existing branch-set
definition of `IsMinor`. The central deliverable is that planarity is closed
under minors. The two forbidden graphs are already proved nonplanar.

This is an implementation plan. New names below are proposed declarations;
the missing closure theorems have not been implemented. The scope is the
forward implication, with the current definitions and dependency pins.

## Existing definitions and results

All project declarations below are in `MonoidProduct.Graph`.

| Existing API | Role in the proof |
| --- | --- |
| `RotationSystem`, `RotationSystem.face`, `RotationSystem.Face` in [Planar.lean](../../MonoidProduct/Graph/Planar.lean) | A rotation permutes darts within each vertex star; faces are all orbits of `rot * dartReverse G`. |
| `RotationSystem.IsSpherical`, `IsPlanar` in the same file | Every component with an edge satisfies `V_c + F_c = E_c + 2`; isolated vertices impose no condition. |
| `not_isPlanar_top_five` in [PlanarExamples.lean](../../MonoidProduct/Graph/PlanarExamples.lean) | Excludes `K₅` using the proved `3v - 6` edge bound. |
| `not_isPlanar_completeBipartite_three_three` in the same file | Excludes `K₃,₃` using the proved bipartite `2v - 4` bound. |
| `IsPlanar.of_iso`, `dartEquivOfIso` in [PlanarIso.lean](../../MonoidProduct/Graph/PlanarIso.lean) | Transport planarity and dart permutations across graph isomorphisms. |
| `IsConnectedSet`, `MinorModel`, `IsMinor`, `contractEdge` in [Minor.lean](../../MonoidProduct/Graph/Minor.lean) | The actual minor definition and the existing simple-graph contraction operation. |
| `MinorModel.ofContractEdge`, `IsMinor.trans` in the same file | Show that contractions are minors and compose models. A converse reduction of arbitrary models to contractions is still needed. |
| `IsMinorClosed`, `IsProperClass` in [Mader.lean](../../MonoidProduct/Graph/Mader.lean) | Optional class-level corollaries once closure is proved. |

There is currently no planarity closure theorem for edge deletion, subgraphs,
induced subgraphs, or contraction. The existing sparsity bounds do not supply
these missing results.

Use `[Finite V]` and `[Finite W]` on the new public closure theorems, with
`Fintype.ofFinite` and `classical` inside proofs as needed. Finiteness matters:
the definition uses `Set.ncard`, and its intended scope is finite graphs.

## Target API

The proposed signatures, in namespace `MonoidProduct.Graph`, are:

```lean
-- Same vertex type for H and G.
IsPlanar.mono {V : Type*} [Finite V] {H G : SimpleGraph V}
    (hG : IsPlanar G) (hHG : H ≤ G) : IsPlanar H

IsPlanar.induce {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsPlanar G) (s : Set V) : IsPlanar (G.induce s)

IsPlanar.contractEdge {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsPlanar G) {x y : V} (hxy : G.Adj x y) :
    IsPlanar (contractEdge G x y)

IsPlanar.of_injective {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsPlanar G) (f : H →g G) (hf : Function.Injective f) :
    IsPlanar H

IsPlanar.of_minor {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsPlanar G) (hHG : IsMinor H G) : IsPlanar H
```

Once `IsPlanar.of_minor` is available, the requested conclusions are:

```lean
theorem IsPlanar.not_isMinor_top_five
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsPlanar G) :
    ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G := by
  intro hM
  exact not_isPlanar_top_five (hG.of_minor hM)

theorem IsPlanar.not_isMinor_completeBipartite_three_three
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsPlanar G) :
    ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  intro hM
  exact not_isPlanar_completeBipartite_three_three (hG.of_minor hM)
```

Also expose `IsPlanar.wagner_easy` giving the conjunction. The class-level
corollaries are `IsMinorClosed (fun _ G => IsPlanar G)` and
`IsProperClass (fun _ G => IsPlanar G)`, the latter witnessed by `K₅`.

## 1. Permutation deletion and cycle counts

Proposed file: `MonoidProduct/Graph/RotationPermutation.lean`.

Define an internal orbit count
`cycleCount p := Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p))`.
Count fixed points as one-element cycles. Mathlib's `cycleFactorsFinset`
counts only nontrivial cycles, so its cardinality cannot replace this count.

For `p : Equiv.Perm D` and `a : D`, define `eraseOne p a` on
`{d // d ≠ a}` by bypassing `a` in its cycle. A concrete construction is to
first form `Equiv.swap a (p a) * p`, which fixes `a`, and then use
`Equiv.Perm.subtypePerm`. This avoids introducing a general first-return
construction. Define erasure of two distinct elements by applying this twice
and transporting to `{d // d ≠ a ∧ d ≠ b}`.

Prove these reusable facts before touching graph Euler equations:

1. The application formula: the successor is `p d`, unless that is the erased
   element, in which case it is the next surviving element.
2. For surviving elements, `SameCycle` after erasure is equivalent to
   `SameCycle` before erasure. Erasure only removes a cycle when that cycle
   has no surviving element.
3. Erasing one element lowers the orbit count by one exactly when it was a
   fixed point; otherwise it preserves the count.
4. For `a ≠ b`, right multiplication by `Equiv.swap a b` splits one cycle
   into two if `p.SameCycle a b`, and merges two cycles otherwise. Thus its
   orbit count changes by `+1` or `-1`, respectively.
5. Cycle counts and these operations respect conjugation by an equivalence.

The transposition lemma is a principal proof task. Prove the orbit
decomposition explicitly, using finite orbit lists or powers; handle
one-element cycles separately if using Mathlib's `toList` API. This provides
both the numerical result and the `SameCycle` facts needed for vertex stars.

Useful pinned APIs include `Equiv.Perm.sameCycle_subtypePerm`,
`Equiv.Perm.SameCycle.exists_nat_pow_eq`, `Equiv.permCongr`,
`Equiv.removeNone`, and the root-level `map_equiv_removeNone`.

## 2. Edge deletion and the Euler invariant

Proposed file: `MonoidProduct/Graph/RotationDeletion.lean`, importing the
permutation helpers and the existing planarity modules.

For `ρ : RotationSystem G`, let:

- `C` be the number of connected components, including isolated vertices;
- `I` be the number of isolated vertices;
- `F` be `Nat.card ρ.Face`;
- `F̂ = F + I` be the completed face count.

Use the integer invariant

\[
\Delta(\rho)=2C-|V|+|E|-\widehat F.
\]

Call this `RotationSystem.eulerDefect`. The main intermediate targets are
`eulerDefect_deleteEdge_le`, `eulerDefect_nonneg`, and
`isSpherical_iff_eulerDefect_eq_zero`, proved in that order.

Cast each count to `ℤ` before subtraction. The extra face for an isolated
vertex is internal bookkeeping; it does not change `RotationSystem.Face`
or `IsSpherical`. The completed count is a sum of component face counts,
with a contribution of one from each isolated component.

**Construct deletion first.** For a dart `a = (x,y)`, put `b = a.symm` and
`H = G.deleteEdges {a.edge}`. Its darts correspond to the darts of `G` other
than `a,b`. Erase `a,b` from `ρ.rot`, and transport the resulting permutation
to `H.Dart`. The surviving darts at each vertex remain one cycle, so this
gives `RotationSystem.deleteEdge ρ a`.

Write `r = ρ.rot`, `α = dartReverse G`, `f = r * α`, and
`τ = Equiv.swap a b`. Under the dart correspondence, prove the identity

\[
f_{\rm deleted}=\operatorname{erase}_{a,b}(f\tau).
\]

The multiplication order matters: in Lean, `(p * q) d = p (q d)`.
Erasing fixed points of `fτ` accounts exactly for endpoints that become
isolated. Consequently:

| Situation before deletion | Change in `C` | Change in `F̂` | Change in `Δ` |
| --- | ---: | ---: | ---: |
| The edge is a bridge | `+1` | `+1` | `0` |
| It is not a bridge, and `a,b` are in different face cycles | `0` | `-1` | `0` |
| It is not a bridge, and `a,b` are in the same face cycle | `0` | `+1` | `-2` |

Two graph facts need proofs alongside this table:

- Deleting an existing bridge increases the number of components by exactly
  one; deleting an existing nonbridge preserves it. Use the component map
  from the deleted graph to the original graph and count its fibers.
- A bridge's two darts belong to the same face cycle in every rotation.
  Otherwise follow the finite face orbit of `a` after its first dart: it
  returns from `y` to `x` without either dart of this edge, contradicting
  the bridge condition. Package face segments as walks to use Mathlib's
  bridge API.

Mathlib supplies [edge deletion identities](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/DeleteEdges.html)
and [bridge reachability lemmas](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Connectivity/Connected.html).
The pinned names checked locally include `deleteEdges_sdiff_eq_of_le`,
`isBridge_iff`, `reachable_deleteEdges_iff_exists_walk`, and
`Reachable.reachable_deleteEdges_of_not_isBridge`. Supply edge membership
explicitly where required: `IsBridge` itself does not assert membership in
the edge set in this Mathlib version.

**Derive the Euler inequality without assuming planarity.** The table proves
`Δ(deleteEdge ρ a) ≤ Δ(ρ)` for every rotation. Induct on the finite edge count:
the edgeless graph has `C = I = |V|` and `F = 0`, hence defect zero, and the
deletion inequality yields `0 ≤ Δ(ρ)` for every finite rotation system.
This argument uses no closure theorem and no topological genus theorem.

**Recover the componentwise definition.** Restrict a rotation to an entire
connected component by restricting to its invariant dart set. Rotation,
reversal, and face permutations all preserve this set. Apply the preceding
nonnegativity theorem to the induced component, and prove that the total
defect is the sum of these nonnegative component defects. Isolated
components have defect zero. For a component with an edge, its defect is
`2 - V_c + E_c - F_c`.

It follows that `ρ.IsSpherical ↔ Δ(ρ) = 0`. Prove this equivalence before
using a global count to infer sphericality: the nonnegative summands are
what justify the inference. The vertex and edge fiber-counting arguments
inside the existing `mul_ncard_edgeSet_add_le` provide reusable proof patterns.

Finally obtain sphericality of the deleted rotation from
`0 ≤ Δ(deleted) ≤ Δ(original) = 0`. Iterate single-edge deletion to prove
`IsPlanar.deleteEdges` and `IsPlanar.mono`.

For `IsPlanar.induce`, first delete edges with an endpoint outside the chosen
set. The remaining outside vertices are isolated. Restrict the rotation to
the chosen vertex set, which is now a union of whole components. This also
handles the empty set and any isolated vertices retained inside it.

Acceptance for this stage: the actual spherical witness survives deletion
of a cycle edge, deletion of a bridge, and deletion of the only edge of `K₂`.

## 3. Simple-graph contraction

Proposed file: `MonoidProduct/Graph/PlanarContraction.lean`, importing deletion
closure and `Minor.lean`.

First prove contraction closure under the extra hypothesis
`Disjoint (G.neighborSet x) (G.neighborSet y)`. This ensures that contracting
`xy` creates no duplicate edges. For the two darts `a = (x,y)`, `b = (y,x)`,
splice their distinct vertex cycles by forming `r * Equiv.swap a b`, then
erase `a,b`. Transport the surviving darts using the vertex map

```lean
q v := if h : v = y then ⟨x, hxy.ne⟩ else ⟨v, h⟩
-- q : V → {v // v ≠ y}
```

Prove that this is a bijection on surviving darts onto the darts of the
existing `contractEdge G x y`. Prove the vertex-star and face identities;
under this correspondence they are

\[
r_{\rm contracted}=\operatorname{erase}_{a,b}(r\tau),\qquad
f_{\rm contracted}=\operatorname{erase}_{a,b}(f).
\]

Vertex and edge counts both decrease by one, the component count is
unchanged, and `F̂` is unchanged. An entire face disappears only when the
contracted component is `K₂`; the new isolated vertex supplies the missing
unit in `F̂`. Thus the defect is unchanged, and the contracted rotation is
spherical whenever the original one was.
The existing `RotationSystem.face_ne` and `face_face_ne` help isolate this
exceptional two-dart face.

Remove the no-common-neighbor hypothesis by thinning the graph first. Set

\[
S=\{\{y,z\}:z\in N_G(x)\cap N_G(y)\},\qquad G_0=G-S.
\]

For each common neighbor retain `xz` and delete `yz`. Prove:

1. `G₀ ≤ G` and `G₀.Adj x y`;
2. `x,y` have no common neighbor in `G₀`;
3. `contractEdge G₀ x y = contractEdge G x y` as simple graphs on the same
   subtype `{v // v ≠ y}`.

Apply deletion closure, the restricted contraction theorem, and this equality.
This gives `IsPlanar.contractEdge` using only simple graphs throughout.

Acceptance for this stage: contract `K₂`, a leaf edge of a tree, an edge of
a cycle, and an edge of `K₄`. The `K₄` case exercises removal of duplicates.

## 4. Reduce branch-set models to contractions

Proposed file: `MonoidProduct/Graph/MinorContraction.lean`, importing
`Minor.lean` without a planarity dependency.

Given `m : MinorModel H G` and an edge `xy` whose endpoints lie in the same
branch set, construct a model of `H` in `contractEdge G x y` by replacing
each branch `B` by `q '' B`, with `q` as above. Call the construction
`MinorModel.contractEdge`. Prove:

- Images remain nonempty and connected.
- Different branch images remain disjoint: the only distinct vertices
  identified by `q` are `x,y`, and these belong to the same original branch.
- An edge witnessing adjacency between different branches survives as an
  edge after contraction.

The connectivity proof must allow a walk step to collapse to equality.
The map `q` is not a simple-graph homomorphism, since it collapses `xy`.
Add a lemma transporting connected sets under a map that sends adjacent
vertices to equal or adjacent vertices, proving it by induction on walks
in `restrictTo G B`. The existing `IsConnectedSet.image` for graph
homomorphisms is insufficient for this particular map.

Also prove that a connected branch containing two distinct vertices contains
an edge with both endpoints in the branch. Take the first edge of a nontrivial
walk supplied by `IsConnectedSet`.

Proposed file: `MonoidProduct/Graph/PlanarMinor.lean`, importing these model
lemmas, contraction closure, and `PlanarIso.lean`.

First establish `IsPlanar.of_injective`. For an injective homomorphism
`f : H →g G`, its image graph is a spanning subgraph of `G`. Apply
`IsPlanar.mono`, restrict to `Set.range f`, and transport along the resulting
isomorphism with `H`. Extra edges of `G` are removed in the image graph.

Now prove `IsPlanar.of_minor` by strong induction on `Nat.card V`, generalizing
over the ambient vertex type and graph so the induction hypothesis applies
to `{v // v ≠ y}`:

1. If every branch is a singleton, choose its representative. Disjointness
   makes the resulting map injective, and the adjacency witnesses make it
   a graph homomorphism. Apply `IsPlanar.of_injective`.
2. Otherwise choose an internal edge of a nonsingleton branch. Contract it,
   apply `IsPlanar.contractEdge`, push the model forward, and invoke the
   induction hypothesis. The ambient vertex count decreases strictly by one.

The singleton case also covers an empty target vertex type. Unused ambient
vertices and unwanted edges are handled by injective-image closure; there is
no need to choose a spanning tree in every branch or to formalize an entire
minor-sequence equivalence first.

## 5. Exclusions, exports, and verification

Proposed file: `MonoidProduct/Graph/Wagner.lean`, importing `PlanarMinor.lean`
and `PlanarExamples.lean`, with `Mader.lean` for the class-level corollaries.
Implement the two endpoint proofs displayed above and their conjunction.

Use `MonoidProduct/Graph/PlanarMinorAcceptance.lean` to pin the public
statements against the existing definitions. Include meaningful boundary
examples for the closure machinery:

- Edge deletion splitting a component into two components that both retain
  edges; deletion of a leaf edge; and deletion of an isolated `K₂` edge.
- Induced subgraphs on the empty vertex set and on a set containing isolated
  vertices.
- Contraction with common neighbors, and a model with at least one
  nonsingleton branch, extra ambient edges, and unused ambient vertices.
- Both requested exclusions with only `[Finite V]` and `IsPlanar G` as
  hypotheses; no connectedness or bipartiteness assumption on `G`.

Keep all existing definitions and edge-bound endpoints. Add the public modules
to [Graph.lean](../../MonoidProduct/Graph.lean) and axiom guards for the new
headline theorems to [MonoidProductChecks.lean](../../MonoidProductChecks.lean).
Update [PAPER_CORRESPONDENCE.md](PAPER_CORRESPONDENCE.md), the graph overview,
and the changelog when the results are implemented. In particular, update the
current statement that planarity has not been shown closed under subgraphs.
Do not extend the claim to the minor closure of fixed-genus or outerplanar
classes without separate proofs.

Build each new module as it is completed, then run the repository gates:

```sh
LEAN_NUM_THREADS=1 lake build
python3 scripts/export-monoid.py --check-only
```

Acceptance requires proofs from the existing definitions with no added axioms
or unfinished proofs. The permitted axioms are `propext`, `Classical.choice`,
and `Quot.sound`, as specified in [CONTRIBUTING.md](../../CONTRIBUTING.md).

The largest work items are the permutation split/merge theorem, component
counting under deletion, and the connection between total defect and the
componentwise spherical condition. The final forbidden-minor proofs are short
once that infrastructure and the branch-set reduction are complete.

## Planning checks

A temporary Lean file checked the endpoint compositions and the
class-level corollaries with minor closure supplied as an explicit hypothesis.
It also checked the listed API names against the pinned checkout. This verifies
the final composition, not the missing minor-closure theorem.

Finite computation checked the proposed surgery identities and count changes
on every labelled graph and every rotation on at most four vertices, plus
800 sampled rotations on five to eight vertices. All 925 rotations, 7,974
edge deletions, 1,466 contractions without common neighbors, and 7,974 thinning
identities passed. These are supplementary checks of the proposed formulas;
the Lean proof obligations above remain to be discharged.
