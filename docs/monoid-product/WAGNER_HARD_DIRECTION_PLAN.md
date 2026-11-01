# Lean plan for the hard direction of Wagner's theorem

Prepared on 2026-11-01 against source commit `756b53d`, Lean `v4.35.0-rc2`,
and pinned Mathlib commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

Prove that a finite simple graph with neither a `K₅` minor nor a `K₃,₃` minor
has a spherical rotation system in the project's existing sense. Combine
this with the easy direction to obtain the full finite Wagner equivalence.

The [easy-direction development](WAGNER_EASY_DIRECTION_PLAN.md) is assumed
complete for purposes of this plan, as requested. Its implementation is
underway; references to its proposed declaration names below are interface
requirements, to be matched to the completed implementation. This plan adds
the converse and its prerequisites, without changing `IsPlanar` or `IsMinor`.

The mathematical reference is Christian Doczkal's
[A Variant of Wagner's Theorem Based on Combinatorial Hypermaps](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2021.17)
(ITP 2021). The relevant results are Proposition 7 and Theorem 8 for the
induction, Theorem 11 for contractible edges, Lemma 12 for cyclic attachments,
and Theorem 25 and Lemmas 28–30 for embedding operations. Its
[formal development](https://github.com/rocq-community/graph-theory) supplies
a proof reference. The Lean interfaces and permutation constructions below
are proposed adaptations to this repository, not a claim that the Coq code
can be imported. In particular, use the project's exact simple-graph darts
and its treatment of isolated vertices.

## Deliverables and assumed foundation

All proposed project names are in namespace `MonoidProduct.Graph`.
The public targets are:

```lean
-- Proposed declaration signatures.
wagner_hard {V : Type*} [Finite V] {G : SimpleGraph V}
    (h5 : ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G)
    (h33 : ¬ IsMinor
      (completeBipartiteGraph (Fin 3) (Fin 3)) G) :
    IsPlanar G

wagner_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsPlanar G ↔
      ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G ∧
      ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G
```

The conclusion must cover empty graphs, isolated vertices, and disconnected
graphs. The public hypotheses require finiteness, with no connectivity or
decidability assumptions. Use classical choices and local `Fintype.ofFinite`
instances inside proofs. An efficient embedding algorithm, subdivisions,
and equivalence with drawings in the real plane are outside this deliverable.

The following foundation is supplied by the easy direction or existing code:

| Interface | Use here |
| --- | --- |
| `IsPlanar.mono`, `.induce`, `.of_injective`, `.of_iso` | Small graphs, restrictions, and changes of vertex labels. |
| `IsPlanar.contractEdge`, `.of_minor` | Available closure results; contraction is also used to construct an edge gluing. |
| `IsPlanar.wagner_easy` | The forward implication in the final equivalence. |
| Dart erasure, transposition split/merge, and cycle-count lemmas | Construct and count the new rotations and their faces. |
| Concrete rotation deletion and transport under isomorphism | Track a particular face through a construction. Existence of some planar rotation alone is insufficient here. |
| `RotationSystem.eulerDefect`, nonnegativity, and sphericality iff defect zero | Certify the new rotations by exact count changes. |
| `MinorModel`, `IsMinor.trans`, `isMinor_induce`, `isMinor_contractEdge` | Transfer excluded-minor hypotheses and build obstruction witnesses. |
| `isPlanar_top_four` | Every graph with at most four vertices is planar, by an injective homomorphism into `K₄`. |

For a rotation `ρ`, retain the easy direction's integer invariant

\[
\Delta(\rho)=2C-|V|+|E|-(F+I),
\]

where `C` counts all components, `F` counts dart-face orbits, and `I` counts
isolated vertices. Use the proved componentwise equivalence with
`ρ.IsSpherical`; do not replace the definition with an unproved global Euler
condition. If useful witness-level helpers are private in the completed easy
direction, expose or wrap those helpers rather than rebuilding its proofs.

## Implementation sequence

These are proposed new files under `MonoidProduct/Graph/`.

| Stage | Files | Completion criterion |
| --- | --- | --- |
| 1 | `WagnerConnectivity.lean`, `CycleArcs.lean` | A graph-level connectivity predicate, proper separations, and usable cyclic intervals. |
| 2 | `RotationFaces.lean` | Simple face boundaries for 2-connected graphs; vertex deletion produces a specified neighbor-containing face. |
| 3 | `RotationInsert.lean` | Insert a leaf, a chord, and a new vertex adjacent to selected face vertices, retaining a specified boundary interval. |
| 4 | `WagnerObstructions.lean` | Explicit branch-set models from bad cyclic attachment patterns, and the resulting interval lemma. |
| 5 | `WagnerContractible.lean` | A 3-connected graph on at least five vertices has an edge with a 3-connected contraction. |
| 6 | `PlanarGlue.lean` | Combine embeddings across separators of size zero, one, and two. |
| 7 | `WagnerConverse.lean` | The 3-connected converse, then the unrestricted finite converse. |
| 8 | `WagnerAcceptance.lean` and existing export files | Exact equivalence, boundary examples, axiom checks, and documentation. |

Stages 2 and 3 are the first substantial milestones: complete their precise
face statements before assembling the main induction. Stages 4 and 5 use
graph and list arguments without assuming planarity. Stage 6 uses the marked
face operations from Stages 2–3 and contraction closure from the easy direction.

Keep helper imports below the `Wagner.lean` umbrella. In particular,
`WagnerConverse.lean` should import the needed easy-direction modules directly,
not `Wagner.lean`; the latter can import the converse and assemble `wagner_iff`
without an import cycle.

## Stage 1: Connectivity, separations, and cyclic intervals

Introduce a proposition on `SimpleGraph`, with the convention already used
by the Boolean `isVertexConnected` in
[VertexReadouts.lean](../../MonoidProduct/Graph/VertexReadouts.lean):

```lean
def IsKConnected {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Nat.card V ∧
    ∀ S : Finset V, S.card < k →
      (G.induce {v | v ∉ S}).Connected
```

Prove the adapter
`isVertexConnected k S = true ↔ IsKConnected (toGraph S) k`.
Do not route the structural proofs through edge-set certificates or Boolean
outputs. Under `[Finite V]`, establish monotonicity in `k`, the minimum-degree
bound, and the fact that deleting one vertex of a 3-connected graph leaves
a 2-connected graph. Record the isomorphisms for successive vertex deletions
so nested subtypes do not spread through later proofs.

Represent a proper separation by sets `A,B` with:

- `A ∪ B = Set.univ`;
- no edge between `A \ B` and `B \ A`;
- both `A \ B` and `B \ A` nonempty.

The separator is `A ∩ B`. The no-edge condition is on the exclusive parts;
it must allow edges incident with separator vertices. A minimum-cardinality
vertex separator yields such a separation by taking one component of its
complement on one side and all remaining components on the other. Prove
that every vertex of this separator has a neighbor in every complementary
component. Also prove the strict cardinality bounds `Nat.card A < Nat.card V`
and `Nat.card B < Nat.card V`.

For a two-vertex minimum separator `{x,y}`, prove both marker-edge minor
statements:

```text
IsMinor ((G ⊔ SimpleGraph.edge x y).induce A) G
IsMinor ((G ⊔ SimpleGraph.edge x y).induce B) G
```

For the first model, choose a complementary component `D ⊆ B \ A`.
Use `{x} ∪ D` as the branch of `x`, and singleton branches for every other
vertex of `A`. Connectedness of `D` and its neighbors at both `x,y` give
the connected branch and the marker-edge witness. This works even when
`xy` was absent. Use the symmetric construction for the other side.
Only these augmented sides are asserted to be minors; the whole graph
`G ⊔ edge x y` need not be a minor of `G`.

For cyclic intervals, use duplicate-free lists with wraparound adjacency.
The existing `List.next` and permutation `toList` APIs are suitable starting
points. Define a half-open interval `arc C a b`, including `a` and excluding
`b`, and `closedArc C a b` by adding `b`. For distinct endpoints on `C`, prove
nonemptiness, endpoint membership, connectedness of the induced arc, and
partition/disjointness for successive marked vertices. Prove invariance under
cyclic shifts. These endpoint conventions will be used in actual minor models.

An internal abbreviation for the conjunction of the two exclusions is useful.
Its inheritance under `IsMinor` follows from transitivity, independently of
any theorem about planarity. Keep the public Wagner statements explicit.

## Stage 2: Face boundaries and vertex deletion

Define `RotationSystem.Face.vertices f` as the vertices that occur as tails
of darts representing `f`. Enumerate an anchored face by
`ρ.face.toList d`. This list has distinct darts; `ρ.face_ne` rules out the
fixed-point case in which Mathlib's `toList` would be empty. Its image under
`Dart.fst` is the face's cyclic vertex walk, which need not initially have
distinct vertices.

The main structural target is:

```lean
-- Proposed signature, with {V}, [Finite V], and {G} in scope.
RotationSystem.fst_injective_on_face
    (ρ : RotationSystem G) (hρ : ρ.IsSpherical)
    (hG : IsKConnected G 2) {d e : G.Dart}
    (hface : ρ.face.SameCycle d e) (hfst : d.fst = e.fst) :
    d = e
```

Use vertex splitting to prove it directly from the Euler invariant:

1. Suppose distinct darts `a,b` have tail `z` and belong to the same face.
   Write `r = ρ.rot`, `f = ρ.face`, and `τ = Equiv.swap a b`.
2. Set `r' = τ * r`, using **left** multiplication. This splits the old
   rotation cycle at `z` into two nonempty cycles. Since `f = r * α`, the
   new face permutation on the same dart labels is `f' = τ * f`, which also
   splits a cycle into two.
3. Realize `r'` as a rotation of a simple graph obtained by splitting `z`
   into two vertices. Assign each former neighbor of `z` to the half
   containing its outgoing dart. There is no edge between the two halves.
   Establish a dart equivalence explicitly; no edge is lost or duplicated.
4. The graph with `z` removed is connected, and each new half has a neighbor
   in it. Thus the split graph is connected. Its changes are `V + 1`,
   unchanged `E`, and `F + 1`, with no isolated vertices.
5. Its defect is therefore `Δ(ρ) - 2 = -2`, contradicting the easy-direction
   nonnegativity theorem for every finite rotation system.

Deduce that every face of a 2-connected spherical rotation is a simple
cycle. This argument is the proposed replacement for a general combinatorial
Jordan-curve development. The graph realization in step 3 is part of the
proof obligation, not just a permutation-count assertion.

Next prove a vertex-deletion theorem retaining a face witness:

```text
Given ρ : RotationSystem G, ρ.IsSpherical, IsKConnected G 2, and z : V,
produce σ : RotationSystem (G.induce {v | v ≠ z}) with σ.IsSpherical,
and f : σ.Face such that every original neighbor of z belongs to f.vertices.
```

Use the concrete deletion construction from the easy direction. At a surviving
vertex only the dart to `z`, if present, is removed from its star. Prove the
resulting application formula by skipping that dart in `ρ.rot`; this also
identifies the chosen construction with the existing spherical restriction.

For an outgoing dart `a` at `z`, `f(a)` survives deletion: its tail is a
neighbor of `z`, whose degree was at least two. The old face containing `a`
has exactly two darts incident with `z`, namely `a` and `α(r⁻¹(a))`.
Following its surviving segment proves that `f(a)` and `f(r⁻¹(a))` lie in
the same new face. Iterate around the one rotation cycle at `z` to put all
neighbors in a single new face.

The deletion theorem needs only 2-connectivity of the original graph. Its
output face can repeat vertices. Later, 3-connectivity of the contracted
graph ensures its vertex-deleted graph is itself 2-connected, allowing the
simple-face theorem to be applied to that output.

## Stage 3: Insertions with explicit face boundaries

Define a partial apex operation `attachVertex G A` on `Option V`, with

```text
none adjacent to some v  iff  v ∈ A
some u adjacent to some v  iff  G.Adj u v
```

The existing `apex` implementation in
[Outerplanar.lean](../../MonoidProduct/Graph/Outerplanar.lean) supplies the
representation pattern. Keep the existing `apex` API intact.

Build two elementary witness-level operations:

- **Leaf insertion at a chosen face corner.** Add a new vertex adjacent to
  that corner's vertex. The chosen boundary acquires the excursion
  `u, new, u`. Vertex and edge counts each increase by one; the face count
  is unchanged.
- **Chord insertion between chosen corners of one face.** Require distinct,
  currently nonadjacent endpoints. Insert the two new darts into the
  specified vertex stars. A boundary written cyclically as
  `[u] ++ P ++ [v] ++ Q` splits into `[v,u] ++ P` and `[u,v] ++ Q`.
  Edge and face counts each increase by one.

In each case prove both sphericality and the indicated face transformation.
Use dart corners, not just vertex membership. Intermediate faces after leaf
insertion repeat a vertex, so the chord primitive must work for arbitrary
face walks. Requiring simple face boundaries at every intermediate step would
make the construction unusable.

The principal insertion contract is a fan with a retained boundary interval:

```text
Input: a spherical rotation with a simple face cycle C;
       A ⊆ vertices(C), with at least two elements;
       distinct p,q ∈ A consecutive in A around C.
Output: a spherical rotation of attachVertex G A with a face whose cyclic
        vertex list is [none] ++ map some (closedArc C p q).
```

Equality of cyclic lists can be expressed up to `List.IsRotated`. The whole
closed interval must survive in the output statement; mere planarity of the
augmented graph will not suffice for the second insertion in the main proof.

Construct the fan by adding the leaf at `p`, then adding edges from the new
vertex to the other members of `A` in cyclic order, starting with `q`.
After the first chord, retain the face along `closedArc C p q`; continue
inserting into the other face. Keep enough of the chord operation's orbit
description to show that the retained face is unchanged. For `k = |A|`,
the total changes are `V + 1`, `E + k`, and `F + k - 1`.

Also expose an unmarked corollary: a new vertex can be joined to any set of
at least two distinct vertices of a simple face. The main proof uses the
marked theorem for its first new vertex and this corollary for its second.

## Stage 4: Explicit obstruction models and the interval lemma

Work in an arbitrary graph with an edge `xy` and a simple cycle `C` avoiding
`x,y`. Put `X = N(x) ∩ vertices(C)` and `Y = N(y) ∩ vertices(C)`.
No rotation system is needed in this stage.

Implement the following branch-set constructors using `MinorModel`:

| Configuration on the cycle | Branch sets |
| --- | --- |
| Three common attachments `u,v,w` in cyclic order | A `K₅` model with branches `{x}`, `{y}`, `arc C u v`, `arc C v w`, `arc C w u`. |
| Four distinct attachments in order `x₁,y₁,x₂,y₂`, with `xᵢ ∈ X`, `yᵢ ∈ Y` | A `K₃,₃` model with left branches `{x}`, `arc C y₁ x₂`, `arc C y₂ x₁`, and right branches `{y}`, `arc C x₁ y₁`, `arc C x₂ y₂`. |

Prove the models' connectivity, disjointness, and cross-edge witnesses
from the interval API. Instantiate the project's exact vertex types `Fin 5`
and `Fin 3 ⊕ Fin 3`. Extra edges between branches cause no difficulty for
the existing minor definition.

The two exclusions now give an interval lemma: if both `X` and `Y` have at
least two elements, there are consecutive distinct `p,q ∈ X` with
`Y ⊆ closedArc C p q`. A useful purely cyclic intermediate statement has
the hypotheses `|X ∩ Y| ≤ 2` and absence of four distinct alternating
attachments; prove it by partitioning `C` at the vertices in `X`.

Include the case `Y ⊆ X` explicitly. The sets can overlap at one or both
endpoints of the selected interval, and the case `|X| = 2` is essential.
All claims about common neighbors concern attachments on this particular
cycle; excluding `K₅` does not globally bound the number of common neighbors
of an edge by two.

## Stage 5: A contractible edge in a 3-connected graph

The proposed structural endpoint is:

```text
exists_contractEdge_isKConnected_three
  (hG : IsKConnected G 3) (hV : 5 ≤ Nat.card V) :
  ∃ x y, G.Adj x y ∧ IsKConnected (contractEdge G x y) 3
```

It has no planarity or excluded-minor hypothesis. Prove it using the finite
separator API, without adding a general Menger theorem as a prerequisite.

First show that contracting any edge leaves a 2-connected graph. If a
contraction fails to be 3-connected, a two-vertex separator must contain
the merged vertex; lift it to a three-vertex separator `{x,y,z}` in `G`.

For the existence proof, assume every edge is bad. Among all triples arising
this way and all components after deleting the triple, choose a component
`D` of maximum cardinality. Choose an edge from the third separator vertex
to a different component, and apply the bad-edge hypothesis again. The
minimum-separator neighbor property and the absence of two-vertex separators
show that `(D ∪ {x,y})` with at most one vertex removed lies in a component
for the new triple. Its cardinality is strictly larger than `D`, a
contradiction.

Package the component containment and cardinality arguments as separate
lemmas. Use the existing `contractEdge` definition throughout, including
its simplification of common neighbors. Record
`Nat.card {v // v ≠ y} + 1 = Nat.card V` for subsequent induction steps.

## Stage 6: Gluing rotations across small separators

Prove disjoint union closure by combining the dart permutations. The
componentwise spherical condition handles isolated vertices directly.

For a one-vertex gluing, start with disjoint tagged copies of the two graphs.
When the identified vertex has darts on both sides, select one outgoing dart
on each side and left-multiply the disjoint rotation by their transposition.
This merges both vertex cycles and the two chosen face cycles. Identify the
two vertex labels, and verify the new graph's dart equivalence. With both
selected stars nonempty, `V`, `C`, and `F` each decrease by one, preserving
the defect. Treat an empty selected star by the direct isolated-vertex case.

Expose a marked version of this gluing: the new face contains the images
of both chosen old faces. This provides a particularly useful reduction of
edge gluing to operations already available:

1. In two disjoint graph copies containing distinguished edges `x₁y₁` and
   `x₂y₂`, glue `x₁` to `x₂`, choosing the faces containing those darts.
2. The merged face contains the still-distinct vertices `y₁,y₂`. There is
   no edge between these vertices, since they came from different copies.
3. Insert the chord `y₁y₂` using Stage 3.
4. Apply the easy direction's `IsPlanar.contractEdge` to this new edge.
   Prove that the result is isomorphic to the desired gluing along `xy`.
   The two copies of `xy` become one simple edge under contraction.

This construction handles a distinguished edge that is a bridge and does
not require a multigraph embedding representation. The intermediate face
may repeat the glued vertex, which is another reason the chord primitive
must use general dart corners.

Export separation-facing lemmas: planarity of `G.induce A` and `G.induce B`
implies planarity of `G` when the intersection is empty, a singleton, or
the endpoints of an edge of `G`. These statements must include the proper
separation/cover conditions from Stage 1. The two-vertex case with no existing
edge will be handled in the main proof by adding the marker edge first.

## Stage 7: Assemble the two inductions

First prove a convenience lemma that every graph with at most four vertices
is planar. Choose an embedding of its vertex type into `Fin 4`, regard it
as an injective homomorphism into the complete graph, and use
`isPlanar_top_four` with `IsPlanar.of_injective`.

### The 3-connected converse

Prove `wagner_threeConnected` by strong induction on the number of vertices,
generalizing over the ambient finite vertex type and graph.

1. Use the small-graph lemma for at most four vertices. Otherwise obtain
   `xy` from Stage 5. Put `K = contractEdge G x y`.
2. `K` inherits both minor exclusions by `isMinor_contractEdge` and
   transitivity. Its vertex count is smaller, and it is 3-connected, so
   the induction hypothesis supplies a spherical rotation of `K`.
3. Remove its merged vertex `x̄`. Stage 2 supplies a specified face containing
   all its neighbors. The remaining graph is 2-connected, so that face has
   a simple cyclic boundary.
4. Prove and use the isomorphism
   `K - x̄ ≃g G.induce {v | v ≠ x ∧ v ≠ y}`. Call this latter graph `H`.
   Its vertex type is `U := {v : V // v ≠ x ∧ v ≠ y}`. Transport the
   rotation and the face witness to this canonical vertex type.
5. Let `X,Y : Set U` be the original neighbors of `x,y`, respectively.
   They lie on the chosen cycle. Each has at least two vertices, by the
   minimum-degree-three lemma for `G` and the fact that `xy` is an edge.
6. Lift the boundary cycle into `G` and apply Stage 4. Obtain consecutive
   `p,q ∈ X` with `Y ⊆ closedArc C p q`.
7. Apply the marked fan insertion with attachment set `X`. The new face
   contains the new vertex and the entire interval containing `Y`.
   Apply the unmarked insertion theorem to the attachment set consisting
   of that new vertex together with the lifted copy of `Y`.
8. The resulting graph is
   `attachVertex (attachVertex H X) ({none} ∪ some '' Y)`.
   Give an explicit isomorphism to `G`: the outer `none` maps to `y`,
   `some none` maps to `x`, and `some (some v)` maps to the original vertex
   underlying `v : U`. Check all adjacency cases and finish by isomorphism.

The first fan's retained face is what makes step 7 possible. The construction
also restores the separate edges to common neighbors of `x,y`, which the
simple contraction had merged. It does not assume that an arbitrary vertex
split of a planar graph preserves planarity.

### The general converse

Prove `wagner_hard` by a second strong induction on `Nat.card V`.

1. Handle at most four vertices with the small-graph lemma. If `G` is
   3-connected, apply the already completed `wagner_threeConnected`.
2. Otherwise choose a minimum-cardinality separator of size at most two
   and its proper separation `A,B` from Stage 1.
3. For an empty or singleton separator, both induced sides are smaller
   minors of `G`. Apply the induction hypothesis and Stage 6.
4. For separator `{x,y}`, apply the marker-edge minor models to both sides
   of `G⁺ = G ⊔ edge x y`. Each side has fewer vertices and inherits the
   exclusions from `G`, even if `xy` was absent in `G`.
5. Apply the induction hypothesis to these augmented sides, glue along
   their common edge to obtain `IsPlanar G⁺`, and conclude with
   `IsPlanar.mono` using `G ≤ G⁺`.

Use vertex count as the measure in both inductions. Adding a marker edge
does not reduce edge count, but both side vertex types are strictly smaller.
The marked-side minor proof and the 3-connected theorem must be independent
of this second induction, so no circular use of the converse is possible.

Finally, in the umbrella module, the equivalence has the form:

```lean
theorem wagner_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsPlanar G ↔
      ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G ∧
      ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  exact ⟨fun hG => hG.wagner_easy, fun h => wagner_hard h.1 h.2⟩
```

This final fragment assumes the proposed easy-direction conjunction name;
adapt it to the implemented API.

## Stage 8: Acceptance and integration

Use focused examples that exercise the mathematical requirements:

- The empty graph, edgeless graphs, and a disjoint union with isolated vertices.
- Vertex deletion from a triangle, giving a two-dart face in `K₂`; distinguish
  this from the simple-cycle output promised under 3-connectivity.
- Leaf insertion followed by a chord, with the intermediate repeated-vertex
  face; fan insertion with exactly two attachments and an interval crossing
  the end of the anchored list.
- Common attachment sets of sizes zero, one, and two; the `Y ⊆ X` interval
  case; and both explicit obstruction models with their exact target graphs.
- One-vertex gluing with an isolated selected vertex, and marked gluing of
  two `K₂` graphs followed by chord insertion and contraction.
- A two-vertex separator whose marker edge is absent, such as a suitable
  separation of a cycle, and a case where it is already present.
- A 3-connected example larger than `K₄`, exercising contraction and both
  insertions, with a regression involving common neighbors.
- `wagner_hard` and `wagner_iff` with only `[Finite V]` and the displayed
  graph hypotheses, on arbitrary vertex types.

Add headline axiom guards in
[MonoidProductChecks.lean](../../MonoidProductChecks.lean), including the
simple-face theorem, contractible-edge theorem, 3-connected converse, full
converse, and equivalence. Retain the project's permitted axioms only:
`propext`, `Classical.choice`, and `Quot.sound`.

Update the graph exports, [PAPER_CORRESPONDENCE.md](PAPER_CORRESPONDENCE.md),
graph documentation, and changelog when the results are proved. Keep the
existing definitions, query bounds, and dependency pins. State that the
equivalence is proved for the project's combinatorial planarity definition;
equivalence with topological drawings remains a separate result.

Build the individual new modules as they are completed, then run the gates
from [CONTRIBUTING.md](../../CONTRIBUTING.md):

```sh
LEAN_NUM_THREADS=1 lake build
python3 scripts/export-monoid.py --check-only
```

Completion requires the actual spherical rotation conclusion, with all
prerequisite proofs implemented and no additional axioms or unfinished
proofs. Stage 2's vertex-splitting realization, Stage 3's retained face, and
Stage 5's separator argument are the main proof risks. Their named interfaces
let the final induction remain stable while those proofs are developed.

## Checks made while preparing this plan

A temporary Lean file checked the proposed `IsKConnected` definition and its
adapter to `isVertexConnected`, the `attachVertex` adjacency interface, and
the listed list/permutation APIs against the pinned dependencies.

Finite computation checked the proposed permutation constructions on small
graphs: 168 vertex splits in rotations of 2-connected graphs, 810 fan
insertions retaining the specified cyclic interval, and 1,936 marked
one-vertex gluings followed by cofacial chord insertion and the underlying
edge identification. The input rotations were enumerated on graphs with at
most four vertices; the constructed graphs can be larger. The tested count,
boundary, and adjacency identities passed.

These checks support the proposed interfaces and formulas. They do not prove
the general lemmas or implement either induction. The easy direction is an
assumed prerequisite throughout this plan, not a new proof obligation here.
