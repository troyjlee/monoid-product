# Section 6 formalization plan

Status: all stages (0–10) are implemented (`MonoidProduct/Certificates/`,
`MonoidProduct/Matroid/Certificates.lean`, `MonoidProduct/Graph/` and
`MonoidProduct/Quantum/{Reindex,PositionAlphabet}.lean`). Stage 5 defines
planarity by rotation systems of genus 0 and proves `3v - 6` by face counting.
Stage 6 proves Mader's theorem for graph minors (linear edge bounds for every
proper minor-closed class), and direct edge bounds for outerplanarity (apex
graph), surfaces (embedding schemes, Euler genus) and treewidth (tree
decompositions); the topological equivalences are cited. Stage 8 proves the
vertex certificate by a greedy construction with a Mader-type count (at most
`2kv` edges), not by Nagamochi–Ibaraki's scan-first search. Stage 10 integrated
the documentation and guarded every public theorem of the Section 6 modules.
Implemented names that differ from the names proposed below:
`surfaceEmbedding_strongCertificateSize_le` (linear, `(3k + 4)·v`),
`edgeFailureProfile_qMatrix_theta`, `vertexFailureProfile_qMatrix_theta`,
`extensionMonoidGreedyMulEquiv`; the conditional
`planarity_strongCertificateSize_le_of_edge_bound` was not needed, since the
planarity bound is proved unconditionally.

Prepared on 2026-11-01 against `MonoidProduct` commit `e1f7ef2` and Section 6,
“Applications: matroid bases and graph certificates,” of
`/Users/troylee/TEX/POSET/monoid.tex`.

The target is the standalone repository at
`/Users/troylee/TEX/ADVERSARY/MonoidProduct`, with remote
`https://github.com/troyjlee/monoid-product.git`. The older package under
`ADVERSARY/lean/MonoidProduct` is not the implementation target.

## 1. Deliverables and completion criteria

Formalize the extension monoid, strong certificates, their equality with
product breadth, and the resulting quantum query theorem. Connect the existing
matroid development to this framework. Give every graph application a named
certificate-size endpoint, including applications that are only paragraphs or
table rows in the paper. Derive their query bounds through the common theorem.
Also cover the full failure-profile upper and lower bounds of Proposition 35.

For an application, the primary endpoint should be a theorem about the actual
graph property or output, such as `strongCertificateSize connectedComponents ≤ v - 1`.
An existence theorem providing the certificate should accompany it. A generic
theorem whose hypothesis already assumes the required sparse certificate or
edge bound is useful infrastructure, but does not complete that application.

The scope includes the mathematical applications in Sections 6.1–6.4. It does
not include formalizing every cited prior algorithm, historical comparison, or
running-time result. Keep existing public matroid endpoints and constants.
Proposed declaration and module names below are design targets, not claims
that they already exist or have been typechecked.

## 2. Existing code and dependency audit

The repository pins Lean 4.35.0-rc2, Mathlib commit
`065356127b1dc0016f66b7283ce0ce2c4055aa55`, QuantumQueryComplexity commit
`517ba85eb211232771429804d8583e3f52b9d541`, and TCSFormalizations commit
`55d7c9c11ee4240328a71b1ab43d66f27a976da6`.

The standalone checkout has no `.lake` directory yet. This plan was checked
against its source files and selected sources at the pinned dependency commits;
no baseline Lean build was run. The old checkout's Mathlib is v4.33.0 and must
not be used to infer availability in the target project.

| Existing declaration or file | Reuse |
| --- | --- |
| `Width/Breadth.lean`: `IsBreadthBound`, `breadth`, `isBreadthBound_breadth` | Predicate and least-bound API for both breadth equalities. `breadth` defaults to zero when no bound exists, so establish existence before using its least-bound properties. |
| `Width/PaperForms.lean`: `qQuery_prodFun_le_min_of_breadth_le` | Product upper bound with constant `2^18`, on the original input alphabet with a letter map. |
| `Quantum/WidthApplications.lean`: `summary_qQuery_le_min_sqrt` | Direct upper bounds for position-dependent encodings without adding unnecessary oracle-simulation constants. |
| `Matroid/Greedy.lean`: `greedy_subset`, `isBasis_greedy`, `greedy_union_eq_greedy_union_greedy` | Certificate construction for greedy bases. |
| `Matroid/GreedyMonoid.lean`: `GreedyBasisMonoid`, `greedy_greedy_union`, `greedyBasis_breadth_eq_rank` | Concrete realization of the extension monoid for the greedy map. |
| `Matroid/Quantum.lean`, `Records.lean` | The minimum-weight basis theorem, rank-zero case, truthful records, and input indices already exist. |
| `Matroid/Selection.lean`, `Graphic.lean`, `GraphicRank.lean`, `Vector.lean` | Existing endpoints for selection, minimum spanning forests, and vector bases; preserve and reuse them. |
| `Matroid/Graphic.lean`: `reachable_of_forall_adj_reachable`, `card_add_natCard_connectedComponent_le`, `eRank_graphicMatroid_le_card` | Connectivity replacement arguments and forest edge counts. Existing edge representation is `Sym2 V`, with diagonal edges excluded from independent sets. |
| Mathlib `SimpleGraph/Acyclic.lean`: `exists_isAcyclic_reachable_eq_le`, `IsAcyclic.isBipartite` | Spanning forests and their two-colourability are available at the pinned revision. |
| Mathlib `SimpleGraph/Bipartite.lean` | `IsBipartite` is available; its module still lists the odd-cycle characterization as a TODO. Use the forest-plus-one-edge proof below instead of assuming that characterization. |
| Mathlib `SimpleGraph/Connectivity/EdgeConnectivity.lean` | Edge-failure connectivity predicates and bridge lemmas, useful for readouts. |
| QQC `Quantum/Postcomp.lean`, `ReadFactor.lean`, `AlphabetSimulation.lean` | `qQueryOn_postcomp_le`, `qQueryOn_comp_le`, `qQueryOn_alphabetMap_le`. The last gives a factor-two simulation for a position-independent alphabet map; the graph reductions need a position-dependent version or a direct summary argument. |
| QQC `Quantum/LowerBound/Main.lean` | A general-output adversary lower bound is available at error `1/16`. Account for constant-cost error reduction when presenting a general-output endpoint at error `1/3`. |
| `Capped/Lower.lean`, `Layer/Lower.lean` | Examples of explicit adversary matrices, product eigenvectors, query-mask bounds, and transport to promise problems. |

No applicable planar edge-bound, general graph-minor sparsity theorem, or
vertex-fault sparse-certificate theorem was identified in this audit. The
pinned dependency tree has no dedicated planarity or graph-minor module.
These are substantial prerequisites, not one-line applications of an existing
Lean theorem. Do not add axioms for them.

## 3. Core definitions and representation choices

Use namespace `MonoidProduct.Certificates` for the general theory and
`MonoidProduct.Graph` for graph applications. Use `Finset U` for subsets of a
finite universe. Public statements should assume finite `U` and finite `O`,
as the paper does, with decidable equality instances where the APIs require
them. Noncomputable classical instances are acceptable: the query model treats
input-independent computation as free.

The initial interface is:

```lean
ExtensionEquiv (f : Finset U → O) (S T : Finset U) : Prop
  -- ∀ K : Finset U, f (S ∪ K) = f (T ∪ K)

IsStrongCertificate (f : Finset U → O) (C S : Finset U) : Prop
  -- C ⊆ S ∧ ExtensionEquiv f C S

HasStrongCertificateBound (f : Finset U → O) (b : ℕ) : Prop
  -- ∀ S, ∃ C, IsStrongCertificate f C S ∧ C.card ≤ b

strongCertificateSize (f : Finset U → O) : ℕ
ExtensionMonoid (f : Finset U → O) : Type
```

Define `strongCertificateSize` as the least uniform bound, paralleling
`breadth`. Prove its equivalence to the paper's maximum of minimum certificate
sizes. Self-certification gives a bound of `Fintype.card U`, so the defining
set is always nonempty. Include:

- `hasStrongCertificateBound_iff_size_le`, existence of an optimal certificate,
  `strongCertificateSize_le_card`, and `strongCertificateSize_eq_zero_iff` for
  constant functions.
- Reflexivity, symmetry, transitivity, and union congruence of `ExtensionEquiv`.
- The interval lemma: if `C ⊆ T ⊆ S` and `C` certifies `S`, then `T` certifies `S`.
- `IsStrongCertificate.postcomp` and `strongCertificateSize_postcomp_le`:
  certificates for an output also certify every function of that output.
- An equality criterion for mergeable outputs: if `f (S ∪ T)` is determined
  by `f S` and `f T`, then `ExtensionEquiv f S T ↔ f S = f T`.

Construct `ExtensionMonoid f` as a new quotient type with multiplication induced
by union and identity the empty set. Put instances on this type, not on
`Finset U`. Provide `CommMonoid`, idempotence, `IsAperiodicMonoid`, `Fintype`,
and `DecidableEq`, together with the quotient map and readout. Derive any
needed `Nonempty O` instance from `f ∅` rather than adding an unnecessary
public hypothesis.

For graphs, fix `[Fintype V] [DecidableEq V]` and define

```lean
Edge V := {e : Sym2 V // ¬ e.IsDiag}
```

This is the complete universe of unordered pairs of distinct vertices. Prove
its cardinality is `Nat.choose (Fintype.card V) 2`. Convert between
`Finset (Edge V)` and `SimpleGraph V`; prove these conversions preserve union,
inclusion, edge count, and deletion. Reuse the existing graphic matroid through
the injection into `Sym2 V`. Keep isolated vertices in the fixed type `V`.
Do not reintroduce an arbitrary possible-edge universe in the graph endpoints.

Represent the component partition by its labelled reachability relation,
for example a `Finset (V × V)`, rather than by a graph-dependent quotient type.
Represent all proper two-colourings by a `Finset (V → Fin 2)`. Both outputs
have fixed finite types, and their equality has exactly the required meaning.

## 4. Section 6.1: breadth and the common query theorem

Suggested files: `Certificates/Basic.lean`, `ExtensionMonoid.lean`,
`Breadth.lean`, and `Quantum.lean`.

For the singleton/null alphabet define
`extensionLetter f : Option U → ExtensionMonoid f`, sending `none` to the
identity and `some u` to the class of `{u}`. Prove product and subword formulas
as classes of unions of the nonnull input symbols.

The paper-facing endpoints for `thm:certificate-breadth` are:

```lean
extensionLetter_breadth_eq :
  breadth (extensionLetter f) = strongCertificateSize f

extensionMonoid_breadth_eq :
  breadth (id : ExtensionMonoid f → ExtensionMonoid f) =
    strongCertificateSize f
```

Prove the corresponding `IsBreadthBound` equivalences first. In one direction,
enumerate a set without repetition and turn a core into a certificate. In the
other, choose a small certificate of the union of arbitrary representative
sets, retain one input factor covering each certificate element, and use the
interval lemma. This must handle repeated letters, the identity, an empty
certificate, and the empty word.

For `cor:certificate-queries`, define `recordSet x` as the union of
`(x i).toFinset` for `x : Fin n → Option U`. Target:

```lean
strongCertificate_qQuery_le_min_sqrt :
  (qQuery (fun x : Fin n → Option U => f (recordSet x)) (1 / 3) : ℝ)
    ≤ min (n : ℝ)
        (2 ^ 18 * Real.sqrt ((n : ℝ) * strongCertificateSize f))
```

Use the existing product upper bound with `extensionLetter f`, then free
postprocessing by the quotient readout. The letter map is already part of
that theorem, so an extra alphabet-simulation factor is unnecessary here.
Handle `n = 0` separately because the existing transfer assumes a nonempty
index type. Include a bound-parameter form consuming
`HasStrongCertificateBound f b`, a finite-index form, and a zero-query result
when the certificate size is zero.

Also provide the unnamed cardinality bound following the corollary:
`Fintype.card (ExtensionMonoid f) ≤ ∑ j ∈ range (b_f + 1), Nat.choose #U j`.
Map the finite family of small representatives onto the quotient. This is
separate from the query theorem and must not introduce a dependence on `#M_f`
into its query bound.

## 5. Section 6.2: connect the existing matroid results

Add `Matroid/Certificates.lean`, importing the general certificate theory and
the existing matroid modules. Prove:

- `greedy_isStrongCertificate` from `greedy_subset` and `greedy_greedy_union`.
- `extensionEquiv_greedy_iff`: extension equivalence is equality of greedy bases.
- `greedy_strongCertificateSize_le_rank`, and preferably equality at exact rank.
- `extensionMonoid_greedy_mulEquiv`, identifying the quotient with
  `GreedyBasisMonoid`.
- The corresponding certificate bound for the existing `recordMatroid` on
  `WeightedRecord (Fin n) E W`, using its already-proved rank bound.

Give an alternate derivation of the minimum-weight-basis query bound through
the certificate theorem. Preserve the current operational endpoints and
correctness statements, including positions, actual records, weight minimality,
ties, repeated elements, and rank zero. Position tagging is a public
position-dependent encoding; use the general encoded-summary lemma described
below if needed. Avoid an import cycle by placing the new bridge downstream
of `Matroid/Quantum.lean`, not by making existing files import it.

The examples already have endpoints and do not need fresh implementations:
`smallestWeights_select_and_qQuery`, `lightestPerType_select_and_qQuery`,
`cheapestTypes_select_and_qQuery`, `minSpanningForest_minWeight_and_qQuery`,
`vectorBasis_minWeight_and_qQuery`, and `spanBasis_isBasis_and_qQuery`.
Record their reuse in the correspondence table. Add certificate aliases only
where they make the new common interface easier to use.

## 6. Section 6.3: a certificate endpoint for every graph example

Write `b(f)` below for `strongCertificateSize f`, with domain
`Finset (Edge V)`, and `v = Fintype.card V`, `N = Nat.choose v 2`.
These are intended unconditional endpoints unless a hypothesis is displayed.

| Application | Proposed endpoint | Certificate bound |
| --- | --- | --- |
| Full component partition | `connectedComponents_strongCertificateSize_le` | `b(connectedComponents) ≤ v - 1` |
| Connectivity decision | `connectivity_strongCertificateSize_le` | `b(isConnected) ≤ v - 1` |
| Fixed `s`–`t` connectivity | `stConnectivity_strongCertificateSize_le` | `b(isSTConnected s t) ≤ v - 1` |
| All proper two-colourings | `twoColorings_strongCertificateSize_le` | `b(twoColorings) ≤ v` |
| Bipartiteness decision | `bipartite_strongCertificateSize_le` | `b(isBipartite) ≤ v` |
| A canonical proper two-colouring, or failure | `properTwoColoring_strongCertificateSize_le` | `b(properTwoColoring) ≤ v` |
| Cycle detection | `cycle_strongCertificateSize_le` | `b(hasCycle) ≤ v` |
| Sparse yes-instances, Proposition 34 | `sparseYes_strongCertificateSize_le` | If `P S = true → S.card ≤ L`, then `b(P) ≤ min #U (L + 1)`; specialize to graphs |
| Planarity | `planarity_strongCertificateSize_le` | If `3 ≤ v`, then `b(isPlanar) ≤ min N (3*v - 5)` |
| Fixed proper minor-closed class `P` | `minorClosed_strongCertificateSize_le_linear` | A constant `C_P`, uniform in `v`, with `b(P) ≤ C_P*v` for `v ≥ 1` |
| Outerplanarity | `outerplanarity_strongCertificateSize_le_linear` | A uniform linear bound, derived from its proved sparsity or minor-closedness |
| Embeddability in a fixed surface | `surfaceEmbedding_strongCertificateSize_le_linear` | Linear bound with constant depending only on the fixed surface |
| Treewidth at most fixed `t` | `treewidth_strongCertificateSize_le_linear` | Linear bound with constant depending only on `t` |

For Boolean endpoints use `decide` of the actual graph predicate, with classical
decidability if needed. Do not define a property to mean that its edge count
satisfies the desired bound. The full component and two-colouring outputs are
the main constructions; their decision endpoints follow by postprocessing.

### Connectivity

Use a spanning forest supplied by Mathlib, or the existing graphic-matroid
greedy basis. Its edge set is contained in the input, has at most `v - 1`
edges, and has the same reachability relation. Prove that equality of
reachability is preserved by union with any graph: replace every edge of a
walk in the larger graph by a path in the forest, retaining extension edges.
`reachable_of_forall_adj_reachable` is a useful existing helper. This gives
the strong certificate, not just equality of the present connectivity answer.

### Bipartiteness and proper colourings

Prove `twoColorings (S ∪ T) = twoColorings S ∩ twoColorings T` first.
For a bipartite input, any spanning forest preserves all its two-colourings:
two proper colourings of a connected component agree up to swapping the two
colours. Prove this elementary walk lemma and use a colouring of the input.

For a nonbipartite input, take a spanning forest `F` and one of its proper
two-colourings. Some input edge violates this colouring. Its endpoints lie
in the same forest component. Every proper colouring of that component has
the same equality/inequality relation on those endpoints, so adding this
one edge leaves no proper two-colouring. The resulting certificate has at
most `(v - 1) + 1 ≤ v` edges. This avoids requiring the missing odd-cycle
characterization while proving the exact certificate-size conclusion.

Choose a canonical colouring from the finite set when nonempty, otherwise
return `none`. Its correctness and certificate bound are postprocessing
corollaries of the full-colouring-set endpoint.

### Sparse yes-instances and cycle detection

Put the generic sparse-yes theorem in `Certificates/Sparse.lean`: retain `S`
when `S.card ≤ L`; otherwise retain any `L+1` elements. Every extension then
fails `P`. The displayed `min` combines this bound with self-certification;
the generic statement needs no monotonicity and no assumption `L < #U`.
Specialize it to obtain the paper's Proposition 34 with its stated hypotheses.

For cycle detection, apply this theorem to acyclicity, using the forest edge
bound, then postcompose with Boolean negation. Alternatively, retain an actual
simple cycle. Both routes give the required unconditional `≤ v` endpoint.

### Planarity and the further sparse graph classes

The planarity endpoint is a required deliverable, not an optional consequence
assuming the planar edge bound. Implement its prerequisite as a separate
graph-theory component:

1. Recheck the pinned libraries for a suitable planarity definition and theorem.
   If still unavailable, add a conventional finite planar-embedding development.
   A finite rotation-system/spherical-map representation is a promising route
   to Euler's formula. Document its precise meaning and establish its agreement
   with the intended planar-graph notion; a surrogate sparsity predicate is
   insufficient.
2. Prove the simple planar graph edge bound `|E| ≤ 3v - 6` for `v ≥ 3`, including
   disconnected graphs, bridges, and isolated vertices. These cases cannot be
   omitted from a lemma justified by face counting.
3. Apply sparse yes-instances and the finite-universe cap. Handle `v < 3`
   separately for total query wrappers; the exact certificate statement has
   the paper's `v ≥ 3` hypothesis.

A temporary theorem `planarity_strongCertificateSize_le_of_edge_bound` is a
useful integration step, but is not the final endpoint or evidence that
planarity is formalized.

Likewise, the general minor-closed claim requires a property of graphs across
vertex types/sizes, a genuine minor relation, properness, and a proved uniform
linear edge bound (for example via a suitable excluded-clique-minor bound).
It cannot follow just from a Boolean predicate on one fixed `V`. Outerplanarity,
fixed-surface embeddability, and bounded treewidth each need actual definitions
and a proof connecting them to the sparsity theorem. Give these named wrappers
even when their proofs are short once that graph theory is available. A generic
`_of_linear_edge_bound` theorem may be implemented early, with all remaining
instantiations tracked explicitly.

## 7. Query models and graph query endpoints

Suggested files: `Graph/QueryModels.lean` and `Graph/Quantum.lean`.

Define `QList f n` for `Fin n → Option (Edge V)`, including arbitrary order,
nulls, and repetitions; `QMatrix f` for Boolean answers indexed by `Edge V`;
and `QAdj f deg` for a public degree vector and neighbour-array access indexed
by `Σ u, Fin (deg u)`. Specify the valid undirected adjacency-array promise:
no loops, no repeated neighbour in a row, and symmetric adjacency. For valid
arrays, `∑ u, deg u = 2m`. Parameterizing first by `deg` is more precise than
just `m`; a worst-case-over-degree-vectors form can recover the paper's notation.

Prove the paper's model comparisons with the factor two for reversible
simulation, including any finite-index relabeling:

- `QMatrix f ≤ 2 * QList f N`.
- `QAdj f deg ≤ 2 * QList f (∑ u, deg u)`.

For matrix access, position `e` encodes `some e` or `none` according to its bit.
For adjacency arrays, `(u,j)` encodes the unordered pair `{u, neighbour(u,j)}`.
The encoding depends on the public query position; the existing
`qQueryOn_alphabetMap_le` cannot be cited directly as though it already has
that stronger signature. Extend its simulation or supply a local analogue.
Use `qQueryOn` for the validity promise and prove the relevant restriction
and output identities.

Also add an encoded-input certificate/summary theorem for
`enc : ι → A → Option U`. This follows the existing `encodedBasisSummary`
pattern, with extension-monoid state. It gives bounds for all encodings
directly and reuses the proof that essential positions are bounded by a core.

For every certificate endpoint above, expose named list and matrix query
corollaries, and adjacency-array corollaries through the common interface.
Use an explicit universal constant and real square roots, rather than Lean
asymptotic notation. Preserve the exact read-all cap separately where useful.
The resulting bounds are:

- List: `min {n, C*sqrt(n*b)}`.
- Matrix: `min {N, C'*sqrt(N*b)}`, hence `O(v*sqrt(b))`.
- Adjacency array: `min {2m, C''*sqrt(m*b)}`, hence the paper's
  `O(min{m,sqrt(m*b)})` statement.

The table's `O(v^(3/2))` form can be written `C*v*Real.sqrt v` in Lean.
No new matching lower bounds for the Boolean graph examples are required
merely because their literature bounds are called optimal in the introduction.

## 8. Section 6.4: failure profiles and their certificates

Suggested files: `Graph/FailureProfiles.lean`, `EdgeFaults.lean`, and
`VertexFaults.lean`.

Define edge-failure indices as `{F : Finset (Edge V) // F.card < k}`; they
include absent edges. Define vertex-failure indices similarly using `Finset V`.
Use a fixed finite output type for the whole profile. For vertex deletions,
record reachability only between surviving vertices, setting pairs involving
deleted vertices to false, or use an equivalent finite dependent function.
Deleting incident edges while retaining a deleted vertex's reflexive
reachability is not by itself the paper's component partition on `V \ X`.

Prove deletion commutes with union and profile equality persists under every
extension. A subgraph with the same profile is then a strong certificate.

| Output | Proposed endpoint | Required bound |
| --- | --- | --- |
| Full edge-failure profile | `edgeFailureProfile_strongCertificateSize_le` | `≤ min N (k*(v-1))` |
| Full vertex-failure profile | `vertexFailureProfile_strongCertificateSize_le` | `≤ min N (C_vertex*k*v)`, with one explicit universal constant |
| Bridges and partitions after deletion | `bridges_strongCertificateSize_le`, plus profile readout correctness | Linear in `v`, by `k = 2` |
| Articulation points and partitions after deletion | `articulationPoints_strongCertificateSize_le`, plus readout correctness | Linear in `v`, by `k = 2` |
| `k`-edge-connectivity | `edgeConnectivity_strongCertificateSize_le` | `O(kv)` via the edge profile |
| `k`-vertex-connectivity | `vertexConnectivity_strongCertificateSize_le` | `O(kv)` via the vertex profile, with `v > k` as in the paper |

For edge failures, implement the union of `k` successive spanning forests of
the residual graphs. Prove their edge sets are disjoint. For each omitted
edge, each forest contains a path between its endpoints; fewer than `k`
deleted edges cannot meet all these paths. Replace surviving input edges by
surviving certificate paths and conclude equality of every component relation.
This proof does not require a general Menger theorem.

For vertex failures, formalize the sparse vertex-connectivity certificate
theorem used in the paper, including its ordered-search construction and the
guarantee for every pair of surviving vertices after every deletion of fewer
than `k` vertices. Extract an explicit constant from that proof. The source
is Nagamochi–Ibaraki, with the full residual-components requirement described
in [Parter–Tzalik's introduction](https://arxiv.org/abs/2411.11054).
Preserving only the Boolean statement that the graph is `k`-connected is
insufficient. Arbitrary successive forests cannot replace this prerequisite.

Conditional wrappers consuming a proved certificate-existence theorem can
be written first, but completion requires discharging that theorem without
additional axioms. Keep the difficult classical prerequisite separate from
the short extension-equivalence and quantum consequences.

Derive the two named profile query upper bounds
`O(min{n,sqrt(n*k*v)})`, their matrix forms, and the bridge/articulation
readouts. Include profile truncation in `k`, the `k = 1` component-partition
identity, and the harmless constant-profile `k = 0` case for the API.

## 9. Proposition 35: full-profile lower bounds

Suggested files: `Graph/Lower/Enumeration.lean` and `FailureProfiles.lean`.
This is a separate proof task; the product lower bound does not automatically
apply to a readout of an extension-monoid class.

1. Prove a reusable lower bound for identifying `r` independent weight-`d`
   subsets of a `q`-element set from their membership bits, for `1 ≤ d < q`.
   Use the Cartesian sum of Johnson exchange graphs. Its constant vector has
   eigenvalue `r*d*(q-d)`. A query mask leaves biregular blocks of degrees
   `d` and `q-d`, with norm at most `sqrt(d*(q-d))`. A lower bound on the
   numerator norm and an upper bound on the masked norms suffice; do not
   formalize the full Johnson spectrum unnecessarily.
2. Obtain `c*r*sqrt(d*(q-d))` at error `1/3`. The output is not Boolean.
   Verify and reuse a general-output amplification route to the pinned
   error-`1/16` adversary theorem, or prove the required constant-error
   general-output corollary. Do not use the Boolean error-`1/3` theorem with
   a multivalued output or introduce an output-size logarithm.
3. For `2 ≤ k ≤ v/4`, use the paper's known clique `B`, independent set `A`,
   and unknown `(k-1)`-element neighbourhoods. Prove that each profile
   determines every neighbourhood via the allowed isolation tests. Embed
   membership bits into the full undirected matrix, with other entries fixed.
4. For `k = 1`, a convenient self-contained alternative to importing the
   published connectivity lower bound is to make **both** `A` and `B`
   independent and give each vertex of `A` exactly one unknown neighbour
   in `B`. Every component contains exactly one vertex of `B`, so the
   component partition identifies each row's unique neighbour. The same
   enumeration lemma with `d = 1` gives `Ω(v^(3/2))`.
5. Use profile truncation and `k0 = floor(v/4)` for larger `k`. Check small
   `v` separately, using a nonconstant two-input restriction where necessary.

Final endpoints `edgeFailureProfile_matrix_qQuery_theta` and
`vertexFailureProfile_matrix_qQuery_theta` should be explicit two-sided
inequalities, uniform over `v ≥ 2` and `1 ≤ k ≤ v`, with scale
`min ((v : ℝ)^2) ((v : ℝ)*Real.sqrt ((v : ℝ)*k))`.
The vertex upper half depends on the completed vertex-certificate theorem.

## 10. Suggested implementation order

| Stage | Work | Acceptance condition |
| --- | --- | --- |
| 0 | Initialize pinned dependencies and build the existing project | Existing library and axiom checks pass without changing dependency pins |
| 1 | Certificates, extension monoid, both breadth equalities, cardinality bound | Definitions and Theorem 29 have exact, checked endpoints, including zero cases |
| 2 | Generic query corollary and matroid bridge | Corollary 30 and the certificate interpretation of Section 6.2 are checked; existing matroid endpoints remain valid |
| 3 | Graph representation, connectivity, bipartiteness, cycles, sparse yes-instances | Each application has a named unconditional certificate-size theorem; Proposition 34 is covered |
| 4 | Query models and graph query wrappers | Model comparisons and list/matrix/adjacency-array endpoints are checked on the stated domains |
| 5 | Planarity prerequisites and endpoint | The actual planarity predicate has the exact `min(N,3v-5)` certificate bound, without an edge-bound assumption |
| 6 | Further sparse classes | Proper minor-closed, outerplanar, fixed-surface, and bounded-treewidth applications have genuine named endpoints |
| 7 | Failure profiles and edge certificates | Full edge profiles and bridge readouts have certificate and query upper bounds |
| 8 | Vertex-certificate prerequisite | Full vertex profiles and articulation readouts have unconditional certificate and query upper bounds |
| 9 | Enumeration adversary and profile lower bounds | Both halves of Proposition 35 are checked, with uniform constants and all stated parameter ranges |
| 10 | Integration and correspondence | Root imports, acceptance statements, documentation, axiom checks, and library boundary checks are complete |

Stages 5, 6, and 8 contain the largest graph-theory dependencies. Stage 9 can
proceed after the profile definitions, without waiting for those upper-bound
prerequisites. Do not describe the whole section as formalized after only
Stages 1–4; track the remaining endpoints by name.

## 11. Validation and documentation

Before implementation, run `lake exe cache get` and a baseline
`lake build MonoidProduct MonoidProductChecks`. Build each new module as it is
added, then run the full build and:

```sh
python3 scripts/export-monoid.py --check-only
```

Use `Graph/Acceptance.lean` (and a certificate acceptance module if useful) to
pin the intended paper-facing statements. Add `#print axioms` guards for both
breadth equalities, the generic query theorem, every graph certificate endpoint,
and both profile two-sided bounds. Only the project's permitted classical
axioms are allowed; no `sorryAx` or new mathematical axioms. Record the actual
permitted subset printed for each theorem rather than manufacturing extra
axiom dependencies.

Check the mathematical interfaces on empty input, empty universe, constant
functions, repeated/null entries, disconnected graphs and isolated vertices,
the `v < 3` planar cases, `k = 0,1,2`, and the upper end of the profile range.
In particular, test that certificates preserve **all extensions**, and that
full two-colouring sets and residual component partitions have not accidentally
been weakened to Boolean readouts. Small examples are sanity checks, not
replacements for the general proofs.

Update `MonoidProduct.lean`, `MonoidProductChecks.lean`, the library guide, and
`docs/monoid-product/PAPER_CORRESPONDENCE.md` as endpoints land. The current
correspondence still describes Section 6 as only matroid bases and uses the
earlier statement numbers. Match by stable LaTeX labels:

- `def:extension-monoid`, `def:strong-certificate`;
- `thm:certificate-breadth`, `cor:certificate-queries`;
- `lem:matroid-greedy-merge`, `prop:matroid-greedy-monoid`,
  `thm:matroid-basis-query`;
- `prop:sparse-certificates`, `prop:failure-profile-complexity`;
- individual named rows for the application paragraphs and model comparisons.

Mark conditional intermediate statements explicitly in the correspondence,
and replace their status only when the missing prerequisite is proved. Keep
planning-file links and progress labels out of exported Lean source docstrings,
as required by `scripts/export-monoid.py`. No changes to the paper are part of
implementing this plan unless separately requested.

## 12. Sources for the audit

The principal source is the settled Section 6 in `monoid.tex`; the local
repository sources listed above determine which results can already be reused.
Dependency observations were checked at the manifest revisions, including:

- [Mathlib spanning forests and two-colourings](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Combinatorics/SimpleGraph/Acyclic.lean).
- [Mathlib bipartite graphs and its odd-cycle TODO](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Combinatorics/SimpleGraph/Bipartite.lean).
- [QQC alphabet simulation](https://github.com/troyjlee/quantum-query-complexity/blob/517ba85eb211232771429804d8583e3f52b9d541/QuantumQueryComplexity/Quantum/AlphabetSimulation.lean).
- [QQC general-output adversary lower bound](https://github.com/troyjlee/quantum-query-complexity/blob/517ba85eb211232771429804d8583e3f52b9d541/QuantumQueryComplexity/Quantum/LowerBound/Main.lean).

The two citations recently added for the edge list model support the model's
terminology; their triangle-finding and MST-verification algorithms are not
additional formalization targets.
