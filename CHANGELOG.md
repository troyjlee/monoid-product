# Changelog

## Unreleased

- Strong certificates (`MonoidProduct.Certificates`, the paper's Section
  6.1): equivalence under extensions, strong certificates and the
  certificate size `strongCertificateSize`, the extension monoid
  `ExtensionMonoid` and its cardinality bound, the equality of product
  breadth with the certificate size (`certificate_breadth`), and the query
  bound `strongCertificate_qQuery_le_min_sqrt`, also for position-dependent
  encodings (`encodedCertificate_qQuery_le_min_sqrt`).
- Greedy bases as strong certificates (`Matroid/Certificates.lean`): the
  extension monoid of the greedy-basis map is the greedy-basis monoid, and
  the minimum-weight basis bound is rederived through the certificate
  theorem. The existing matroid endpoints are unchanged.
- Graph certificates (`MonoidProduct.Graph`, the paper's Section 6.3):
  - graphs on a fixed vertex set as subsets of the possible edges;
  - strong certificates of at most `v - 1` edges for the component
    partition, connectivity and `s`–`t` connectivity;
  - strong certificates of at most `v` edges for the set of all proper
    two-colourings, bipartiteness, a canonical colouring and cycle
    detection;
  - Proposition 34 (`sparseYes_strongCertificateSize_le`), for graphs and
    for any finite universe.
- Graph query models (`Graph/QueryModels.lean`, `Graph/Quantum.lean`):
  - edge lists (`qList`), adjacency matrices (`qMatrix`) and valid
    adjacency arrays with public degrees (`qAdj`, `qAdjEdges`);
  - their comparison `qMatrix f ≤ 2·qList f C(v, 2)` and
    `qAdj f deg ≤ 2·qList f (∑ deg)`, through two new oracle simulations
    (`qQueryOn_positionAlphabetMap_le`, `qQueryOn_reindex`);
  - the query bounds `min{n, 2^18·√(n·b_f)}` for edge lists,
    `min{C(v, 2), 2^18·√(C(v, 2)·b_f)} ≤ 2^18·v·√b_f` for matrices and
    `min{2m, 2^19·√(m·b_f)}` for adjacency arrays, and named list, matrix
    and adjacency-array bounds for every graph application above.
- The paper correspondence follows the paper's current numbering, which
  shifted from Section 6 onward. It lists as not yet formalized planarity
  and the further sparse classes of Section 6.3, and Section 6.4.

## 0.1.0

- First public release of the `MonoidProduct` library.
- Formalizes the results of *The quantum query complexity of the semigroup
  product problem* (Lee and Santha): commutative aperiodic monoids,
  stably ordered monoids, finite aperiodic semigroups, and minimum-weight
  matroid bases.
- Depends on QuantumQueryComplexity and on the `Sunflower` library of TCS
  formalizations, each pinned to a fixed commit.
- Requires Lean and Mathlib 4.35.0-rc2; exact dependencies are in the manifest.
