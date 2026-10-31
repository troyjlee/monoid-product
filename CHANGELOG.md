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
- The paper correspondence follows the paper's current numbering, which
  shifted from Section 6 onward. It lists as not yet formalized the query
  models and graph query bounds of Section 6.3, planarity and the further
  sparse classes, and Section 6.4.

## 0.1.0

- First public release of the `MonoidProduct` library.
- Formalizes the results of *The quantum query complexity of the semigroup
  product problem* (Lee and Santha): commutative aperiodic monoids,
  stably ordered monoids, finite aperiodic semigroups, and minimum-weight
  matroid bases.
- Depends on QuantumQueryComplexity and on the `Sunflower` library of TCS
  formalizations, each pinned to a fixed commit.
- Requires Lean and Mathlib 4.35.0-rc2; exact dependencies are in the manifest.
