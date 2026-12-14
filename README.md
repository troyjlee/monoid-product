# MonoidProduct: quantum query complexity of semigroup products in Lean

[![CI](https://github.com/troyjlee/monoid-product/actions/workflows/ci.yml/badge.svg)](https://github.com/troyjlee/monoid-product/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23063464.svg)](https://doi.org/10.5281/zenodo.23063464)

A Lean 4 and Mathlib formalization of *The quantum query complexity of the
semigroup product problem* by Troy Lee and Miklos Santha. The problem is to
compute a product `x₁ ⋯ xₙ` in a fixed finite semigroup, where one query
reveals one input element and the multiplication table is known.

The [library guide](docs/monoid-product/README.md) states the main results and
their Lean counterparts; the
[paper correspondence](docs/monoid-product/PAPER_CORRESPONDENCE.md) maps each
result of the paper to its Lean statement and records differences in
hypotheses, constants, or scope. Newer results formalize manuscripts in
preparation, which docstrings cite by tags such as [MS1]; the
[list of manuscripts in preparation](docs/MANUSCRIPTS.md) describes them.

## Main results

The library also proves the unconditional full-product bound
`2^{O(k³)} sqrt(n)` for the partial-translation monoids Mₖ. The final theorem
constructs finite native quantum circuits with success at least 2/3 and a
fixed worst-case query cap for arbitrary monoid letters. See
[`Dyck/FixedHeight/RootQuery.lean`](MonoidProduct/Dyck/FixedHeight/RootQuery.lean)
and the [general-height verification report](docs/mk-root/FORMALIZATION_STATUS.md).

The *product breadth* `β` of a semigroup is the smallest bound such that
every input word has a subsequence of at most `β` letters with the same
product.

- **Commutative aperiodic monoids.** For a nontrivial finite commutative
  aperiodic monoid, the bounded-error quantum query complexity is
  `Θ(min{n, √(nβ)})`. A monoid `M` with aperiodicity index `k` has
  `β = O(k log(|M|+1) log log(|M|+2))`, and products of capped counters
  nearly match this bound. Lean: `advPM_prodFun_le_breadth`,
  `commutative_qQuery_sandwich`, `breadth_le_indexK_paper` and
  `cappedLen_qQuery_theta`. As applications, a function `f` of a set of
  `n` records whose strong certificates have at most `b` elements is
  computed with `O(min{n, √(nb)})` queries
  (`Certificates.strongCertificate_qQuery_le_min_sqrt`), and a
  minimum-weight basis of a rank-`r` matroid with `O(min{n, √(nr)})` queries
  (`Matroid.matroidBasis_minWeight_and_qQuery`). For graphs on `v` known
  vertices, the component partition, two-colourings, cycle detection,
  planarity and every fixed proper minor-closed class have certificates of
  `O(v)` edges, hence `O(v^{3/2})` adjacency-matrix queries
  (`Graph.minorClosed_strongCertificateSize_le_linear`), and the edge- and
  vertex-failure profiles cost `Θ(min{v², v^{3/2}√k})` matrix queries
  (`Graph.edgeFailureProfile_qMatrix_theta`,
  `Graph.vertexFailureProfile_qMatrix_theta`). Beyond the paper, Wagner's
  theorem holds for the combinatorial planarity used here: a finite graph is
  planar exactly when it has neither a `K₅` nor a `K₃,₃` minor
  (`Graph.wagner_iff`).
- **Stably ordered monoids.** For a monoid with a stable partial order whose
  minimum is the identity, the bounded-error quantum query complexity is at
  most `√(n+1) · ((β+2) log(n+2))^O(log(β+2))`. Applications include the best
  time to buy and sell stock problem and products of unitriangular tropical
  matrices of fixed dimension, each with `Õ(√n)` queries. Lean:
  `ordered_qQuery_third_le_quasipoly` and
  `ordered_truthful_core_alg_quasipoly`, with the applications
  `GenStock.gstockProfit_qQuery_third_le` and `utrop_qQuery_third_le_paper`.
- **Finite aperiodic monoids and semigroups.** A monoid of order `N` has
  bounded-error product complexity at most `min{n, √n · 2^(19215 N^(1/3))}`.
  For semigroups use `N + 1` and nonempty words. For every `N ≥ 2^27`, one
  aperiodic inverse monoid of order at most `N` needs at least
  `√n · 2^(N^(1/3)/40)` queries for all `n ≥ 2^(N^(1/3))`.
  See [the sharp cube-root theorem](MonoidProduct/Aperiodic/Sharp.lean),
  `aperiodic_qQuery_sharp`, `aperiodic_semigroup_qQuery_sharp`,
  `Sharp.cubeRoot_inverse_witness` and `aperiodic_envelope_sharp`.
- **Dyck lower bounds.** At height `h`, the full Dyck monoid product needs
  `Ω(√n · min{2^(h/2), n^η})` queries, where `η = log₁₈₇ 4 > 1/4`.
  For the language on even lengths the height factor is `2^(h/4)`.
  Both problems take `n^(1−o(1))` queries at superlogarithmic height and
  `Θ(n)` at height `Ω((log n)^(3/2))`. See the
  [Dyck theorems](MonoidProduct/Dyck/Sharp.lean) and
  [proof correspondence](docs/monoid-product/PAPER_CORRESPONDENCE.md#dyck-lower-bounds).

All names are in the `MonoidProduct` namespace, and every `O(·)` is an
explicit constant in Lean.

## Adaptive-separator square-root bounds

The new proof in [MS3] Section 3.5 is fully formalized in
[`Infix/SquareRootUpperBound.lean`](MonoidProduct/Infix/SquareRootUpperBound.lean).
It exports unconditional `hasDual_inf_sqrt`, `A2_qQuery_sqrt`, and
`B2_qQuery_sqrt`, explicit Big-O statements, and matching square-root
sandwiches. All separator and recursion prerequisites are discharged,
including length zero; there are no new axioms or `sorry` proofs.
See the [proof map and constants](docs/monoid-product/ADAPTIVE_SEPARATOR_STATUS.md).

## Colored inversion and exact stock optimization

[`Stock/ColoredQuantumUpperBound.lean`](MonoidProduct/Stock/ColoredQuantumUpperBound.lean)
proves the unconditional alphabet-uniform O(√n) full-value quantum decision
bound for colored inversions, with an actual attained native query count.
[`Stock/ColoredWitness.lean`](MonoidProduct/Stock/ColoredWitness.lean) returns
a genuine inversion witness with the same asymptotic cap and no false pairs.
[`Stock/OptimizationRoot.lean`](MonoidProduct/Stock/OptimizationRoot.lean)
proves the exact maximum later-minus-earlier gain and an attaining strict pair
in O(√n) native queries for every length at least two. The constants are
absolute and independent of price magnitude and precision. Concrete band
search, stochastic weights, exact purification, recursive child factors,
Chan optimization, error coupling, padding and negative-profit preprocessing
are all supplied rather than assumed. See the
[formalization status and proof map](docs/stock-root/FORMALIZATION_STATUS.md).

## Block triangular product theorem

The square-root query theorem for block upper triangular max-plus products is proved for
every configuration, with no hypothesis (`BlockTriangular.productSqrtBound`,
`Jones/LevelOne.lean`), and so is the upper bound of `cor:aperiodic`: every finite aperiodic
monoid has a square-root family (`BlockTriangular.hasRootFamily`).
The [block triangular max-plus formalization plan](docs/tropical/BLOCK_TRIANGULAR_FORMALIZATION_PLAN.md)
covers fixed aperiodic Boolean diagonal blocks and arbitrary numerical upper
blocks. It maps the proof to existing code and records its two
prerequisites: the Jones development and hidden unitriangular
products (both formalized, see below). The general block-product
square-root theorem is proved from the diagonal square-root family
(`productSqrtBound_of_diagonalRoot`), and directly for scalar diagonal
blocks (`productSqrtBound_scalar`). The diagonal family is closed under
division and finite direct products and holds for commutative aperiodic, Rees,
Boolean unitriangular and partial-translation monoids, which gives the theorem
for diagonal blocks dividing finite products of these
(`productSqrtBound_of_blocks`). For a general finite aperiodic diagonal monoid
the theorem follows from the square-root bound for Jones monoids on the hook–identity alphabet
(`productSqrtBound_of_jonesSqrtBound`); the Jones algebra it uses (the
inflation product law, hook generation and aperiodicity) is formalized in `Jones/`.
The rank ladder of the Jones theorem is proved (`Jones/RankLadder.lean`), so that
bound reduces to the rank-loss predicate at each level of the ladder
(`jonesSqrtBound_of_jonesRankLoss`); `J_3` has a square-root family by a direct argument.
The transfer through a rank-one ideal action is proved for a supplied event sampler
(`transfer_hasDual`, `Jones/Transfer.lean`), and the sampler is constructed from the
eligible-event dual and the capped eligible finder at its level
(`exists_transferSampler`, `Jones/SamplerTransfer.lean`), with the finder constructed from
the level duals of the invariant (`eligibleFinder_of_nodeDuals`, `Jones/FinderAssembly.lean`);
so the rank-loss input reduces to the level-zero step and those level duals at each positive
level (`rankLossInput_of_nodeDuals`). The lifting of the level duals to the next level is proved
from the source sampler of the manuscript (`nonempty_nodeDuals_succ`, `Jones/Lifting.lean`), and
that sampler is constructed from the level duals and the quotient families
(`sourceSampler_of_nodeDuals`, `Jones/SourceSamplerBuild.lean`). The level duals at level one
are constructed from a source sampler at source level zero, by the lifting at that level
(`nodeDuals_levelOne`, `Jones/LevelOne.lean`); they also give the level-zero step, so the
rank-loss input holds (`LevelOne.rankLossInput`) and the Jones bound is proved
(`BlockTriangular.jonesSqrtBound`).
Auinger's generation theorem, that every finite aperiodic monoid divides a Jones
monoid, is proved (`auingerGeneration`, `Jones/Auinger/`), from the Krohn–Rhodes
theorem for finite aperiodic monoids (`KrohnRhodes/`), Auinger's labelled Jones
monoids (`Jones/Labelled/`), his reset gadget and his marker embedding.
Its algebraic layer is formalized in `Tropical/Block/`: the block monoid,
block paths, Green-class endpoint products, and the finite local stream
reduction as an exact identity on visible macroletters. The diagonal
square-root prerequisite is stated as an explicit hypothesis, and the
hidden-atom source contracts are in `Tropical/HiddenAtoms/`, with ordinary
unit atoms as a proved instance, closure under fixed neighbourhoods (mass
inflation), the hidden neighbour OR, fixed-arity optimization on hidden
atoms, hidden colored inversion, two ordered streams on hidden atoms,
and hidden unitriangular products of every width (`hid:unitriangular`).
The diagonal hulls of a `J`-class, their paid access, nonregular classes
and the macroletter partition with its locator and scanner (canonical atom
access) are in `Tropical/Block/Hulls/`, conditional on diagonal products and
the products of the higher classes; the class step, the class induction and the
native extraction are in `Tropical/Block/ClassStep.lean`, `Induction.lean` and
`RootQuery.lean`. See the
[block triangular status](docs/tropical/BLOCK_TRIANGULAR_STATUS.md).

## M₂ square-root product bound

[`Dyck/M2/RootUpperBound.lean`](MonoidProduct/Dyck/M2/RootUpperBound.lean)
proves the unconditional O(√n) quantum query upper bound for full product over
arbitrary letters of the fifteen-element monoid M₂. The endpoints
`M2.product_queryCounts`, `M2.product_qQuery_sqrt`, and
`M2.product_qQuery_isBigO_sqrt` include length zero. The attained algorithm has
error at most 1/16 and a literal worst-case square-root query cap.
Stratified detectors, scale estimation, the physical reset finder, all-error
validity costs, purification, and exact boundary recursion are fully proved.
See the [formalization status and proof map](docs/m2-root/FORMALIZATION_STATUS.md).

## Dependencies

The library uses Lean **4.35.0-rc2** and Mathlib **v4.35.0-rc2**, pinned in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).
It depends on two further Lake packages, each pinned to a fixed commit in the
[lakefile](lakefile.toml):

- [QuantumQueryComplexity](https://github.com/troyjlee/quantum-query-complexity),
  for the quantum query model, adversary duality and composition, and the
  conversion of dual certificates into algorithms;
- [TCS formalizations](https://github.com/troyjlee/tcs-formalizations), for
  its `Sunflower` library, which provides the Rao–Bell–Chueluecha–Warnke
  sunflower bound (`Sunflower.RaoBCW`).

All three packages share the same Lean toolchain and Mathlib revision.

## Build

Install [elan](https://lean-lang.org/install/), then run from the repository
root:

```sh
lake exe cache get
lake build
```

The cache command fetches compiled Mathlib. The default build compiles the
`MonoidProduct` library and the `MonoidProductChecks` axiom checks, together
with the modules they import from QuantumQueryComplexity and Sunflower.
`LEAN_NUM_THREADS=1` is useful on machines with limited memory.

## Verification

The proof library is sorry-free.
[MonoidProductChecks.lean](MonoidProductChecks.lean), part of the default
build, uses `#guard_msgs` to require that each headline theorem depends on
exactly `[propext, Classical.choice, Quot.sound]`, the axioms of ordinary
classical mathematics in Lean. A new axiom or a `sorry` fails the build.

CI builds both targets and runs

```sh
python3 scripts/export-monoid.py --check-only
```

which scans the Lean sources and rejects imports outside the library,
Mathlib, QuantumQueryComplexity, Sunflower, and the Lean core.

Lean checks the encoded statements and proofs; comparing those statements
and definitions with the paper also requires mathematical interpretation,
which the paper correspondence records.

## License and attribution

Apache License 2.0. Formalization by Troy Lee, with AI-assisted development
using Claude and Codex. [CITATION.cff](CITATION.cff) provides citation
metadata for the software; please also cite the paper by Lee and Santha for
the mathematical results.
