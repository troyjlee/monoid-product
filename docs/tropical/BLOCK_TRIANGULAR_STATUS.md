# Block upper triangular max-plus products: formalization status

Source: `square-root-products-and-optimization.tex`, cited by LaTeX label.
Plan: [BLOCK_TRIANGULAR_FORMALIZATION_PLAN.md](BLOCK_TRIANGULAR_FORMALIZATION_PLAN.md).

This is a partial formalization. The square-root query theorem
`main:statement` / `main:block-product` is **not** proved in Lean; the
algebraic layer, the finite local stream reduction, the factor and source
contracts, their closure under fixed neighbourhoods (mass inflation), the
hidden neighbour OR and fixed-arity optimization on hidden atoms are. Its
statement is fixed as the definition `ProductSqrtBound`, and nothing assumes
it. No new axioms or unfinished proof placeholders are introduced. All names
below are in namespace `MonoidProduct.BlockTriangular` unless stated
otherwise.

## Proved: block algebra and block paths

`MonoidProduct/Tropical/Block/Defs.lean`, `Paths.lean`, `Special.lean`.

- **Representation.** `BMat m` holds Boolean matrices under the Boolean
  product, with the faithful multiplicative max-plus embedding `BMat.toTrop`.
  A `BlockConfig` fixes `k ≥ 1`, positive block sizes and, for each block, a
  finite aperiodic `Submonoid` of Boolean matrices. States are `Fin d` with
  `d = ∑ d_r`, identified with `Σ r, Fin d_r` by the explicit equivalence
  `BlockConfig.idx`.
- **Block letters.** `BlockLetter cfg` is a monoid under max-plus
  multiplication: lower blocks are `-∞`, diagonal blocks are images of elements
  of `D_r` (not necessarily triangular), and strictly upper blocks are
  arbitrary. `BlockLetter.diagHom : BlockLetter cfg →* ∏ r, D_r` reads the
  diagonal labels off the matrix. `BlockLetter.build` assembles a letter from
  its diagonal tuple and upper entries.
- **Products.** `wordMat` and `fullProd` give the exact product of a word; it
  equals the library's `linProd`, and its diagonal blocks are Boolean products
  (`diagBlock_wordMat`).
- **Block paths.** An entry of a product is the best weight of a state path
  whose block index never decreases (`wordMat_eq_sup_bpathMono`). Ordinary
  states may decrease inside a block. A block path makes at most
  `blk t − blk s ≤ k − 1` block changes. Its weight is `-∞` unless every stay is
  allowed, and then it is the sum of the entries used at the block changes
  (`tpathWeight_eq_ite`). Entries are `-∞` exactly when every block path is
  (`wordMat_eq_bot_iff`), and finite entries are attained (`exists_optimal_bpath`).
- **Special cases.** Scalar diagonal blocks give `UTrop k`
  (`scalarMulEquiv`); a single block gives its diagonal monoid
  (`oneBlockMulEquiv`).
- **Target statement.** `ProductSqrtBound cfg` fixes the quantifier order:
  one `C ≥ 0` for the configuration, then every finite record alphabet, letter
  map and length, with an attained native query count `q ≤ C·√n` at error
  `1/3` for the whole matrix. The empty word needs no query
  (`zero_mem_queryCounts_fullProd_zero`).

## Proved: Green classes and endpoint products

`MonoidProduct/Tropical/Block/Green.lean`, generic in a finite aperiodic
monoid and specialised to `D = ∏ r, D_r`.

- `alg:green`: stability, trivial `H`-classes, and a class is regular iff some
  product of two of its members stays in it. A nonempty product staying in a
  class is determined by its first factor's `R`-class and its last factor's
  `L`-class.
- `alg:endpoint-table`: `endpoint a R L`, on actual principal ideals.
- `alg:gap-product`: a nonempty product that stays in the class is the table
  entry at its endpoints. Survival in the class is a hypothesis, and the Brandt
  monoid check shows it cannot be dropped. `gapProd` returns the identity for
  empty gaps.
- Induction over `J`-classes from larger to smaller, measured by the number of
  classes strictly above (`jClass_induction`).

## Proved: the finite local stream reduction

`MonoidProduct/Tropical/Block/Clusters.lean`, `StreamPatterns.lean`,
`StreamUpper.lean`, `StreamLower.lean`, `StreamReduction.lean`.

- `alg:stream-reduction` as an exact identity on a visible word of
  macroletters (`wordMat_eq_sup_patternObjective`). The letters' diagonal
  tuples and their product's diagonal tuple lie in one `J`-class. Then every
  entry `(s, t)` with `blk s < blk t` is the maximum, over the valid patterns,
  of ordered objectives `max_{j₁ < ⋯ < j_t} ∑_r g_r(j_r)`
  (`alg:ordered-objective`, `orderedObjective`).
- A pattern (`Pattern`) records the number and lengths of the clusters of
  selected letters, the states before and after each selected entry, a
  representative of each internal gap's `R`- and `L`-label, and whether the
  prefix and suffix gaps are empty. The pattern type is finite, and its
  cardinality is explicit and depends only on the configuration
  (`card_pattern`). Its validity conditions involve the pattern alone: identity
  evolution between adjacent selections, and the fixed Boolean test of each
  internal gap against the endpoint table.
- Each stream is a function of the window of radius `k` around its index,
  with sentinels, and of the prepared first and last diagonal labels
  (`stream`, `stream_window`). It reads the letters just before and just
  after its cluster: a one-letter gap is tested on that single letter from
  both sides.
- Cluster shifts `j_r = i_r − σ_r` and `alg:strict-shift`
  (`Pattern.strict_shift`, in integer arithmetic). On the path side, the
  clusters of selected positions are the level sets of `c_q − q`
  (`Clusters.lean`).
- Both directions are proved: objective ≤ entry by splitting the product at
  cluster boundaries (`patternObjective_le`); entry ≤ objective by building the
  pattern of an optimal block path (`pathPattern_valid`,
  `tpathWeight_le_patternObjective`).
- `exists_stream_reduction` displays the quantifier order: patterns, widths
  (between `1` and `k − 1`) and streams first, then the length and the word.
  `wordMat_entry_cases` covers the remaining entries: `-∞` below the block
  diagonal, and the product's diagonal tuple on the diagonal blocks.

## Proved: exact composition and the source contracts

`MonoidProduct/Tropical/ProfileCompose.lean`, `Block/DiagonalRoot.lean`,
`HiddenAtoms/Interface.lean`, `HiddenAtoms/UnitAtoms.lean`.

- **Composition with inputwise profiles.** The library's exact-history layer
  (`Tropical/ExactHistory.lean`, `ExactHistoryRandom.lean`, namespace
  `MonoidProduct.Tropical.ExactHistory`) already gives `adv:history` with
  pointwise profiles: one factorization bounding both loads, retained
  histories with a single final output mask, promise restriction, and finite
  public seeds. Added here: joint outputs (`HasProfile.pair`) and shared-query
  substitution (`HasProfile.substitute_weighted`, `HasProfile.substitute`),
  with an outer factorization on a promise of derived words and inner
  factorizations on the original, possibly overlapping, positions.
- **The diagonal prerequisite as a hypothesis.** `DiagonalRootFamily M A`:
  one coefficient `A` such that, for every finite record alphabet, letter map
  into `M` and length `n`, the ordered product has a total clean factorization
  of cost `A √n`. Window, promise and block-diagonal forms
  (`DiagonalRootFamily.window`, `promise`, `diagonal_window`, `diagonal_full`)
  restrict the family and pull it back along coordinate embeddings, so they
  introduce no new product oracle. Nothing proves an instance for a nontrivial
  monoid.
- **Hidden atoms** (namespace `MonoidProduct.HiddenAtoms`). A `Partition`
  fixes a public host `[lo, hi)` of integer ticks; each input determines its
  boundaries, hence consecutive half-open atoms, and their payloads.
  `HasLocator` is the containing-atom contract with profile `c √(mass)`;
  `HasScanner` is the size-capped first/last center scan of
  `hid:strong-interface` (real scale `R`, real window of length at most `R`,
  cap `2R`, cost `κ √R`); `HasStrongInterface` combines them, keeping the
  scanner as a separate hypothesis. Proved properties: positive masses, exact
  total mass, endpoint ownership, sentinels outside the host, promise
  restriction, whole-atom restriction with shared boundaries (a subhost's
  scans are the parent's on the clipped window), window clipping with
  unchanged scale and cap, right identity padding, lattice refinement, and the
  conversions of real points and of the manuscript's right-closed atoms to
  ticks. Every contract is stated on the original physical oracle; supports
  may overlap.
- **Unit atoms.** `unit_hasStrongInterface`: ordinary positions with payload
  `φ(x_i)` satisfy the strong interface with `c = 2`, `K = 3/2`.

## Proved: fixed-neighbourhood closure by mass inflation

`MonoidProduct/Tropical/HiddenAtoms/Neighbors.lean`, `Walk.lean`, `Decode.lean`,
`Coverage.lean`, `Anchors.lean`, `ScannerLocator.lean`, `RootPrep.lean`,
`Inflation.lean` (namespace `MonoidProduct.HiddenAtoms`).

- **Statement** (`mass:inflation`, `massInflation`). From a base partition with
  locator coefficient `c` and scanner coefficient `κ`, a radius `h` and derived
  records `G` of the base atoms at offsets `-h, …, h` (sentinel `none` beyond
  the host): the root context (the two inflated host ends) has profile
  `4 h c √L`; the inflated host has mass between `L` and `(2h+1) L`; on every
  root fiber the inflated partition `inflate` has the strong interface, with
  scanner coefficient `(24h + 20) κ` and locator coefficient `16 (24h + 20) κ`,
  on the original source map.
- **Coordinates.** Neighbours are reached by the boundary maps `nextB`, `prevB`
  and their iterates, which stay at the host ends (global padding); atom
  ordinals are never used. `inflY = ∑_{s=-h}^h x_{i+s}`; the inflated mass of an
  atom is exactly the span of its neighbourhood (`inflMass_eq`).
- **Capped neighbour primitive** (`stepR_eq`, `stepL_eq`): a scan returns the
  next (previous) atom exactly when it is below the cap, so an oversized
  neighbour's payload is never returned. Walks of `2h + 1` steps have constant
  profile (`hasProfile_walkR`, `hasProfile_walkL`).
- **Scanner.** Two base anchors at `p = a/(2h+1)` (resp. `b/(2h+1)`), walks from
  them, and public decoding of the explored runs (`Decode.lean`).
  `inflate_firstIn_eq_out` and `inflate_lastIn_eq_out` prove that the decoded
  answer is the inflated scan on every input: reported atoms are genuine
  (`mem_pool`) and the target is always covered (`firstTarget_loc`,
  `lastTarget_loc`, `covered_first`, `covered_last`, `known_of_anchor_left`,
  `known_of_anchor_right`), including the host ends and the case where `p`
  lies in the atom just outside the target neighbourhood.
- **Locator.** Derived from the inflated scanner by the general lemma
  `HasScanner.hasLocator` (scans of doubling scale around the tick, stopping at
  the first answer containing it; coefficient `16 κ`). The manuscript instead
  starts from a base lookup at `q/(2h+1)` and explores at doubling scales; the
  bound has the same form.
- **Not included:** the remark on arbitrary fixed mass caps `aR`.

## Proved: hidden neighbour OR

`MonoidProduct/Tropical/HiddenAtoms/NeighborOr/` (`Defs`, `Geometry`, `History`,
`Ledger`, `Preparation`, `Recursion`; namespace `MonoidProduct.HiddenAtoms.NeighborOr`).

- **Statement** (`hid:neighbor-or`, `hasProfile_neighborOr`). For a partition
  with the containing-atom locator of coefficient `c` and public Boolean
  functions `v` of an atom and `e` of two adjacent atoms (endpoints and
  payloads, no ordinal), the OR of `v` over the atoms of the host and of `e`
  over its adjacent pairs has profile `10^7 c √L`. Only the locator is used.
- **Recursion** (`adv:erasure`, through the library's promised recursion
  `NeighborORPromised.root_profile`). States are whole-atom subhosts `[a, b)`;
  the pivot is a public tick of the middle quarter; its atom and its two
  neighbours inside the subhost are located; a true tested value ends the
  branch; otherwise the atom is erased, leaving the children `[a, s)` and
  `[t, b)` with no edge across the erasure (`target_split`). Each nonempty child
  gets one public uniform sample, `U = √(D/M)`, with exact moments
  (`sample_mean`, `sample_sq_le`).
- **Ledger.** Potential `Φ = ∑ d^{3/2}` and budget `B (10000 √L - Φ/L)` with
  `B = 1000 c`. The expected preparation is at most `49 c Φ/L` against a saving of
  `100 c Φ/L` (`preparation`), and the continuation saves enough in every case
  (`continuation_saved`): terminal, two children after a small or a large
  erasure, and one or both children empty (`adv:reciprocal` via
  `exact_reciprocal_bounds`). Subhosts of mass at most `16` are solved by
  locating every tick (`base_family`).

## Proved: optimization on hidden atoms

`MonoidProduct/Tropical/HiddenAtoms/Chan/` (`Optimizer`, `Cuts`, `Hidden`,
`HiddenMax`) and `NeighborOr/Subhost.lean` (namespace `MonoidProduct.HiddenAtoms`).

- **`opt:chan`** (`Chan.hasProfile_hiddenOpt`, `Chan.qQueryOn_hiddenOpt_le`). An
  objective `F` on whole-atom subhosts with threshold tests `τ < F` (every `τ`,
  including `-∞`) of clean cost `K c √|u|`, and a crossing value of cost
  `K_b c √|u|` with `F u = max (V_cross, F over the cut children)`, has clean cost
  `200 (K + 2 (K_b + 256)) c √L` and a bounded-error algorithm with the literal
  query cap `8192 (1 + …)`. The cut children are the whole-atom gaps left by
  removing the atoms that meet `256` public cut ticks (`cutChildren`, located at
  cost `256 c √|u|`; atom partition `subStarts_eq_cut_union`).
- **Route.** The general optimizer `Chan.hasProfile_optimize` works on exact
  factors: for each public seed (a fresh uniform order of the children at every
  node) the whole recursive procedure (incumbent the crossing value, a
  threshold test per child, recursion only on strict improvement) is one exact
  history, masked once; averaging over seeds bounds the profile by the expected
  selected cost, and the strict-record expectation (`H₂₅₆/√128 < 1`) bounds that.
  The manuscript instead runs a native algorithm with bounded-error calls, a
  first-error coupling and a Markov cap; the native query cap here comes from
  the uniform extraction theorem applied to the clean bound.
- **Hidden maximum** (`Chan.hasProfile_hiddenMax`): assuming only the locator,
  the maximum of any public score over the atoms of the host has clean cost
  `200 (10^7 + 1536) c √L`, with threshold tests from the hidden neighbour OR on
  subhosts (`NeighborOr.hasProfile_target_valid`).

## Remaining obligations

1. Colored inversion on weighted hidden atoms and the two-stream encoding
   (`hid:cip`, `hid:twostream`), building on the hidden neighbour OR, the
   erasure recursion and hidden-atom optimization; the hidden unitriangular theorem
   `hid:unitriangular`, against the interface above.
2. Physical diagonal hulls, macroletters and their access (`alg:hull-gap`,
   `alg:atom-access`, `alg:nonregular`), producing instances of the interface
   above, to which mass inflation then applies.
3. Combining the stream reduction with mass inflation and the hidden
   unitriangular theorem, which gives a paid implementation on hidden
   macroletters; then the block theorem conditional on a diagonal square-root
   family, and its native extraction.
4. The diagonal prerequisite itself, an instance of `DiagonalRootFamily`:
   a square-root full-product theorem for the fixed finite aperiodic diagonal
   monoid. The manuscript obtains it
   through the Jones development and Auinger's theorem; neither is complete in
   Lean.
