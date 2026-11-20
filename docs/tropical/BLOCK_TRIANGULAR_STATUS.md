# Block upper triangular max-plus products: formalization status

Source: `square-root-products-and-optimization.tex`, cited by LaTeX label.
Plan: [BLOCK_TRIANGULAR_FORMALIZATION_PLAN.md](BLOCK_TRIANGULAR_FORMALIZATION_PLAN.md).

This is a partial formalization. The square-root query theorem
`main:statement` / `main:block-product` is proved in Lean **conditional on the
diagonal square-root family** `DiagonalRootFamily cfg.Diag A` (the manuscript's
`jt:aperiodic`), which is the only remaining hypothesis: for every configuration
with such a family, `productSqrtBound_of_diagonalRoot` proves the target
statement `ProductSqrtBound cfg`, with a coefficient fixed from the configuration
and `A` before the alphabet and the length. The diagonal family is closed under
division and finite direct products (`jg:division-closure`), and it is proved for
finite commutative aperiodic monoids, Rees matrix monoids over the trivial group,
the Boolean unitriangular monoids `UT_k(𝔹)` and the partial-translation monoids
`Mₖ`. The theorem is therefore unconditional whenever every diagonal block divides
a finite direct product of such monoids: for example commutative diagonal blocks,
diagonal entries `0` or `-∞`, unitriangular Boolean blocks and partial-translation
blocks, as well as scalar diagonal blocks, i.e. max-plus upper unitriangular
products (`productSqrtBound_scalar`). For a general finite aperiodic diagonal
monoid the family is proved conditionally on one named statement that is not
formalized, the square-root bound for Jones monoids on the hook–identity alphabet
(`JonesSqrtBound`): Auinger's generation theorem (`AuingerGeneration`) is proved
(`auingerGeneration`), and `productSqrtBound_of_jonesSqrtBound` gives the theorem
for every configuration from `JonesSqrtBound` alone. The rank ladder of `jt:jones`
is proved as well, so `JonesSqrtBound` follows from the rank-loss input of that
ladder (`JonesRankLoss`, `jonesSqrtBound_of_jonesRankLoss`), the transfer step of the
manuscript; `J_3` has a family unconditionally (`hasRootFamily_jones_three`). Through a formalized
Krohn–Rhodes theorem for finite aperiodic monoids, Auinger's theorem is equivalent
to `ResetCascadeJones`: every cascade of two-state resets divides a finite direct
product of Jones monoids, which is proved too (`resetCascadeJones`). The
algebraic layer, the finite local stream reduction, the factor and source
contracts, their closure under fixed neighbourhoods (mass inflation), the
hidden neighbour OR, fixed-arity optimization on hidden atoms, hidden
colored inversion, two ordered streams on hidden atoms, hidden
unitriangular products of every width (`hid:unitriangular`), the diagonal hulls
of a `J`-class with their paid access, nonregular classes, the macroletters as a
hidden partition with the strong interface (canonical atom access), the class
step and the class induction are all proved. No new axioms or unfinished proof
placeholders are introduced. All names below are in namespace
`MonoidProduct.BlockTriangular` unless stated otherwise.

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
  introduce no new product oracle. Instances for particular monoids are proved
  later (see "Proved: division closure and diagonal root families").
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

## Proved: hidden colored inversion

`MonoidProduct/Tropical/HiddenAtoms/Cip/` (`Defs`, `Semantics`, `Summary`,
`Search`, `LeftSearch`, `Geometry`, `Average`, `History`, `Ledger`,
`Preparation`, `Recursion`, `Unit`) and `HiddenAtoms/Reflect.lean` (namespace
`MonoidProduct.HiddenAtoms`).

- **`hid:cip`** (`Cip.hasProfile_cip`, `Cip.qQueryOn_cip_le`). Every atom carries
  one record `rec (start, stop, payload) ∈ CRecord ℝ` (idle, red `R(α)` or blue
  `B(β)`); a colored inversion is a red atom strictly before a blue atom of larger
  value, in atom order. With only the containing-atom locator of coefficient `c`
  (no scanner), colored inversion over the atoms of the host has clean cost
  `cipConst c √L`, `cipConst = 10^8 (1 + cr)`, `cr = 20 (1 + ks)`,
  `ks = 400 (10^7 + 1536)`, independent of the partition, the records and the
  value alphabet, and a bounded-error algorithm with the literal cap
  `8192 (1 + cipConst c √L)`.
- **Summaries.** The extremum summary of a whole-atom interval (maximum of `-α`
  over red atoms, of `β` over blue atoms) is two hidden maxima on the restricted
  partition (`Cip.hasProfile_summ`, cost `ks c √M`); it is good exactly for a
  compatible interval (`Cip.good_summ_iff`). No colored-inversion subroutine is
  used.
- **Exact radius search** (`Cip.rsearch`, `Cip.hasProfile_rsearch`,
  `Cip.rsearch_det`). From a known compatible prefix, doubling rounds locate the
  atom of the probe tick and summarize the prefix through it; at the first
  failure, a cached bisection on the unknown whole-atom interval summarizes only
  the atoms between the cache and the located midpoint atom. The transcript costs
  `cr c (√R + ovR)` and determines the radius end `rad` and the right guard; the
  overshoot charge `ovR` is the root mass of the atom of the tick
  `min (s + 2R - 1) (b - 1)` (the failed probe's atom is that atom or has mass at
  most `R`). The doubling rounds summarize `[s, stop H)` from scratch rather than
  only the extension, at the same order of cost.
- **Bands.** The left extension of a band is the radius search of the reflected
  partition (`Partition.reflect`, ticks `p ↦ lo + hi - p`, the same input and
  payloads; `HasLocator.reflect`), so compatibility, radii and overshoots
  transfer (`Cip.compat_reflect`, `Cip.rad_reflect`, `Cip.hasProfile_lsearch`).
  The band outcome (`Cip.classify`) is a positive certificate for a blue right
  guard or a red left guard, a negative one for a compatible whole subhost, and
  otherwise the erasure of the guarded band with the exact identity
  `cip u = cip (a, w) || cip (v, b)` (`Cip.classify_term`, `Cip.cip_split`).
- **Ledgers.** The potential `Φ = ∑ d √R` (`Cip.phi`) satisfies
  `∑ d^{3/2} ≤ Φ ≤ L^{3/2}`, restriction monotonicity (`Cip.phi_restrict`) and the
  weighted loss `Φ ≤ Φ_- + Φ_+ + 2 d √L` (`Cip.phi_loss`). Averages over a uniform
  pivot: band average `∑ d √(band) ≤ (3/2) Φ` (`Cip.band_average`, plateaus of
  the radius end are initial segments of their band) and the overshoot averages
  (`Cip.ovR_average`, `Cip.ovL_average`). Auxiliary samples are exact child radii
  at uniform ticks, `U = √(R/M)`, with `E U = Φ_child/M^{3/2}` and `E U² ≤ E U`
  (`Cip.samples_mean`, `Cip.samples_second`). The round is closed by the existing
  promised reciprocal-weight recursion (`Cip.preparation`,
  `Cip.continuation_saved`, `Cip.localData`).
- **Unit atoms** (`Cip.unit_cip_eq`, `Cip.CIP_qQuery_le`): ordinary colored
  inversion over a finite totally ordered alphabet is the unit-atom instance
  (values replaced by their ranks), giving
  `qQuery (CIP n) (1/3) ≤ 8192 (1 + 2 cipConst √n)`, a second proof of the
  colored-inversion square-root bound.

## Proved: two ordered streams

`MonoidProduct/Tropical/HiddenAtoms/Stretch.lean` and `TwoStream.lean`
(namespace `MonoidProduct.HiddenAtoms`).

- **`hid:twostream`** (`TwoStream.hasProfile_twoStream`,
  `TwoStream.qQueryOn_twoStream_le`). For two fields `u, v : ℕ × ℕ × P → Trop`
  of the located atoms (a missing field is `-∞`) and a threshold `τ : Trop`, the
  predicate "some atom `s` strictly before an atom `s'` has `τ < u(s) + v(s')`"
  (`TwoStream.Pred`) has clean cost `cipConst c √(2L)` with only the
  containing-atom locator of coefficient `c`, and the literal cap
  `8192 (1 + cipConst c √(2L))`. Finite thresholds may be negative
  (`TwoStream.pred_coe_iff`); for `τ = -∞` the predicate is the existence of an
  ordered pair of finite fields (`TwoStream.pred_bot_iff`).
- **Stretching** (`Partition.stretch`). Every atom `[s, t)` becomes the two atoms
  `[2s, s + t)` and `[s + t, 2t)` of the original mass; the payload of a half is
  the original answer and the side. A containing query at a stretched tick `p` is
  the original one at `p / 2` (`Partition.stretch_locate`, `Partition.stretch_mass`),
  so the locator keeps its coefficient (`Partition.HasLocator.stretch`).
- **Encoding.** The left half carries `B(v)` and the right half `R(τ - u)`
  (`B(1)` and `R(0)` for `τ = -∞`; idle for a missing field). A colored inversion
  of the stretched records is exactly an ordered pair of distinct atoms above the
  threshold (`TwoStream.pred_iff_inv`, `TwoStream.twoStream_eq_cip`): blue before
  red inside an atom rules out using both fields of one atom. Hidden colored
  inversion on the stretched partition, of host mass `2L`, gives the bound; its
  whole-atom subhosts keep the stretched locator and the original source map even
  when a child endpoint separates the two halves of one atom.
- **Ordinary arrays** (`TwoStream.unit_pred_iff`,
  `TwoStream.unit_twoStream_qQuery_le`): `∃ i < j, τ < fu (x i) + fv (x j)` for
  fields of a finite alphabet and every `τ : Trop` has
  `qQuery ≤ 8192 (1 + 2 cipConst √(2n))`; with `u = -z`, `v = z` this is the stock
  threshold `τ < z_j - z_i` for thresholds of every sign.

## Proved: hidden unitriangular products through width three and numerical completion

`MonoidProduct/Tropical/HiddenAtoms/Utri/` (namespace
`MonoidProduct.HiddenAtoms.Unitriangular`). The letters are `k × k` max-plus
matrices of the located atoms, `L : ℕ × ℕ × P → TMat k`.

- **Semantics.** `hprod A L u x` is the ordered product of the letters of the
  atoms whose left end lies in `u = [a, b)`, and `product A L x` is the product
  over the host. It splits at every tick (`hprod_split`), an atom alone gives its
  letter (`hprod_atom`), it is the project's ordered product `linProd` of the
  sorted atoms (`hprod_eq_linProd`), and a whole-atom subhost has the parent's
  product (`product_restrict`).
- **Bound statements.** `PureBound k C`, `ThresholdBound k T` and `UtriBound k C`
  quantify over every promise, payload type and physical source with the strong
  interface of coefficients `c`, `K c`, and over all letters (pure, pure with a
  real top threshold, unitriangular). The profile is `C (1 + K) c √L` with `C`
  fixed first, so it is uniform over all finite numerical alphabets.
  `UtriBound k C` is the statement of `hid:unitriangular`.
- **Numerical completion** (`hid:completion`, `pureBound_of_thresholdBound`): the
  full products of pure width `k + 1` and the top thresholds of pure width `k + 2`
  give the full products of pure width `k + 2`. The optimizer of `opt:chan` runs on
  the top entry with the crossing value `crossVal` (the cut letters and the
  children's products with erased tops, `topEntry_hprod_eq_foldr`); two products
  of width `k + 1` give all proper entries.
- **The pure base** (`hid:pure-base`): `thresholdBound_two` is the vertex-only
  hidden OR and `thresholdBound_three` is two ordered streams; with the
  completion step they give `pureBound_two` and `pureBound_three`.
- **State paths** (`utriBound_of_pureBound`): the `2^k` pure chain products
  (`chainLetter`, `product_eq_sup_chain`) determine the product of arbitrary
  unitriangular letters, so pure bounds up to width `k` give `UtriBound k`.
- **Widths at most three** (`utriBound_le_three`, `qQueryOn_product_le`):
  `hid:unitriangular` for `k ≤ 3` with coefficient `16 · widthThreeConst`, and the
  literal native cap `8192 (1 + C (1 + K) c √L)`. On ordinary arrays
  (`Checks.unit_utri_qQuery_le`) the exact product of `n` unitriangular matrices of
  width at most three from any finite alphabet has
  `qQuery ≤ 8192 (1 + 80 · widthThreeConst · √n)`.

The width step for pure width `k ≥ 4` is the proof of `ThresholdBound (k + 2)`
from `PureBound (k + 1)` that the completion step and the state-path reduction
then turn into `hid:unitriangular` for every width. Its saturation geometry and
its macro-atoms are formalized in the next two sections.

## Proved: saturation geometry of hidden words

Same directory and namespace; pure letters of width `k + 4`, and every cost
assumes the full products of pure width `k + 3` (`PureBound (k + 3) C`) on the
strong interface.

- **Saturation** (`hid:U`). `widest M` is `U(M)` with zero-based states and
  `Sat τ M` is `τ < U(M)`; it reads only proper entries (`widest_eraseTop`).
- **Center-assigned words.** `cStarts A x a b` are the atoms whose center lies in
  the real window `[a, b)` and `cprod` is their ordered product. Centers increase
  with the atoms, so a window's word is a contiguous run: it splits at every real
  point (`cprod_split`), it is the product of its whole-atom span
  (`cprod_eq_hprod_span`), and on a whole-atom window it is the product of the
  subhost (`cprod_eq_hprod`). Two distinct atoms centered in a window have mass
  below twice its length (`mass_lt_of_two`). Saturation persists under
  contiguous extension (`sat_cprod_mono`), words of at most one atom are
  unsaturated, and unsaturated words have top entry at most `τ`.
- **The fixed dyadic tree** (`hid:dyadic`). The array development's tree
  `DyadicNode D` is placed at the host's left end; a node is assigned the atoms
  whose center lies in it (`nStarts`, `nprod`), even when they extend beyond it.
  Nodes past the host end are assigned nothing, which replaces padding. Hulls
  (`IsHull`) are the minimal saturated nodes; saturation passes to ancestors
  (`nodeSat_hereditary`), a node is saturated iff it contains a hull
  (`nodeSat_iff_exists_hull`), both children of a hull have atoms, the span of a
  hull's word satisfies `hid:hull-span` (`hull_span`), and distinct hulls have
  disjoint intervals and words (`hull_separated`, `hull_disjoint`). The capped
  word of a hull is its proper word with the capped interior cross of its two
  children as top entry (`hull_cap_eq`, `hid:hull-cross`).
- **Paid node access** (`hid:node-geometry`). `winSpan` and `winProper` read a
  window with the size-capped scans and then compute two products of width
  `k + 3` on the scanned whole-atom span; they are defined on every input, and
  they are exact when the window's atoms have mass at most twice the scale
  (`winProper_eq_some`). Saturation tests (`hasProfile_nodeSat`) and capped hull
  words (`hullCap`, `hullCap_eq`, `hasProfile_hullCap`) cost
  `O(accConst C (1 + K) c √|Q|)` with `accConst C = 4 + 8C`. A node whose scans
  miss a lone large atom is unsaturated anyway.
- **Gaps** (`hid:gap`). A whole-atom window containing no hull is tiled by its
  ordered maximal dyadic tiles; each tile assigns only atoms of mass at most
  four times its length (`tile_mass_le`) and is unsaturated, so the capped ordered
  product of the paid tile words is the capped word of the gap (`gapCap_eq`), at
  profile `32 accConst C (1 + K) c √(g₂ - g₁)` (`hasProfile_gapCap`).
- **Hull scans** (`hid:hull-scan`). The descent (`descend`, `descendR`) finds the
  first or last hull below a saturated node at geometric cost; the first or last
  hull lying in a public window (`firstHull`, `lastHull`), the hull crossing a
  tick with a height cap (`crossHull`), and the first or last hull midpoint in a
  window among hulls of capped height (`firstMid`, `lastMid`) all have profile
  `O(accConst C (1 + K) c √R)`.

## Proved: macro-atoms, the width step and every width

Same directory and namespace; pure letters of width `k + 4`, and every cost
assumes `PureBound (k + 3) C` on the strong interface. `q` is the last hull of
the input (`IsLastHull`), found by the paid `lastHull` on the whole tree
(`lastHull_root_eq_some_iff`).

- **Macro-atoms** (`hid:sources`). `macroPart A L τ q` is a hidden partition of the
  same host whose boundaries are the host ends and the midpoints of the hulls
  other than `q` (`preHulls`, `mbd`). The source word of a macro-atom
  (`source`, `srcEnd`) is the word of the atoms centered from the right end of the
  hull at its left boundary to the right end of the hull at its right boundary:
  the atoms after the hull `H_{i-1}` through `H_i` (`nhi_le_center_iff`,
  `center_lt_nlo_iff`). The last source runs to the host end and contains `q` and
  the hull-free tail. The sources tile the word (`product_eq_sources`) and each is
  saturated (`sat_source`). The payload of a macro-atom is its capped source word.
- **The hidden OR** (`hid:adjacent`). On an input whose last hull is `q`, the top
  threshold is the neighbour OR on the macro-atoms of the vertex flag (capped
  source top above `τ`) and the neighbouring flag (an interior cross of two
  adjacent payloads above `τ`) (`threshold_iff_target`, from the list form
  `lprod_gt_iff_adjacent` of the neighbouring-block identity). Without a hull the
  threshold fails (`not_threshold_of_no_hull`).
- **The macro-atom locator** (`hid:macro-locator`). A doubling search
  (`round`, `search`) looks for the nearest hull midpoints on both sides of a point
  within distance `2^r`, among hulls of length at most `2^(r+1)`, with windows
  clipped below `q`'s midpoint. A decisive round names the macro-atom
  (`round_correct`), and the search is decisive by the macro-atom's scale
  (`done_of_mass_le`, `two_pow_firstDone_le`). The payload is computed from the
  incident hulls (`payload`, `payload_eq`: their spans, then `gapCap` and `hullCap`;
  for the last macro-atom also `hullCap q` and the tail). On every promise whose
  inputs have last hull `q` the macro partition has the containing-atom locator
  with coefficient `20000 accConst C (1 + K) c` (`hasLocator_macroPart`,
  `hid:macro-profile`).
- **The width step** (`thresholdBound_step`, `hid:threshold-cost`): `lastHull`,
  then on each of its fibers the hidden neighbour OR on the macro-atoms, gives
  `ThresholdBound (k + 4) (10^12 accConst C)`; with the completion step,
  `pureBound_step`.
- **Every width** (`pureBound_all`, `utriBound_all`): `PureBound k (pureConst k)`
  for every `k`, and `hid:unitriangular` for every width with coefficient
  `utriConst k = 2^(k+1) ∑_{r ≤ k} pureConst r`, uniform over all finite numerical
  alphabets, with the native cap `qQueryOn_product_le_utriConst`. On ordinary
  arrays (`SourceChecks.unit_utri_qQuery_le_all`) the exact product of `n`
  unitriangular matrices of any width `k` from any finite alphabet has
  `qQuery ≤ 8192 (1 + 5 · utriConst k · √n)`.
- **Departures.** The manuscript keeps `H_s` and the hull-free tail as a literal
  known right context after a separate preprocessing. Here only `q = H_s` is
  fixed (the fiber of `lastHull`), and the locator of the last macro-atom
  recomputes that context, still at cost `O(√D_s)`; the early exit on a positive
  suffix is the vertex flag of the last macro-atom. The search's hull-length cap
  is `2R` instead of `4R`. The tree has depth `⌈log₂ L⌉` without padding, and "no
  hull" replaces a separate root saturation test.

## Proved: diagonal hulls, hull access and macroletters

`MonoidProduct/Tropical/Block/Hulls/`, namespace
`MonoidProduct.BlockTriangular.Hulls`. A word of block letters is read through a
letter map from the physical records on a finite promise; `wprod` is the weighted
product of a position interval (identity padding past the word, free) and `dprod`
its diagonal tuple. Everything is conditional on two hypotheses:
`DiagonalRootFamily cfg.Diag A`, and `AboveFamily cfg a C`, the weighted products
of every `J`-class strictly above the class of `a` with one coefficient
(`ClassFamily cfg b C`: profile `C √n` on every promise where the whole word's
diagonal tuple lies in the class of `b`). The class induction of the block
theorem below derives `AboveFamily` from the diagonal family, and the diagonal
family is proved for the monoids listed under the division closure.

- **Checked higher-class calls.** `checkedProd` computes the diagonal tuple of an
  interval first and calls the promised routine of that tuple's class only on its
  fibers strictly above `a` (`hasProfile_checkedProd`, `2 (A + C) √R`). Every
  higher-class product below goes through it, so each such call is preceded by a
  diagonal-class check in the exact history. `ClassFamily.window`,
  `hasProfile_dprod`: windows of the word.
- **Intrinsic hulls.** On the fixed dyadic tree of the positions, a node is
  saturated when its diagonal tuple lies in the ideal below the class (`NodeSat`),
  and a hull is a minimal saturated node (`IsHull`). Saturated leaves are hulls
  (`isHull_leaf_iff`), unlike the numerical saturation of the unitriangular
  development. Saturation is hereditary, an internal hull has two unsaturated
  children (`isHull_iff_children`), every saturated node contains a hull, and
  distinct hulls are disjoint. On the promise `InClass` (the whole word's diagonal
  tuple in the class) an unsaturated node lies strictly above the class, every
  interval containing a hull lies in it, and a hull exists.
- **Hull and gap access** (`alg:hull-gap`). Whole-hull test and first or last hull
  of a window (`firstHull`, `lastHull`: all maximal cover nodes tested, then a
  descent, `80 A √R`; only dyadic nodes are tested, never the window itself). The
  weighted product of a hull from its two children (`hullProd`, a leaf is read
  directly, `8 (1 + A + C) √len`), and of a window containing no whole hull from
  its cover tiles (`freeProd`, `32 (1 + A + C) √R`; the window's own product may
  lie in the class). The hull containing a position (`coverHull`) and the first or
  last hull midpoint in a window among hulls of capped height (`firstMid`,
  `lastMid`, `400 A √(2^h)`); longer crossing hulls are filtered, never paid.
- **Nonregular classes** (`alg:nonregular`). A nonregular class has at most one
  hull on the promise (`hull_unique`), and its weighted products follow from the
  hypotheses with coefficient `1000 (1 + A + C)` (`classFamily_of_nonregular`):
  find the hull, then the product before it, the hull, and the product after it.
- **Macroletters** (`alg:source-delimiters`). With `q` the last hull
  (`IsLastHull`, found by the paid `lastHull` of the whole tree), the delimiters
  are the host ends and the midpoints of the other hulls (`preHulls`, `mbd`), and
  `macroPart q` is a hidden partition whose payload is the macroletter `source`:
  the weighted product of `(r_{i-1}, r_i]`, from the end of one hull to the end of
  the next, with the last macroletter running to the end and containing `q` and
  the final tail. The macroletters multiply to the word (`macroWord_prod`), each
  lies in the class on the promise (`class_source`), and each represents at most
  as many positions as its atom's mass (`srcSpan_le_mass`).
- **Departures.** Midpoints use the manuscript's own factor-two rescaling: position
  `i` occupies the ticks `[2i, 2i + 2)` and the hull `[l, r)` has midpoint tick
  `l + r`, so masses double. Hull searches use diagonal calls only, so they cost
  `O(A √R)`, below the manuscript's `O((A + C) √R)`. The tree extends past the word
  with free identity padding. All cover nodes are tested instead of stopping at
  the first saturated one (same bound). The midpoint cap is a height cap with
  window length at most `2^(h+1)` ticks, so hulls inside the window satisfy it
  automatically.

## Proved: canonical atom access

`MonoidProduct/Tropical/HiddenAtoms/DelimScan.lean`, `DelimScanLast.lean`, and
`MonoidProduct/Tropical/Block/Hulls/Delims.lean`, `AtomPay.lean`, `ScanFirst.lean`,
`ScanLast.lean`, `Access.lean`. Conditional on the same two hypotheses, on every
promise in the class whose last hull is `q` (the fiber of the paid last-hull
search), the macroletter partition `macroPart q` satisfies the strong hidden-atom
interface (`alg:atom-access`).

- **Scans from delimiter searches**, for any hidden partition
  (`firstIn_eq_pick`, `lastIn_eq_pick`). Let `m` be the integer mass cap of the
  scale `R` and `E` a *visible* set of boundaries (`VisibleSet`): it contains both
  ends of every atom of mass at most `m`, and a boundary outside `E` between two
  elements of `E` forces them more than `m` apart. Then the first scan of a window
  `[α, β)` of length at most `R` is decided by three searches of `E`: the last
  element `p` in `[α - m, α]`, the first `q` in `(α, α + m]`, and the first `r` in
  `(q, q + m]`. It reports `[p, q)` if that pair passes the scan test, otherwise
  `[q, r)` if that pair passes, otherwise nothing. The last scan is the mirror
  image, with `[β - m, β)`, `[β, β + m]` and `[p - m, p)`. This is the
  manuscript's `p`, `q`, `r` argument with the strict and weak conventions of
  half-open atoms and windows.
- **Visible delimiters** (`visDelims`): the host ends and the midpoints of the hulls
  left of `q` of height at most `h`; they form a visible set for every cap
  `m ≤ 2^h` (`visibleSet_visDelims`), because a hull midpoint is at least half the
  hull length from every other delimiter (`len_le_of_mem_mbd`). The first or last
  visible delimiter of a window is one capped midpoint search of the window clipped
  before `q`'s midpoint plus the literal sentinels (`isMinIn_firstOf`,
  `isMaxIn_lastOf`); `q`'s midpoint is not a delimiter. Distinct nodes have
  distinct midpoints (`dmid_injective`), so the represented word of an atom is a
  public function of its endpoints (`srcEnd_eq_pubEnd`).
- **Paid macroletters** (`atomPay`): the hull-free gap from the end of the left
  hull to the right hull, then that hull; for the last atom the gap up to `q`, `q`
  and the hull-free final tail. On the promise it is the macroletter at every atom
  (`atomPay_eq`), and its cost is at most `72 (1 + A + C) √mass` (`payCost_le`).
  Only pairs of mass at most the cap are ever paid for.
- **The scanner and the locator.** The paid scans (`firstScan`, `lastScan`: three
  capped midpoint searches and one payload) equal the scans of the partition on the
  promise and cost `scanConst A C √R` with `scanConst A C = 10000 (1 + A + C)`
  (`hasProfile_firstIn_macro`, `hasProfile_lastIn_macro`, `hasScanner_macroPart`).
  The containing locator follows with coefficient `16 scanConst A C`
  (`hasLocator_macroPart`), and `hasStrongInterface_macroPart` gives the strong
  interface `(16 scanConst A C, 1/16)`, also on the fiber of the last-hull search
  (`hasStrongInterface_lastHull`). Whole-atom restrictions keep it, with their
  boundary delimiters as shared sentinels (`HasStrongInterface.restrict`).
- **Departures.** The locator is derived from the scanner by the general doubling
  search `HasScanner.hasLocator` (as for mass inflation), not by the manuscript's
  direct doubling search over delimiter searches; the cost has the same form. The
  manuscript's "prepared last hull and final tail" are not a separate shared
  context: the last macroletter recomputes `q` and the tail, which its tick mass
  pays for (the host has the doubled length). Searches use height caps
  (`capOf R ≤ 2^h`) and search windows of at most `m + 1` ticks.

## Proved: the block theorem conditional on the diagonal family

`MonoidProduct/Tropical/HiddenAtoms/AtomIndex.lean`, `InflateProduct.lean`, and
`MonoidProduct/Tropical/Block/Selection.lean`, `MacroStreams.lean`,
`RootFiber.lean`, `ClassStep.lean`, `Induction.lean`, `RootQuery.lean`
(`main:block-product`, `alg:finite-recurrence`, `main:statement`).

- **Atoms in order** (namespace `MonoidProduct.HiddenAtoms.Unitriangular`). The
  sorted left ends of the atoms (`hostList`) index the payloads as a word
  (`payWord`). The neighbour walks of mass inflation are index shifts
  (`nextB_iter_hostList`, `prevB_iter_hostList`); the neighbour at offset `r - h`
  of the `i`-th atom is the `(i + r - h)`-th atom, or the sentinel exactly when
  that index is outside the word (`nbrAtom_hostList`). Hence the hidden product
  over the window-inflated partition is the ordered product, over the indices of
  the payload word, of the letters of its windows of radius `h`
  (`product_inflate_payWin`). The index is a semantic device: no query reads it.
- **Ordered objectives as unitriangular top entries.** With the selection matrices
  `selMat` (the unit on the diagonal, the stream values on the superdiagonal), the
  top entry of the ordered product is `max_{j₁ < ⋯ < j_t} ∑_r g_r(j_r)`
  (`topEntry_lprod_selMat`), so `hid:unitriangular` computes every ordered
  objective of `alg:ordered-objective`.
- **The streams on the macroletters.** On the promise, the macroletters `macroZ`
  multiply to the word and they and their product lie in the class
  (`blockProd_macroZ`, `class_macroZ`, `class_blockProd_macroZ`), which are the
  hypotheses of the stream reduction; the prepared first and last labels are read
  by the containing locator at the two extreme ticks (`firstLabel_macroZ`,
  `lastLabel_macroZ`). On one mass inflation of radius `k` whose derived record is
  the whole window, the top entry of the hidden product of a pattern's selection
  matrices is the pattern's objective (`topEntry_product_inflate`); the diagonal
  tuple and all objectives determine the product (`wprod_eq_of_patterns`).
- **One class step** (`Hulls.classFamily_step`): from `DiagonalRootFamily cfg.Diag A`
  and the products of the strictly higher classes `AboveFamily cfg a C`, the
  products of the class of `a` with coefficient
  `stepConst cfg A C = 3·10^9 (k + 1)^2 (1 + d² |patterns| utriConst k) (1 + A + C)`,
  the form of `alg:finite-recurrence` (`stepConst_eq`, `TheoremChecks.stepConst_formula`).
  The layers are composed on exact shared histories, each with one output mask:
  the paid last-hull search of the root window, the first and last macroletters by
  the locator (`hasProfile_lastFiber`), the inflated root context
  (`hasProfile_labelFiber`), and on each root fiber the diagonal tuple and the
  hidden unitriangular products of all `d² |patterns|` objectives
  (`hasProfile_rootFiber`). The host is `[0, 2^D)` with `D = ⌈log₂ n⌉`, so the tick
  mass is less than `4n`; the empty word is a constant.
- **The class induction** (`Hulls.classFamily_all`, `classFamily_uniform`): along
  the measure `numAbove` of `alg:green`, with coefficients `classConst cfg A m`
  defined by a recursion over the finitely many classes (not over the word length,
  so no logarithm of `n` enters). `hasProfile_product_of_diagonalRoot`: on every
  finite promise, the diagonal tuple of the word and then the routine of its class,
  with profile `productConst cfg A · √n`.
- **The block theorem and native extraction.**
  `hasDual_product_sqrt_of_diagonalRoot` (clean dual of cost
  `productConst cfg A · √n` for every finite record alphabet),
  `product_queryCounts_of_diagonalRoot` (an attained bounded-error query count at
  most `rootQueryConst cfg A · √n`, `rootQueryConst = 8192 (1 + productConst)`, the
  whole output matrix correct with probability at least `2/3`; zero queries for the
  empty word), `product_qQuery_sqrt_of_diagonalRoot`, and
  `productSqrtBound_of_diagonalRoot : DiagonalRootFamily cfg.Diag A →
  ProductSqrtBound cfg`. `diagonalRootFamily_of_subsingleton` and
  `productSqrtBound_scalar`: the unconditional scalar-diagonal case.
- **Departures.** No regular/nonregular case split: the stream reduction holds for
  every class once the macroletters and their product lie in it, so the macroletter
  route serves every class (`Hulls.classFamily_of_nonregular` remains available
  with a smaller coefficient but is not used). One mass inflation of radius `k`,
  carrying the whole window, serves every entry and pattern, instead of one
  inflation per pattern. All `d² |patterns|` objectives are computed, including
  those of invalid patterns and of entries on or below the block diagonal, whose
  values are not used; their number depends only on the configuration. The
  recurrence uses `1 + A + C` in place of `A_D + max(1, C_{>J})`.

## Proved: division closure and diagonal root families

`MonoidProduct/Tropical/Block/RootClosure.lean`, `RootInstances.lean`,
`RootBlocks.lean` (`jg:division-closure`).

- **Division closure.** `Divides N M` says that `N` is a homomorphic image of a
  submonoid of `M`; it is reflexive and transitive and contains submonoids and
  quotients (`Divides.refl`, `Divides.trans`, `Divides.of_injective`,
  `Divides.of_surjective`). The diagonal family transfers with explicit
  coefficients: unchanged along injective homomorphisms, i.e. to submonoids and
  isomorphic monoids (`DiagonalRootFamily.comap`, `submonoid`, `ofMulEquiv`);
  `2A` along surjective homomorphisms (`map`: a fixed lift of each letter, the
  product upstairs, the homomorphism applied to the output) and to divisors
  (`of_divides`); `2 (A + B)` and `2 ∑ᵢ Aᵢ` to binary and finite direct products
  (`prod`, `pi`: all coordinate products on one shared history). `of_self`: a dual
  for the words over the monoid itself gives the family for every record alphabet,
  at a factor `2` for relabelling the records by the letter map. `HasRootFamily M`
  (some coefficient exists) is closed under all of these
  (`HasRootFamily.of_divides`, `HasRootFamily.pi`, `HasRootFamily.of_divides_pi`,
  …).
- **Base families**, each obtained from an unconditional dual already proved in
  the library. Finite commutative aperiodic monoids, coefficient `16 √|M|`
  (`diagonalRootFamily_comm`). Rees matrix monoids `Rees1 P` over the trivial
  group, including `A₂¹` and `B₂¹`, coefficient `2 (8 z(P) c + 48)`, where `z(P)`
  is the number of zero sandwich entries and `c = Infix.infixSqrtConstant`
  (`diagonalRootFamily_rees`). Boolean unitriangular monoids `UT_k(𝔹)`,
  `8 √(k choose 2)` (`diagonalRootFamily_but`). Partial-translation monoids `Mₖ`,
  `2^(c (k+1)^3)` with one exponent `c` for every height
  (`exists_diagonalRootFamily_dyck`).
- **The block theorem for these diagonal blocks.** One family per block gives one
  for `cfg.Diag`, with coefficient `2 ∑ᵣ Aᵣ` (`diagonalRootFamily_diag`). Hence
  `productSqrtBound_of_blocks` (every block has a root family) and
  `productSqrtBound_of_divides` (every block divides a monoid that has one). The
  unconditional instances are:
  - commutative diagonal blocks (`productSqrtBound_of_comm`);
  - max-plus upper triangular matrices whose diagonal entries are `0` or `-∞`
    (`boolDiagConfig`, `productSqrtBound_boolDiag`);
  - unitriangular Boolean blocks (`utriSubmonoid`, a copy of `UT_m(𝔹)`,
    `productSqrtBound_of_le_utri`, `utriConfig`);
  - blocks embedding in a partial-translation monoid, through its faithful
    Boolean representation on the heights `0, …, k` (`dyckBoolHom`,
    `partialTranslations`, `productSqrtBound_of_embeds_dyck`, `dyckConfig`;
    `M₁ = B₂¹`).

  The regressions are in `RootClosureChecks.lean`. They include a configuration
  with one partial-translation block and one unitriangular block.
- **Departures.** The closure is proved for clean duals rather than for
  algorithms. Coordinate products are computed by one dual on a shared history,
  so no error amplification is needed. Output post-processing and record
  relabelling each cost the general factor `2`. `HasRootFamily` uses the classical
  decidable equality; `hasRootFamily_iff` shows that this choice is immaterial.

## Proved: Jones algebra and the reduction of the general diagonal family

`MonoidProduct/Jones/InflationProduct.lean`, `Flip.lean`, `HookGeneration.lean`,
`Aperiodic.lean` (namespace `MonoidProduct.Jones.Diagram`) and
`MonoidProduct/Tropical/Block/RootWords.lean`, `RootJones.lean` (`jg:cup-bridge`,
`jg:one-cup-hooks`, `jt:jones-generators`, the arbitrary-letter step of `jt:jones`,
the easy inclusion of `jg:auinger`, and `jt:aperiodic` from its two inputs).

- **Inflation products.** `inflateCups x a b` is the square form of `A_a x B_b`.
  Coincident middle cups close one discarded loop:
  `(A_a x B_c)(A_c y B_z) = A_a (x y) B_z` (`inflateCups_mul_inflateCups`, proved by
  mapping paths of the three-row stack in both directions). The general law
  `(A_a x B_b)(A_c y B_z) = A_a (x · B_b A_c · y) B_z`, with the concrete bridge
  `cupDerivativeBridge b c` (`inflateCups_mul_inflateCups_bridge`), and
  `jg:derivative-factorization` for every nonempty list of one-cup diagrams
  (`bridgeWord`, `prod_oneCup_eq_inflateCups`).
- **Hooks.** `D_{a,b} = h_a h_{a+1} ⋯ h_b` for `a ≤ b` and the decreasing word for
  `b ≤ a` (`oneCup_eq_prod_up`, `oneCup_eq_prod_down`); distant hooks commute
  (`hook_mul_hook_comm`). Every nonidentity diagram is `A_a y B_b`
  (`exists_eq_inflateCups_of_ne_one`; the adjacent lower cup comes from the vertical
  reflection `flip`). **The hooks generate `J_n`** (`closure_hooks`), and every
  diagram is a word of one common length `c` over the hook–identity alphabet
  (`hookLetter`, `exists_hookWord`).
- **Aperiodicity.** A diagram is determined by its cups and its rank
  (`eq_of_cups_subset`); so `e g = g = g e` with `rank e ≤ rank g` forces `e = g`
  (`eq_of_mul_eq_of_rank_le`), every maximal subgroup is trivial, and every `J_n` is
  aperiodic (instance `Diagram.isAperiodicMonoid`).
- **Fixed-length words.** `RootFamilyOn ι A`: a square-root family on one fixed
  alphabet `G` read through `ι : G → M`. If every element of `M` is a `G`-word of
  one length `c`, the diagonal family follows with coefficient `2 A √c`
  (`DiagonalRootFamily.of_words`): each virtual position of the expanded word reads
  one original record.
- **Jones monoids.** `JonesHookRootFamily n A` (a family on the hook–identity
  alphabet of `J_n`) gives `DiagonalRootFamily (Diagram n) (2 A √c)`
  (`exists_diagonalRootFamily_jones_of_hook`, the arbitrary-letter step of
  `jt:jones`); conversely (`hasRootFamily_jones_iff`). For `n ≤ 2` the family is
  unconditional (`hasRootFamily_jones_of_le_two`: `J_0`, `J_1` are trivial and
  `J_2 = {1, h_0}` is commutative), and so it is for `J_3`
  (`RankLadder.hasRootFamily_jones_three`, `Jones/RankLadder.lean`: the quotient
  of `J_3` by its minimum-rank ideal is the constructed level-zero quotient, and
  the rectangular lift `jt:rectangular-lift` recovers the product).
- **The rank ladder.** `RankLadder.jonesSqrtBound_of_jonesRankLoss`:
  `JonesSqrtBound` follows from `JonesRankLoss`, the statement that at every level
  of the ladder of `J_{k+2}` the rank-loss predicate `rank < k - 2t` has root-cost
  duals given the quotient families below it (in the manuscript:
  `ja:initial-quotient`, `jt:sampler-transfer`, `jt:transfer`, `jt:action`; the
  action `jt:action` is proved in `Jones/LowerAction.lean`, `jt:bounded-count`
  in `Jones/BoundedCount.lean`, `jt:transfer` for a supplied sampler in
  `Jones/Transfer.lean`, `jt:sampler-transfer` in `Jones/SamplerTransfer.lean` and
  `jf:eligible-finder` in `Jones/FinderAssembly.lean`, with
  `rankLossInput_of_nodeDuals` reducing the input to the level-`0` step and the level
  duals of the invariant at every level `t ≥ 1`; `jl:lifting` in `Jones/Lifting.lean`
  from the source sampler `js:sampler`, which `Jones/SourceSamplerBuild.lean` constructs,
  with `rankLossInput_of_levelOne` reducing the input to the level-`0` step and the level
  duals at level one). The
  rank-layer reconstruction `jt:recover-layer`, the lift `jt:rectangular-lift` for
  the minimum-rank ideal of `J_r` and the ladder itself are proved; see "Link
  patterns and the rank ladder" in `docs/jones/FORMALIZATION_STATUS.md`. With Auinger's theorem,
  `productSqrtBound_of_jonesRankLoss` gives the block theorem for every
  configuration.
- **Auinger's theorem.** `AuingerGeneration` is the statement that every finite
  aperiodic monoid divides a finite direct product of the concrete Jones monoids.
  The easy inclusion is proved (`isAperiodicMonoid_of_divides_jones`), so the
  statement is equivalent to the Jones monoids generating the pseudovariety of
  finite aperiodic monoids (`auingerGeneration_iff`). It is proved in
  `Jones/Auinger/Generation.lean` (`auingerGeneration`).
- **The general theorem from its two inputs.** `hasRootFamily_of_auinger` (Auinger's
  theorem and families for all Jones monoids give one for every finite aperiodic
  monoid), `hasRootFamily_of_auinger_jones`, and
  `productSqrtBound_of_auinger_jones : AuingerGeneration → JonesSqrtBound →
  ProductSqrtBound cfg` for every configuration.

  The regressions are in `Jones/HookGenerationChecks.lean` and
  `Tropical/Block/RootJonesChecks.lean`.
- **Departures.** The manuscript generates `A_a y B_b` through `y` with two extra
  vertical strands. Here inflation at coincident positions is multiplicative, the
  identity inflates to a hook, and a hook of the smaller strip inflates to a product
  of two one-cup diagrams by the separated bridge formula. The manuscript uses the
  aperiodicity of `J_n` implicitly (in `jg:auinger`); it is proved here. The two
  inputs are named propositions in the statements, not fields of a structure.
  `AuingerGeneration` is now proved (`auingerGeneration`); `JonesSqrtBound` is
  reduced to `JonesRankLoss` (`jonesSqrtBound_of_jonesRankLoss`), which is not
  formalized.

## Proved: the aperiodic Krohn–Rhodes theorem and the reset-cascade form of Auinger's theorem

`MonoidProduct/KrohnRhodes/` (namespace `MonoidProduct.KrohnRhodes`) and
`MonoidProduct/Tropical/Block/RootAuinger.lean`.

- **Covers.** Transformation monoids are submonoids of `Function.End X`. `Covers T S`:
  an invariant code set and a decoding onto `X` under which every transformation in
  `S` is simulated by one in `T`. Covers are reflexive and transitive, covering
  generators covers the generated monoid, and a cover is a division of the monoids
  (`Covers.divides`).
- **Cascades of resets.** `cascade ι`: transformations of bit vectors in which each
  bit is kept or reset, the choice depending only on the old bits below it (the
  iterated wreath product of the two-state reset monoid); `resetCascade n` on `n`
  bits. Cascades are finite and aperiodic and absorb wreath products
  (`CascadeCovered.wreath`).
- **Decomposition.** A finite aperiodic semigroup is right simple, monogenic, or the
  union of a proper right ideal and a proper subsemigroup (`exists_decomposition`,
  via a `J`-maximal element, its `R`-class and stability).
- **The Krohn–Rhodes theorem for finite aperiodic monoids.** The action monoid of a
  semigroup on `S¹` (left multiplications and constants) is covered by a cascade: the
  base cases are right-zero semigroups and monogenic semigroups, and `V ∪ T` is
  covered by the wreath product of the action monoids of `V` and `T`
  (`covers_wreath`, `cascadeCovered_actionMonoid`). Hence every finite aperiodic
  monoid divides some `resetCascade n` (`krohnRhodes_aperiodic`).
- **Auinger's theorem.** `ResetCascadeJones`: every `resetCascade n` divides a finite
  direct product of Jones monoids (proved as `resetCascadeJones`, from the marker
  embedding below).
  `auingerGeneration_iff_resetCascadeJones : AuingerGeneration ↔ ResetCascadeJones`.
  The case `n = 1` is proved (`divides_resetCascade_one_jones`: the three resets of one
  bit are the identity, `h_0` and `D_{1,0}` in `J_3`).
  `productSqrtBound_of_resetCascadeJones`: `ResetCascadeJones` and `JonesSqrtBound`
  give the block theorem for every configuration.

  The regressions are in `KrohnRhodes/Checks.lean` and
  `Tropical/Block/RootAuingerChecks.lean` (among them, `J_4` divides a cascade).
- **Departures.** The manuscript cites Auinger's theorem; Auinger proves it with the
  Krohn–Rhodes theorem and a construction specific to the Jones monoids. Both parts are
  formalized: the Krohn–Rhodes part here, the Jones-specific construction in
  `Jones/Labelled/` and `Jones/Auinger/` (below). Transformation semigroups act on the
  left, and the decomposition uses right ideals accordingly.

## Proved: rotation, reset wreath products and the cascade induction of Auinger's theorem

`MonoidProduct/Jones/Rotation.lean`, `MonoidProduct/KrohnRhodes/ResetWreath.lean` and
`MonoidProduct/Jones/Auinger/Cascade.lean`, following K. Auinger, *Pseudovarieties
generated by Brauer type monoids*, Forum Math. 26 (2014), Sections 2 and 4.

- **Rotation.** `Diagram.rotate` turns a diagram by a half turn (`upper i ↦ lower (rev i)`).
  It is a planar diagram because the no-interlacing condition is invariant under cyclic
  shifts. It is an involution, fixes the identity and reverses products (`rotate_mul`),
  so `Diagram n` is a `StarMul` monoid and `rotateMulEquiv : Diagram n ≃* (Diagram n)ᵐᵒᵖ`.
  Rotation differs from the reflection `Diagram.flip`.
- **Reset wreath products.** `ResetWreath S` (left action, as in `KrohnRhodes.wreath`) and
  `RightResetWreath S` (Auinger's right action) on `(Bool → S) × U₂`, with
  `RightResetWreath S ≃* (ResetWreath Sᵐᵒᵖ)ᵐᵒᵖ`, coefficient functoriality, and the
  transformation realization `mrange (realize S) = wreath S resetMonoid`.
  `resetCascadeSuccEquiv : resetCascade (k+1) ≃* ResetWreath (resetCascade k)` splits off
  the lowest bit.
- **The cascade induction, conditional on the wreath step.** `RightWreathStep` (proved
  below as `rightWreathStep`) is Corollary 4.2(1) for Jones monoids: a finite divisor `S` of `J_n`, `n > 0`,
  has `RightResetWreath S` dividing `J_(5(n+2))`. It implies the left-action form
  `WreathStep`, through `Sᵐᵒᵖ` and rotation. Under `WreathStep`, `resetCascade k` divides
  `J_(width k)` (`width = 1, 3, 25, 135, 685, …`), every finite aperiodic monoid divides
  a single Jones monoid, and `AuingerGeneration` holds
  (`auingerGeneration_of_rightWreathStep`, `auingerGeneration_of_cascadeStep`).
- **Labelled products.** `MonoidProduct/Jones/Labelled/` (Section 3 of the paper):
  `LabelledJones S m` labels every string by an element of a monoid with involution,
  recorded at both endpoints. The label of a string of a product is the ordered word of
  the non-backtracking walk that forms it in the stack (`Walk`, `mul_label_eq_of_walk`),
  with backward strings read as involuted labels. Associativity (`mul_assoc'`) comes from
  contracting one gluing of the three-factor stack (`Walk.contract`). `frame` is a
  surjective homomorphism onto `J_m`, and `labelledProduct U` is Auinger's `T Ⓛ U`.
- **The reset gadget (Lemma 4.1(1)).** `MonoidProduct/Jones/Auinger/ResetGadget.lean`:
  the three labelled forms of Figure 12 (`formI`, `formA`, `formB`) multiply by nine
  explicit rules in every monoid with involution, each proved by exhibiting the walks of
  the stack (`mul_eq_of_stackedString`). Their parameters form a monoid embedded in
  `T Ⓛ J₅` with frames in `U₂(J₅) = {1, A, B}`, and the decoder of Figure 14 maps it onto
  `RightResetWreath T` (`divides_rightResetWreath_resetFrames`,
  `divides_rightResetWreath_labelled`).
- **The wreath step from the marker embedding.** `MonoidProduct/Jones/Auinger/WreathStep.lean`:
  `CablingStep` is Theorem 3.3(2) at frame width 5, an embedding of
  `J_n Ⓛ J₅` in `J_((n+2)·5)` for `n > 0`. It gives `RightWreathStep` with Lemma 4.1(1),
  hence `AuingerGeneration` (`auingerGeneration_of_cablingStep`).
- **The marker embedding (Theorem 3.3(2)) and Auinger's theorem.**
  `MonoidProduct/Jones/Labelled/{Pad,CableWalk,Cable,CableProduct}.lean`: `pad` (marker
  strings, an injective homomorphism `J_n →* J_(n+2)` commuting with rotation); the
  cabling `cable` of a labelled diagram with labels in any `J_w` (each frame vertex
  becomes a block of `w` vertices, each label sits between the blocks of its string),
  multiplicative by the cable lemma `Path.cable` (`cable_mul`); and the injective
  marker embedding `jonesCabling n m : J_n Ⓛ J_m →* J_((n+2)·m)`
  (`jonesCabling_injective`). `MonoidProduct/Jones/Auinger/Generation.lean`:
  `cablingStep`, `exists_divides_jones`, **`auingerGeneration : AuingerGeneration`**,
  and `productSqrtBound_of_jonesSqrtBound`.

## Remaining obligations

1. The diagonal prerequisite for a general finite aperiodic diagonal monoid, an
   instance of `DiagonalRootFamily`. Every step from the manuscript's two inputs is
   proved (`productSqrtBound_of_auinger_jones`), and so is Auinger's theorem, so the
   block theorem for every configuration needs only `JonesSqrtBound`
   (`productSqrtBound_of_jonesSqrtBound`):
   - `JonesSqrtBound`: a square-root family on the hook–identity alphabet of every
     Jones monoid, the quantum part of `jt:jones` (the sampler, the eligible-event
     duals and the quotient ladder; see "Still open" in
     `docs/jones/FORMALIZATION_STATUS.md`). Its algebraic event lemma (`lem:events`,
     `jg:events`) is proved in `Jones/Events.lean`, derivative-record recovery
     (`lem:records`) from the lower rank-quotient families in
     `Jones/RecordRecovery.lean`, the outgoing-volume and weighted continuation
     geometry (`lem:volumes`, `lem:overlap`) in `Jones/Continuation.lean`, and the
     probability and budget ledger of the sampler (`lem:sampler`, for supplied
     detectors and finders) in `Jones/ScaleEstimation.lean` and
     `Jones/SamplerBudget.lean`, with its threshold detectors built from a supplied
     lower dual in `Jones/SourceDetector.lean`; the exact-certificate induction that
     produces that dual from measured procedures is in
     `Jones/CertificateInduction.lean`. The rank-layer reconstruction and the ladder
     are proved in `Jones/RankLayers.lean` and `Jones/RankLadder.lean`, so
     `JonesSqrtBound` follows from the rank-loss input `JonesRankLoss`
     (`jonesSqrtBound_of_jonesRankLoss`), which is what remains;
   - `AuingerGeneration`: Auinger's theorem (`jg:auinger`) is proved
     (`auingerGeneration`, `Jones/Auinger/Generation.lean`), through the Krohn–Rhodes
     theorem, the cascade induction, the reset gadget and the marker embedding.

   Until `JonesSqrtBound` is proved, the unconditional general endpoints of the plan
   remain open.
