# Exponential-width tropical products: formalization status

The qualitative `O(C^k sqrt(n))` bounded-error quantum query upper bound is now
proved in Lean for the full product of arbitrary unitriangular tropical letters.
The construction started November 8, 2026 against `constant.tex`,
`sec:unitriangular-candidate`, and closed on November 11, 2026.

The headline theorem is
`MonoidProduct.Tropical.LocalQuery.UtriChainQuery.full_qQueryOn_upper` in
`Tropical/UtriChainQuery.lean`. It assumes only unitriangular letters, and covers
every matrix dimension, every word length (including zero), every finite record
alphabet and every finite input promise on the original read map. Its bound is
`32768 * prefactor * exponentialBase^k * sqrt(n)`, where
`prefactor = 24 + 2 * (4 + WidthThree.fullDualConstant)` and
`exponentialBase = 2 * (10^26 + 2)` are universal constants. No local factor,
threshold solver, recurrence or algorithmic premise remains.

The input model is the repository's coherent finite-value oracle: querying an
original position returns its entire alphabet record (by a blank/record swap),
not an individual matrix entry. The public letter map turns that record into a
matrix. Error is at most `1/3`; unrestricted finite workspace and input-independent
operations are allowed. This is a query-count result, not a finite-precision
implementation or gate-complexity bound.

The proof first constructs arbitrary-width pure canonical outputs and their
original-path readouts, deriving each new threshold from the previous output.
It then reconstructs arbitrary unitriangular products from the `2^k` pure
state-chain products, combining their exact factors additively and charging
one final output mask. Identity padding and tagged alphabets preserve the
original query oracle. All dimensions and empty words are included.

This is the qualitative exponential-width bound, not the sharper batched
coefficient. No gate, time, precision, matching-lower-bound or polynomial-width
claim is made. The separate block-upper-triangular extension is still distinct.
The component descriptions below record each module's individual scope; earlier
conditional interfaces are now instantiated by the final construction.

## Proved components

- `Tropical/PurePaths.lean` defines pure letters as genuinely unitriangular
  matrices with missing skip edges. It proves that finite-weight paths have
  only stays and single-state advances, that reversed-endpoint pure paths meet
  at a time layer, and that an optimum of an existing finite product has this
  geometry, and gives the exact product supremum over nearest-neighbor paths.
  This is the geometric premise of `lem:ut-antimonge`.
- `Tropical/PureAntiMonge.lean` completes `lem:ut-antimonge`: exchanging
  tails at a shared state-time vertex preserves the sum of weights for
  arbitrary tropical matrices, and reversed-endpoint optimal pure paths
  give the anti-Monge inequality for the actual product. The theorem allows
  weak endpoint order, missing entries and the empty word. Finite crossed
  entries imply finite uncrossed entries. Boundary regressions also show
  that upper triangularity without purity is insufficient.
- `Tropical/PureSwitching.lean` completes the widest switching bounds
  `lem:ut-switching` for actual pure products: the full-entry upper bound,
  the widest-switch minimum, and monotonicity under adding pure prefixes
  and suffixes. One-sided extension even permits an arbitrary unitriangular
  matrix. All proper-entry finiteness is derived, missing bounds are handled
  explicitly, and singleton unsaturation is proved. The same theorem gives
  the actual-product self-cross inequality `eq:ut-self-cross`.
- `Tropical/ContextualDeletion.lean` proves `lem:ut-delete` for arbitrary
  unitriangular left and right contexts. Under the top-entry and interior
  deletion inequalities, simultaneously deleting the top and every strict
  interior entry preserves the strict threshold predicate. Missing entries,
  negative thresholds and non-extreme selected endpoints are covered.
  Regressions include counterexamples when either main hypothesis is removed.
- `Tropical/PureDeletion.lean` connects the two preceding results for actual
  pure blocks of dimension at least four: weak widest-switch saturation
  supplies every deletion inequality, and a small top entry then permits
  contextual deletion. Strict saturation supplies a strictly positive
  self-cross at every interior state. No required finite entry is assumed.
- `Tropical/AdjacentSaturation.lean` proves the finite-real cancellation in
  `eq:ut-self-cross` from the two explicitly stated inequalities. Given weak
  self-saturation at every coordinate, any positive ordered cross exists if
  and only if a positive adjacent cross exists. No finiteness or cardinality
  assumption on the coordinate type is needed. The three-block counterexample
  without self-saturation is proved too. The full matrix-product connection
  is now supplied by the following modules.
- `Tropical/BlockCross.lean`, `TropicalAdjacent.lean` and
  `NeighborBlocks.lean` complete `lem:ut-neighbors` / `eq:ut-neighbor-identity`.
  Positivity of the actual ordered product of saturated pure blocks is exactly
  an internal block flag or an adjacent cross at a common interior state.
  Blocks may have different lengths. The final theorem assumes saturation,
  not small top entries, and adjacency is in the original block order.
  Empty sequences and missing values are covered. A concrete regression has
  no finite block top entries but a positive adjacent witness.
- `Tropical/CappedProduct.lean` and `CappedProductPaths.lean` prove the
  capped-product algebra from the hull/gap payload construction. Capping only
  the full top entry commutes with capped multiplication, which is
  associative for unitriangular matrices. Iterating it preserves every proper
  entry, the strict top threshold and the exact retained top value. A retained
  top has an attaining path in the original word, with its strict-transition
  subword certificate. No clean-query implementation is supplied by this
  algebraic result.
- `Tropical/DyadicHulls.lean` constructs bounded nodes of the fixed original
  tree, with original `nodeSet` positions and actual `nodeProd` products.
  It proves laminarity, intrinsic minimal-node existence and disjointness,
  actual widest-saturation heredity and singleton unsaturation, and the
  two-unsaturated-children characterization. A minimal hull's top threshold
  is exactly an interior cross of its two child products.
- `Tropical/DyadicGaps.lean` constructs the maximal original-tree cover of a
  public window, proves coverage, disjointness and at most two tiles of each
  height, then discharges the hypotheses of `DyadicGapsBounds.lean` to obtain
  the explicit bound `sum_Q sqrt(|Q|) <= 8 sqrt(|W|)`. A full minimal hull
  lies in the window exactly when a cover node is saturated. Hull-free gap
  tiles are unsaturated and have top at most the threshold; the entire gap
  is not asserted to be unsaturated.
- `Tropical/DyadicCutLocator.lean` proves that crossing nodes form a chain,
  with one node per height, and that a length cap confines their support to
  the cut's local neighborhood. Given the first true crossing node, its
  two-child test exactly decides whether a minimal hull crosses that cut.
  The initial conditional scan-size bound is at most `8 sqrt(R)`.
  `DyadicScans.lean` now supplies a computable increasing-height scan and
  exact Some/None specification without a first-true premise, and charges
  both final child tests, with multiplicity, for a total at most `10 sqrt(R)`.
  Actual Boolean saturation access remains explicit.
- `Tropical/PhysicalBlocks.lean` proves exact disjoint original-position
  coverage, whole-hull inclusion, positive masses summing to `N`, and payload
  and validation-support lengths at most twice the logical mass. The last
  known hull and its tail are kept literally in the final source block.
  `PhysicalBlocksLocator.lean` proves capped nearest brackets are consecutive,
  true containing-block boundaries are eligible, and a doubling radius exists
  with `W <= 4D` for unit-length hulls. `DyadicPhysical.lean` now constructs
  that ordered family from all intrinsic original minimal hulls, with exact
  enumeration, separation, hull-free gaps, an actual last hull, and derived
  unit lengths. This mathematical enumeration is noncomputable and is not
  free hidden-family discovery. `PhysicalLocatorScan.lean` supplies actual
  finite nearest-index and first-success doubling code, and
  `DyadicPhysicalLocator.lean` connects it to the constructed family. Exact
  boundary tests, which may depend on the hidden family, remain premises.
- `Tropical/DyadicDescent.lean` gives height-fuelled left/right canonical
  descents from marked original nodes, with exact minimality, endpoint
  extremality, and eager child-test size sums at most `8 sqrt(|u|)`.
  `DyadicWindowSearch.lean` is an executable exhaustive reference search.
  `DyadicWindowSearchCover.lean` instead computes the public maximal cover
  using only node geometry, scans each cover tile once, then descends in
  the first/last true tile. It proves canonical Some/None specifications,
  absence-detector validity conditions, and a `16 sqrt(|W|)` call-size sum.
  Public geometry computation has no efficient-runtime claim.
- `Tropical/DyadicDescentPrograms.lean` and `DyadicSearchPrograms.lean`
  supply explicit exact-node-query programs and an interpreter retaining
  every ordered call. Output and full trace correspondence are proved for
  both descents, crossing search, and first/last cover search. Thus their
  geometric charges apply to actual interpreted exact-oracle programs,
  including repeated calls. The later profile modules now connect these
  programs to actual local two-family factors.
- `Tropical/LocalQueryBase.lean` constructs concrete MAX-derived factors on
  original full-record addresses, with both families zero outside an injective
  selected-address image. Width-two matrix values cost `24 sqrt(m)` and
  width-three proper values cost `48 sqrt(m)`.
  `LocalQueryCanonical.lean` strengthens these: the full width-two matrix
  plus its earliest attaining one-edge record has clean cost `16 sqrt(m)`;
  the width-three proper matrix plus both canonical adjacent-entry records
  has clean cost `32 sqrt(m)`. Empty/all-missing records have a single bottom
  output; attainment, maximality and earliest ties are proved. Indices are
  local, agreeing with earliest original positions for increasing address
  maps. The width-three `(0,2)` entry is explicitly excluded.
  `LocalQueryQuantum.lean` separately converts these factors into native
  error-`1/3` `qQueryOn` upper bounds `8192(1 + 16 sqrt(m))` and
  `8192(1 + 32 sqrt(m))`, without an alphabet-size term. These are not
  zero-error algorithms. The full pure width-three base is supplied below.
- `Tropical/ExactHistory.lean` proves `lem:transcript` with input-dependent
  loads on the original physical read map. Local two-family factors are
  supplied only on the inputs reaching each exact history. Selected call
  profiles add pointwise, and one final disagreement mask costs factor two.
  `ExactHistoryRandom.lean` constructs square-root-weighted orthogonal seed
  blocks for finite, input-independent, nonnegative normalized public seeds.
  Every seed must determine the same exact output; bounded-error answers
  are not averaged. These are general composition constructions, not supplied
  tropical local factors or a proved recursive query budget.
- `Tropical/WidthThreeProduct.lean` proves that the actual pure three-state
  top entry equals the strict original-position pair maximum, including
  missing values and empty/singleton words. Finite optima give original
  attaining positions, both finite raw weights, and genuine optimal pure
  paths with exactly those two strict transitions.
- `Tropical/WidthThreeOptimizer.lean` reduces independent missing-aware
  streams to the existing unconditional stock theorem by lexicographically
  tagged prices. Blue slots precede red slots at each date; tag-two trades
  are exactly the valid strictly ordered pairs. Lower lexicographic fields
  select earliest positions and retain raw values. This is a proved encoding,
  not an identification of independent streams with one unmodified price
  stream. `WidthThreeQuery.lean` explicitly charges shared original-record
  queries for duplicated virtual slots and a final output mask.
- `Tropical/WidthThreeRecords.lean` and `WidthThreeFull.lean` complete the
  unconditional pure width-three clean base. The actual matrix, both
  canonical adjacent-entry records and the canonical top record have cost
  `C3 sqrt(m)`, where `C3 = 32 + 8 * stockDualConstant coloredSqrtConstant`.
  The constant is independent of alphabet, values and length. Missing-record
  validity, earliest pairs, both raw weights, and an actual optimal top path
  are proved. Factors have zero support outside the selected original arena.
  A separate error-`1/3` native bound is `8192(1 + C3 sqrt(m))`.
  Earliest physical chronology requires an increasing address map, not
  injectivity alone. No optimizer or previous-width premise remains here.
- `Tropical/RestrictProduct.lean` proves that leading/trailing principal
  restrictions preserve purity and commute with actual multiplication,
  ordered words and original node products. `SaturationFactors.lean` composes
  exactly two previous-width full-product factors, retaining their supported
  joint output and applying one Boolean mask. The saturation cost is
  `2(C+D)`, hence `4C sqrt(m)` for two `C sqrt(m)` premises, with support
  preserved. Higher-width full-product factors remain explicit premises.
- `Tropical/DyadicLocalProduct.lean` proves the exact node-to-linear-word
  address bridge: `localAddress u i = u.lo+i`, strictly increasing and
  injective, with range exactly the node positions and length `2^height`.
  Supported linear factors therefore transfer without hidden length or
  source-address assumptions. `SaturationFactorsWidthFour.lean` instantiates
  the two-product construction with the proved canonical three-state factors:
  actual pure four-state saturation costs `4 C3 sqrt(m)`, including original
  nodes, without any previous-width or optimizer hypothesis.
- `Tropical/DyadicMidpointSearch.lean` combines one whole-window extreme and
  the two endpoint-crossing searches into canonical capped midpoint access.
  Ownership is `2a < lo+hi <= 2b`, and `b-a <= R` is explicit. No hidden hull
  family is enumerated. `DyadicMidpointPrograms.lean` proves the actual
  interpreted trace bound `16 sqrt(|window|) + 20 sqrt(R)`, hence `56 sqrt(W)`
  for cap `4W`. `DyadicMidpointClipping.lean` excludes exactly the known last
  hull by clipping at its start while retaining the original cap and budget.
- `Tropical/NodeProgramProfiles.lean` constructs finite padded exact
  transcripts of the interpreted programs. Equal histories determine the
  same remaining program; halted stages cost zero; selected costs equal the
  actual trace sum, including repeats. One final mask gives twice that sum.
  Local factors are required only on reaching-history fibers, and public
  seeds use expected trace costs. The bounds and midpoint modules yield
  crossing `20C sqrt(R)`, descent `16C sqrt(|u|)`, cover `32C sqrt(|W|)` and
  midpoint `112C sqrt(W)` profiles from individual node factors. Ordinary
  and clipped actual-saturation access costs `448C sqrt(W)` from two
  supported previous-width full-product factors. The physical read map and
  loads are preserved. Subsequent supported-history modules prove both
  families vanish outside the input's actual selected-trace support union.
- `Tropical/SaturationFactorsWidthFourMidpoint.lean` discharges those
  previous-width premises for pure four-state letters: ordinary and retained-
  boundary clipped midpoint access have clean profile `448 C3 sqrt(W)`.
  A retained cut is not discovered or validated for free. This is an
  unconditional local-access result, not a full four-state product theorem.
- `Tropical/LocalQueryRead.lean` supplies explicit load-one physical record
  factors and descriptor-selected optional reads. Missing branches cost zero;
  retaining the descriptor adds only the selected read's load.
- `Tropical/ExactHistorySupport.lean` and `NodeProgramSupport.lean` prove
  support preservation by the actual orthogonal history construction, not
  post-hoc zeroing. Halted histories add no support. Ordinary/clipped midpoint
  and two-sided-round factors retain the actual input-dependent trace union;
  pure four-state constants are `448 C3 sqrt(W)` and `896 C3 sqrt(W)`.
- `Tropical/PaidBlockLocatorRound.lean` constructs two clipped searches and
  range-checked sentinel fallbacks, without a hidden family/count input.
  Integral minimal-hull midpoints give strict-left/inclusive-right ownership
  at pivot `c+1`. `PaidBlockLocatorCorrect.lean` proves interior outputs omit
  no intrinsic hull and identify actual consecutive physical sources and the
  containing logical block. Trace cost is `112 sqrt(W)`, clean cost
  `224 C sqrt(W)` from node factors, or `896 C sqrt(W)` from previous-width
  products. Four-state factors discharge the latter premises. The last hull
  must be a genuine retained label; sentinel block linkage and doubling remain.
- `Tropical/GapPayloadFactors.lean` constructs total validated tile matrices:
  saturation rejects, otherwise the actual capped matrix is returned.
  Retaining all tile answers costs their sum, with one final assembly mask.
  `OrderedGapCover.lean` sorts the public cover and proves contiguous tiling
  and equality with the actual noncommutative original interval product.
  Total gap rejection is exactly presence of a full intrinsic saturated hull;
  accepted gaps may be positive across tiles. Cost is `64 C sqrt(b-a)` from
  explicit previous-width products, unconditionally `64 C3 sqrt(b-a)` for
  pure four-state letters, with original-window support. These matrix outputs
  do not yet include canonical witness records. Boundaries are public or
  explicitly retained in the promise domain.
- `Tropical/NeighborSampling.lean` derives finite cell laws from actual fiber
  cardinalities of a containing-block map: normalized auxiliary moments,
  potential bounds, locator-load averages and central-quarter preparation
  bound `24 C P/N`, including lattice rounding. The map specifies correct
  mathematical outputs, not a free block-location algorithm.
- `Tropical/ReciprocalWeightBudget.lean` transports existing general stochastic
  inequalities to abstract geometric block erasures. Normalized finite moments
  allow correlated samples but keep the selected child fixed. Constants
  `beta=1/10000`, `theta=99/100` give saving `B P/(10 L)`, with large, single,
  empty and terminal cases and payment when `B>=10C`. Actual geometric data
  and paid-history profiles still need to be assembled.
- `Tropical/NeighborORContinuation.lean` constructs reciprocal child vectors
  and shared-label orthogonal sums, with exact opposite-output identity and
  loads. Positive-child selection uses input and primary label, not auxiliary
  samples. Physical query supports may overlap. `NeighborORPreparation.lean`
  derives the preparation Gram identity from genuine exact-history factors,
  using the first family on positive inputs and the second on negative inputs.
  Normalized public seeds and terminal fibers are constructed too. Genuine
  paid label profiles remain explicit inputs. The subsequent conditional
  rank induction constructs the recursive child factors rather than assuming them.
- `Tropical/PaidBlockSentinels*.lean` proves that every successful two-sided
  locator output names the consecutive boundaries of the unique true physical
  block, including either or both sentinels. A radius at least the actual block
  mass proves success and the exact output; no nearest-boundary oracle is assumed.
- `Tropical/PaidBlockDoubling*.lean` constructs a finite first-success program
  with a public horizon. Its complete repeated-node trace costs at most
  `1792 sqrt(D)` for the actual containing-block mass `D`. The supported clean
  profile is `3584 C sqrt(D)` from local node profiles, or `14336 C sqrt(D)`
  from supported previous-width products. Pure four-state letters instantiate
  this at `14336 C3 sqrt(D)` without previous-width premises. All accumulated
  visited-node positions, including repeated calls, are paid. The retained last
  hull is fixed on the promise domain; discovery is not supplied free.
- `Tropical/PaidRightContext*.lean` pays for last-hull discovery and its exact
  capped hull-plus-tail matrix. `payload_interval` identifies the actual original
  interval `[u.lo, 2^L)`, and saturation and the exact positive-top flag are proved.
  The hull matrix is computed from its two unsaturated child tiles. Unconditional
  pure-four cost is `72 K4 sqrt(N) = 288 C3 sqrt(N)`. These outputs do not include
  canonical path records. The subsequent `PaidBlockAccess` now composes paid
  discovery, adaptive doubling and the matrix payload on literal label fibers.
- `Tropical/NeighborBlockGeometry*.lean` supplies fixed-original-host length and
  potential splits, central contraction, and the reciprocal erasure data.
  Actual finite cells have a unique original containing block, and a proved
  bijection gives exact original block masses as fiber cardinalities. First and
  second moments therefore use the original potential. `DyadicIntegralCuts.lean`
  constructs all required natural cuts from unmarked-leaf dyadic geometry and
  proves every block has mass at least one. No integrality/fiber-mass premise is
  left for the intrinsic family. The erasure constructor with two children is
  specific to nonempty children; `PaidNonBaseContinuation` below handles the
  empty and single-child cases as well.
- `Tropical/ExactHistorySupportRandom.lean` and `NodeProgramSupportRandom.lean`
  preserve inputwise support under normalized input-independent public seeds,
  excluding zero-weight seeds from the support union. Expected actual transcript
  cost is paid with one final factor-two output mask, not a mask at every stage.
- `Tropical/NeighborORRecursion.lean` constructs actual terminal and reciprocal
  child vectors, source pullbacks preserving physical reads, and natural-rank
  strong induction. It converts the oriented family to a standard Boolean dual
  without increasing its profile. `LocalData` requires paid exact histories,
  strict child-rank decrease, exact fiber OR semantics, and inputwise preparation
  and continuation ledgers; it assumes neither a parent dual nor recursive child
  feasibility. The concrete algorithm below instead instantiates its reached-
  promise refinement, avoiding global child-feasibility assumptions.
  The scalar small-child estimate fixes child functions/selection while averaging
  auxiliary outcomes; that requirement must be maintained in the instantiation.
- `Tropical/PaidBlockAccess.lean` removes the globally fixed last-hull premise:
  actual discovery, adaptive boundary lookup and capped right-context output
  compose on the literal discovered-label fibers. The supported pure-four
  profile is `72 K4 sqrt(N) + 14336 C3 sqrt(D(x))`, with zero continuation mass
  when there is no hull. The endpoint exposes universal support, not a confined
  local neighborhood. Its context matrix does not yet retain canonical records.
- `Tropical/PaidCanonicalPayload.lean` constructs actual canonical shorter
  records from the proved width-three factors, without another output mask:
  pure-four tile cost `2 C3 sqrt(length)`, minimal-hull child records plus capped
  matrix `4 C3 sqrt(length)`, and ordered gap transcript plus exact capped
  interval matrix `16 C3 sqrt(length)`. The original node labels and physical
  query addresses are retained, and recorded raw pair weights are authentic.
  The subsequent hull-path readout supplies an actual positive original path
  for a minimal positive hull. Extraction across a full gap/block remains.
- `Tropical/CappedPathRecords.lean` gives original-path records for retained
  capped entries, explicit supplied-prefix `snoc` composition, original strict
  support/mask certificates, and unique least-natural-code semantic selection.
  This selection is neither an earliest-position order nor a paid query selector;
  the theorem must not be used to claim free witness recovery from matrices.
- `Tropical/PublicCellSeeds.lean` and `PublicCentralSeeds.lean` realize exact
  uniform and rounded central-pivot distributions from a finite input-independent
  seed table for every bounded host length. The host length may depend on the
  fixed input. This does not permit reusing an already conditioned realization;
  a new auxiliary stage uses a fresh product-seed component.
- `Tropical/NeighborAuxiliaryLedger.lean` and `NeighborAuxiliaryPublicSeeds.lean`
  instantiate actual original-cell observations, moments, locator expectations
  and small-erasure continuation savings. The shared public seed handles varying
  child lengths and correlated child observations. Child functions and the
  positive selector are fixed during auxiliary averaging. Per-cell locator
  factors/load bounds and inductive child loads remain explicit; the moments
  and scalar saving are derived, not assumed.
- `Tropical/NeighborPrimaryHistory.lean` composes three paid descriptor/payload
  calls on exact fibers, derives terminal versus induced-child path semantics,
  and proves three-neighbor weighted load `3P` and central average `24P/N`.
  The descriptor version never charges a hidden global block ordinal as free.
  `NeighborLocalAlgorithm.lean` names actual children by literal physical
  endpoints, proves strict physical-length rank decrease and shared child names
  even when two inputs assign different hidden ordinals to the same descriptor.
  The individual paid neighbor calls still need their actual implementation.
- `Tropical/NeighborNestedSeeds.lean` assembles `LocalData` from paid primary
  factors and fiberwise auxiliary factors under separate primary/auxiliary
  public seed components. Children ignore the auxiliary seed. Preparation is
  bounded only after averaging over primary pivots, so a large neighbor may
  cost more than an individual pivot's saving; conditional continuation bounds
  then give the global ledger. This removes a potential per-pivot assumption,
  but does not yet supply the complete geometric/algorithmic instantiation.
- `Tropical/PaidHullPaths.lean` extracts a positive original four-state path
  solely from the retained shorter child records. Both interior-cross choices
  have authentic ordered original positions and raw weights, and the explicit
  three-jump path has the claimed weight and support. Minimality and a positive
  hull top prove completeness. `supported_hullWithPath` retains it at unchanged
  `4 C3 sqrt(hull length)`. The mathematical readout may use classical choice
  over records; it does not choose from the unread word, claim executable/gate
  efficiency, or impose a global earliest/maximum four-state tie rule.
- `Tropical/CappedChunkPaths.lean` concatenates actual supplied path records for
  arbitrary adjacent original chunks, preserving each boundary state, strict
  position and exact sum of weights. Capped multiplication selects only an
  attaining intermediate state; constituent paths are not reselected. This
  algebra still needs paid retained-record tables for full gap propagation.
- `Tropical/PaidPhysicalPayload.lean` combines the original gap and its whole
  unknown hull with all canonical shorter records and the exact capped
  represented-interval matrix. Source cuts are physical right endpoints, not
  logical midpoints. Intrinsic geometry discharges gap-freeness and bounds the
  inputwise supported profile by `40 C3 sqrt(D)` for unknown blocks with fixed
  retained sources on the promise domain. Support is the represented interval;
  predecessor-boundary validation and final hull-plus-tail integration remain.
  It does not yet return a positive path spanning arbitrary gap tiles.
- `Tropical/PaidNeighborCalls.lean` implements neighboring boundary discovery
  from literal paid pivot-output fibers. Points immediately across retained
  cuts select the actual within-host left/right neighbors, each charged its own
  `14336 C3 sqrt(D_neighbor)` supported profile. Absent neighbors have zero
  profile. No hidden ordinal is queried. Complete neighbor payload and total
  validation calls still need composition with this boundary step.
- `Tropical/PaidAuxiliaryCalls.lean` constructs the actual public-seed locator
  on retained physical host endpoints. Its returned boundary coordinates decode
  the true `sqrt(D/M)` observation. Supported pure-four profiles and their
  `14336 C3 P/M` expected envelope are derived from actual calls, not postulated.
  Partitions may vary with the input while retained endpoints stay fixed.
  The retained-host correspondence and genuinely last `q` still require the
  relevant prior-history promise; this module does not create that history.
- `Tropical/NeighborContinuationCases.lean` supplies actual vector-load savings
  for large two-child erasures, single-child cases, terminal and empty families.
  An edge child being empty forces a large erasure by actual central geometry.
  `sampled_two_child_saved` now combines small and large cases without a small
  erasure premise, under the common public seed. Child loads remain inductive
  premises; recursion correctness and complete history assembly are separate.
- `Tropical/PaidTilePaths.lean` and `PaidTileLocalPaths.lean` decode all five
  strictly upper proper four-state entries solely from paid shorter records.
  They prove finite-entry completeness, exact original weights and correct
  local boundary vectors on the actual tile word. Tile/gap transcript costs
  remain `2 C3 sqrt(tile length)` and `16 C3 sqrt(gap length)`. No additional
  query or output mask is charged. These are retained per-tile paths, not yet
  a full gap witness.
- `Tropical/PaidGapPaths.lean` gives word-independent retained matrices/path
  tables and their supplied-vector concatenation. Choosing an attaining
  intermediate state inspects only the supplied matrices. Valid tables remain
  valid on the concatenated original word and expose genuine positive top
  witnesses. Packaging actual unsaturated tiles into complete tables, including
  diagonal cases, and folding the original ordered cover remain separate.
- `Tropical/PaidBlockValidation.lean` constructs total predecessor/current-hull
  minimality and full-gap validation. Bad public geometry and over-budget
  declared support are rejected without input queries. Arbitrary false hull or
  consecutive-gap claims are rejected; every accepted output is the exact capped
  original gap-plus-current-hull matrix. The support includes the predecessor.
  It computes the matrix rather than validating externally supplied matrix or
  witness fields, and does not yet return the full rich canonical payload.
- `Tropical/PaidValidationMass.lean` discharges the original predecessor,
  current-hull and gap specification for genuine intrinsic labels. The entire
  validation support has length at most `2 D`; the supported validation profile,
  including predecessor queries and cleanup, is `272 C3 sqrt(D)` on true fixed
  unknown-block labels. True blocks pass any public budget at least `2 D`.
  This own-mass theorem excludes the final context block and single-block case;
  the total validator itself needs no truth promise.
- `Tropical/PaidPrimaryHistory.lean` composes actual pivot, left and right
  boundary calls on literal preceding-history fibers. Hidden ordinals are
  proof-side, support is the union of actual traces, and absent neighbors cost
  zero. Each existing neighbor is charged its own mass. The retained last hull
  and containing-block/host geometry remain prior-history hypotheses. Payload
  factors, central expected cost and final recursive local data are not supplied.
- `Tropical/PaidRetainedHosts.lean` constructs the full original root host and
  both nonempty child hosts on a literal paid pivot-output fiber. Public offsets
  and lengths come from the retained labels; varying hidden ordinals retain the
  same original cuts. Both physical child ranks strictly decrease, including
  empty children. This removes supplied child-endpoint advice, but complete
  root-discovery/primary/auxiliary composition still remains.
- `Tropical/PaidTileTables.lean` packages every genuine unsaturated four-state
  tile into a complete word-independent retained table: five proper decoders,
  four diagonal constant paths, absent lower entries and absent capped top.
  Authentic accepted records imply validity on the actual local tile word.
- `Tropical/PaidGapTableFold.lean` and `PaidGapTables.lean` fold those supplied
  tables over the actual original ordered cover. Exact length and address
  identities identify the folded word with the original interval, including
  the empty case. An accepted gap has a complete valid table and stored positive
  top paths that may cross tiles. Retaining the paid transcript preserves
  `16 C3 sqrt(gap length)` with no extra oracle or disagreement mask. Rejected
  tile defaults never receive an accepted validity claim.
- `Tropical/PaidRichValidation.lean` retains actual gap and hull-child canonical
  shorter records alongside both tested flags and the total validated matrix.
  Public geometry/support failures reject before records. Comparing an external
  shorter-record claim checks every field against this actual paid output;
  this extra Boolean comparison costs `2 * cost`, hence at most `544 C3 sqrt(D)`
  on true unknown labels. Producing the rich output itself stays at `272 C3 sqrt(D)`.
- `Tropical/PaidBlockTables.lean` combines the complete original gap with both
  unsaturated hull children into a represented-block table. Actual rich
  acceptance implies original-interval validity and supplies stored positive
  block paths. Retaining the table preserves payload cost `40 C3 sqrt(D)` or
  predecessor-inclusive rich validation cost `272 C3 sqrt(D)`, respectively.
  The latter API takes public geometry; total bad-geometry rejection is the
  underlying rich validator. Intrinsic mass statements concern true fixed
  unknown-block labels, not the final context block.
- `Tropical/PaidCanonicalContext.lean` and `PaidContextTables.lean` retain both
  hull-child records and the full original tail, with complete original context
  paths. Actual last-hull discovery is paid on reaching fibers at
  `(32 K4 + 20 C3) sqrt(N)`, where `K4 = 4 C3`. Adding a fixed prefix gap gives
  a full final interval table at fixed-label cost `36 C3 sqrt(N)`. Actual
  `singleContext` discovery plus prefix/context costs `(32 K4 + 36 C3) sqrt(N)`;
  uniqueness of the discovered minimal hull proves its whole-word table valid.
  On multiple-hull inputs this remains a candidate, not a complete root solver.
  Own-mass bounds and total final validation are supplied by the modules below.
- `Tropical/PaidAuxiliaryHistory.lean` composes the actual optional two-child
  calls with trace-support union, additive own-mass profiles, correct paid
  observations and expected original potential-per-length charge. Missing
  children cost zero. A shared fresh public seed needs only marginal laws.
  The general-width version explicitly assumes supported previous-width factors.
- `Tropical/PaidDerivedAuxiliary.lean` constructs those children from retained
  parent cuts and literal paid descriptor fibers, rather than assuming supplied
  child hosts or factors. Public containment gates handle impossible fibers and
  bound seed sizes; true histories identify exactly the nonempty physical
  children. The descriptor fiber equals the actual paid-output fiber. The new
  auxiliary profiles are composed with full primary discovery below; payload
  and recursive semantic assembly remain separate.
- `Tropical/PaidFinalBlockMass.lean` restricts the complete final table to its
  original suffix and proves `72 C3 sqrt(D)` for the actual final logical mass.
  `PaidFinalValidation.lean` checks predecessor/current minimality and both
  hull-free gaps, retaining complete records and the original table. Acceptance
  is equivalent to the stated final-block specification. Its actual factor
  costs `336 C3 sqrt(D)`, including predecessor queries and rejection cleanup;
  predecessor-plus-suffix support spans at most `2D`. Last-hull discovery remains
  separately paid, rather than treated as part of this fixed-label charge.
- `Tropical/PaidDescriptorPayload.lean` decodes paid boundary labels and composes
  actual discovery with nonfinal rich validation at `14608 C3 sqrt(D)`.
  `PaidAllDescriptorPayload.lean` adds the right-sentinel final branch using
  retained true root context. Actual locator plus canonical validated table costs
  `14672 C3 sqrt(D)` for every block, including the both-sentinel single case,
  on the union of executed locator and validation supports. Invalid public
  geometry rejects without input queries. The root hull remains a prior promise.
- `Tropical/PaidPrimaryAuxiliary.lean` composes the full literal three-call
  primary answer with derived auxiliary calls on the refined primary fiber.
  `PaidSmallAuxiliary.lean` supplies an executable public small-erasure gate;
  its equivalence to physical smallness is proved on true central histories.
  Rejected gates execute pure returns with zero cost and zero observations.
  Enabled children have at least quarter-parent mass, and actual conditional
  preparation is at most `4 * 14336 * C3 * P/M`, using physical potential splitting.
  `PaidGatedPrimaryAuxiliary.lean` composes precisely these gated programs.
- `Tropical/PaidPrimaryAverage.lean` proves the actual three-locator central
  charge at most `24 * 14336 * C3 * P/M`, with original masses masked outside
  the retained host. `PaidCentralDiscovery.lean` constructs the public central
  pivot/cell/index bridge and derives every pivot/neighbor membership promise.
  Its actual full five-call supported profile has two-fresh-seed expectation
  at most `28 * 14336 * C3 * P/M`; there is no expected-profile premise.
  This is discovery only, not a charge for all neighbor payloads or root preparation.
- `Tropical/NeighborGatedContinuation.lean` proves reciprocal continuation
  saving with genuine observations on small erasures and the public zero vector
  on large erasures. The large case needs only observations in `[0,1]`.
  Child factors and their profile bounds remain explicit and are fixed before
  the auxiliary seed; this is not an unconditional recursive parent factor.
- `Tropical/PaidGatedContinuation.lean` identifies the literal paid decoded
  auxiliary pair with these gated observations, derives the mass gate from the
  actual central cell, and proves the two-child expected saving `B * P/M/10`.
  No moment, observation-identity or gate-correctness premise is left. Exact
  node-test correctness, hereditary/leaf properties, true root/parent geometry
  and fixed inductive child profiles remain explicit.
- `Tropical/PaidPrimaryPayload.lean` now pays all three canonical validated
  payloads on the full executed boundary-history fiber, at `14672 C3 sqrt(D)`
  for each present block and zero for absent neighbors. Original supports are
  united and repeated calls remain charged. `PaidFullPreparation.lean` adds
  actual gated auxiliary programs on the finer rich-primary fiber. The same
  full supported profile has two-fresh-seed expectation `409472 C3 P/M`, namely
  `24 * 14672 + 4 * 14336`; this includes payloads, unlike the earlier discovery bound.
- `Tropical/PaidTermination.lean` decodes true capped original interval matrices
  and their actual vertex/neighbor predicates. `PaidPrimaryTermination.lean`
  connects those predicates to the executed rich primary record, proves positive
  terminal correctness and exact original physical child-OR semantics, and
  derives child rank descent. Retaining the derived branch does not increase
  the paid full-history profile or support.
- `Tropical/PaidRootCases.lean` pays actual discovery followed by a complete
  no-hull gap or last-hull candidate at `164 C3 sqrt(N)`. Paid prefix acceptance
  is equivalent to uniqueness of the last hull. Every returned solved table is
  valid on the whole original word; unsolved labels correspond exactly to
  multiple hulls and retain the genuine last hull on their literal output fiber.
- `Tropical/PaidShortHost.lean` executes validated block access at every public
  cell of a retained host of length at most 16. Its original-block coverage is
  complete, and matching literal boundaries is equivalent to original adjacency,
  so duplicate records never create self-edges. The retained transcript and exact
  induced-path terminal bit cost `234752 C3 sqrt(M)`. This statement retains the
  history; a bit-only projection must be justified separately.
- `Tropical/PaidStatePromises.lean` defines endpoint-state validity by ordered
  original cuts, including empty children, and constructs retained geometry only
  on valid-input subtypes. Genuine paid labels preserve both child promises and
  strictly reduce rank. No off-promise host or promise-membership query is supplied.
- `Tropical/ExactHistoryFiniteRange.lean` packages real-valued rich primary and
  auxiliary histories in separate finite input ranges, preserving exact kernels
  and supported profiles without another mask. Auxiliary samples cannot name
  children through the primary range.
- `Tropical/NeighborORPromised.lean` supplies genuine rank induction on reached
  input promises. Child factors are constructed inductively and extended by zero
  outside their own promises, with no off-promise Boolean feasibility claim.
  Its local interface uses actual subtype histories and continuation loads
  uniformly over bounded child vectors, not an assumed feasible parent.
  `NeighborPromisedSeeds.lean` enforces primary-only child selection before fresh
  auxiliary sampling and lifts conditional vector-load estimates to this interface.
  These generic interfaces are instantiated by `PaidNonBaseRecursion` below.
- `Tropical/PaidSharedWeights.lean` gives total positive public-label weights.
  Arbitrary mismatched auxiliary labels are clipped and zero-length children use
  a positive fallback. On actual reached two-child histories, clipping disappears
  and the weights equal the proved physical reciprocal weights exactly.
- `Tropical/PaidRecursionBudget.lean` chooses `B = 4094720 C3`, proves that the
  actual full preparation fits `B P/(10M)`, and bounds twice the short-host
  history charge by the reciprocal budget. Its root envelope is numerical;
  this arithmetic module alone asserts no query factor.
- `Tropical/PaidShortBase.lean` now discharges the actual promised base factor
  for every state of rank at most 16. Rank zero has a constant-false target and
  zero vectors; positive rank uses the actual all-cell transcript, a paid
  factor-two Boolean mask, orientation and zero extension outside the promise.
  The resulting feasible vectors fit the chosen reciprocal budget. State
  target/potential/profile definitions are reusable, and the potential is proved
  independent of the proof-side choice of original interval indices.
- `Tropical/PaidRootThreshold.lean` stitches the actual represented source
  intervals back to the original word and derives every block's strict
  saturation from its contained intrinsic hull. These interval and neighbor
  identities work at arbitrary pure width at least four. At width four, every
  paid canonical matrix is identified with the capped source product, and the
  full original-word strict top threshold is exactly the paid vertex/neighbor
  physical-path predicate. This is a semantic identity, not a query factor.
- `Tropical/PaidNonBaseData.lean` constructs finite images of actual paid
  primary and auxiliary histories on valid-state inputs, with all-label rank
  descent, reached child validity, exact positive termination and child-OR
  semantics. Its preparation theorem pays the actual full history, not a
  supplied factor or a free hidden descriptor.
- `Tropical/PaidNonBaseContinuation.lean` dispatches every actual continuation
  case: terminal, two nonempty children, either single child, and both empty.
  Empty-state load is zero from its budget and load nonnegativity, with no
  feasibility assumption. Reached weights equal the paid reciprocal weights;
  child targets and positive selection stay fixed before auxiliary sampling.
  `PaidNonBaseRecursion.localData` supplies every promised-recursion field.
- `Tropical/PaidRecursiveProfile.state_family` constructs genuine factors for
  all ranks using the actual short bases and non-base local instance. Its root
  physical-path profile is `40947200000 C3 sqrt(N)` on a positive-hull domain
  with a retained true last hull. Neither child factors nor local ledgers remain
  assumptions; the root promises are paid in the subsequent composition.
- `Tropical/PaidRootComposition.lean` composes on the literal finite root-label
  fibers. Solved zero/single-hull fibers cost zero; unsolved fibers derive their
  positive hull count and true last hull from the paid outputs. The final
  threshold projection costs one explicit factor-two mask.
  `PaidWidthFourThreshold.lean` discharges its recursive-fiber premise with the
  actual constructed root profile, proving the unconditional dyadic pure-four
  strict threshold at cost `81894400328 C3 sqrt(N)` and its native query bound.
- `Tropical/PaidThresholdPadding.lean` proves exact identity-padding semantics
  and removes all artificial positions from dual vectors by restriction before
  query extraction. `PaidThresholdAllLengths.lean` instantiates the proved
  dyadic solver, with only a universal factor-two square-root overhead. For
  every finite original alphabet/input promise, pure four-state letter map,
  real threshold and length n, the actual strict top threshold has
  `qQueryOn(1/3) <= 16384 * (2 * 81894400328 * C3) * sqrt(n)`.
  Empty words have exactly zero queries. No alphabet-size factor or generic
  width recurrence is assumed. This Boolean result is not full product output.
- `Tropical/ProperProductInterface.lean` generalizes retained smaller-width
  outputs: two contiguous principal products determine all proper entries, at
  additive clean cost on the original oracle, and saturation costs twice that
  sum. Its pure-four instance uses actual canonical three-state factors.
  `PureOptimizationSplit.lean` proves the exact erased-top crossing/max-child
  identity for arbitrary unitriangular widths, with actual equal-block regrouping.
- `Tropical/FiniteThresholdBottom.lean` extends real-threshold factors to the
  missing incumbent using a real floor fixed over all possible inputs of the
  public finite instance. `FiniteScalarValidation.lean` uses public separating
  cuts to validate any scalar proposal with two threshold calls and an explicit
  output mask. This avoids an attaining-witness circularity during scalar cleanup.
  These constructions use unrestricted nonuniform finite-alphabet preprocessing;
  they claim no preprocessing-time or finite-precision implementation bound.
- `Tropical/WidthFourScalarValues.lean`, `WidthFourEntryAlphabet.lean` and
  `WidthFourScalarTree.lean` supply a single finite ordered alphabet across all
  recursive lengths and nodes, exact original-coordinate tree products and the
  true scalar leaf/successor/root identities. `WidthFourCrossingCalls.lean` and
  `WidthFourNativeSchedule.lean` construct the actual amplified crossing and
  strict-improvement native calls with explicit depth/error schedules.
- `Tropical/WidthFourScalarOptimizer.lean` instantiates the finite capped
  256-way Chan program. Its exact scalar answer succeeds with probability at
  least 5/6, with an attained cap at most
  `(48 * scalarOptimizerCoefficient + 2) * sqrt(256^D)`, including error paths.
  No optimizer or primitive decision oracle is assumed.
- `Tropical/WidthFourScalarAllLengths.lean` purifies that actual preparation
  with the constructed scalar validators, then removes all padded identity
  positions from the dual vectors. The arbitrary-length scalar coefficient is
  `scalarDualConstant = 16 * 3 * (2 * (48 * scalarOptimizerCoefficient + 2)
  + 4 * PaidThresholdAllLengths.dualConstant)`.
  `scalar_hasDual`, `scalar_profile` and `scalar_qQueryOn_upper` have no
  preparation, threshold, recursion or cleanup premises.
- `Tropical/WidthFourFullProduct.lean` pairs the scalar and actual proper-entry
  factors. Proper entries plus the top have exactly the full matrix equality
  kernel, so no additional projection mask is charged. Its full matrix dual
  coefficient is `4 * WidthThree.fullDualConstant + scalarDualConstant`, and
  native error-1/3 queries are bounded by 16384 times this coefficient times
  sqrt(n). Empty words cost zero. This value theorem alone has no top witnesses.
- `Tropical/CanonicalFirstTransition.lean` proves the source's actual
  first-transition path maximum, earliest attainment, left/right split,
  scalar/proper-entry decomposition and exact suffix-cache updates. These are
  semantic identities, not a free cached-suffix oracle or search-query bound.
- `Tropical/FiniteTiePerturbation.lean` proves finite public gap scales and radix
  tie orders. `WidthFourPathCodes.lean` identifies the actual pure-four product
  top with strictly increasing triples and proves exact adjacent-letter penalties.
  `WidthFourCanonicalDecode.lean` chooses its scale over every possible input
  and candidate triple, then uses an honest positional alphabet whose query
  disagreement masks exactly match the original oracle. The resulting scalar
  equality kernel is precisely the original optimum/earliest-code descriptor.
  This is nonuniform public preprocessing, not input advice or a gate bound.
- `Tropical/WidthFourCanonicalSemantics.lean` proves actual optimum projection,
  exact missingness, strict attainment, minimum radix code and lexicographically
  earliest original positions. `WidthFourCanonicalRaw.lean` pays for three
  adaptive original-record reads and retains their complete transcript.
  `WidthFourCanonicalFull.lean` charges one final factor-two mask to return the
  actual full matrix, two canonical proper products, top value/code, decoded
  triple and authentic raw weights. `canonicalWidthFour_top_spec` proves the
  returned weights attain the optimum at the earliest original triple.
  Missing/short inputs return no top tuple or weights, and empty input costs
  zero. The actual canonical dual coefficient is
  `2 * (2 * WidthThree.fullDualConstant + scalarDualConstant + 3)`;
  `canonicalWidthFour_qQueryOn_upper` multiplies this by 16384 and sqrt(n).
  No optimizer, witness-recovery or validation oracle is assumed.
- `Tropical/WidthFiveLocalAccess.lean` uses the proved full four-state matrix
  factors to construct pure-five proper-entry pairs at `2 C4 sqrt(m)`, strict
  saturation at `4 C4 sqrt(m)`, original dyadic-node factors, and capped/clipped
  midpoint profiles at `448 C4 sqrt(W)`. No smaller-width factor remains a
  premise in these concrete results. A separate retained canonical proper pair
  costs twice the newly proved canonical four-state coefficient, with all
  proper and top witness records kept. Full five-state threshold/product
  construction and the general width recurrence are not established by them.
- `Tropical/PureTransitionCodes.lean` and `PureTransitionProduct.lean` prove
  the actual product top at arbitrary pure width equals the maximum over
  strictly increasing original transition positions. Prefix endpoints, zero
  transitions, empty words, missing values and attainment are included.
  Generic bounded/injective radix codes give lexicographic order and exact
  missing-preserving positional penalties for every candidate tuple.
- `Tropical/GenericScalarFactors.lean` through `GenericScalarProduct.lean`
  construct a width-parametric native capped optimizer, finite common alphabet,
  exact tree semantics, amplification, scalar validation/cleanup and padding.
  `Factors.of_smaller` derives proper-entry factors from genuine products one
  state smaller, but retains the genuine same-width strict-threshold factor as
  an explicit hypothesis. Scalar and full-matrix bounds follow from these two
  inputs, not from an assumed optimizer. The coefficients are explicitly affine
  in the two input costs. `pureFourFactors` is a concrete established instance.
- `Tropical/GenericCanonical.lean` and `GenericCanonicalPath.lean` generalize
  finite public perturbation, honest positional oracle transport, earliest
  strict optimum recovery and paid raw-record queries to arbitrary width.
  Canonical bounds require the actual perturbed scalar factor on the entire
  tagged alphabet. A widest transcript with k transitions costs `(C+k) sqrt(n)`;
  the zero-length case is handled separately. No witness oracle is assumed.
- `Tropical/WidthParametricCoefficient.lean` bounds the actual constructed full
  solver by `10^13 * (1 + proper cost + threshold cost)`, uniformly in width.
  The one-state-smaller input version costs at most
  `4 * 10^13 * (1 + smaller cost + threshold cost)`. These are actual conditional
  algorithmic reductions, not an assumed numerical recurrence.
  `WidthParametricCanonical.lean` supplies the generic canonical transport's
  perturbed scalar factor from the constructed optimizer itself. Matrix values
  plus the widest canonical transcript have coefficient at most
  `2 * 10^13 * (1 + proper cost + threshold cost) + number of transitions`.
  This output does not yet contain canonical proper-entry witnesses.
- `Tropical/WidthParametricPayload.lean` constructs retained original tile,
  ordered-gap and child-hull payloads at `2C`, `16C` and `4C` square-root costs
  from a smaller-width output that determines its matrix. Concrete canonical
  three/four-state instances supply actual four/five-state local payloads.
  `WidthParametricPayloadValidation.lean` proves total acceptance exactly for
  genuine predecessor/current minimality and a hull-free intervening gap,
  exact original capped interval values, support-budget rejection and
  `272C sqrt(own mass)` cost including predecessor queries and the output mask.
  Matrix determination alone is not treated as canonical path semantics.
- `Tropical/WidthParametricPathTables.lean` reconstructs every finite entry's
  actual original boundary path from two smaller uncapped path tables.
  The decoder is word-independent; unsaturation proves that the omitted top
  is missing. `WidthParametricPathTablesPaid.lean` separately requires a
  previous-width record-only path decoder with proved validity and retains
  accepted tile tables at the unchanged `2C sqrt(tile length)` cost.
  `WidthParametricPathInstances.lean` constructs a concrete all-length
  `canonicalThreePathReadout` from the actual retained MaxRecords and pair
  record, including zero-length/diagonal cases. A canonical four-state instance
  and generic gap/hull/final-block histories are supplied by the later
  `WidthCanonicalTable*` and `Parametric*` constructions below.
- `Tropical/NeighborPotential.lean` proves the exact graph-path split/erasure
  identity, Young's neighbor inequality, each directional summed charge, the
  universal factor-three total weighted-load bound, and its average-load
  consequence. It proves the auxiliary first-moment identity and second-moment
  inequality. Neighbor mass is paid explicitly; no pointwise bound by the
  pivot mass is asserted. The first-moment identity is algebraic; normalization
  is proved when the masses sum to the host mass. `PhysicalBlocks.sum_mass`
  supplies the analogous partition identity for its ordered hull family;
  the later `ParametricNonBaseRecursion` supplies the actual hidden-OR
  instantiation.
- `Tropical/ExponentialCoefficient.lean` proves explicit scalar recurrence
  envelopes. For the manuscript's recurrence from width three, with `K >= 0`,
  `D = max 16 (C 3)` and `A = max 4 (2*K)` give
  `C(k+3) <= D*A^k`. Polynomial and square-root dimension factors can be
  absorbed into an enlarged exponential base. The recurrence is an explicit
  hypothesis, not a proved property of a query algorithm.
- `Tropical/BatchedCoefficient.lean` proves the binomial squared-sum identity,
  the Cauchy–Schwarz bound, and the distance-indexed estimate
  `sum_{r=1}^d A^(r+1)*sqrt(choose(d-1,r-1)) <=
   A^2*sqrt(d)*sqrt(1+A^2)^(d-1)` for `d >= 1`.
  It does not yet identify these combinatorial terms with a composed quantum
  maximum-finding algorithm or prove the final sum over matrix entries.

## Complete arbitrary-width construction

- `WidthCanonicalTable*` lifts genuine smaller canonical records to complete
  current-width paths, with a word-independent decoder and every query charged.
- `ParametricWitnessAssembly`, `ParametricFinalWitnessTables`, descriptor payloads
  and full paid histories supply total original-block validation, final contexts,
  primary and auxiliary records, and exact own-mass charges.
- `ParametricPreparationBudget` links literal histories to their two-seed saving.
  `ParametricShortBase`, `ParametricNonBaseRecursion` and
  `ParametricRecursiveProfile` construct all rank cases without a local-factor
  or continuation hypothesis.
- `ParametricRootCases` and `ParametricRootComposition` supply all root promises
  on paid reaching fibers. `ParametricThresholdAllLengths.hasDual` proves the
  actual same-width threshold at coefficient `163788800656 * C`, explicitly
  using the smaller output on `Option S` for identity padding.
- `PureWidth.uniform` closes the alphabet-uniform canonical-output induction.
  `PureWidth.full_qQueryOn_upper` proves the unconditional pure bound with base
  `10^26 + 2`. The recurrence is derived from algorithms, not assumed.
- `UtriChain.product_eq_sup` and `determines` reconstruct every arbitrary full
  unitriangular product from state-subset pure products on unchanged input
  records. `LocalQuery.hasDual_family` adds the complete family costs.
  `UtriChainQuery.full_qQueryOn_upper` is the final native bounded-error theorem.

## Scope beyond the proved theorem

The optimized batched-distance coefficient and its MAX implementation, matching
lower bounds in the precise full-record model, efficient gate/preprocessing
bounds and the separate block-upper-triangular extension are not proved here.
The final general reduction returns full matrix values; it does not add a
canonical witness decoder for arbitrary non-pure letters. None of these is an
assumption of the qualitative exponential-width upper bound above.

## Latest verification

November 11, 2026: full `MonoidProduct` and `MonoidProductChecks` build passed
(10,424 jobs). Export validation passed for 1,335 modules
(257,642 lines). All 74 new modules are warning-free. There are
319 new exact root guards, for 233 public theorems and their supporting
definitions. Only `propext`, `Classical.choice` and `Quot.sound` (or fewer)
occur. The cumulative continuation adds 2,053 guards across
386 new modules. No placeholders or new axioms; dependency
pins are unchanged and `git diff --check` passed. Existing dependency warnings
remain. Independent source review found no circularity, unpaid root promises,
missing continuation case, oracle relocation or uncharged family projection.

Evidence:
`audit-evidence/2026-11-11-general-exponential-width-query/verification-summary.txt`.
