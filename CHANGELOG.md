# Changelog

## Unreleased

- Proved the sharp cube-root size exponent for finite aperiodic products.
  Both native and one-hot queries satisfy `min{n, √n · 2^(19215 N^(1/3))}`
  for monoids of order `N`. Adjoining one identity gives the semigroup bound.
  Added the inverse monoid witness, matching worst-case envelope, and the
  threshold for square-root cost up to a subpolynomial factor.
- Added square-root bounds in terms of ordinary and regular Green class
  heights. The latter is polynomial in the order at fixed regular height.
- Generalized the dyadic interval proofs in `Tropical/Block/Hulls` to
  homomorphisms with finite codomain via `BlockTriangular.HullProjection`.
  The block specialization uses the original diagonal map. The new proof
  also applies the same lemmas to Rees quotients.
- Proved the exponential-height and near-linear Dyck lower bounds for
  recognition and the full product. Linear cost follows at height
  `Ω((log n)^(3/2))`. The Dyck witness also gives linear worst-case
  cost for aperiodic monoids at order budget `64 (log₂ n)^(9/2)`.
  The length-187 certificate is checked by the Lean kernel.
- Added 50 Lean modules and 52 guarded axiom checks. Dependency pins are unchanged.

## 0.5.0

- Proved `MonoidProduct.Tropical.LongProduct.tradeoff_upper`. For any finite
  alphabet of unitriangular max-plus matrices of width `k ≥ 2`, length
  `n ≥ 2` and every `t` in `[1/4, 1/2]`, the full product takes at most
  `√n · 2^((K² + 2(1+t) K J) / (4 h(t)) + 332 K log₂(2 + K))` queries, where
  `K = log₂ k`, `J = log₂ ⌈log₂ n⌉` and `h` is the binary entropy. The width
  step (`step_hyp`) splits the states into three blocks.
- The alphabets of `weighted_lower_bounds`, `weighted_corner_lower`,
  `all_lengths_lower` and `all_lengths_row_lower` have integer finite entries,
  and the theorems now say so. `Valid` has a new field `int`, and
  `EntryEstimate` asks for an integral alphabet. Proofs that destructure these
  theorems need one more component.
- Added `LongProduct/FiniteEntries.lean`: the map `phi` (`phi_injOn`,
  `phi_entries`, `phi_product_entry`) and the lower bounds
  `weighted_lower_bounds_nonneg`, `weighted_corner_lower_nonneg`,
  `all_lengths_lower_nonneg` and `all_lengths_row_lower_nonneg` for alphabets
  all of whose entries above the diagonal are nonnegative integers, with the
  same constants and alphabet sizes.
- Added 8 Lean modules and 13 guarded axiom checks. Lean and Mathlib remain at
  `v4.35.0-rc2`, with all dependency pins unchanged.

## 0.4.0

- Added bounds for the bounded-error quantum query complexity of multiplying
  `n` unitriangular max-plus matrices of width `k`. One query returns a whole
  matrix. In `MonoidProduct.Tropical.LongProduct`, `logarithmic_upper` and
  `polynomial_log_upper` give explicit bounds for the numerical product.
  When `log log n = o(log k)`, the exponent above √n is at most
  `(1/4 + o(1)) (log₂ k)²`.
- Proved `weighted_lower_bounds` for the full product and first row, and
  `weighted_corner_lower` for the first-to-last entry. For sufficiently large
  `k` and `n ≥ k^a`, an alphabet of at most `3k` matrices forces at least
  `c √(n k^a) 2^(c min(N − aK, √(KN), K² / log₂ K))` queries. Here
  `K = log₂ k`, `N = log₂ n`, and `a = 3, 2, 1` respectively.
- Proved `MonoidProduct.Tropical.WeightedGraph.Lower.incidence_adversary`
  for graph collision on the finite-field incidence graph with point cost 1
  and line cost `q^(-1/24)`. The [proof map](docs/monoid-product/PAPER_CORRESPONDENCE.md#long-tropical-products)
  describes how this adversary yields the tropical lower bounds.
- Added 71 Lean modules and 105 guarded axiom checks. The new theorems are
  available through `import MonoidProduct`. Lean and Mathlib remain at
  `v4.35.0-rc2`, with all dependency pins unchanged.

## 0.3.0

- Proved the level-one bound the induction uses and `ja:initial-quotient`
  (`Jones/LevelOne.lean`): a source sampler at source level zero (`levelZeroSampler`;
  `Jones/LevelZeroSampler.lean`: a uniform verified eligible active pivot by marked search, the
  geometric successor windows, the two letters read by one query each, exact all-coordinate
  validity duals; laws and charges in `LevelZeroLaws`, `LevelZeroAfter`, `LevelZeroBounds`;
  level-zero events in `LevelZeroEvents`), and the lifting run at source level zero give the
  level duals of `𝓘_1` with no product family (`nodeDuals_levelOne`). The exponents are
  `θ_1 = 1/4`, `δ_1 = 1/8`, weaker than the `θ_1 = 0`, `δ_1 = 1/2` of `ja:level-one`;
  `NodeDuals` needs only `θ < 1/2` and `δ > 0`. The lifting now holds at every source level:
  `Lifting.exists_liftedDual` and `Lifting.nonempty_nodeDuals_succ` no longer assume `1 ≤ t`
  (a valid split or END naming no child has no target, `kids_targets_split`,
  `kids_targets_last`, `term_sign`). Hence, with no hypothesis: the rank-loss input
  (`LevelOne.rankLossInput`), the square-root bound for every Jones monoid on its
  hook–identity alphabet (`BlockTriangular.jonesSqrtBound`), square-root families for every
  finite aperiodic monoid (`BlockTriangular.hasRootFamily`, `cor:aperiodic`) and the block
  triangular theorem for every configuration (`BlockTriangular.productSqrtBound`). On
  `k + 2 ≥ 4` strands (`2 + k % 2 ≤ k`), the admissible range of `ja:initial-quotient`: the
  level-`0` step (`levelZeroStep`) and `Ladder k 1` (`initialQuotient`).

- Constructed the source sampler of `js:sampler` (`Jones/SourceSamplerBuild.lean`,
  `sourceSampler_of_nodeDuals`) from the level duals of `𝓘_t` and the product families of
  `R_0, …, R_{t+1}`, on the sub-hosts of the thinned dense hosts: the one-allowance sampler of
  `js:one-guess` (`Jones/OneGuess.lean`: count-scale estimation with detectors from the level
  duals of the thinned sub-hosts, EMPTY, fresh isolation with the capped eligible finder on the
  thinned sub-host, the successor and the bridge; load `OneGuessLoad`, masses `OneGuessWindow`,
  `OneGuessIsolation`), labels with exact validity duals (`Jones/SourceLabels.lean`), the
  mixture over allowances and the dense branch. Thinning uses masks of the whole thinned base
  (`Jones/CompositeThinning.lean`), so thinned sub-hosts are again hosts of the level duals; the
  finder cap holds on sub-hosts (`EligibleFinding.procs_cost_piece`, `Jones/SubFinder.lean`).
  Hence the level duals at every needed level from `NodeDuals k 1` and the quotient ladder
  (`nodeDuals_of_levelOne`), and the rank-loss input and `JonesSqrtBound` from the level-`0`
  step and `NodeDuals k 1` only (`rankLossInput_of_levelOne`, `jonesSqrtBound_of_levelOne`). An
  unconditional `NodeDuals k 1` also gives the level-`0` step (`levelZero_of_levelDual`), hence
  the level duals at every needed level, the rank-loss input and `JonesSqrtBound` from it alone
  (`nodeDuals_of_levelDual`, `rankLossInput_of_levelDual`, `jonesSqrtBound_of_levelDual`). The
  central-rank count is shared by both samplers (`SourceIsolation.card_le_two_mul_central`).

- Proved `jl:lifting` and `jl:exponents` on the sub-hosts of the thinned dense hosts
  (`Jones/Lifting.lean`): from the source sampler of `js:sampler`, a named hypothesis
  (`SourceSampler`: total validity duals, positive useful mass and the two simultaneous raw
  bounds), one exact dual for the eligible level-`(t+1)` events on every host and eligible
  subset (`exists_liftedDual`), by the weighted continuation as a certificate system
  (`Jones/LiftNodes.lean`) and the proved exact-certificate induction. Hence `NodeDuals k (t+1)`
  from `NodeDuals k t` and the sampler, with `θ_{t+1} = 1/4 + θ_t/2` and
  `δ_{t+1} = (1/2) min(1/4 - θ_t/2, δ_t/2)` (`nonempty_nodeDuals_succ`); the explicit
  exponents (`exponents_explicit`); and the rank-loss input and `JonesSqrtBound` from the
  level-`0` step, `NodeDuals k 1` and the samplers (`rankLossInput_of_samplers`,
  `jonesSqrtBound_of_samplers`).

- The two exact-dual assemblies (`TransferStep`, `CertificateAssembly`) share the tensor-vector
  algebra (`QueryGram.filteredSum_eq_mul`, `sum_mul_sum_sum`, `filteredSum_tensor`,
  `load_tensor`); the sampler's event-mass laws follow from those of `prepEventMass`
  (`DenseSampler.eventMass_eq_prepEventMass`); the bounded count uses
  `QuotientSearch.relabel_prob_ge`. Documentation: the finder, bounded-count and
  reconstruction costs are expected costs on every input; the scale estimator stops at a good
  scale with probability at least `1/2`; `jt:transfer` uses of its property 4 only the correct
  terminals given by the valid mass; `lowerPattern_mul_congr` is for each fixed right factor;
  `piece` lifts an inconsistent zero instead of rejecting it.

- Proved `jf:eligible-finder` on the thinned dense hosts (`Jones/FinderAssembly.lean`): from
  the level duals of the invariant at every level `1 ≤ q ≤ t` on the sub-hosts of the thinned
  dense hosts (`NodeDuals`) and the product families of `R_0, …, R_t`, the capped eligible
  finder `DenseHost.EligibleFinder` (`eligibleFinder_of_nodeDuals`): bisection with node
  detectors and crossing lists recursively over the levels, guarded first-minimal-interval
  searches of `R_q` at candidate starts, and the eligible active search at level `0`;
  correctness with geometric error allocation (`procs_correct`) and the cap
  `K (e + 1)^p B^{θ/2} (ℓ W)^{1/4} (1 + log(B + 2))^c` (`procs_cost`). Hence
  `jt:sampler-transfer` from the quotient ladder and the level duals at `1 ≤ q ≤ t`
  (`exists_transferSampler_of_nodeDuals`), and the rank-loss input and `JonesSqrtBound`
  from the level-`0` step (`ja:initial-quotient`, a separate hypothesis) together with
  those level duals at every level `t ≥ 1` (`rankLossInput_of_nodeDuals`,
  `jonesSqrtBound_of_nodeDuals`).

- Proved `jt:sampler-transfer` (`Jones/SamplerTransfer.lean`) from the product families of
  `R_0, …, R_t`, the level-`t` eligible-event dual (`DenseHost.LevelDual`) and the capped
  eligible finder (`DenseHost.EligibleFinder`), both stated on the thinned dense hosts:
  the one-allowance sampler on the dense base (`DenseSampler.sampler`: count-scale
  estimation with threshold-detector cascades, fresh isolation with the finder and a
  public span guard, and an empty-source branch returning the lifted complete quotient
  product) is a `TransferSampler` for the minimal `I_{p_t}` intervals with load profile
  `(1 + log(m + 2))^d / (m + 1)^{ζ_t}`, `ζ_t = min (1/4 - θ_t/2, δ_t/2)`
  (`exists_transferSampler`; load, valid-mass and centrality bounds in
  `Jones/DenseSamplerLoad.lean` and `Jones/DenseSamplerMass.lean`).
  `rankLossInput_of_samplerInputs` reduces the rank-loss input of the Jones ladder to the
  level-`0` step and these two inputs at every level `t ≥ 1`.

- Proved `jt:transfer` (`Jones/Transfer.lean`): for an ideal `I` of a finite monoid and an
  action `φ : M →* PT Q` in which every member of `I` has image size at most one, a
  sampler of minimal `I` intervals with the load, valid-mass and centrality properties of
  the proposition (`TransferSampler`) gives exact duals of load `A √N` for every
  predicate `[φ(x₁ ⋯ x_N)(s) ∈ T]` (`transfer_hasDual`) and for the complete partial
  transformation (`transfer_action_hasDual`). The proof purifies the sampler, builds
  the Bellman continuation of the contextual identity (`AndStep.assemble`,
  `inCtx_mul_mul`) and inducts on host length with the potential
  `K(m) = A + B ∑ H(j)/(j+1)`. `rankLossInput_of_transfer` reduces the rank-loss input
  of the Jones ladder to the level-`0` step and transfer samplers for `I_{p_t}`.
  `PT Q` now has `Fintype` and `DecidableEq` instances for a finite state set.

- Proved `jt:bounded-count` (`Jones/BoundedCount.lean`): from a verified product family
  for `M / I`, a root-cost procedure that decides whether a word has fewer than `m₀`
  minimal ideal intervals and in that case returns its complete product in `M`
  (`boundedCount_correct`, `boundedCount_cost`, `boundedCountFamily`), with exact duals
  for the output and for validity of a proposed label. It repeats the first-interval
  search from just after each start found (`collectSpec_eq`) and multiplies the lifted
  quotient products of the pieces between the starts (`assemble`).

- Proved the partial-constant Jones action (`jt:action`, `Jones/LowerAction.lean`):
  `lowerActionHom : Diagram n →* PT (LowerPattern n p)` on the lower link patterns of
  rank `p`, well defined because, for each fixed right factor, the lower pattern of a
  product depends on the left factor only through its lower pattern
  (`lowerPattern_mul_congr`, `Jones/PatternTransport.lean`).
  Diagrams of rank below `p` act as the empty map, rank-`p` diagrams as nonempty partial
  constants, and for `p` of the parity of `n` the action is empty exactly below rank `p`
  (`lowerAction_eq_none_iff`, using `exists_rank_mul_rank_eq` in `Jones/RankReach.lean`).

- Proved the rank ladder of the Jones product theorem (`Jones/LinkPatterns`,
  `CrossingReconstruction`, `DualFamilies`, `RankLayers`, `RankLadder`): link patterns
  determine a planar diagram and persist under rank-preserving products; the
  reconstruction of the next rank layer from the first and the latest crossing
  (`recoverLayer`, `jt:recover-layer`) and the lift from the minimum-rank quotient
  (`minRankLift`, `jt:rectangular-lift`), both at the level of verified preparation
  families. `JonesSqrtBound` now follows from one named input, the rank-loss predicate
  at each level of the ladder (`jonesSqrtBound_of_jonesRankLoss`), and `J_3` has a
  square-root family with no hypothesis (`hasRootFamily_jones_three`).

- Proved Auinger's generation theorem (`auingerGeneration : AuingerGeneration`,
  `Jones/Auinger/Generation.lean`): every finite aperiodic monoid divides a Jones
  monoid. The last input is his marker embedding, Theorem 3.3(2): the injective
  homomorphism `jonesCabling n m : J_n Ⓛ J_m →* J_((n+2)·m)` (`Jones/Labelled/Pad`,
  `CableWalk`, `Cable`, `CableProduct`), built from the cabling of labels in any `J_w`
  and the marker strings. The block theorem for every configuration now depends only
  on `JonesSqrtBound` (`productSqrtBound_of_jonesSqrtBound`).
- Proved Lemma 4.1(1) of Auinger's paper (`Jones/Auinger/ResetGadget.lean`): the
  nine products of the labelled forms of his Figure 12, and the surjection of their
  monoid onto `RightResetWreath T` (`divides_rightResetWreath_resetFrames`). Proved
  Auinger's generation theorem conditional only on the marker embedding of his
  Theorem 3.3(2) at frame width 5 (`auingerGeneration_of_cablingStep`,
  `Jones/Auinger/WreathStep.lean`).
- Constructed Auinger's labelled Jones monoids (`Jones/Labelled/`): labels in a monoid
  with involution, products read along non-backtracking walks of the stack
  (`mul_label_eq_of_walk`), associativity by contraction (`mul_assoc'`), and the
  surjective frame homomorphism.
- Defined the rotation involution of the Jones monoids (`Diagram.rotate`,
  `rotate_mul`, `rotateMulEquiv : Diagram n ≃* (Diagram n)ᵐᵒᵖ`), the left- and
  right-action reset wreath products with their opposite equivalence and coefficient
  functoriality, and the lowest-bit split `resetCascade (k+1) ≃* ResetWreath
  (resetCascade k)`. Proved Auinger's generation theorem conditional on the wreath step
  of his Corollary 4.2(1) (`auingerGeneration_of_rightWreathStep`,
  `Jones/Auinger/Cascade.lean`).
- Completed the unconditional qualitative `O(C^k sqrt(n))` query upper bound
  for full arbitrary unitriangular tropical matrix products, at every dimension
  and length, on every finite alphabet and finite original-input promise.
- Constructed the arbitrary-width paid threshold recursion, complete canonical
  output/readout induction and explicit universal exponential cost recurrence.
- Proved the exact `2^k` state-chain reduction, additive dependent-family clean
  factors and final native query extraction, including small/empty dimensions
  and empty words. The sharper batched coefficient remains separate.
- Added complete exact axiom guards and regressions.

Earlier entries below describe intermediate milestones before this closure.

- Proved the arbitrary-width pure-product transition formula and generic
  lexicographic perturbation/paid original-record recovery.
- Generalized the actual capped scalar optimizer and cleanup to explicit
  proper-product/strict-threshold inputs, preserving the unresolved threshold
  construction rather than assuming a higher-width recurrence.
- Added width-parametric retained tile/gap/hull payloads, total block validation
  with predecessor-inclusive own-mass bounds, and stored path-table lifting
  from genuine previous-width record decoders.

- Constructed the actual 256-way native scalar optimizer for pure four-state
  products, including fresh random orders, bottom-aware strict tests,
  amplification, record accounting and an honest worst-case query cap.
- Purified scalar outputs with exact threshold-only validity factors and removed
  identity padding, proving unconditional square-root bounds for exact scalar
  values and full pure four-state matrix values at every length.
- Constructed complete canonical pure four-state output by public finite tie
  perturbation, with earliest original positions, three paid raw-record reads,
  exact witness semantics, and an explicitly charged final output mask.
- Generalized proper-entry determination and retained smaller-width factors;
  instantiated concrete pure-five saturation, original-node access and midpoint
  profiles from the newly proved four-state full-product solver; retained
  canonical proper pairs use the actual full canonical solver too.

- Completed actual pure-width-four neighbor recursion at every physical rank,
  including terminal, empty and single-child continuation cases, finite paid
  histories, original-cut promises and shared reciprocal weights.
- Composed that recursion on actual paid root fibers and proved unconditional
  strict top-entry threshold factors at every word length. Identity padding
  preserves the product and removes dummy query positions without charging them.
- Proved a homogeneous bounded-error original-oracle threshold query bound
  `16384 * (2 * 81894400328 * C3) * sqrt(n)`, with exactly zero queries for
  the empty word and no alphabet-size factor. This is a pure width-four
  Boolean threshold result; exact full-product values are supplied by the
  subsequent optimizer above. The higher-width recurrence was still open at that milestone.

- Composed all three actual validated neighbor payloads with gated auxiliary
  discovery on exact rich-history fibers; proved full expected preparation
  `409472 C3 P/M`, including repeated calls and each neighbor's own mass.
- Connected actual paid terminal records to positive termination and exact
  original child-OR semantics; added complete short-host cell enumeration,
  coverage, true adjacency and the retained terminal bit.
- Completed paid root zero/single/multiple classification and whole-word solved
  tables at `164 C3 sqrt(N)`, retaining a genuine last hull on recursive fibers.
- Constructed actual promised short-state Boolean factors within the reciprocal
  budget, including zero rank, an explicit output mask, and interval-independent
  state potential.
- Proved original source-block stitching and inherited saturation at general
  pure width, and identified the width-four whole-word threshold with the
  actual paid physical-path vertex/neighbor predicate.
- Added concrete original-cut state promises, finite rich-label ranges, promised
  rank induction, primary-independent nested seeds, total shared reciprocal
  weights and an explicit coefficient paying the full local preparation.
  The complete local dispatch, root threshold query factor and width recurrence
  remain separate obligations.

- Completed final-block own-mass tables and total rich validation at
  `72 C3 sqrt(D)` and `336 C3 sqrt(D)`, with predecessor-inclusive support.
- Added all-block paid descriptor/validation composition at `14672 C3 sqrt(D)`,
  including final/single sentinel branches; root discovery remains separate.
- Composed literal full primary discovery with actual gated auxiliary calls,
  proved the executable gate equals true small erasure, and derived the two-seed
  expected discovery cost `28 * 14336 * C3 * P/M`. Full payload/termination and
  recursive semantic assembly, and the general-width recurrence, remain open.
- Added reciprocal continuation saving with zero-query large-erasure samples;
  recursive child factors still have explicit inductive profile hypotheses.

- Completed paid unsaturated tile tables and actual original ordered-gap folding,
  including stored cross-tile positive paths at unchanged `16 C3 sqrt(length)`.
- Completed represented-block tables and rich canonical shorter-record validation:
  payload table `40 C3 sqrt(D)`, predecessor-inclusive rich table `272 C3 sqrt(D)`;
  separate external rich-claim comparison includes one additional output mask.
- Added complete last-hull/tail context tables, fixed-prefix final tables, and
  actual-discovery single-block whole-word validity. Final logical-mass bounds
  remain separate from the proved root-cost constructions.
- Added actual optional two-child auxiliary histories and derived their child
  hosts from paid descriptor fibers. Full primary/auxiliary recursive composition
  and the general-width recurrence remain open.

- Decoded all five proper four-state path records, including original and
  tile-local boundary vectors, at unchanged paid transcript cost. Added
  word-independent retained-table concatenation; full gap folding was pending then.
- Constructed total predecessor/current-hull and gap matrix validation with
  query-free geometry/support-budget rejection and genuine unknown-block
  `272 C3 sqrt(D)` profiles, paying the predecessor explicitly.
- Composed actual pivot/neighbor boundary histories and derived original child
  hosts from literal paid labels. Full rich payload, auxiliary/recursion assembly
  and the higher-width query recurrence remain open.

- Extracted genuine positive original four-state hull paths solely from paid
  shorter records at unchanged cost. Added arbitrary supplied-record chunk
  concatenation; full gap/block witness propagation remains separate.
- Constructed represented unknown-block canonical payloads with exact interval
  matrices and supported `40 C3 sqrt(D)` profiles from intrinsic geometry.
- Added actual within-host neighbor and public-seed auxiliary boundary calls,
  including literal paid fibers, true mass readout and expected auxiliary cost.
- Proved actual vector-load savings for all two-child erasure sizes, single-child
  and terminal/empty cases. Full correctness-bearing recursion assembly remains.

- Composed paid last-hull discovery, adaptive block lookup and exact capped
  right context without free globally fixed boundary advice.
- Added unconditional pure-four canonical shorter tile/hull/gap records, with
  exact original addresses and capped matrices. Positive-witness extraction
  remains separate from the proved semantic path-record existence/composition.
- Constructed input-independent bounded-host cell/central sampling and derived
  actual auxiliary moments, locator averages and small-erasure saving.
- Added paid descriptor histories, original physical child semantics, and nested
  primary/auxiliary LocalData assembly with averaged primary preparation. Full
  local profile instantiation, all recursion cases and width recurrence remain.

- Proved sentinel-complete physical block correctness and actual adaptive
  doubling: full trace `1792 sqrt(D)`, supported pure-four boundary profile
  `14336 C3 sqrt(D)` for the true block mass, with retained last context explicit.
- Constructed paid pure-four last-hull and exact capped right-context matrices
  at `288 C3 sqrt(N)`, with original-interval, saturation and positivity proofs.
- Connected fixed-original-host geometry to genuine integer cell fibers and
  moments, and added support-preserving public-seed history composition.
- Added conditional natural-rank neighbor-OR induction constructing recursive
  child factors, with explicit local-history and scalar-ledger obligations.
  Canonical records, full local instantiation and the width recurrence remain open.

- Proved total validated gap matrices with exact original-order public-cover
  multiplication and preserved cross-tile positive paths. Cost `64 C sqrt(W)`
  uses previous-width products; pure-four cost `64 C3 sqrt(W)` is unconditional.
- Added actual two-sided locator rounds and interior physical-neighbor
  correctness, with supported pure-four cost `896 C3 sqrt(W)`. Adaptive
  composition now preserves actual selected-trace support. Sentinel/doubling and capped right-context access are now supplied by the
  subsequent modules above; complete witness interfaces remain open.
- Constructed genuine finite cell laws, reciprocal-weight budgets and explicit
  neighbor child/preparation vectors. Preparation Gram identities follow from
  exact-history factors, including normalized public seeds and terminal fibers.
  Actual block geometry and conditional recursive OR induction are now proved;
  the complete local-history instantiation and width induction remain open.

- Completed the unconditional full canonical pure three-state clean base:
  actual matrix, earliest one- and two-transition witness records, both raw
  weights and genuine optimal top-path semantics, at an explicit universal
  `C3 sqrt(n)` cost. A proved tagged-stock encoding handles independent
  streams, missing edges and ties, with duplicate physical queries charged.
- Proved actual principal restriction/product identities and supported
  saturation composition from two smaller full products. The exact original
  node-address bridge and three-state base now give unconditional four-state
  node saturation at `4C3 sqrt(m)`.
- Connected explicit exact-node programs to padded-history clean profiles,
  with actual trace-load identities and one final mask. Constructed capped
  first/last midpoint discovery, known-last clipping, and conditional paid
  access; for pure four-state letters the midpoint profile is unconditional
  at `448C3 sqrt(W)`. Complete block interfaces, hidden-neighbor OR and the
  higher-width recurrence remain open.


- Constructed the complete ordered physical hull family from intrinsic
  original-tree minimal hulls, including exact enumeration, separation,
  hull-free gaps/tail, original source ownership and automatic unit lengths.
  Connected it to executable finite nearest-boundary and doubling scans;
  hidden-boundary test implementation remains explicit.
- Added canonical exact crossing and first/last window searches. Public
  maximal-cover computation uses no saturation answers. Explicit oracle
  programs and interpreters prove output/trace correspondence and geometric
  multiplicity-aware bounds: `10 sqrt(R)` for cuts and `16 sqrt(|W|)` for
  windows. These do not supply quantum saturation factors.
- Constructed supported clean factors for canonical width-two full outputs
  at `16 sqrt(m)` and width-three proper outputs at `32 sqrt(m)`, including
  exact earliest one-edge witness records. Added separate native error-1/3
  query bounds via the existing uniform compiler. The top optimizer was completed in the subsequent three-state milestone
  above; the full exponential-width theorem was still open at that milestone.


- Formalized fixed original dyadic hulls, their actual saturation heredity,
  child characterization and minimal-hull payload identity. Constructed
  maximal public gap covers with disjointness, coverage and an explicit
  `8 sqrt(length)` geometric sum. Added crossing-cut chain/locality and
  first-true child-test correctness with the first-true premise explicit.
- Proved physical source-block ownership, total logical mass, whole-hull
  containment and support-length bounds, including the last known context.
  Capped nearest brackets identify consecutive boundaries; unit hulls give
  a doubling radius at most four times the containing block mass. The
  ordered family is supplied, and paid locator/validation factors remain open.
- Constructed exact-history two-family composition with inputwise selected
  load profiles and one factor-two output mask, plus normalized finite
  public-seed averaging. These compose supplied exact local factors; they
  do not construct the tropical calls or prove the final exponential query
  theorem. Added boundary, adaptive-branch and seed regressions.


- Completed the actual neighboring-block threshold identity in
  `Tropical/NeighborBlocks.lean`, using `BlockCross` for simultaneous
  word-level deletion and the all-pairs identity, and `TropicalAdjacent`
  for finite-threshold tropical cancellation. Strictly saturated actual
  pure blocks may have different lengths; internal positive flags remain
  explicit, and adjacency is in the original block order. Added regressions
  including a positive cross with all individual block tops missing.
- Formalized full-top capping and its associative multiplication in
  `Tropical/CappedProduct.lean`, with exact finite-word proper entries,
  threshold preservation and retained top values. `CappedProductPaths`
  supplies original-word attaining paths and strict-transition certificates.
  Regressions cover equality thresholds, negative values, cross-factor
  paths, and failure when capping an internal rather than extreme entry.
  Physical hull/locator access and the quantum query theorem remain open.

- Completed the actual-product widest-switching dependency in
  `Tropical/PureSwitching.lean`: finite/missing-value arithmetic, proper
  subentry finiteness, top-entry upper bounds, the widest-switch minimum,
  monotonicity under contiguous pure-word extension, singleton unsaturation,
  and self-cross/threshold inequalities. `Tropical/PureDeletion.lean`
  derives the deletion hypotheses from actual widest saturation and applies
  contextual deletion while retaining its explicit small-top hypothesis.
  These are algebraic prerequisites; the hidden-access constructions and
  the `O(C^k sqrt(n))` quantum query theorem remain unfinished.

- Formalized simultaneous contextual deletion `lem:ut-delete` in
  `Tropical/ContextualDeletion.lean`: deleting the top and all strict
  interior entries preserves a finite strict-threshold predicate in any
  pair of unitriangular contexts under the paper's explicit inequalities.
  Missing entries, negative thresholds and non-extreme endpoints are
  included. Added regression counterexamples for the necessity of the
  top-entry and interior-domination premises, plus twelve axiom guards.

- Completed the pure weighted anti-Monge dependency `lem:ut-antimonge`
  in `Tropical/PureAntiMonge.lean`. Tail swapping at a shared state-time
  vertex preserves the total weight for arbitrary tropical matrices. The
  product inequality follows for pure letters, including missing entries,
  empty words, and weak endpoint order; finite crossed entries force finite
  uncrossed entries. Added boundary and nonpure-counterexample regressions
  and five permanent axiom guards. The exponential-width quantum theorem
  was still open at that milestone; the constructions are completed above.

- Proved the exact-certificate assembly and induction of `lem:base` and `prop:lift`
  (`Jones/CertificateAssembly.lean`, `CertificatePotential.lean`,
  `CertificateInduction.lean`): purified measured procedures at the nodes of a well-founded
  recursion give one exact dual for the existence of a target. Its loads obey the
  potentials `Φ sqrt(K+U)(A - B(s+1)^{-ε})` and `Φ' sqrt K (A' r^{-ε} - B'(s+1)^{-ε})`, in
  the form of `eq:invariant`, and it feeds the threshold detectors. The measured
  procedures are not yet supplied.

- Built the threshold detectors of the Jones source sampler from a supplied lower exact
  dual (`Jones/ThresholdDetector.lean`, `SourceDetector.lean`): restriction to the detector
  promise and global balancing (`eq:threshold`), extraction and amplification into actual
  capped quantum algorithms with errors `η/(R+1)^a`, dyadic detector families with
  deterministic caps that meet the sampler's cascade hypotheses, and the detector stage on
  Jones continuation nodes with `eq:premature` and the late-YES bound. The lower dual itself
  is not yet constructed.

- Proved the probability and budget ledger of the Jones source sampler `lem:sampler`
  for supplied detectors and finders (`Jones/ThresholdCascade.lean`, `MaskChernoff.lean`,
  `ScaleEstimation.lean`, `SamplerBudget.lean`): the descending threshold cascade (exact
  NO law, geometric work bound, false NO `2^a η/(u+1)^a`, and deterministic caps for
  native detectors), a Chernoff tail for the
  public block mask and the premature-stop bound, fresh-mask stages and the scale
  estimator with EMPTY and FAIL, and the exponent and dyadic-sum estimates through the
  final load ratios. The detectors, the capped finder and the validity duals are not
  yet constructed.

- Proved the outgoing-volume lemma `lem:volumes` and the rest of the weighted
  continuation lemma `lem:overlap` for the actual Jones events (`Jones/Volumes.lean`,
  `SplitCounts.lean`, `Continuation.lean`): `U_t ≤ t(t+1)/2 · L`, outgoing spans never
  grow under restriction, children with disjoint eligibility have total volume at most
  the parent's, and thinning divides the expected volume exactly. At a nontarget pair
  split the source and target counts add exactly (`s_L + s_R = s - 1`, `r_L + r_R = r`),
  mass and volume do not increase, both children stay admissible, and END keeps every
  target. Every continuation step shrinks the eligible set, so continuation is well
  founded.

- Proved derivative-record recovery `lem:records` (`Jones/EventRecords.lean`,
  `EventRecordsHook.lean`, `InitialQuotient.lean`, `RecordRecovery.lean`): event
  records follow the bridge recursion, events are the rank-minimal windows of the
  rank quotients, the level-zero quotient family is constructed from first-active
  search, and from supplied families for the levels `1, …, q` a record is recovered
  and a hull/product/record label is verified on every input with root-span cost and
  an exact validity dual.

- Proved the Jones event lemma `lem:events` (`Jones/EventWord.lean`, `Events.lean`,
  `EventsHook.lean`): the cup derivative of placed one-cup words preserves interval
  ranks, and the level-`t` events are exactly the inclusion-minimal intervals of rank
  at most `r - 2(t + 1)`, each of exactly that rank. For hook–identity words the events
  are the generic consecutive-pair hierarchy with the rank bridge, so the coverage
  bound and restriction locality hold for them.

- Formalized the Krohn–Rhodes theorem for finite aperiodic monoids
  (`KrohnRhodes/`): covers of transformation monoids, cascades of two-state resets
  and their closure under wreath products, the decomposition of a finite aperiodic
  semigroup, and `krohnRhodes_aperiodic` (every finite aperiodic monoid divides a
  cascade of resets). Reduced Auinger's generation theorem to the named statement
  that every cascade of resets divides a finite product of Jones monoids
  (`auingerGeneration_iff_resetCascadeJones`, `Tropical/Block/RootAuinger.lean`),
  proved for one bit.

- Completed the Jones algebra: the general multiplication law for inflated
  diagrams and the nonempty one-cup word factorization (`Jones/InflationProduct.lean`),
  the vertical reflection and adjacent lower cups (`Flip.lean`), the one-cup hook
  words, distant hook commutation and hook generation of every Jones monoid with
  fixed-length hook–identity words (`HookGeneration.lean`, `Aperiodic.lean`), and
  aperiodicity of every Jones monoid. Reduced the general diagonal family to two
  named, unformalized inputs (`Tropical/Block/RootWords.lean`, `RootJones.lean`): the
  hook–identity square-root bound for Jones monoids (`JonesSqrtBound`) and
  Auinger's generation theorem (`AuingerGeneration`). Proved fixed-length word
  extension of square-root families, the arbitrary-letter step of the Jones
  theorem, the easy inclusion of Auinger's theorem, the unconditional families of
  `J_0`, `J_1`, `J_2`, and the block theorem for every configuration conditional on
  the two inputs (`productSqrtBound_of_auinger_jones`).

- Proved that the diagonal square-root family is closed under division and
  finite direct products (`jg:division-closure`, `Tropical/Block/RootClosure.lean`)
  with explicit coefficients, and derived it for finite commutative aperiodic
  monoids, Rees matrix monoids over the trivial group, the Boolean unitriangular
  monoids `UT_k(𝔹)` and the partial-translation monoids `Mₖ` from their proved
  square-root duals (`RootInstances.lean`). The block triangular theorem is
  therefore unconditional when every diagonal block divides a finite direct
  product of such monoids, for example commutative blocks, diagonal entries `0`
  or `-∞`, unitriangular Boolean blocks and partial-translation blocks via a
  faithful Boolean representation of `Mₖ` (`RootBlocks.lean`). The general finite
  aperiodic diagonal family is still open.

- Proved the block triangular theorem (`main:block-product`) conditional only on
  the diagonal square-root family: `productSqrtBound_of_diagonalRoot` gives the
  target statement `ProductSqrtBound cfg`, with a clean dual of cost
  `productConst cfg A √n`, an attained native query count at most
  `8192 (1 + productConst cfg A) √n` and zero queries for the empty word
  (`Tropical/Block/RootQuery.lean`). Each `J`-class step composes the last-hull
  search, the locator labels, one mass inflation of radius `k` and the hidden
  unitriangular products of all `d² |patterns|` stream objectives, written as top
  entries of products of selection matrices, with coefficient
  `3·10^9 (k + 1)^2 (1 + d² |patterns| utriConst k) (1 + A + C)`; the finite class
  induction follows (`Tropical/Block/ClassStep.lean`, `Induction.lean`). Trivial
  diagonal monoids satisfy the diagonal family, so scalar diagonal blocks (max-plus
  upper unitriangular products) have the bound unconditionally
  (`productSqrtBound_scalar`).

- Formalized canonical atom access for the macroletters of the block
  triangular theorem (`alg:atom-access`, `Tropical/Block/Hulls/Access.lean`),
  under the same two hypotheses. A generic theorem decides both size-capped
  center scans of any hidden partition by three searches of a visible
  delimiter set (`Tropical/HiddenAtoms/DelimScan.lean`). For the macroletters
  these are capped hull-midpoint searches, and the payload of a found atom is
  computed from its incident hull and hull-free gap. The scanner costs
  `10000 (1 + A + C) √R`; the containing locator and the strong hidden-atom
  interface follow, also on the fiber of the last-hull search.

- Formalized the diagonal hulls of the block triangular theorem
  (`Tropical/Block/Hulls/`), conditional on canonical diagonal products and the
  weighted products of the strictly higher `J`-classes. Intrinsic dyadic hulls
  of a class, with saturated leaves, are disjoint and exist on the class
  promise. Whole-hull searches, hull products, hull-free products through
  higher-class cover tiles, and capped hull-midpoint searches have clean costs
  `O((1 + A + C) √R)`, and every higher-class call is preceded by its diagonal
  check. A nonregular class has a single hull, so its weighted products follow
  (`alg:nonregular`). The macroletters (`alg:source-delimiters`) form a hidden
  partition whose payloads multiply to the word and lie in the class.

- Completed hidden unitriangular products `hid:unitriangular` for every
  width (`Tropical/HiddenAtoms/Utri/`). The midpoints of the saturated hulls
  other than the last one cut the host into macro-atoms whose source words
  tile the input and are saturated. On these the top threshold is the hidden
  neighbour OR of the capped source tops and the adjacent crosses. A doubling
  search over hull midpoints together with gap and hull words gives the
  macro-atoms a containing-atom locator of cost `O(C c √D)`. Hence top
  thresholds of pure width `k + 4` follow from full products of width `k + 3`,
  the completion step and the induction give pure products of every width, and
  the state-path reduction gives `hid:unitriangular` for every width with an
  explicit coefficient and the native query cap.

- Formalized the saturation geometry of hidden words used by the width step
  of `hid:unitriangular` (`Tropical/HiddenAtoms/Utri/`). Words are assigned to
  the nodes of a fixed dyadic tree by atom centers, and saturation is the
  widest switching bound. Hulls are minimal saturated nodes, with the span,
  disjointness and capped-cross identities of the manuscript. Saturation
  tests, capped hull words, capped words of hull-free gaps, and first, last,
  crossing and midpoint hull scans have clean costs `O(C c √R)`, given the full
  products of the previous width. Each is built from size-capped scans and
  previous-width products on whole-atom spans. The source map, the macro-atom
  locator and the final hidden OR remain open.

- Formalized hidden unitriangular products `hid:unitriangular` through
  width three (`Tropical/HiddenAtoms/Utri/`). It covers the exact hidden
  product of matrix letters on the atoms and the numerical completion
  step: pure threshold tests and the previous width give the full product. It
  also covers the pure base, with the vertex OR at width two and two ordered
  streams at width three, and the reduction of arbitrary unitriangular letters
  to pure state paths. Hidden unitriangular products of width at most three
  therefore have clean cost `O(c √L)` and a literal native query cap. Ordinary
  products of width at most three have `O(√n)` queries for every finite
  alphabet. The width step for widths four and above remains open.

- Formalized two ordered streams `hid:twostream` on hidden atoms
  (`Tropical/HiddenAtoms/Stretch.lean`, `Tropical/HiddenAtoms/TwoStream.lean`).
  For two fields of the atoms with missing values `-∞` and any threshold in
  `ℝ ∪ {-∞}`, deciding whether some atom before another has field sum above
  the threshold has clean cost `O(c √L)` with only a containing-atom locator,
  and a literal native query cap. Every atom is stretched into a blue half and
  a red half of the original mass, and hidden colored inversion is applied.
  On ordinary arrays this decides stock thresholds of every sign.

- Formalized hidden colored inversion `hid:cip` (`Tropical/HiddenAtoms/Cip/`,
  `Tropical/HiddenAtoms/Reflect.lean`). With only a containing-atom locator of
  coefficient `c`, colored inversion over the atoms of a hidden partition has
  clean cost `O(c √L)` and a literal native query cap, uniformly in the records
  and the value alphabet. The proof is the reciprocal-weight erasure recursion
  with potential `∑ d √R`: an exact radius search (doubling, then cached
  bisection with hidden-maximum summaries), the left band extension as the same
  search on the reflected partition, the guarded erasure identity, the band and
  overshoot averages and the weighted potential loss. Unit atoms recover the
  colored-inversion square-root bound.

- Formalized fixed-arity record optimization `opt:chan` on hidden atoms
  (`Tropical/HiddenAtoms/Chan/`): threshold tests and a crossing value over the
  whole-atom gaps between `256` located cut atoms give clean cost `O(c √L)`
  and a literal native query cap, via an exact-factor optimizer (one exact
  history per public seed of child orders, a single output mask, averaging
  over seeds, strict-record expectation). The hidden maximum of any public
  score is a complete instance assuming only the locator.

- Formalized the hidden neighbour OR `hid:neighbor-or` of the block triangular
  manuscript (`Tropical/HiddenAtoms/NeighborOr/`). On a partition with a
  containing-atom locator of coefficient `c`, the OR of public vertex and
  adjacent-edge tests has profile `10^7 c √L`, by the reciprocal-weight erasure
  recursion on whole-atom subhosts: middle-quarter pivots, located neighbours,
  public child samples with exact moments, and the existing promised recursion
  and scalar ledger.

- Formalized the fixed-neighbourhood closure `mass:inflation` of the block
  triangular manuscript (`Tropical/HiddenAtoms/Inflation.lean` and its
  supporting modules). Derived records of the `2h + 1` base atoms around each
  atom form an inflated hidden partition with the strong interface on every
  root fiber; the root context costs `4hc√L`. The capped neighbour steps never
  return an oversized neighbour, walks move only across known boundaries, and
  the inflated scans are proved equal to a public decoding of two anchored
  explorations. A general lemma derives a containing locator from any
  scanner (`HasScanner.hasLocator`).

- Added the source contracts of the block triangular manuscript.
  `Tropical/ProfileCompose.lean` proves joint outputs and shared-query
  substitution (`adv:history`, its two consequences) with inputwise profiles,
  on the original positions, extending the exact-history profile layer.
  `Tropical/Block/DiagonalRoot.lean` states the diagonal square-root
  prerequisite `DiagonalRootFamily` as an explicit hypothesis (one coefficient
  for every finite record alphabet) and derives window, promise and
  block-diagonal forms by restriction and coordinate pullback only.
  `Tropical/HiddenAtoms/Interface.lean` defines hidden partitions of a public
  host and the containing-atom and size-capped center-scan contracts
  (`hid:strong-interface`), with sentinels, exact total mass, endpoint
  ownership, whole-atom restriction, window clipping, identity padding,
  lattice refinement and the right-closed conversion.
  `Tropical/HiddenAtoms/UnitAtoms.lean` proves that ordinary unit atoms
  satisfy the strong interface. This change provides no instance of the
  diagonal family for a nontrivial monoid; the division-closure entry above
  adds them.

- Formalized the finite local stream reduction `alg:stream-reduction` of the
  block triangular manuscript as an exact identity on a visible word of
  macroletters (`Tropical/Block/StreamReduction.lean` and its supporting
  `Clusters`, `StreamPatterns`, `StreamUpper` and `StreamLower`). When the
  letters' diagonal tuples and their product's diagonal tuple lie in one
  `J`-class, each entry above the block diagonal is the maximum, over a fixed
  finite set of valid patterns, of ordered objectives whose streams read a
  window of radius `k` and the prepared first and last diagonal labels. The
  pattern count is explicit (`card_pattern`). Cluster shifts and the
  strict-shift equivalence are proved, and both directions between paths
  and patterns are constructed. The hidden-macroletter implementation and
  the query bound remain open.

- Began the block upper triangular max-plus product formalization
  ([MS1]) with its algebraic layer in
  `Tropical/Block/`. `Defs` sets up Boolean matrices, block configurations
  (fixed block sizes and finite aperiodic Boolean diagonal monoids), the block
  monoid with its diagonal homomorphism, the full product of a word, and the
  statement `ProductSqrtBound` of `main:statement` as a definition with the
  coefficient fixed before the alphabet. `Paths` proves the block path
  formula: only block-monotone state paths contribute, at most `k - 1` block
  changes, zero-weight stays, exact missing paths and optimal paths. `Special`
  identifies scalar diagonal blocks with `UTrop k` and a single block with its
  diagonal monoid. `Green` proves `alg:green`, the endpoint table and
  `alg:gap-product` (survival in the class is a hypothesis; empty gaps are the
  identity), and induction over `J`-classes. Regression files cover a
  downward Boolean move inside a block, missing paths, and a regular class of
  the Brandt monoid that is not closed under multiplication. No query bound
  for block products is proved yet. Status:
  `docs/tropical/BLOCK_TRIANGULAR_STATUS.md`.

- Began the exponential-width tropical product formalization with pure-letter
  path geometry, the saturated all-pairs-to-adjacent scalar reduction, exact
  path-host erasure, neighbor-potential and auxiliary-moment estimates, the
  width-three-based exponential recurrence envelope, and the sharp batched
  square-root-binomial coefficient. The quantum root-product theorem remains
  open: no clean locator/hidden-OR construction or width recurrence is assumed
  as an axiom. Added axiom guards and a precise scope/dependency document at
  `docs/tropical/EXPONENTIAL_WIDTH_STATUS.md`.

- Began the Jones formalization with thirty-five proved foundations:
  `Jones/Diagram` gives concrete noncrossing boundary pairings and full rank
  iff vertical identity; `Jones/Stacking` gives actual three-row connectivity
  with both identity laws; `Jones/Overlap` proves weighted continuation
  geometry; `Jones/SamplerPurification` constructs finite valid-label and
  query vectors from explicit preparation and total-validity data; and
  `Jones/SourceIsolation` constructs a zero-query public mask with exact
  all-mask cost and volume laws, a low-volume isolation bound, and an
  empty-base guard. `Jones/BaseFinder` constructs amplified first/last
  eligible-active search from native verified minimum trials, with proved
  correctness, all-input costs, and physical Gram factors.
  `Jones/AlternatingMatching` and `Jones/StackMatching` prove that arbitrary
  stacked connectivity has exactly two external endpoints per boundary
  component and extract the actual fixed-point-free mate involution.
  `Jones/EventHierarchy` constructs finite consecutive-pair event levels
  with strict endpoint order, complete crossing candidates, multiplicity,
  interval locality, and initial weighted admissibility. Its bridge tests
  remain explicit data, with Jones rank semantics still open.
  `Jones/Noncrossing` and `Jones/StackPlanarity` prove noncrossing closure
  by adjacent-boundary gluing and construct actual Diagram-valued stacking
  with both identity laws and exact connectivity semantics.
  `Jones/ConnectivityElimination` and `Jones/StackAssociativity` now prove
  associativity through a common four-row graph and install the actual
  finite Jones monoid instance. `Jones/QuotientSearch`,
  `Jones/MinimalIdealIntervals`, and `Jones/QuotientFinder` construct physical
  first-minimal-interval search conditional on an amplified quotient-product
  preparation, with explicit error, expected preparation-cost, and physical
  Gram-load bounds. They do not claim a worst-case native query circuit or
  construct the Jones quotient oracle. `Jones/Rank` proves both concrete
  product-rank inequalities, and `Jones/RankIdeals` constructs two-sided rank
  ideals and their finite collapse quotient monoids. Absorbing quotient
  classes require an actual ideal member. `Jones/RankParity`, `CupBlocks`,
  `AdjacentCups`, and `RankZero` now prove exact possible ranks, construct
  every adjacent hook and its idempotence, find adjacent cups in nonidentity
  diagrams, and install canonical quotient zero exactly for nonempty ideals.
  `Jones/QuotientLastFinder`, `QuotientValidity`, `QuotientProductRecovery`,
  and `ReesQuotientBridge` add last-interval search, total bounded-error
  verification of minimal hulls and original-product labels, and the proved
  generic Rees nonzero lift. All preparation-cost bounds retain an explicit
  quotient oracle. `Jones/QuotientExactValidity` now derives inputwise exact
  validity and canonical-output duals, while `Jones/RankQuotientFinder`
  proves the concrete quotient lift, physical rank-minimality semantics, and
  conditional finder/label duals. The actual rank-product family is still
  supplied as a hypothesis; no unconditional Jones algorithm or native
  worst-case compiler is claimed. Seven cup-derivative modules now construct
  boundary insertion/removal, rank-preserving outer inflation/contraction,
  asymmetric one-cup diagrams, both local bridge branches, the exact
  two-factor derivative formula, and neighboring-hook absorption. General
  inflation multiplication and arbitrary-word factorization remain open.
  There are 266 permanent axiom guards, 118 regression examples, and four
  named loop-erasure, idempotence, and strict-rank-loss regressions.
  Distant-hook commutation, generation and general derivative composition, the
  remaining higher-level finder and complete sampler, and the Jones quantum
  query theorem remain open. See
  `docs/jones/FORMALIZATION_STATUS.md` for the precise scope.

- Completed the unconditional general-height `2^{O(k³)} sqrt(n)` full-product
  quantum query bound in `Dyck/FixedHeight/RootQuery`. The theorem supplies
  actual finite native circuits over arbitrary Mₖ letters, with success at
  least 2/3 and a fixed worst-case query count. It includes all positive
  heights, and a shifted bound includes height zero and empty inputs.
  The physical eligible/product induction, all sampler/validity obligations,
  and growth of the actual implementation coefficients are proved. The
  full 9973-job build, 35 permanent headline axiom guards and 887-module
  export check pass. No new axioms or sorry proofs. See
  `docs/mk-root/FORMALIZATION_STATUS.md` for the model and coefficient scope.

- Completed the unconditional O(√n) full-product quantum query upper bound
  for arbitrary M₃ letters in `Dyck/M3/RootQuery`. The final theorem supplies
  finite native circuits with success probability at least 2/3 and a fixed
  worst-case C√n query count, including length zero. All eligible-dual,
  event-semantic, actual sampler, total-validity, and recursion obligations
  are discharged. Headline axiom audits use only the standard classical
  Lean axioms. The full 9817-job build, permanent axiom guards, and module
  export check pass. This is a query-complexity theorem, not a gate-efficient
  implementation or an all-height formalization. See
  `docs/m3-root/FORMALIZATION_STATUS.md`.
  The operational proof includes the capped level-two physical finder,
  finite E₂ scale estimator, cached M₂-based event search,
  overlap-preserving bounded-count terminal, total physical validity
  factors, all-history charges, and constant measured recursive progress.

- Completed unconditional arbitrary-eligibility E₂ asymmetric physical duals
  and native promise circuits, including source-zero normalization and empty
  carriers. The construction includes the actual fresh-isolation/successor
  sampler, shared original EMPTY verifier, public-volume mixture,
  same-eligibility dense fallback, and all-input raw-charge/progress funding.
  No local preparation or dual premise remains in the E₂ endpoint.

- Added verified M₃ prerequisites: the strengthened arbitrary-carrier E₁
  dual and native promise detectors; carrier-preserving eligible recursion;
  recursive physical-event geometry and start-based successor cap geometry;
  level-two event/M₂-product semantics and signed M₃ rank-one hulls;
  pointwise purification with a shared cost/progress denominator;
  arbitrary-exponent continuation profiles; and fixed-width full-product
  recovery through sixteen singleton-context tests. The actual final
  sampler now discharges the boundary recursion's local separator-data
  premise, including all erroneous measured histories.

- Completed the unconditional O(√n) native quantum query upper bound for
  full product over arbitrary M₂ letters in `Dyck/M2/RootUpperBound`.
  Includes actual stratified detectors and scale estimation, a physical
  shrinking reset finder, all-input query and erroneous-output validity
  budgets, signed reset purification, concrete boundary recursion, and
  constant-overhead arbitrary-letter reduction. Attained algorithms have
  error at most 1/16 and a literal worst-case square-root cap; one-third-error
  and Big-O endpoints are also proved. No preparation or dual premise
  remains. See `docs/m2-root/FORMALIZATION_STATUS.md`.

- Completed the unconditional colored-inversion O(√n) full-value quantum
  decision bound. Includes genuine capped band/radius preparations, exact
  validity duals, inputwise purification with preserved conditional sample
  laws, stochastic reciprocal weights, physical child families, and strong
  length induction. Native attained query-count and Big-O statements are
  exported in `Stock/ColoredQuantumUpperBound`. All prerequisites are
  discharged, with only standard classical Lean axioms. Also completed the
  unconditional exact-stock value-plus-attaining-pair theorem in
  `Stock/OptimizationRoot`, including native capped Chan calls, error coupling,
  padding, negative-profit handling, and canonical witness extraction.
  Optional-no-trade and explicit stock Big-O corollaries are proved with the
  same native query cap. `Stock/ColoredWitness` completes native witness
  extraction, with two physical verification queries and no false pairs
  on any error branch.
  See `docs/stock-root/FORMALIZATION_STATUS.md`.

- Completed the unconditional adaptive-separator O(√n) quantum query upper
  bounds for clean infix, A₂¹, and B₂¹ from [MS3] Section 3.5.
  Includes native verified search, finite retained-history expected-cost
  factors, probability-weighted validity purification, concrete recursive
  child factors, and the input-sensitive potential. Explicit Big-O and
  square-root sandwich theorems are exported in `Infix/SquareRootUpperBound`.
  All prerequisites are discharged; no axioms or `sorry` proofs were added.
  Constants are explicit and deliberately loose. See
  `docs/monoid-product/ADAPTIVE_SEPARATOR_STATUS.md` for the full proof map.

## 0.2.0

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
- Planar graphs (`Graph/Planar.lean`, `Graph/PlanarExamples.lean`,
  `Graph/PlanarCertificate.lean`):
  - rotation systems on Mathlib's darts, their faces, and planarity as a
    rotation system satisfying Euler's formula in every component with an
    edge (`IsPlanar`);
  - the edge bound `|E| ≤ 3v - 6` for `v ≥ 3` (`IsPlanar.ncard_edgeSet_le`),
    and `|E| ≤ 2v - 4` for two-colourable planar graphs;
  - `K₄` is planar, and `K₅` and `K₃,₃` are not;
  - `b_planar ≤ min{C(v, 2), 3v - 5}` (`planarity_strongCertificateSize_le`)
    and the query bounds, with `2^19·v·√v` matrix queries.
- Minor-closed and sparse classes (`Graph/Minor.lean`, `Graph/Mader.lean`,
  `Graph/Outerplanar.lean`, `Graph/Treewidth.lean`, `Graph/Surface.lean`,
  `Graph/PlanarIso.lean`, `Graph/SparseClasses.lean`):
  - graph minors by minor models, with transitivity and edge contraction,
    and Mader's theorem (`isMinor_top_of_le`);
  - every proper minor-closed class has a linear edge bound
    (`IsMinorClosed.exists_ncard_edgeSet_le`), hence `b_P = O_P(v)`
    (`minorClosed_strongCertificateSize_le_linear`) and its query bounds;
  - outerplanarity (planarity of the apex graph, `2v - 3` edges), tree
    decompositions (`t·v` edges for treewidth at most `t`), and embedding
    schemes with the Euler genus (`3v - 6 + 3k` edges), each with linear
    certificate and query bounds;
  - planarity is invariant under isomorphism, and planar graphs have
    genus `0`.
- Planar subgraphs (`Graph/RotationPermutation.lean`,
  `Graph/RotationDeletion.lean`, `Graph/PlanarSubgraph.lean`):
  - cycle counts of permutations, fixed points included, under a
    transposition (which splits or merges cycles) and under erasing
    elements (`cycleCount_mul_swap_of_sameCycle`, `cycleCount_eraseOne`);
  - the Euler defect `2C − V + E − F̂` of a rotation system and its change
    when an edge is deleted: none for a bridge or for an edge whose darts
    lie on two faces, minus two otherwise (`eulerDefect_deleteEdge_le`);
  - Euler's inequality `V − E + F ≤ 2` in every component, for every
    rotation system (`eulerDefect_nonneg`,
    `ncard_supp_add_ncard_facesIn_le`), and sphericity as defect zero
    (`isSpherical_iff_eulerDefect_eq_zero`); every rotation system of a
    forest is spherical;
  - planarity is closed under subgraphs and induced subgraphs
    (`IsPlanar.mono`, `IsPlanar.deleteEdges`, `IsPlanar.induce`).
- Planar minors (`Graph/MinorContraction.lean`, `Graph/PlanarContraction.lean`,
  `Graph/PlanarMinor.lean`, `Graph/Wagner.lean`):
  - contracting an edge keeps the Euler defect when its ends have no common
    neighbour (`eulerDefect_contract`), and common neighbours can be thinned
    away first, so planarity is closed under edge contraction
    (`IsPlanar.contractEdge`);
  - minor models pass through contractions inside a branch set
    (`MinorModel.contractEdge`), so planarity is closed under injective
    homomorphisms and minors (`IsPlanar.of_injective`, `IsPlanar.of_minor`);
  - the easy direction of Wagner's theorem: a planar graph has no `K₅` and
    no `K₃,₃` minor (`IsPlanar.wagner_easy`); planarity is a proper
    minor-closed class (`isMinorClosed_isPlanar`, `isProperClass_isPlanar`);
  - the Petersen graph is not planar, by its `K₅` minor, although it is
    within the edge bound `3v − 6`.
- Connectivity and cyclic arcs (`Graph/WagnerConnectivity.lean`,
  `Graph/CycleArcs.lean`):
  - `k`-connectivity (`IsKConnected`), which agrees with `isVertexConnected`;
    monotonicity, the degree bound, vertex deletion and minimum separators;
  - proper separations from separators, with smaller sides; every vertex of
    a minimum separator has a neighbour in every component of the rest
    (`exists_adj_reachable`);
  - marker edges: for a separator `{x, y}` of a `2`-connected graph, each
    side with the edge `xy` added is a minor of the graph
    (`isMinor_sup_edge_induce_left`, `isMinor_sup_edge_induce_right`);
  - arcs of cyclic lists: distances, membership, rotation invariance,
    concatenation, disjointness, consecutive marks, and connectedness along
    a cycle of the graph.
- Face walks (`Graph/FaceWalk.lean`):
  - orbits of permutations as lists (`orbitList`), with their members,
    rotation along the cycle, and the identification of a list shifted
    cyclically by a permutation as an orbit (`orbitList_eq_of_getElem`);
  - the darts and the walk of the face through a dart (`faceDarts`,
    `faceWalk`): adjacency of consecutive vertices, and a walk without
    repeated vertices is a cycle of the graph (`isCycleList_faceWalk`);
  - rotation systems carried along isomorphisms (`RotationSystem.mapIso`),
    which stay spherical and carry face walks to face walks
    (`IsSpherical.mapIso`, `faceWalk_mapIso`); `IsPlanar.of_iso` now
    follows from them.
- Obstructions on a cycle (`Graph/WagnerObstructions.lean`): for an edge
  `xy` and a cycle avoiding it, three common neighbours of `x` and `y` on
  the cycle give a `K₅` minor and four alternating ones a `K₃,₃` minor, with
  explicit branch sets of arcs (`isMinor_top_five_of_three_common`,
  `isMinor_completeBipartite_of_alternating`); in a graph with neither minor,
  if `x` and `y` each have at least two neighbours on the cycle, the
  neighbours of `y` lie on the closed arc between two consecutive neighbours
  of `x` (`exists_isConsecutive_subset_closedArc`).
- A contractible edge (`Graph/WagnerContractible.lean`): every `3`-connected
  graph on at least five vertices has an edge whose contraction is
  `3`-connected (`exists_contractEdge_isKConnected_three`); contracting an
  edge of a `(k + 1)`-connected graph leaves a `k`-connected graph
  (`isKConnected_contractEdge`), and an edge fails exactly when it lies in a
  separating triple (`isKConnected_contractEdge_three_iff`).
- Faces of `2`-connected embeddings (`Graph/RotationSplit.lean`,
  `Graph/RotationFaces.lean`): in a spherical rotation system of a
  `2`-connected graph distinct darts of a face have distinct tails, so every
  face walk is a cycle (`RotationSystem.fst_injective_on_face`,
  `RotationSystem.isCycleList_faceWalk_of_isKConnected`), by splitting a
  vertex into two (`RotationSystem.splitRotation`, Euler defect `-2`);
  deleting a vertex leaves a spherical rotation system
  (`exists_rotationSystem_induce_ne`) with, for a `2`-connected graph, a face
  through all the neighbours of the deleted vertex
  (`exists_induce_ne_faceWalk`).
- Insertions into faces (`Graph/RotationChord.lean`,
  `Graph/RotationInsert.lean`): a chord between two corners of one face, with
  the two new faces read off as lists of darts (`RotationSystem.insertChord`,
  `faceDarts_insertChord`), keeps a rotation system spherical, so joining two
  vertices of one face keeps planarity (`isPlanar_sup_edge_of_sameCycle`); a
  leaf at a corner (`RotationSystem.insertLeaf`); a new vertex joined to
  vertices of a face without repeated vertices (`attachVertex`), keeping a
  face through the new vertex and a whole closed interval of the old face
  (`exists_isSpherical_attachVertex_faceWalk`), and its planarity
  (`isPlanar_attachVertex_of_subset_faceWalk`).
- Gluing planar graphs (`Graph/PlanarGlueVertex.lean`, `Graph/PlanarGlue.lean`):
  disjoint unions of planar graphs are planar (`IsPlanar.sum`), and so are
  two planar graphs glued at a vertex (`IsPlanar.glueVertex`, with a marked
  version keeping two chosen faces in one, `exists_isSpherical_glueVertex`);
  a graph whose two sides of a separation are planar is planar when the
  separator is empty, one vertex, or the two ends of an edge
  (`isPlanar_of_induce_of_inter_eq_empty`, `_singleton`, `_pair`).
- Wagner's theorem (`Graph/WagnerConverse.lean`, `Graph/Wagner.lean`): a
  finite graph with neither a `K₅` minor nor a `K₃,₃` minor is planar
  (`wagner_hard`), first for `3`-connected graphs (`wagner_threeConnected`);
  with the easy direction, a graph on a finite vertex type is planar exactly
  when it has neither minor (`wagner_iff`); acceptance examples in
  `Graph/WagnerAcceptance.lean`.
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
- Edge-failure profiles (`Graph/EdgeFaults.lean`, `Graph/FailureQueries.lean`,
  the paper's Section 6.4):
  - the profile `edgeFailureProfile k` of partitions after fewer than `k`
    edge deletions, its combination under union, truncation, and the cases
    `k = 0, 1`;
  - certificates of at most `k(v - 1)` edges from `k` successive spanning
    forests (`edgeFailureProfile_strongCertificateSize_le`);
  - the bridges (also characterized by the number of components), the
    partitions after their deletion, and `k`-edge-connectivity, with
    certificates of at most `2(v - 1)` and `k(v - 1)` edges;
  - the query bounds `min{n, 2^18·√(n·k(v - 1))}` for edge lists and
    `2^18·min{v², v·√(v·k)}` for matrices, and `2^19·v·√v` matrix queries
    for the bridges;
  - `strongCertificateSize_le_of_determined`: an output determined by another
    has no larger certificate size.
- Failure-profile lower bounds (`Graph/VertexFaults.lean`,
  `Graph/Enumeration.lean`, `Graph/FailureLower.lean`):
  - the vertex-failure profile `vertexFailureProfile k`, whose coordinates
    are the partitions of the surviving vertices in the induced graphs;
  - the enumeration adversary: identifying `r` independent `d`-subsets of a
    `q`-set from their membership bits costs `Q_{1/3} ≥ (7/1376)·r√(d(q−d))`
    (`enumeration_qQuery_ge`), with a weighted Schur test for the masks;
  - `(1/10000)·min{v², v√(vk)} ≤ Q_matrix` for both profiles, every `v ≥ 2`
    and every `k`, and the two-sided bound for edge failures
    (`edgeFailureProfile_qMatrix_theta`).
- Vertex-failure certificates (`Graph/VertexCertificate.lean`,
  `Graph/VertexReadouts.lean`, `Graph/VertexQueries.lean`):
  - the sparse vertex-connectivity certificate: every graph has a subgraph
    with at most `2kv` edges and the same partition after every deletion of
    fewer than `k` vertices (`exists_vertexFailureCertificate`), from a
    greedy construction and a Mader-type count (`card_le_of_blocking`);
  - the vertex profile's combination under union, and
    `b_{Σ^V_k} ≤ min{C(v, 2), 2kv}`
    (`vertexFailureProfile_strongCertificateSize_le`);
  - the articulation points (by the number of components and by
    separation), the partitions after their deletion, and
    `k`-vertex-connectivity, with certificates of at most `4v` and `2kv`
    edges;
  - the query bounds `min{n, 2^18·√(n·2kv)}` for edge lists and
    `2^18·min{v², v·√(v·k)}` for matrices, `2^19·v·√v` matrix queries for
    the articulation points, and the two-sided matrix bound for both
    profiles (`failureProfiles_qMatrix_theta`).
- The paper correspondence follows the paper's current numbering, which
  shifted from Section 6 onward. All numbered results of Section 6 are
  formalized, and the README and library guide list the graph applications
  among the headline statements.
- `MonoidProductChecks.lean` guards the axioms of every public theorem of
  the Section 6 modules.
- The sampling lemma and the rank-doubling lemma of the ordered-product
  section as standalone statements in the paper's form, with explicit
  constants: `beta_sampling` (`lem:beta-sampling`, cost
  `768·β·T·√h·L^{3/2}`, `Ordered/BetaSampling.lean`) and `rank_doubling`
  (`lem:beta-rank-doubling`, for an arbitrary rank-`r` family with arbitrary
  seed weights, cost `5760·β·A·L⁴·√m`, `Ordered/RankDoublingLemma.lean`).
  The recursion behind the logarithmic-exponent theorem applies exactly this
  doubling step (`summary2_succ_succ_eq`).

## 0.1.0

- First public release of the `MonoidProduct` library.
- Formalizes the results of *The quantum query complexity of the semigroup
  product problem* (Lee and Santha): commutative aperiodic monoids,
  stably ordered monoids, finite aperiodic semigroups, and minimum-weight
  matroid bases.
- Depends on QuantumQueryComplexity and on the `Sunflower` library of TCS
  formalizations, each pinned to a fixed commit.
- Requires Lean and Mathlib 4.35.0-rc2; exact dependencies are in the manifest.
