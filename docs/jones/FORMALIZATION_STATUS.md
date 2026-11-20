# Jones formalization status

## Scope and source

The foundation modules (the Jones modules in the library root, with their
regression modules in the checks root) are proved and exported, including the actual
finite Jones monoid with graph-derived multiplication, associativity, rank
monotonicity, exact possible ranks, concrete hooks, and finite rank-collapse
quotients with canonical zero for nonempty ideals. Concrete cup insertion,
contraction, both local derivative branches, the two-factor formula, the
general inflation-product law, the arbitrary nonempty-word factorization,
distant-hook commutation, hook generation with fixed-length hook words, and
aperiodicity of every Jones monoid are also proved, as is the finite
outgoing-volume and weighted continuation geometry of the actual Jones events,
the probability and budget ledger of the source sampler, its threshold
detectors built from a supplied lower dual, and the exact-certificate assembly
and induction that turn purified measured procedures into that dual. The
rotation involution of every Jones monoid, Auinger's labelled Jones monoids,
his reset gadget, his marker embedding, and hence Auinger's generation theorem
(every finite aperiodic monoid divides a Jones monoid) are proved too. So are
link patterns, the reconstruction of the rank layers (`jt:recover-layer`, and
`jt:rectangular-lift` for the minimum-rank ideal) and the rank ladder of
`jt:jones`, which reduces the
hook--identity Jones bound to one named rank-loss input (`JonesRankLoss`), and
the partial-constant action of `J_r` on lower link patterns (`jt:action`),
the bounded number of ideal events (`jt:bounded-count`), the transfer
through a rank-one ideal action (`jt:transfer`) for a supplied event sampler,
that sampler (`jt:sampler-transfer`) from the level-`t` eligible-event dual
and the capped eligible finder, that finder (`jf:eligible-finder`) from the
level duals of the invariant on the sub-hosts, and the lifting of those level
duals to the next level (`jl:lifting`) from the source sampler `js:sampler`,
and that sampler from the level duals and the quotient families, and finally the level-one
duals (`ja:level-one`, with the weaker exponents `θ_1 = 1/4`, `δ_1 = 1/8`, which suffice) from
a source sampler at source level zero, which also give the level-`0` step
(`ja:initial-quotient`, on `k + 2 ≥ 4` strands). So the rank-loss input holds for every Jones
monoid (`LevelOne.rankLossInput`), and the square-root bound on the hook–identity alphabet of every
Jones monoid is proved (`BlockTriangular.jonesSqrtBound`), with no hypothesis.
The existing fixed-height partial-translation theorems are unchanged.

Current Jones manuscript `jones.tex` checked on 2026-11-08:
SHA-256: `99c3de589b0700642ad477f0855850dc65091c8e088c2f6953a4eea69a45a225`.
References below use stable source labels because the manuscript's section
numbers have changed since the first overlap formalization.

## Concrete planar pairings

`MonoidProduct/Jones/Diagram.lean` defines `Diagram n` as a fixed-point-free
involution on the actual `2*n` boundary vertices, with a no-interlacing
condition for chords in cyclic boundary order. The upper row runs left to
right; the lower row runs right to left around the boundary. This is the
static connectivity model of `sec:jones-background`.

- `Diagram.identity` is the reversal pairing, joining corresponding columns.
- `Diagram.rank` counts upper vertices joined to the lower row.
- `Diagram.rank_le` and `Diagram.rank_identity` prove the width bound and
  full rank of the vertical identity.
- `Diagram.through_order` derives order preservation from noncrossing.
- `Diagram.rank_eq_iff_identity` proves full rank iff vertical identity,
  including width zero. This also supplies the full-rank base fact used in
  the hook-generation argument in `sec:ladder`.

Finiteness is derived from the concrete partner map. Diagram-valued stacking,
associativity, and the actual monoid instance are constructed below, as are
rank parity and concrete hooks. Both local derivative branches, general
inflation composition, arbitrary-word factorization, and hook generation are
proved below, not assumed as fields of a Jones monoid.

## Actual stacking connectivity

`MonoidProduct/Jones/Stacking.lean` builds the physical three-row graph of
two diagrams with their shared middle boundary identified. Its edges are
exactly the constituent strings. `Diagram.Stacked` restricts their
reflexive-symmetric-transitive connectivity closure to the external rows;
entirely internal components then have no outer-boundary representatives.

- `stacked_equivalence` proves equivalence of external connectivity.
- `stacked_upper_cup`, `stacked_lower_cup`, and `stacked_through` construct
  the direct surviving cup and composed-through paths.
- `stacked_identity_right` and `stacked_identity_left` prove that placing a
  vertical identity below or above preserves exactly the original diagram's
  connectivity, by explicit path collapse and lifting.
- `StackingChecks.twoCups_stacked` proves that stacking the width-two cup
  diagram with itself leaves precisely the two original external cups.
  Additional examples exhibit the middle component and show that it creates
  no external through string.

Matching and noncrossing closure have now been proved and an actual
Diagram-valued stacking operation constructed in the following modules.
The later associativity module completes the monoid laws. The identity
theorems in this module are at the connectivity-relation level; the later
planarity module proves actual diagram equalities.

## Unique partners and matching closure of arbitrary stacks

`MonoidProduct/Jones/AlternatingMatching.lean` proves a general finite
alternating-graph theorem. One involution follows strings and has no fixed
points. Another performs gluing and fixes exactly the external endpoints.
`period_even` shows the alternating orbit of an external endpoint has even
period. `existsUnique_boundary_partner` gives precisely one other external
endpoint in its component, without an acyclicity hypothesis. Closed internal
components and parallel edges of different colors are allowed.

`MonoidProduct/Jones/StackMatching.lean` constructs these involutions on the
doubled boundary of two actual diagrams and proves that its connectivity
is exactly the three-row connectivity in `Stacking` by explicit path maps.

- `Diagram.existsUnique_stacked_partner` proves every external endpoint has
  exactly one distinct external endpoint connected to it.
- `Diagram.stackMate` chooses that uniquely proved partner. Its no-fixed-point
  and involution laws are proved, not supplied as diagram-model fields.
- `Diagram.stacked_iff_eq_or_stackMate` proves that each external component
  consists exactly of the endpoint and its mate.
- `Diagram.stackBoundaryMate` transports this actual matching to the cyclic
  `Fin (2*n)` boundary representation, with no fixed points and involution.
- `Diagram.stackBoundaryMate_identity_right` and
  `Diagram.stackBoundaryMate_identity_left` recover the original diagram's
  complete mate function under identity stacking.

The planarity construction below now proves noncrossing of this same mate
map and packages it as `Diagram n`; associativity is then proved below.
Rank monotonicity, both local cup-derivative branches, the general
inflation-product law and the arbitrary-word factorization are proved below.

## Noncrossing closure and Diagram-valued stacking

`MonoidProduct/Jones/Noncrossing.lean` proves the finite-order gluing lemma:
merging the equivalence blocks containing two adjacent live boundary
vertices preserves noncrossing. The live set can have deleted gaps, and
subsequently removing boundary vertices preserves the property.

`MonoidProduct/Jones/StackPlanarity.lean` concatenates the cyclic boundary
orders of two diagrams and glues middle columns from left to right. Each
step joins adjacent remaining vertices. Noncrossing is maintained throughout,
and explicit path maps prove that the final relation is exactly the actual
three-row stacking relation already constructed.

- `Diagram.stackBoundaryMate_noncrossing` proves the required no-interlacing
  condition for the extracted concrete mate map.
- `Diagram.stack` now returns an actual `Diagram n`, with all three invariants
  proved: involution, no fixed points, and noncrossing. Closed internal
  components have no external representatives.
- `Diagram.stack_identity_right` and `Diagram.stack_identity_left` prove
  both identity equations as equalities of diagrams.
- `Diagram.stack_connected_iff` proves that this output has exactly the
  external connectivity of the original three-row graph.
- `Diagram.eq_of_connected_iff` proves that row-labelled connectivity
  determines the entire diagram.
- `StackPlanarityChecks.twoCups_stack_self` proves the width-two internal-loop
  erasure example as an actual planar diagram equality, with a rank-zero
  regression and separate width-zero and identity regressions.

This completes closure of binary stacking. The following construction now
also proves associativity and supplies the actual monoid instance. Rank
monotonicity is then proved from surviving cups. Concrete hooks are also
constructed below. The local derivative identity, its general composition law,
the arbitrary-word factorization, and hook generation are proved later.

## Associativity and the concrete finite Jones monoid

`MonoidProduct/Jones/ConnectivityElimination.lean` proves the general
internal-vertex elimination theorem. Replacing an equivalence relation on
the full vertex space by its restriction to the attachment boundary preserves
all resulting boundary connectivity after additional edges are attached.
The proof requires no finiteness or embedding injectivity and permits closed
internal components. `boundary_connectivity_iff` uses no proof axioms.

`MonoidProduct/Jones/StackAssociativity.lean` identifies both bracketings of
three actual diagrams with one four-row connectivity graph. The elimination
theorem justifies replacing either adjacent pair by its already-proved
boundary connectivity, and diagram extensionality yields equality.

- `Diagram.stack_assoc` proves actual diagram-valued stacking is associative.
- `Diagram.instMonoid` is the noncomputable `Monoid (Diagram n)` instance,
  with multiplication `stack` and unit the vertical identity. Together with
  the existing `Finite` instance, this constructs the finite Jones monoid.
- `Diagram.mul_eq_stack` and `Diagram.one_eq_identity` expose the precise
  operations used by the instance, with no abstract multiplication assumption.
- Regressions verify associative and unit laws, the empty-word product,
  concatenation of words, width-two cup idempotence, and its positive powers.

This is a mathematical monoid construction, not an efficient evaluation
algorithm or a Jones quantum query theorem. The following modules prove
rank monotonicity and ideals, the local cup derivative, the hook relations,
general inflation composition, generation, and aperiodicity. The
event-hierarchy connection remains open.

## Rank monotonicity, ideals, and finite collapse quotients

`Jones/Rank.lean` proves the two concrete rank inequalities from
`sec:jones-background`; `Jones/RankIdeals.lean` constructs the rank ideals
and their actual collapse quotient monoids used in `sec:ladder`.

- `lowerThrough_card_eq_rank` counts lower through endpoints by following
  the concrete partner map from upper endpoints.
- `paired_upper_mul` and `paired_lower_mul` prove that each upper cup of the
  left factor and each lower cup of the right factor survives multiplication.
  The corresponding through-endpoint subsets prove `rank_mul_le_left` and
  `rank_mul_le_right`, with no assumed rank-compatible multiplication.
- `rank_sandwich_le`, the positive-power and word-product bounds, and
  `mul_eq_one_iff` follow for actual diagram products. The last theorem says
  a product is one exactly when both factors are one; it does not by itself
  establish aperiodicity at nonidentity idempotents (proved in `Jones/Aperiodic`).
- `rankIdeal p` is the concrete rank-at-most-`p` ideal. Both absorption laws,
  sandwich and word closure, and monotonicity in the threshold are proved.
  The ideal is the whole monoid exactly when `n≤p`, hence proper exactly
  when `p<n`.
- `rankCongruence p` identifies precisely equal diagrams or two ideal
  members. `RankQuotient n p` is its finite monoid quotient, with the actual
  surjective monoid map `rankProjection p`. All diagrams outside the ideal
  remain distinct.
- The class of an actual ideal member absorbs every quotient element on
  both sides and differs from one when `p<n`. Nontriviality is proved from
  properness and an explicit ideal member. No member is assumed for an
  empty ideal, so a zero class is not invented at unsupported thresholds.

`RankChecks.disjoint_hooks_rank_zero` constructs two width-four rank-two
hooks whose actual stacked product has rank zero. Thus a word can enter a
rank ideal without any individual letter belonging to that ideal. The
regressions also check threshold-dependent quotient equality, width zero,
proper-ideal identity exclusion, and a concrete nontrivial quotient.

The next modules supply rank parity, witnesses at all permitted ranks, and
a canonical `MonoidWithZero` interface for nonempty rank ideals. The finite
quotient construction alone supplies neither the amplified product oracle
required by `QuotientFinder` nor the final quantum theorem.
See `RANK_IDEALS.md` for the detailed API and empty-ideal distinction.

## Exact ranks, concrete hooks, adjacent cups, and quotient zero

`Jones/RankParity`, `Jones/CupBlocks`, `Jones/AdjacentCups`, and
`Jones/RankZero` establish additional concrete foundations from
`sec:jones-background` and prerequisites for `lem:derivative`.

- `rank_mod_two` counts the fixed-point-free pairing of upper cup endpoints
  to prove that rank has the width's parity. `rank_add_two_le_of_ne_one`
  proves that every nonidentity diagram loses at least two through strings.
- `cupBlock n a k h` constructs nested cups in both rows of `2*k` consecutive
  columns, with vertical strings elsewhere. Its partner map is explicitly
  defined and proved noncrossing; its rank is `n-2*k`. `exists_rank_iff`
  proves that ranks are exactly the values at most `n` of the same parity.
- `hook n a h` is the adjacent hook at zero-based columns `a,a+1`.
  Its two named cup pairings, rank `n-2`, and nonidentity are proved.
  `hook_mul_self` proves its actual stacking idempotence. More generally,
  `mul_self_of_vertical_through` proves idempotence for every diagram whose
  through strings are vertical, including all cup blocks.
- `exists_adjacent_upper_cup_in` finds an adjacent cup inside any upper cup
  by finite descent using noncrossing. Every nonidentity diagram therefore
  contains an adjacent upper cup. No removal operation is assumed or built
  by this existence theorem.
- `minimalRankDiagram n` is an explicit diagram of rank `n%2`, proving
  `rankIdeal_nonempty_iff`: the ideal at threshold `p` is nonempty exactly
  when `n%2≤p`.
- Under `[Fact (n%2≤p)]`, `RankQuotient n p` gains a `MonoidWithZero` instance
  with zero the projected minimum-rank diagram. Under `[Fact (p<n)]` it is
  also nontrivial. `rankProjection_eq_zero_iff` and its word-product form
  identify quotient zero exactly with actual product rank at most `p`.

No zero instance is installed for an empty odd-width rank-zero ideal.
At width zero, the nonempty quotient is correctly allowed to satisfy `0=1`.
The eighteen regressions include those boundary cases, exact and impossible
ranks, hook idempotence, adjacent cups, and proper-quotient zero laws.

The following modules now construct combined outer cup insertion/removal,
one-cup diagrams with differing upper/lower cup positions, both local bridge
formulas, and neighboring-hook absorption; general inflation composition,
arbitrary-word factorization, distant-hook commutation, and hook generation are
proved in `Jones/InflationProduct`, `HookGeneration`, and `Aperiodic`. A concrete
quotient-product algorithm is still required.
See `CUP_STRUCTURE.md` for this earlier milestone's precise scope.

## Concrete cup insertion, contraction, and local derivative

`Jones/CupInsertion`, `CupRemoval`, `CupInflation`, `CupDeflation`, `CupBridge`,
`CupBridgeSeparated`, and `CupDerivative` prove the two local bridge cases
and outer rank preservation from `lem:derivative` using actual diagrams.

- `insertCup` inserts a paired adjacent boundary pair while preserving every
  old mate through an explicit ordered embedding. `removeCup` restricts and
  reindexes the actual mate map. Both inverses and unique reconstruction
  are proved. A single boundary insertion changes the row cut and is not
  claimed to preserve rank.
- `inflateCups d a b` inserts one upper and one lower cup with independently
  chosen positions, realizing the combined outer action `A_a d B_b` without
  separate rectangular objects. `deflateCups` contracts specified cups.
  Both inverses, exact surviving-endpoint pairing, and exact rank
  preservation hold for every middle diagram `d`.
- `oneCup a b` inflates identity, with independent upper/lower positions.
  Its rank and two cups characterize it uniquely; `oneCup_self_eq_hook`
  identifies its symmetric case with the existing hook.
- `cupDerivativeBridge_of_close` gives identity when the two middle cup
  indices differ by at most one. The coincident internal loop and both
  adjacent orientations are justified by actual stacked paths.
- `cupDerivativeBridge_of_separated` gives the smaller one-cup diagram:
  its upper index is `c` if `c<b`, otherwise `c-2`; its lower index is `b`
  if `b<c`, otherwise `b-2`. The surviving cups and every through connection
  are proved using paths and the explicit deletion-index identity.
- `contractedOneCupProduct_independent` proves independence from the outer
  cup choices. `oneCup_mul_factorization` gives the exact two-factor formula
  `oneCup a b * oneCup c z = (cupDerivativeBridge b c).inflateCups a z`.
  The product and its bridge have equal rank.
- `hook_mul_hook_mul_of_close` proves neighboring-hook absorption; equality
  of the two hook positions is also allowed.

These modules prove only the `d=e=identity` case of the law for arbitrary
middle diagrams. The general law, the nonempty-word factorization
`eq:diagramfactor`, distant-hook commutation, and hook generation are proved in
the next section. The iterated event correspondence remains open. See
`CUP_DERIVATIVE.md` for the exact APIs and boundary-case distinctions.

## Inflation products, hook generation, and aperiodicity

`Jones/InflationProduct`, `Flip`, `HookGeneration`, and `Aperiodic` complete
`lem:derivative`, prove the hook relations of `sec:jones-background` and the
hook-generation argument in the proof of `thm:jones`, and prove that every Jones
monoid is aperiodic.

- `inflateCups_mul_inflateCups`: coincident middle cups,
  `inflateCups x a c * inflateCups y c z = inflateCups (x * y) a z`, for arbitrary
  middle diagrams. The proof maps paths of the actual three-row stack in both
  directions; the two middle cups form the one discarded internal loop.
- `inflateCups_mul_inflateCups_bridge`: the general law
  `inflateCups d a b * inflateCups e c z =
  inflateCups (d * cupDerivativeBridge b c * e) a z`, from the coincident case and
  the two-factor formula. `prod_oneCup_eq_inflateCups` with `bridgeWord`: the
  nonempty-word factorization `eq:diagramfactor`.
- `oneCup_eq_prod_up`, `oneCup_eq_prod_down`: `D_{a,b} = h_a h_{a+1} ⋯ h_b` and
  the decreasing word. `hook_mul_hook_comm`: distant hooks commute.
- `flip`: vertical reflection of a diagram, an involution exchanging the two rows
  (`flip_paired_iff`). It gives an adjacent lower cup in every nonidentity diagram
  (`exists_adjacent_lower_cup_of_ne_one`), so every nonidentity diagram is
  `inflateCups y a b` (`exists_eq_inflateCups_of_ne_one`).
- `closure_hooks`: the hooks generate `J_r`. Inflation at coincident positions is
  multiplicative, the identity inflates to a hook, and a hook of the smaller strip
  inflates to a product of two one-cup diagrams by the separated bridge formula;
  this replaces the manuscript's embedding with two extra vertical strands.
  `hookLetter` and `exists_hookWord`: one common padded length for hook–identity
  words, as used for arbitrary input letters in `thm:jones`.
- `eq_of_cups_subset`: a diagram is determined by its cups and its rank.
  `eq_of_mul_eq_of_rank_le` then shows that every maximal subgroup is trivial, so
  every Jones monoid is aperiodic (instance `Diagram.isAperiodicMonoid`).

The reduction of `cor:aperiodic` to `thm:jones` on hook–identity letters and
`thm:auinger`, through these results and the division closure, is in
`Tropical/Block/RootJones.lean`. Auinger's theorem is now proved (below), so the
only remaining input is `thm:jones` on hook–identity letters.

`Jones/Rotation.lean` adds the rotation involution used by Auinger's labelled
products: `Diagram.rotate` turns a diagram by a half turn of the cyclic boundary
(`upper i ↦ lower (rev i)`). Planarity is preserved because the no-interlacing
condition is invariant under cyclic shifts (`noncrossing_iff_not_interlaced`,
`interlaced_halfTurn_iff`). Rotation is an involution and reverses products
(`rotate_mul`), by relabelling the three-row stack, so it makes `Diagram n` a
`StarMul` monoid isomorphic to its opposite (`rotateMulEquiv`). It is not the
top-to-bottom reflection `Diagram.flip`: rotation exchanges the two adjacent hooks
of `J_3`, while reflection fixes each of them (`Jones/RotationChecks.lean`).

`Jones/Labelled/` constructs Auinger's labelled products. A `LabelledJones S m`
labels every string of a diagram by an element of a monoid `S` with involution,
read from an endpoint toward its partner, so that the partner reads the involuted
label. `Labelled/Walk.lean` proves the general facts about labelled alternating
walks in a graph of strings and gluings: walks are deterministic, exist from every
external vertex of a finite graph, end at a different external vertex, reverse to
the involuted word, transport along embeddings, and survive contraction of one
part of a split gluing. The product label of a stacked string is the word of its
walk, which never backtracks, so no relation `a * star a = 1` is needed
(`mul_label_eq_of_walk`). The walk ends at the stacked partner
(`walk_outer_target`), its reverse gives the label at the other end, and both
bracketings of a triple product contract the same walk of the three-factor stack
(`mul_assoc'`). `LabelledJones S m` is therefore a monoid, and `frame` is a
surjective homomorphism onto `J_m`. `Labelled/Checks.lean` evaluates the two
label expressions of Auinger's Figure 6 in an arbitrary monoid with involution.

`Jones/Auinger/ResetGadget.lean` proves Lemma 4.1(1) of Auinger's paper: for a
monoid `T` with involution, the reset wreath product `RightResetWreath T`
divides the labelled product `T Ⓛ U₂(J₅)`, where `U₂(J₅)` is the submonoid of
`J₅` formed by the identity and the two reset frames `resetFrameA` and
`resetFrameB`. The three labelled forms of Figure 12 (`formI`, `formA`, `formB`)
multiply by nine explicit rules in every monoid with involution, without
commutativity or `a * star a = 1`. Each rule is proved by exhibiting the walk of
the stack from every endpoint (`mul_eq_of_stackedString`). Their parameters
(`GadgetData T`) are recovered from the labelled diagram, so they form a monoid
embedded in `T Ⓛ J₅`. The decoder of Figure 14 (`gadgetDecode`) is a surjective
homomorphism onto `RightResetWreath T`; it ignores the fourth parameter of the
reset forms, which multiplication still changes
(`divides_rightResetWreath_resetFrames`, `divides_rightResetWreath_labelled`).
`Jones/Auinger/WreathStep.lean` composes this with coefficient functoriality, so
that the wreath step, and hence Auinger's generation theorem, follows from the
marker embedding of Theorem 3.3(2) at frame width 5 (`CablingStep`:
`J_n Ⓛ J₅` embeds in `J_((n+2)·5)` for `n > 0`;
`rightWreathStep_of_cablingStep`, `auingerGeneration_of_cablingStep`).

The marker embedding is proved in `Jones/Labelled/Pad`, `CableWalk`, `Cable` and
`CableProduct`. `pad : J_n →* J_(n+2)` shifts the columns and adds vertical
marker strings in the first and last columns; it is an injective homomorphism
commuting with rotation (Auinger's `J'ₙ`). For labels in any Jones monoid `J_w`,
`cable D ∈ J_(w·m)` replaces boundary vertex `v` of the frame by the block of
vertices `v·w, …, v·w + w - 1` and places each label between the blocks of its
string: an upper endpoint of the label stays in its own block, a lower endpoint
goes to the partner block, read in reverse. Planarity is proved directly from
the planarity of the frame and of the labels. Proposition 3.2 (`cable_one`,
`cable_mul`) rests on a generic cable lemma (`Path.cable`): a walk of the stack
of the frames reading the label word `W` expands, vertex by vertex of its block,
into walks of the stack of the cablings that end where `W` sends them. At a
middle block the two factors read the block in opposite orders, and from the
partner block a label is read rotated, which accounts for backward traversal
and the reversed final factor of Auinger's cup case. The expansion needs no
injectivity, so no simplicity of the frame walk has to be proved.
`jonesCabling n m = cable ∘ (labels padded)` is Auinger's `Φ`. Vertex `0` of
block `v` is always joined to the last vertex of block `mate v`
(`jonesCabling_mate_marker`, Lemma 3.1), so the frame is recovered even when
every label has rank zero; the block restrictions then recover the padded
labels, and `jonesCabling_injective` is Theorem 3.3(2), for all `n` and `m`
(the paper's positivity hypotheses are not needed). `Jones/Auinger/Generation.lean`
proves `CablingStep` and Auinger's generation theorem
`auingerGeneration : AuingerGeneration` (Theorem 4.3(2)), with
`exists_divides_jones` (a single Jones factor suffices) and
`divides_resetCascade_jones` (the `k`-bit reset cascade divides
`J_(width k)`, widths `1, 3, 25, 135, …`). `Jones/Auinger/GenerationChecks.lean`
checks that the cabling without markers sends two rank-zero labellings of
different frames of `J₂` to the same diagram, while the marker embedding
separates them, and divides the two- and three-bit cascades into `J₂₅` and
`J₁₃₅` unconditionally.

## The event lemma

`Jones/EventWord`, `Events`, and `EventsHook` prove `lem:events`.

- `Item k` places a letter of `J_{k+2}` (the identity or `D_{a,b}`) on a closed
  physical hull; ordered lists have strictly increasing starts and ends.
  `wordProd L J` multiplies the letters inside a closed interval.
- `deriv` is the cup derivative: consecutive non-identity letters are replaced
  by their bridge, a letter of `J_k` on the pair hull. `rank_wordProd_deriv`:
  whenever `J` contains a non-identity letter, the derivative product over `J`
  has the same rank (`eq:diagramfactor`).
- `eventLevel k L t`: level `0` is the non-identity hulls, level `t + 1` is
  level `t` of the derivative. `rank_wordProd_add_le_iff`: the product over `J`
  has rank at most `p_t = r - 2(t + 1)` exactly when `J` contains a level-`t`
  hull. `mem_eventLevel_iff_minimal`: the level-`t` hulls are exactly the
  inclusion-minimal intervals of rank at most `p_t`;
  `rank_wordProd_of_mem_eventLevel`: each has rank exactly `p_t`;
  `eventLevel_succ_eq_next`: level `t + 1` is the consecutive-pair family of
  level `t` selected by the rank bridge.
- For hook–identity words, `jonesEvents_eq_level` identifies the events with the
  generic `EventHierarchy.level` under the rank bridge, so strict order, the
  coverage bound `t + 1` (`jonesEvents_coverage_le`), and restriction locality
  (`jonesEvents_restrict`) apply to the actual Jones events.

The records are the derivative letters themselves; their physical recovery
(`lem:records`) is proved in the next section.

## Derivative records and record recovery

`Jones/EventRecords`, `EventRecordsHook`, `InitialQuotient` and `RecordRecovery`
prove `lem:records`, conditional on supplied rank-quotient product families for
the levels `1, …, q` (the same interface as `RankProductFamily` below).

- `eventRecord k L t h` is the record of a level-`t` hull: the letter on `h` in
  the `t`-th cup derivative, a one-cup diagram of `J_{k+2-2t}` written with cup
  positions in `Fin (k + 1)` (`eventRecord_bound`). It exists exactly on the
  level-`t` events (`eventRecord_isSome_iff`). `eventRecord_succ`: a
  level-`(t+1)` event is the pair hull of two consecutive level-`t` events, and
  its record is their bridge (`recordBridge`, the rule of `lem:derivative`).
  `inside_pairHull_iff`: it contains exactly those two level-`t` events.
  `consecutive_iff_no_inside` proves the exclusion test of the manuscript's
  proof: two events are consecutive exactly when no event lies inside
  `[st(e)+1, en(f)-1]`.
- For hook–identity words, `jonesRecord` specializes the records,
  `hookProd_eq_winProd` converts closed intervals to half-open windows, and
  `mem_jonesEvents_iff_rankMinimal` identifies the level-`t` events with the
  rank-minimal windows of threshold `k - 2t` whenever that is a possible rank.
  `firstSpec_lastSpec_of_mem_jonesEvents_succ`: inside a level-`(t+1)` event the
  canonical first and last minimal windows of `R_t` are its two defining events.
- `initialFamily k` constructs the level-zero quotient family: the `R_0` product
  is zero exactly when some letter is a hook (`initial_wordProd_eq`), so the
  constructed first-active finder computes it, with coefficient `4718593`. This
  is the ordinary first/last-active search of the manuscript at level one; no
  product oracle is assumed for it.
- `Ladder k q` holds product families for `R_0, …, R_q` with a common
  coefficient bound `C`; `Ladder.ofUpper` takes `R_0` from `initialFamily`.
  `recoverRecord` reads the letter at level zero; at level `t + 1` it finds the
  first and last minimal windows of `R_t` inside the proposed hull, recursively
  recovers both records on guarded subranges, and applies the bridge.
  `recoverRecord_correct`: on a genuine level-`t` event it returns the record
  with error at most `(2^{t+1} - 2)(1/8)^{depth+2}`. `recoverRecord_cost`: on
  every input and every proposed hull, the expected cost is at most
  `(2^{t+1} - 1)(66 C (depth + 16) + 1) √(b + 1 - a)`.
- `checkRecordLabel` verifies "`[a, b]` is a level-`q` event with actual product
  `v` and record `ρ`": the `R_q` product-label check, then record recovery and
  comparison. It is correct on every input and every label
  (`checkRecordLabel_correct`) with root-span cost (`checkRecordLabel_cost`), and
  `recordLabelValid_hasDual` gives the exact validity dual of cost
  `8((4C(q+3)+1) + (2^{q+1}-1)(66C(q+18)+1)) √(b + 1 - a)`.

The actual product does not determine the record: `RecordsChecks` has
`h_0 h_3 = h_3 h_0` in `J_5` with records `D_{1,0}` and `D_{0,1}`, so the two
labels are verified separately. The families for `R_1, …, R_q` are hypotheses
here; the quotient ladder (see "Link patterns and the rank ladder") constructs
them from the rank-loss input `JonesRankLoss`.

## Weighted continuation geometry

`MonoidProduct/Jones/Overlap.lean` formalizes part of `lem:overlap` in
`sec:overlap`. It uses finite sets of closed physical hulls, with actual
start and finish coordinates. It does not assume that overlapping bases
are disjoint or postulate the desired budgets.

- The left and right bases retain all parent addresses before the pivot end
  and from the successor start respectively. Duplicated addresses receive
  depth `d+1` in both children, exactly halving their real weights.
- `split_mass_le` proves `K_L+K_R≤K`, including possible gaps.
- `split_admissible` proves preservation of `d+coverage≤w`: at every duplicated
  address the eligible pivot covers that address and is absent from both
  child eligible lists, paying the added depth.
- `mass_card_comparison` proves `K≤|P|≤2^w K` on an admissible input.
- `split_eligible_count` proves `s_L+s_R+1=s` for valid strictly ordered
  hulls and consecutive source records. Eligibility selects starts, and the
  successor is allowed to be ineligible. These hypotheses are discharged for
  the actual Jones events in `Continuation` (see "Outgoing volumes and the
  Jones continuation").
- END restriction preserves the promise, cannot increase mass, and strictly
  decreases eligibility whenever the pivot was eligible.

Target-count and outgoing-volume conservation, the event interpretation and
complete recursion descent are proved in the next section.

## Outgoing volumes and the Jones continuation

`Jones/Volumes`, `SplitCounts` and `Continuation` prove `lem:volumes` and the
rest of `lem:overlap` for the actual events of a hook–identity word. These
are finite statements; no quantum algorithm is involved.

- `outSpan S B e` is the outgoing span `d_J(e)` of `sec:overlap`: the least end
  of a later member, capped by `B`. In a strictly ordered family inside
  `[A, B]` this is the successor's end (`outEnd_of_consecutive`), not its
  start, and `B` for the last member (`outEnd_of_last`). `levelVolume` is
  `V_q(J, E)` and `volume lev t A B E` is `U_t(J, E) = ∑_{q<t} V_q(J, E)`.
- `volume_le`: `2 U_t ≤ t (t + 1) (B - A)` whenever at most `q` level-`q`
  members cross a cut. The proof telescopes successive starts
  (`sum_outSpan_le`) and counts crossings (`sum_length_eq`).
- `outSpan_window_le`: restriction to a subinterval never increases an
  outgoing span. `volume_children_le`: children inside the parent with
  pairwise disjoint eligible sets have total volume at most the parent's,
  even when they overlap physically. `volume_average`: thinning eligibility
  with the fresh public mask (each address kept with probability `1/D`)
  divides the expected volume by `D` exactly, without conditioning.
- `SplitCounts` works with an arbitrary bridge-selected target family. At a
  nontarget pair split the children's eligible targets are exactly the
  parent's eligible targets before, respectively after, the pivot
  (`split_targets_left`, `split_targets_right`), so `r_L + r_R = r`
  (`split_target_count`). At END the child keeps every eligible source but
  the pivot and every target (`end_source_count`, `end_targets_eq`).
- `Continuation` instantiates these with the Jones events.
  `intervalEvents w q A B` are the level-`q` events contained in `[A, B]`;
  `intervalEvents_eq_level` identifies them with the events of the word
  restricted to `[A, B]`, and `intervalEvents_succ` with the rank-bridge pairs
  of the level below. A `Node` is an interval `[lo, hi]` with a public base,
  eligible starts and depths. Its sources are the eligible level-`t` events
  and its targets the eligible level-`(t+1)` events (`mem_targets_iff`).
- `IsPairSplit` (consecutive level-`t` events with a nontarget rank bridge and
  an eligible pivot) and `IsEnd` (the last level-`t` event, eligible) define
  the children `leftChild`, `rightChild` and `endChild` of `lem:overlap`.
  `pairSplit_sources`, `pairSplit_targets`, `pairSplit_mass` and
  `pairSplit_volume` prove equation `budgets`: `s_L + s_R + 1 = s`,
  `r_L + r_R = r`, `K_L + K_R ≤ K` and `U_L + U_R ≤ U` for every level count.
  `pairSplit_admissible` and `pairSplit_valid` show that both children
  satisfy the weighted promise and keep their bases inside their intervals.
  The `endChild_*` theorems give the END analogues (`r' = r` exactly).
- Every step keeps the child inside the parent interval, does not lengthen it,
  and strictly shrinks the eligible set (`Continues.eligible_card_lt`). Pair
  splits strictly shorten the interval (`pairSplit_length_lt`), while an END
  can leave it unchanged. Hence `continues_wellFounded`. `root_admissible`
  gives the depth-zero promise on every input, and `Node.mass_comparison`
  gives `K ≤ |P| ≤ 2^{t+1} K`.

`ContinuationChecks` splits `h_0 h_2 h_4 h_0` in `J_8` at the overlapping
level-two events `[0, 2]` and `[1, 3]`, whose bridge is not a target. The
duplicated address `1` has depth one in both children, and the masses are
`3/2 + 3/2 = 3`. The outgoing span of `[0, 2]` is `3`, measured to its
successor's end, and the volumes `U_3` are `0 + 7 ≤ 13`. The checks also
include a span that restriction shortens, and an END whose interval does not
shrink.

## Exact valid-output purification

`MonoidProduct/Jones/SamplerPurification.lean` proves the finite-vector
content of `lem:purify` and the common normalization step of `lem:sampler`.
It reuses the existing pointwise geometric-kernel purifier; it is a genuine
conditional construction, not a construction of the Jones source sampler.

The inputs are one retained-history `Preparation`, a total validity predicate
for each label, finite positive-semidefinite exact validity Gram factors
with pointwise load bounds, and strictly positive raw valid mass. The actual
Jones procedure and these witnesses have not yet been supplied.

- `exists_purified_query_gram` constructs one exact physical-query Gram
  witness of load at most `rawCharge / eventMass valid` on each side.
- `exists_purified_vectors` realizes finite unit label-block states and finite
  query vectors. Invalid blocks vanish exactly; each valid label has its
  original probability divided by the actual valid mass.
- `useful_mass_conditioning` gives useful mass `g/p` with the same denominator
  as the query load. Positive useful mass implies positive valid mass when
  useful labels are valid.
- `exists_simultaneously_funded_gram` proves both load bounds for the same
  witness, assuming both raw bounds `D≤g*F₀` and `D≤g*F₁` for that one input
  preparation and validity family. It does not assert those bounds for an
  unspecified Jones procedure.
- If EMPTY is the only valid label, `empty_verification_cancels` and
  `charge_decomposition_of_only_empty` retain its original verification
  charge once. The remaining invalid-label verification charges are still
  included and divided by valid mass.

Here `rawCharge = 2 * preparation cost + sum(probability * verification cost)`.
The factor two is explicit. There is no assumed uniform validity-success
lower bound and no second success-probability loss. The endpoint supplies
finite mathematical vectors, not a newly constructed native Jones circuit.

## Fresh source isolation and the all-mask ledger

`MonoidProduct/Jones/SourceIsolation.lean` proves the fresh-mask step of
`lem:sampler` for a fixed finite family of physical hulls. It reuses the
proved public-block thinning probability library. Source starts must lie
in the public base; distinct source records must have distinct starts for
isolation. Hull interiors may overlap and several starts may occupy one block.

- `freshMask` is a constructed zero-query retained-history preparation with
  uniform distribution on independently chosen padded block slots. It uses
  no source locations or volume information.
- `selected_sourceWeight_average` proves the exact unconditional average
  `sourceWeight(R)/B` for any fixed hull weights.
- `goodMask_probability_lower` lower-bounds unique isolation in a supplied
  subset `C` together with selected weight at most `W` by
  `(|C|/B)*(1-|R|/B) - sourceWeight(R)/B/W`. The weight must be nonnegative,
  `B>0`, and `W>0`. It subtracts an unconditional Markov loss; it does not
  condition the volume average on isolation or assume their independence.
- `afterMask` binds this fresh preparation to any supplied finite finder.
  Its probability, work, useful mass, and complete preparation-plus-validity
  charge are exactly the averages over all masks, including failed branches,
  using one common final-label verification-cost function.
- `afterMask_good_probability` subtracts finder error once, assuming its
  stated correctness bound on every good isolation mask.
- `guardedFinder` returns failure without calling the finder when the
  selected base is empty. Its verification charge remains `cost failure x`,
  which is zero only when the supplied failure verifier has zero load.
  `guarded_afterMask_good_probability` proves that the guard preserves the
  same success bound because a good mask cannot select an empty base.

The higher-level Jones finder, its conditional correctness and cap, and its
total validity factors remain open. For outgoing-volume weights the average
is also `volume_average` in `Jones/Volumes`. The central isolation mass, scale
selection and volume-mixture budgets are proved in the next section; the final
two simultaneous load bounds of the assembled sampler are not. There is no
claimed full sampler.

## Source-sampler probability and budget ledger

`MonoidProduct/Jones/ThresholdCascade.lean`, `MaskChernoff.lean`,
`ScaleEstimation.lean` and `SamplerBudget.lean` prove the probabilistic and
arithmetic steps of the proof of `lem:sampler`. The threshold detectors, the
capped eligible finder and the label validity duals enter only as supplied
preparations with per-input hypotheses; they are not constructed here.

- `cascade N D` runs supplied detectors `D h` (threshold `2^h`) for
  `h = N-1, …, 0`, stops at the first YES, and retains every history.
  - Its NO probability is the exact product of the detectors' NO probabilities
    (`cascade_prob_none`).
  - The thresholds at or above a promised `2^j` are paid once each, and smaller
    thresholds only after a NO at `2^j` (`cascade_cost_split`). With detector
    costs `K(h+1)q^h` this gives the uniform bound `K/(1-q)^2` and expected work
    `K((j+1)q^j + ε)/(1-q)^2` (`cascade_cost_uniform`, `cascade_cost_geometric`).
    These bound `Preparation.cost`, an expected load, not every execution.
  - Deterministic caps are proved for native detectors, actual capped quantum
    algorithms (`OTrial`).
    - `nativeCascade` is the native first-success circuit. Its query budget is the
      sum of the detector budgets (`nativeCascade_queries`), hence at most
      `K/(1-q)^2` for budgets `K(h+1)q^h` (`nativeCascade_cap`).
    - The retained-history cascade of these detectors has exactly the native
      outcome law, and its expected work is at most the native budget
      (`cascade_ofTrial_prob`, `cascade_ofTrial_cost_le`).
  - False NO at selected count `1 ≤ u < 2^N` is at most `2^a η/(u+1)^a`, and
    false YES on a negative input is at most `2η` (`cascade_false_no`,
    `cascade_false_yes`).
- `stratified_chernoff` proves `P[count < μ/2] ≤ exp(-μ/8)` for the
  independent block mask, through the factorized exponential moment
  (`stratified_exp_moment`). For physical source hulls this is
  `selectedSources_chernoff`; `premature_no_le` is `eq:premature`,
  `P[NO] ≤ exp(-μ/8) + 4^a η/μ^a` with `μ = s/B`, on every input and with no
  volume promise.
- `stage` binds a fresh mask, an empty-base guard that answers NO without
  queries, and a cascade.
  - `stage_prob_none_le` is `eq:premature` for one stage, and
    `stage_prob_some_le` bounds a late YES by `s/B + V/(BW) + 2η`;
    `stage_cost_uniform` is the uniform expected-work bound.
  - For native detectors, `nativeBranch` is the procedure run after a mask: a
    query-free NO on an empty base, otherwise the native cascade.
    `nativeBranch_cap` is the deterministic cap after every mask (sampling the
    mask makes no queries). `stage_ofTrial_prob` and `stage_ofTrial_cost_le`
    connect it to the stage.
  - `stage_cost_le` charges masks with fewer than `μ/2` selected sources the
    cap and the others the cascade bound at a common threshold `2^j ≤ μ/2`.
  - `scaleEstimator` runs stages at `B = 2^i`, `i < M`, stopping at the first
    NO; label `0` is EMPTY and label `M` is FAIL.
    - `scaleEstimator_empty_le` bounds EMPTY by `2^a η/(s+1)^a` for `s ≥ 1`,
      because every source is selected at `B = 1`.
    - `scaleEstimator_early_le` and `scaleEstimator_late_le` give the early
      union bound and geometric late survival.
    - `scaleEstimator_good_range` combines them.
- `SamplerBudget` proves the real-number estimates with `α = 1/4 - θ/2`,
  `β = 1/2 - α`, `γ = min(α, δ/2)`, `ellog x = 1 + log(x+2)`,
  `h(s) = ellog s^d/(s+1)^γ` and `A_W = b^β (k(k+W))^{1/4}`:
  - `threshold_cost_eq` (`eq:threshold`) and `isolated_cap_le`
    (`eq:isolatedcap`);
  - `stage_density_bound` and `scale_work_sum_le` (`eq:oneguesswork`: total
    stage work at most `K A_W ellog b^c h(s)`);
  - `premature_sum_le` (premature stops cost at most
    `K ellog b^c ellog s^c (s+1)^{-α}`);
  - `guessWeight`, `first_adequate_guess` and `guess_cost_le` (the guesses
    `W_j = 2^j k` with weights `∝ 2^{-j/4}`: the first adequate guess has
    probability at least `c(k/(k+U))^{1/4}`, and the mixed cost is at most
    `2^{1/4} J b^β √k`);
  - `dense_branch_le`, `dense_empty_eq`, `empty_charge_le`,
    `central_isolation_mass` and `volume_loss_le`;
  - `ratio_negative` and `ratio_positive` (`eq:ratio-negative` and
    `eq:ratio-positive` from `eq:rawsimultaneous`).
  Every existential constant depends only on the fixed exponents and logarithm
  powers.

`SamplerChecks` checks the descending order, the product law for two fair-coin
detectors (NO with probability `1/4`), a top-threshold YES, full selection at
block size one, and the exponents and guess weights at small parameters. It also
builds a native cascade of three one-query read detectors: its budget is `3`, and
it says YES with probability one on input `true`.

## Threshold detectors from a lower dual

`MonoidProduct/Jones/ThresholdDetector.lean` and `SourceDetector.lean` build the
fixed-cap promise detectors of `lem:sampler` and `lem:cappedfinder` from the
lower exact dual of the existence of an eligible source. The dual is supplied:
a finite oriented family `SourceDual r` on the original query coordinates, with
loads of the `eq:invariant` form (positives `A₁/r^δ`, negatives
`A₀ sqrt(k + U)`). It is constructed at level one in "The first eligible-event dual" and at
the higher levels in "Lifting the eligible-event dual".

- `promise_hasDualOn` restricts the family to the promise
  `R ≤ r ∨ (r = 0 ∧ U ≤ W)`, `R ≥ 1`, and balances the opposite loads by
  reciprocal public scales: positive loads at most `P` and negative loads at
  most `N` give a promise dual of cost `sqrt(P N)`. No positive volume
  condition is used.
- `exists_promiseTrial` turns it into an actual capped quantum algorithm
  (`OTrial`), using the library's adversary-tightness extraction and majority
  amplification. The budget is at most `16384 t (1 + sqrt(P N))` on every input,
  and both errors are at most `(1/4)^t`.
- `exists_thresholdTrial` gives errors `(1/2)^e/(R+1)^a` from the
  `eq:invariant` loads, and `exists_dyadicDetectors` builds detectors at every
  threshold `2^h`.
- For the dyadic family (`DyadicDetectors`):
  - budgets are `K(h+1)q^h` with `q = 2^{-δ/2}` once each balanced cost is at
    least one (`budget_geometric`), so the native cascade has the deterministic
    cap `K/(1-q)^2` (`native_cap`);
  - `native_cap_add` needs no such condition and adds `16384 (e+a) N^2`;
  - `false_no`, `false_yes` and `cost_geometric` are the cascade hypotheses of
    the sampler ledger.
- `detector_scale_le` is `eq:threshold` for a thinned instance: with
  `b' ≤ c b B`, `k' ≤ c k/B` and `k' + W' ≤ c (k+W)/B`, the balanced cost is at
  most `c A A_W B^{-α} R^{-δ/2}`.
- On Jones continuation nodes:
  - `thin` thins a node by a fresh mask; its sources are exactly the selected
    sources (`thin_sources`), and its outgoing volume averages to `U_t/B`
    (`thin_outVolume_average`).
  - `jonesStage` runs, after each mask, the cascade of the dyadic detectors of
    the thinned node. It has a deterministic native cap after every mask
    (`jonesStage_native_cap`) and the native outcome law
    (`jonesStage_native_law`).
  - On every word it obeys `eq:premature` and the late-YES bound
    (`jonesStage_prob_none_le`, `jonesStage_prob_some_le`).

`DetectorChecks` checks the one-bit existence problem: its exact dual has load
one, every input satisfies the promise, and the extracted detector has budget at
most `65536` and error `1/16`. It also checks that thinning at block size one
keeps every source.

## Exact-certificate assembly and induction

`MonoidProduct/Jones/CertificateAssembly.lean`, `CertificatePotential.lean` and
`CertificateInduction.lean` formalize the construction that ends the proofs of
`lem:base` and `prop:lift` ("From measured procedures to exact certificates").
It produces one exact dual for the existence of a target from purified measured
procedures. The procedures themselves enter as supplied node data.

Every node works on a promise domain, such as the weighted domain
`eq:admissible` of `prop:lift`. Its dual is a `PromiseDual`, feasible between
positive and negative inputs of the promise. Only a root, a node whose promise
is every input (depth zero), yields a `SourceDual`.

- `Step` is one node's purified preparation on its promise:
  - oriented query vectors, purified label states, and the public children named
    by each label;
  - the Gram difference: on a positive and a negative input of the promise the
    filtered preparation overlap is `1 - ∑_p ⟨σ_x^p, σ_y^p⟩`;
  - terminal labels are never valid on both kinds of input.
- `assemble` builds the parent's dual from the children's duals. Each label
  state is tensored with the child vectors, scaled by `c_j` on negative inputs
  and by `(r_j/r)/c_j` on positive inputs, and everything is orthogonally summed
  on the original query coordinates. On the promise the filtered sum is exactly
  one because target counts add exactly on valid continuations of positive
  inputs, every child of a negative input is negative, and a valid label keeps
  the input in every child's promise. `assemble_load` gives the load exactly.
- `CertificatePotential` proves the real inequalities of the potential
  calculation:
  - `weighted_cs` (`eq:weightedcs`) and `positive_inequality`
    (`eq:positiveinequality`, `q ≤ p^{1-ε} ≤ ε + (1-ε)p`);
  - `negative_continuation`, `positive_continuation` (savings `B(κ-1)(s+1)^{-ε}`
    on central continuations) and `node_balance`.
- `exists_certificate` is the well-founded induction, over a `System` (targets
  `r`, sources `s`, volume `U`, public mass `K`, child relation, promise
  domains) and its `Node`s.
  - On its promise each node carries unit label states, exact conservation of
    targets, monotone masses, volumes and sources, central useful continuations
    `s_j + 1 ≤ ρ(s+1)`, membership of the input in every child's promise on a
    valid label, and payment of its preparation load by the useful label mass.
  - Every node then gets one exact promise dual with loads on its promise at
    most
    `Φ sqrt(K+U)(A - B(s+1)^{-ε})` on negatives and
    `Φ' sqrt K (A' r^{-ε} - B'(s+1)^{-ε})` on positives, using the scales
    `c_j = (K_j/K)^{1/4}`.
- `certificate_constants` chooses `A, B, A', B'` (`0 < ε < 1`).
  `exists_lowerDual` states the result in the form of `eq:invariant`.
  `exists_rootDual` gives the `SourceDual` at a root, and
  `exists_dyadicDetectors_of_nodes` feeds it to the threshold detectors.

`lem:base` fits with `ε = 1/2`, `K = k`, `U = V_0` and promises equal to every
input. `prop:lift` fits on the weighted promise domains `eq:admissible`, with
roots at depth zero. Neither instantiation is done: their measured procedures
(the level-one enumeration/median/successor preparation; the source sampler)
must still be supplied as node data. `CertificateChecks` runs the induction on
the one-bit terminal node and on a root whose child has a proper promise.

## Constructed level-zero physical finder

`MonoidProduct/Jones/BaseFinder.lean` constructs first/last eligible-active
search, the level-zero base used in `lem:cappedfinder`. It starts from the
existing native verified-minimum trial, takes `t+1` independent repetitions,
and retains the smallest reported local index. Last search reverses only
the fixed public list. Pullback sends every query factor to the original
physical address; no input-dependent ordering or hidden event oracle is used.

- `eligibleFinder` constructs its own increasing enumeration of any public
  finite eligible set. It needs no externally supplied ordering proof.
- `eligibleFinder_correct` proves canonical first/last success at least
  `1 - (1/6561)^(t+1)` on every input. `eligibleCanonical_some_iff` gives
  exact membership, activity, and extremality of the specified output.
- `eligibleFinder_verified` proves every emitted coordinate is eligible and
  active, including on histories with an incorrect extremal answer.
- `eligibleFinder_empty` returns NONE with certainty if all eligible
  addresses are inactive, regardless of active letters elsewhere.
- `eligibleFinder_unique` proves the same success probability for an isolated
  active eligible address, without assuming a finder correctness interface.
- `finder_cost` and `eligibleFinder_cost` bound the constructed preparation
  work by `(t+1)*4718593*sqrt(|P|)` for a public base containing eligibility.
  Empty eligibility returns NONE directly with zero queries.
- `finder_gram_data` supplies exact finite physical Gram-difference factors
  with both loads at most twice that explicit preparation-cost bound.

The hook--identity specialization uses the symbolic alphabet
`Option (Fin (width-1))`: NONE is identity and SOME i is a hook symbol.
Concrete hooks are now constructed above; identifying the symbolic alphabet
with those diagrams in this finder remains open. This
module constructs a retained-history preparation from native finite trials;
it does not supply a new final Jones product circuit. Higher-level event
finding and composition with the actual source-isolation finder obligations
remain open. The conditional physical quotient finder described below now
constructs first-minimal-interval search from supplied quotient-product calls.

## Consecutive-pair event hierarchy and crossing geometry

`MonoidProduct/Jones/EventHierarchy.lean` constructs finite levels from
singleton hulls at an initial set of physical addresses. At each step, it
keeps the hull of each consecutive source pair whose explicit bridge test
succeeds. The predicate may vary by level. This proves structural assertions
of `lem:events` and the crossing-list argument inside `lem:cappedfinder`.

- `level_strictlyOrdered` and `level_valid` derive strictly ordered starts
  and ends and valid physical hulls at every level, with no assumed rank
  semantics or disjointness.
- `crossing_first_mem_candidates` proves that a crossing pair's first child
  either crosses the cut or is the rightmost eligible wholly-left source.
  The successor is taken from the full source list and need not be eligible.
- `crossing_next_eq` proves exact recovery of higher-level crossing hulls
  from checked candidate successors. `crossingPairs_card_le` controls the
  number of checks using uniqueness of the actual immediate successor.
- `level_crossing_card_le` bounds level-`t` crossing hulls by `t`.
  The lower candidate list used for level `t+1` has at most `t+1` entries.
- `level_coverage_le` proves closed-coordinate multiplicity at most `t+1`,
  including the possible hull ending exactly at the coordinate.
- `next_restrict` and `level_restrict` prove closed-interval locality:
  restricting initial addresses yields exactly the original full hulls
  contained in the interval. Bridge tests are kept identical under
  restriction; no new adjacency or truncated record is introduced.
- `level_initial_admissible` discharges the depth-zero weighted-overlap
  promise with width `t+1` on every public base and eligible set.

Crossing means `start≤m<finish`, whereas wholly left means `finish≤m`.
In particular, a singleton at the cut does not cross and must remain a
wholly-left candidate. The proofs allow positive-length hull overlap.

The bridge tests and initial active set are mathematical data; no quantum
algorithm receives unknown event sets for free. Their identification with the
Jones rank-minimal intervals and derivative records is proved
(`jonesEvents_eq_level`, `eventRecord_succ`), and so is the continuation
geometry of `lem:overlap` (`Continuation`). The actual higher-level physical
finder and the recursive budgets of `prop:lift` remain open.

## Physical quotient search and first minimal intervals

`Jones/QuotientSearch`, `Jones/MinimalIdealIntervals`, and
`Jones/QuotientFinder` prove the first-interval bisection portion of
`lem:quotientfinder`. They work for a finite nontrivial monoid with zero and
an explicit letter map. Concrete Jones rank-collapse quotient monoids are now
constructed above, including canonical zero and permitted-rank witnesses.
The concrete finder/lift connection and exact dual conversion are now
supplied below. Constructing the required product-preparation family remains
an open algorithmic obligation.

- `WordFamily.toBlocks` pulls a supplied amplified full-word quotient-product
  preparation back to each physical block. The lower-quotient oracle must
  have expected preparation cost at most `C*(d+1)*sqrt(N)` and correctness
  at least `1-(1/8)^(d+1)`. Neither its construction nor a Jones instance is
  assumed to have been completed by this module.
- `cachedCore` constructs both directions of cached physical bisection.
  The cache is multiplied in physical order, so a nonzero half-block that
  annihilates a nonzero prefix is handled correctly. Error probabilities
  form a summable geometric tail. Finite fuel bounds every branch, and
  `cachedCore_bounds` keeps all supported boundaries inside their public
  bracket even when the oracle answers are wrong.
- `Minimal.proper_nonzero` derives full interval minimality from the two
  endpoint deletions. `First.minimal`, `First.start_le`, and `First.unique`
  prove that the first zero prefix followed by its last zero suffix selects
  the unique first minimal interval in both start and end order. Overlap is
  permitted. `zero_iff_contains_minimal` characterizes absence exactly.
- `findFirst` constructs absence detection and both endpoint searches.
  `findFirst_correct` gives success at least `1-5*(1/8)^(d+3)` on every input,
  including true absence. Empty and reversed windows return NONE without
  any quotient queries. The exact `firstSpec` is a semantic specification,
  not input-dependent information available to the algorithm.
- `findFirst_cost` bounds expected preparation work by
  `33*C*(d+16)*sqrt(|J|)` on every input. Continuation bounds hold for every
  cache and intermediate boundary, including erroneous ones, but the oracle
  contract bounds expected cost, not each history's query count.
- `findFirst_gram_data` retains normalized finite output kernels, the exact
  physical Gram identity, and both Gram loads bounded by
  `66*C*(d+16)*sqrt(|J|)`.

There is no fixed worst-case native-circuit bound here. The following
modules now supply the symmetric last finder and total bounded-error
verification of minimal hulls and actual product labels. The final modules
below also derive exact validity duals and instantiate the concrete rank
quotient. Its product oracle comes from the quotient ladder (see "Link patterns
and the rank ladder"), proved conditionally on the rank-loss input
`JonesRankLoss`; the composition into the eligible-event finder remains open.

## Last minimal intervals and total product-label verification

`Jones/QuotientLastFinder`, `Jones/QuotientValidity`,
`Jones/QuotientProductRecovery`, and `Jones/ReesQuotientBridge` extend
`lem:quotientfinder` at the finite retained-history preparation level.
The amplified quotient-product oracle remains explicit input data.

- `Last.minimal`, `Last.unique`, `Last.finish_ge`, and `exists_last` prove
  the exact last interval and its agreement with both endpoint orders.
  `findLast` searches backward and then forward, always multiplying cached
  factors in physical order. It needs no commutativity or reversed-word
  oracle and allows overlapping minimal intervals.
- `findLast_correct` has error at most `5*(1/8)^(d+3)` on every input,
  including absence. Expected cost is at most `33*C*(d+16)*sqrt(N)`;
  `findLast_gram_data` gives exact physical PSD kernels and both loads
  bounded by `66*C*(d+16)*sqrt(N)`.
- `checkMinimal` queries the full and two endpoint-deleted products.
  `checkMinimal_correct` has no candidate-validity premise: its error is at
  most `3*(1/8)^(d+1)` and expected cost at most `3*C*(d+1)*sqrt(N)`.
  Empty and reversed candidates are rejected without queries.
- `NonzeroLift` explicitly specifies a total lift of nonzero quotient
  images to their original monoid values. `recoverProduct` queries the
  right-deleted product, lifts it, and multiplies by an exact one-query
  physical endpoint read. Correctness needs a nonzero right deletion,
  which every genuine minimal interval has. Error is at most `(1/8)^(d+1)`.
  Expected cost is at most `C*(d+1)*sqrt(N)+1` on every input, including
  invalid intervals and erroneous intermediate quotient answers.
- `checkProductLabel_correct` verifies both minimality and the proposed
  original-monoid value on every input and every label. Error is at most
  `4*(1/8)^(d+1)`, hence at most `1/16` at depth one. Expected cost is at most
  `(4*C*(d+1)+1)*sqrt(N)`; malformed intervals have actual zero cost.
- The existing generic proper `ReesQuot` supplies the proved `reesLift`,
  `MonoidWithZero`, and nontriviality. `rees_product_zero_iff` and
  `rees_minimal_iff` identify physical zero tests with ideal membership of
  original-monoid interval products.

Here `N` is the literal physical span, not the number of unknown events.
`C` comes from the assumed quotient oracle. The total verifiers here are
bounded-error preparations. The next modules derive their exact validity
duals and prove a nonzero lift directly for the concrete Jones rank quotient,
without requiring an isomorphism to the generic Rees representation. No
Jones quotient-product family or native worst-case compiler is constructed.
The final query theorem remains open.
See `QUOTIENT_LAST_VALIDITY.md` for the complete scope.

## Exact validity and concrete rank-quotient finder duals

`Jones/QuotientExactValidity` applies the existing inputwise Boolean
exactification theorem to the actual physical verifiers. It proves the
exact-validity step of `lem:quotientfinder` at the dual/Gram level, rather
than assuming validity factors.

- `minimalValid_gram` and `productLabelValid_gram` give exact PSD physical
  factors with each input's load at most eight times the actual depth-one
  verifier cost on that input. Proposed hulls and product values may be false.
- Uniform validity dual costs are `48*C*sqrt(N)` for minimality and
  `(64*C+8)*sqrt(N)` for minimality with an original-monoid product label.
  Zero-span candidates have zero cost.
- `outputValid_hasDual` derives total equality-to-output duals by relabeling
  an actual preparation of success at least `15/16`: cost at most `8*c`
  from expected preparation cost at most `c`.
- `hasDual_of_accuratePreparation` then derives an exact-output dual of cost
  at most `40*c`. For both canonical first and last hull specifications,
  the equality dual costs `4224*C*sqrt(N)` and the exact-output dual costs
  `21120*C*sqrt(N)`, including NONE and malformed proposed outputs.

`Jones/RankQuotientFinder` instantiates this machinery for the actual finite
Jones stacking monoid and `RankQuotient w p`, under explicit conditions
`w%2≤p` and `p<w` (nonempty and proper rank ideal).

- `rankLift` proves that any nonzero quotient class lifts to its unique
  actual diagram, using the already proved rank congruence. Its value at
  zero is total but no correctness promise is made for erroneous zero reads.
- `product_zero_iff` and `minimal_iff_rankMinimal` identify quotient tests
  with ranks of actual physical stacked products. Every proper contained
  subinterval of a rank-minimal hull stays above the threshold, and a host
  drops to rank at most `p` exactly when it contains such a hull.
- The canonical first and last outputs are sound and extremal among these
  concrete rank-minimal hulls, allowing overlap.
- Given `RankProductFamily letter`, the module proves both physical finder
  correctness results, their exact-output duals, actual-diagram recovery,
  and exact total validity for proposed original diagram labels. This family
  is an amplified full-product preparation for this very quotient and the
  original physical alphabet, not a stronger hidden event oracle.

No inhabitant of `RankProductFamily` is constructed or asserted. The duals
remain conditional on that supplied family; they do not prove an unconditional
Jones product algorithm or a native worst-case compiler for arbitrary adaptive
preparations. Derivative-record recovery and event-hierarchy identification are
proved above. The level-zero family is constructed (`initialFamily`), and the
quotient ladder above it is proved conditionally on the rank-loss input
`JonesRankLoss` (see "Link patterns and the rank ladder"). Higher capped
eligible finding remains open.
See `RANK_QUOTIENT_FINDERS.md` for the complete assumptions and coefficients.

## Link patterns and the rank ladder

`Jones/LinkPatterns`, `CrossingReconstruction`, `DualFamilies`, `RankLayers`
and `RankLadder` prove `jt:recover-layer`, the instance of
`jt:rectangular-lift` for the minimum-rank ideal of `J_r` (the manuscript states
it for any nonempty proper rectangular-band ideal), and the ladder in the proof
of `jt:jones`, in `square-root-products-and-optimization.tex`. `jt:action` is
proved in the next section. The transfer that computes the
rank-loss predicate at each level is the one named input.

- **Link patterns.** `upperPattern` and `lowerPattern` read, from the concrete
  partner map, the partner of every endpoint in its own row, or a through
  string. `eq_of_patterns`: the two patterns determine the diagram, because
  through strings preserve order. `upperPattern_mul_of_rank_eq` and
  `lowerPattern_mul_of_rank_eq`: a product that keeps the rank of its left
  (right) factor keeps that factor's upper (lower) pattern.
  `patternGlue_of_factors`: if `x = a y = z b` and `a`, `b` have the rank of
  `x`, then `x` is the diagram `patternGlue a b` with the upper pattern of `a`
  and the lower pattern of `b`. The two factors may overlap in `x`; the
  regression `crossCup_mul_self_ne` shows that multiplying them instead is
  wrong.
- **Crossing reconstruction** (generic finite monoid, quotient with a nonzero
  lift, target homomorphism `f`). `OutputFamily` is a verified preparation
  family for any function of words (expected cost `C (depth+1) √n`, error
  `(1/8)^(depth+1)` on every input); `PredFamily` is the Boolean case.
  `reconstruct` computes the quotient product (a nonzero value lifts), then a
  predicate (if true, a prescribed value), then the first zero prefix and the
  latest zero suffix by cached bisection, recovers their actual products from
  the adjacent nonzero quotient products and one boundary letter
  (`recoverProduct`, `recoverSuffix`), and returns a supplied combination of
  the two. `reconstruct_correct` and `reconstruct_cost`: error at most
  `(1/8)^(depth+1)` and expected cost at most `(521 C_F + 3 C_G + 2)(depth+1)√n`
  on every input (an average over all branches, erroneous ones included).
- **Duals and preparations.** `PredFamily.ofHasDual`: total duals of cost
  `A √n` for a Boolean property of words give a verified predicate family
  (adversary tightness, then the majority of `4 (depth+1)` runs; coefficient
  `4 U (1 + A)`). `rootFamilyOn_of_outputFamily`: a verified product family on
  a fixed alphabet gives a square-root dual family with coefficient `80 C`.
- **`jt:recover-layer`** (`recoverLayer`): a product family of `J_w / I_p` and
  a rank-loss family at `p ≡ w (mod 2)` give a product family of
  `J_w / I_{p-2}`. **`jt:rectangular-lift`** for `J_w` (`minRankLift`): a
  product family of the quotient by the minimum-rank ideal gives one of `J_w`.
  Both work on any physical alphabet.
- **The ladder.** `RankLossInput k` is the named statement: at every level `t`
  of `J_{k+2}` whose successor threshold is a possible rank, product families
  of `R_0, …, R_t` (a `Ladder k t`) give total duals of cost `A √N` for the
  predicate `rank < k - 2t` on the hook--identity alphabet. In the manuscript
  this is `ja:initial-quotient` at level `0` and `jt:sampler-transfer`,
  `jt:transfer` and `jt:action` at the levels `t ≥ 1`; it is not proved
  (`jt:action` itself is, see the next section).
  `nonempty_ladder` climbs to every admissible level from the constructed
  `R_0` (`initialFamily`), `nonempty_productFamily` lifts the top level, and
  `jonesSqrtBound_of_jonesRankLoss` proves `JonesSqrtBound` from
  `JonesRankLoss = ∀ k, RankLossInput k`; with Auinger's theorem,
  `productSqrtBound_of_jonesRankLoss` gives the block theorem for every
  configuration. For `k ≤ 1` the ladder has no step, so
  `hasRootFamily_jones_three` holds with no hypothesis.

## The partial-constant Jones action

`Jones/PatternTransport`, `RankReach` and `LowerAction` prove `jt:action` in
`square-root-products-and-optimization.tex`, Section `jt:actions-section`.

- **Well-definedness.** `lowerPattern_mul_congr`: if `d` and `e` have the same
  lower pattern, so have `d * y` and `e * y`, for each fixed right factor `y`
  (the manuscript's "the middle connectivity depends only on the original lower
  pattern and `x`"). The proof transports the walk from a lower endpoint of the stack
  (`Labelled.Path.transport`): it uses the strings of `y`, the lower cups of the
  upper factor, and at most one through string of the upper factor, which ends
  it at the top in both stacks. Hence `rank_mul_congr`.
- **The action.** `LowerPattern n p` is the finite set `Q_p` of lower patterns
  of rank-`p` diagrams, and `PT Q` the monoid of partial transformations under
  chronological composition. `lowerAction p x` sends the lower pattern of a
  rank-`p` diagram `d` to the lower pattern of `d * x` when that product keeps
  rank `p`; `lowerAction_apply` shows that every representative `d` gives the
  same value. `lowerAction_one`, `lowerAction_mul` and `lowerActionHom` make it
  a homomorphism `J_n →* PT (Q_p)`.
- **`jt:action`.** Diagrams of rank below `p` act as the empty map
  (`lowerAction_eq_none_of_rank_lt`); a rank-`p` diagram sends every pattern
  where it is defined to its own lower pattern
  (`lowerAction_eq_some_of_rank_eq`) and is defined somewhere
  (`exists_lowerAction_eq_some`), so every member of `I_p` acts with image size
  at most one (`lowerAction_image_subsingleton`); for `p ≡ n (mod 2)` the action
  is empty exactly when the rank is below `p` (`lowerAction_eq_none_iff`).
  `RankLayers.rankLoss_eq_decide_lowerAction` identifies the rank-loss predicate
  of the ladder with the emptiness of the action of the product.
- **Departure.** The manuscript proves nonemptiness for `rank x ≥ p` by an
  explicit lower pattern built from the upper cup pattern of `x`. Here
  `exists_rank_mul_rank_eq` obtains a rank-`p` diagram `d` with
  `rank (d * x) = p` from hook generation (a hook lowers the rank by at most two,
  `rank_le_hookLetter_mul`; so every rank between the minimum and `rank x` of
  the right parity is some `rank (g * x)`, `exists_rank_mul_eq`) and reflection
  (`rank (flip z * z) = rank z`, `rank_flip_mul_self`; take
  `d = flip (g * x) * g`). The manuscript assumes `0 < p < r`; only the parity
  of `p` is used.

## A bounded number of ideal events

`Jones/MinimalCollect`, `CollectSearch`, `PieceAssembly` and `BoundedCount`
prove `jt:bounded-count` in `square-root-products-and-optimization.tex`, for a
finite monoid `M`, a quotient `φ : M →* Q` onto a finite monoid with zero with a
lift of nonzero values, and a verified product family for `M / I` on the
physical letters.

- **Exact search.** `minimalSet letter x lo` holds the minimal zero intervals
  starting at `lo` or later. After the first minimal interval `[a, b)` of
  `[lo, n)`, the minimal intervals starting at `lo` or later are `[a, b)` and
  those starting after `a`, overlapping ones included
  (`minimalSet_of_firstSpec_some`; two minimal intervals with the same start
  coincide, `Minimal.eq_of_start`). `collectSpec_eq`: at most `k` searches,
  each restarted just after the last start, return all minimal intervals when
  there are fewer than `k`, and report "at least `k`" otherwise.
- **The procedure.** `collect` runs these searches with the constructed finder
  (`collect_correct`, error `k · 5 (1/8)^(depth+3)`; `collect_cost`,
  `k · 33 C (depth + 16) √N`). After an absence, `assemble` splits the word at
  the starts found and multiplies, in physical order, the lifted quotient
  products of the pieces and the split letters (`assemble_correct`,
  `assemble_cost`). No piece contains a minimal interval, so its quotient
  product is nonzero (`product_ne_zero_of_avoids`).
- **`jt:bounded-count`.** `boundedCountTarget φ letter m₀ x` is the complete
  product in `M` when the word has fewer than `m₀` minimal zero intervals, and
  `none` otherwise. `boundedCount_correct`: error at most `(1/8)^(depth+1)` on
  every input; `boundedCount_cost`: expected cost at most
  `35 (m₀ + 1)(m₀ + 18)(C + 1)(depth + 1) √N` on every input, the contributions
  of erroneous branches included. This is an expected-cost bound, not a cap on
  individual executions; a fixed query cap comes from extracting an algorithm
  from the exact dual `boundedCount_hasDual`. `boundedCountFamily` packages
  both. `boundedCount_hasDual`
  and `boundedCountValid_hasDual` give total exact duals of root cost for the
  output and for comparing it with any proposed label. For the Jones rank
  quotients the count is that of the rank-minimal intervals
  (`RankFinder.boundedCountTarget_rank`, `rankBoundedCountFamily`).
- **Departures, same statement.** The word is split only at the starts of the
  minimal intervals; the manuscript also splits at their last positions, but a
  window avoiding every start already contains no minimal interval. Each piece
  is charged `C (depth + 1) √N` instead of applying Cauchy–Schwarz to the piece
  lengths. (The manuscript's Cauchy–Schwarz bound concerns the assembly only;
  the repeated searches over up to `m₀` overlapping suffixes and the internal
  depth `depth + m₀ + 2` contribute to the coefficient in both versions, which
  is quadratic in `m₀` here.) The manuscript states `O_{M, m₀}(√N)` for the
  whole procedure, as proved here. Finally, the manuscript rejects
  inconsistent outcomes; here a zero reported for a piece that should be
  event-free is passed through the lift without a check. Such a history is an
  error and is counted in the error allowance `(1/8)^(depth+1)`, so the
  correctness and cost bounds are unaffected.

## Transfer through a rank-one ideal action

`Jones/TransferStep`, `TransferEvents`, `TransferPotential`, `Transfer` and
`RankTransfer` prove `jt:transfer` in `square-root-products-and-optimization.tex`,
for a supplied sampler of ideal events, and connect it to the rank ladder. The
ideal `I` is the zero set of `ψ : M →* Z`, `Z` a finite nontrivial monoid with
zero (the Rees quotient); the events of a word are its minimal `I` intervals
(`QuotientSearch.Minimal (ψ ∘ letter)`), counted by `eventCount`. The action
`φ : M →* PT Q` composes chronologically, and every member of `I` must act with
image size at most one.

- **The sampler.** `TransferSampler letter ψ` gives, for every host length
  `N ≥ 1`, the Gram data of a finitely capped preparation (a retained-history
  `Preparation (Fin N) S O`: finite states, query factors and inputwise load
  bounds; a native stopping schedule or query cap is not part of it) whose
  labels mean a
  pivot `[a, b)` with a claimed product or a full-product terminal, with a
  total exact validity dual for every label (`BoolDual (valid o)`, on both
  sides of the validity predicate) of input load at most `vload o x`, as in
  `ja:purification`; every valid label is sound: a minimal `I` interval with
  its actual complete product, or the actual complete product (property 1).
  `BoolDual.exists_gram` turns such a dual into the PSD validity factor of the
  purification, and `BoolDual.ofHasDual` makes one from a dual of uniform
  cost. Its fields are the remaining
  hypotheses of the proposition: raw preparation-plus-validity load
  (`rawCharge`) at most `C √N h(m)` and valid mass at least `p₀ > 0`
  (property 2); raw mass at least `g₀` of valid central pivots (event rank in
  `[ε m, (1 - ε) m]`) for `m ≥ m₁`, and of valid pivots for `0 < m < m₁`
  (property 3); `h ≤ H` with `H` nonincreasing and `∑ H(j)/(j+1)` summable
  (`jt:summability`). Of property 4 the proof uses only what the valid-mass
  bound gives: at `m = 0` no pivot is valid, so the valid labels there are
  correct full-product terminals. That these terminals come **from the
  quotient value** is not required and does not follow: for a general `ψ`,
  two words with the same nonzero quotient value can have different products.
  For a Rees quotient with a lift of nonzero values (`NonzeroLift ψ`) the
  lifted quotient value is the correct terminal. The quotient algorithm of the
  hypothesis enters only through the supplied preparations and validity
  duals.
- **`jt:transfer`.** `transfer_hasDual`: one constant `A` such that every
  `F_{s,T}(x) = [φ(x₁ ⋯ x_N)(s) defined and in T]` (`ctxPred`) has an exact dual
  of cost `A √N`, for all `s`, `T` and `N`. `transfer_action_hasDual`: the
  complete partial transformation `φ(x₁ ⋯ x_N)`, read off the predicates
  `F_{s,{q}}` (`readAction_ctxPred`), at cost `2 |Q|² A √N`.
  `nonempty_transfer_predFamily`: the bounded-error algorithms, as a verified
  predicate family (`PredFamily.ofHasDual`).
- **The proof.** Each preparation is purified on its valid labels
  (`SamplerPurification.exists_purified_vectors`). `inCtx_mul_mul` is
  `jt:contextual-and`: for a partial constant `p` with value `q`,
  `[(u p w)(s) ∈ T] = [u(s) ∈ dom p] ∧ [w(q) ∈ T]`; an empty `φ(p)` makes the
  label a false terminal (`hand_label`). `AndStep.assemble` builds the
  continuation of `ja:bellman`: a true input uses both child vectors with the
  scale `c_j = (N_j/N)^{1/4}`, a false input one chosen false child with
  `c_j⁻¹`; `AndStep.assemble_load` gives the load exactly and `AndStep.cont_le`
  bounds the continuation by `√N K` when the children's loads are `√N_j K`.
  `BoolDual.pullback` moves a child's dual from the shorter host to the
  physical coordinates of the window, keeping its load. Strong induction on the
  host length gives loads at most `√N K(m)` with the potential
  `K(m) = A + B ∑_{j ≤ m} H(j)/(j+1)` (`potential`): a child of a pivot of
  event rank `j` has at most `j - 1` (prefix) or `m - j` (suffix) events
  (`eventCount_left_le`, `eventCount_right_le`); useful labels save
  `B H(m)(m - m')/(m + 1)` (`potential_saving`), at least
  `B min(ε/2, 1/(m₁+1)) H(m)`, which pays the raw load; at `m = 0` the
  constant `A = C H(0)/p₀` pays it through the valid mass. Summability bounds
  `K` uniformly, and makes `H` nonnegative (`nonneg_of_antitone_summable`).
- **Departures, same statement.** An empty child is kept as a length-zero host
  with the zero dual (its scale is `1`) instead of being omitted or turned into
  a false terminal; a false empty child is then simply a false child of the
  conjunction. The public flag `labelOk` of a pivot tests only whether its
  product acts as a nonempty map. If the action of the product is empty, the
  flag is false and forces a false answer, but both children are kept and a
  false input may still charge one of them; `AndStep.cont_le` covers that
  charge. Single-letter hosts are not read
  directly; they are hosts like any other. The saving at bounded positive
  counts is `B H(m)/(m₁ + 1)` from the potential itself, without enlarging
  initial values of `H`.
- **The rank ladder.** `RankLadder.rankLossInput_of_transfer`: the level-`0`
  step (`ja:initial-quotient`) and, at every level `t ≥ 1` with the ladder
  through `R_t`, a `TransferSampler` for `I_{p_t}` (rank at most `p_t`) give the
  rank-loss input `RankLossInput k`. The action is the lower action
  `lowerActionHom` on `Q_{p_t}`, of image size at most one on `I_{p_t}`
  (`lowerAction_rank_one`, from `jt:action`), and the rank loss is the
  emptiness of the action of the product. `jonesSqrtBound_of_transfer` gives
  `JonesSqrtBound` from these inputs at every strand count. The level-`0` step
  is not constructed; the samplers are constructed from the level-`t` dual and
  the capped eligible finder (see "The Jones sampler supplies the transfer").
- **Checks.** `TransferChecks`: for the identity map of a two-element state set
  no value makes the contextual identity hold; on the word `a b a` of
  `ZMod 2 × ZMod 2` the suffix child of the pivot `[0, 2)` has no event,
  although `m - j = 1`; `K(2) = A + B(H(1)/2 + H(2)/3)`; and a constant
  sampler on the trivial monoid satisfies all hypotheses, so
  `transfer_hasDual` applies to it.

## The Jones sampler supplies the transfer

`Jones/DenseHost`, `DenseSampler`, `DenseSamplerLoad`, `DenseSamplerMass`,
`DenseSamplerLedger` and `SamplerTransfer` prove `jt:sampler-transfer` in
`square-root-products-and-optimization.tex` from three inputs, and connect it
to the rank ladder. The setting is `J_{k+2}` on the hook–identity alphabet, a
level `t ≥ 1` with `p_{t+1} = k - 2(t+1)` a possible rank, and the ideal
`I_{p_t}` of diagrams of rank at most `p_t = k - 2t` (the zero set of
`Diagram.rankProjection (k - 2t)`).

- **Inputs.** The product families of `R_0, …, R_t` (`Ladder k t`); the
  level-`t` one-dual statement of the invariant `js:profile`
  (`DenseHost.LevelDual k t`); and the capped eligible finder of
  `jf:eligible-finder` (`DenseHost.EligibleFinder k t θ`). The last two are
  stated only on the hosts the proof uses: the host `[0, N - 1]`, its dense
  base `[0, N - 1)` thinned by a fresh public mask at block size `B` (a base of
  scale `B` with `k = |P|` addresses) and eligibility equal to that base. The
  dual has the loads of `js:invariant`, `C B^θ (1 + log(B + 2))^c √(k + U_t)`
  without an eligible event and `C (1 + log(B + 2))^c √(B k) / r_t^δ` with
  `r_t > 0` eligible events. The finder, for every error `ε > 0` and allowance
  `W ≥ k ≥ 1`, has expected cost at most
  `A_ε B^{θ/2} (L W)^{1/4} (1 + log(B + 2))^d` on every input (`L = N - 1`) and
  returns the first eligible level-`t` event with probability at least
  `1 - ε` whenever `U_t ≤ W`. Neither is constructed here.
- **The dense host** (`jg:event-geometry`, `jg:outgoing`). `denseNode N`:
  base and eligibility `[0, N - 1)`. At a level `t ≥ 1` its sources are all
  level-`t` events (`denseNode_sources`): no such event starts at the last
  letter. So their number is the number of minimal `I_{p_t}` intervals of the
  word (`sourceCount_dense`), and the event rank of a source's start is its
  rank among the sources (`eventRank_dense`). `denseVolume_le`:
  `2 U_t ≤ t (t + 1) L`, so `W = C_t L` is an adequate allowance on every
  input. `hull_length_le_volume`: an eligible level-`t` event is no longer than
  `U_t`, being the outgoing span of the level-`(t - 1)` event at its start.
- **The sampler** (`js:one-guess` at scale `1`, `k = L`, `W = C_t L`).
  `DenseSampler.sampler`: count-scale estimation at block sizes `2^i`,
  `i < ⌊log₂ N⌋ + 14` (`scaleEstimator`; each stage a fresh mask and the
  descending cascade of native threshold detectors built from the level-`t`
  dual of the thinned host, negative allowance `W_i = C_F (k + W) / 2^i`,
  `C_F = 2^22`), stopping at the first NO. A NO at block size `1` is EMPTY: the
  complete `R_t` product is computed, and a nonzero value lifts uniquely to a
  complete-product terminal (zero gives FAIL). A stop at `2^i`, `0 < i`, is
  followed by fresh isolation at `B = 128 · 2^i` with allowance
  `W' = C_F (k + W) / B`: if the thinned base has between `1` and `W'`
  addresses the finder runs (error `1/4`), and a returned hull `[a, b]` with
  `a < b` and `b - a ≤ W'` (the public span guard) has its actual product
  recovered from `R_t` and becomes the pivot `[a, b + 1)`; everything else is
  FAIL. Validity: a pivot is valid when `[a, b + 1)` is a minimal `I_{p_t}`
  interval with the claimed actual product (`productLabelValid`), a terminal
  when its claimed quotient value is nonzero and equals the complete quotient
  product, which by the unique lift means the word has no ideal event and the
  claimed product; FAIL is never valid. The validity duals come from the `R_t`
  family, of cost `(64 C + 8) √(b + 1 - a)` and `16 C √N` (`vcost`).
  `densePrep` is the resulting `Transfer.TransferPrep`.
- **The ledger.** `densePrep_load`: raw preparation-plus-validity load at most
  `C √N (1 + log(m + 2))^d / (m + 1)^{ζ_t}`, `ζ_t = min (1/4 - θ_t/2, δ_t/2)`,
  on every input (`m` the number of minimal `I_{p_t}` intervals).
  `densePrep_valid_mass`: valid mass at least a fixed `p₀ > 0`.
  `densePrep_central_mass`: for `m ≥ 4`, raw mass at least `g₀ > 0` of valid
  pivots of event rank in `[m/8, 7m/8]`, whether or not the next-level bridge
  is a target. `densePrep_pivot_mass`: for `m ≥ 1`, raw mass at least `g₀` of
  valid pivots.
- **`jt:sampler-transfer`.** `SamplerTransfer.exists_transferSampler`: a
  `TransferSampler` for the minimal `I_{p_t}` intervals whose load profile is
  exactly `h_t(m) = C (1 + log(m + 2))^d / (m + 1)^{ζ_t}`
  (`jt:transfer-profile`), with centrality `ε = 1/8` from `m₁ = 4` on and the
  nonincreasing majorant `H(m) = C' (m + 1)^{-ζ_t/2}`, whose `∑ H(j)/(j + 1)`
  converges (`jt:summability`). `rankLossInput_of_samplerInputs` and
  `jonesSqrtBound_of_samplerInputs`: with `jt:transfer` and `jt:action`
  (`rankLossInput_of_transfer`), the level-`0` step and, at every level
  `t ≥ 1` with the ladder through `R_t`, the level-`t` dual and the finder give
  the rank-loss input, hence `JonesSqrtBound`. The finder is constructed from
  the level duals (see "The capped eligible finder").
- **Departures, same statement.** A singleton host is not read directly: its
  base is empty, every stage answers NO without queries, and EMPTY computes
  the complete product. The successor of the isolated source is not appended:
  the transfer label needs only the pivot and its actual product. The finder
  is called only when the thinned base has between `1` and `W'` addresses (a
  public test); otherwise the branch is FAIL.
- **Checks.** `SamplerTransferChecks`: the three hooks `h_0 h_2 h_4` on six
  strands have the two overlapping level-one events `[0, 1]`, `[1, 2]` as the
  sources of the dense host, hence two minimal `I_2` intervals, with level-zero
  outgoing volume `2`; the dense base of three letters is `{0, 1}`; the span
  guard; and `ζ_t = 4^{-t}` at the manuscript's exponents
  `θ_t = 1/2 - 2^{-t}`, `δ_t = 2^{1 - 2t}`.

## The capped eligible finder

`Jones/FinderGeometry`, `FinderSteps`, `FinderCorrect`, `FinderCost` and
`FinderAssembly` prove `jf:eligible-finder` in
`square-root-products-and-optimization.tex` on the thinned dense hosts, in the
form used by the transfer sampler (`DenseHost.EligibleFinder`), and so remove
that input of `jt:sampler-transfer`.

- **Inputs.** The product families of `R_0, …, R_t` (`Ladder k t`) and the level
  duals of the invariant `𝓘_t` (`NodeDuals k t`): at every level `1 ≤ q ≤ t`, on
  every sub-host `[lo, hi]` of the word whose public base is the dense base thinned
  at block size `B` restricted to `[lo, hi)` (`pieceBase`, scale `B`), and for every
  eligible subset `E` of that base, one exact dual for `r_q > 0` with the loads of
  `js:invariant`. The constants `θ`, `δ`, `C`, `c` are common to the levels.
- **Event geometry** (`FinderGeometry`). Answers are position pairs; the canonical
  first or last eligible event is `extremePair`, the eligible events crossing a cut
  `crossingPairs`, the level-`q` event at a start `eventAtPair`.
  `extremePair_split_first`/`_last`: an event of `[lo, hi]` is wholly left of the cut,
  crossing it, or wholly right, in this order. `crossing_succ`: a crossing eligible
  level-`(q+1)` event is the hull of a consecutive level-`q` pair whose first member
  crosses the cut or is the last eligible level-`q` event wholly left of it, so the
  crossing level-`(q+1)` events are the events at these candidate starts that are
  eligible and cross (`crossing_zero` at level `0`). `sourcePairs_eq_biUnion`: the
  eligible events are the events at the eligible starts. `extremePair_zero`: level
  `0` is the first or last eligible hook. `eventAtPair_guard`: an eligible event at a
  level `q ≥ 1` is no longer than `U_q`; `U_q` is monotone in `q` and under
  restriction. A window of length `ℓ` holds at most `ℓ / B + 2` addresses of the
  thinned base, and at most `q` level-`q` events cross a cut.
- **Steps** (`FinderSteps`). `detector`: the node detector `jf:node-detector`, the
  level dual of a half restricted to the promise and balanced
  (`exists_promiseTrial`), with error `(1/4)^r` after `r` rounds and cost at most
  `16384 r (1 + √(posLoad · negLoad))`. `eventAt`: one first-minimal-interval search
  of `R_q` (`jf:quotient-bisection`) on the guarded window `[a, min(hi, a + ⌊W⌋)]`,
  kept when it starts at `a`; on the promise the guard keeps the event at an
  eligible start. `baseSearch`: the first or last eligible hook
  (`BaseFinder.eligibleFinder`). `collect`: searches at the starts of a public list.
- **Procedures.** `procs q`, by recursion on the level. The crossing list `cross` is
  empty at level `0`; at level `q + 1` it takes the crossing list of level `q`, the
  last eligible level-`q` event of `[lo, m]`, and the level-`(q+1)` events at their
  starts (at most `q + 1` searches), kept when eligible and crossing. The finder
  `find` is `baseSearch` at level `0`; at a level `q ≥ 1` it bisects (`findRec`): on
  at most `B` letters the events at all eligible starts (`leaf`); otherwise the
  detector of the near half, a recursion there on YES, and on NO the crossing list,
  its extreme member if nonempty, else a recursion on the far half. The accuracy
  offset `e` gives `e + 4` rounds and search depth. Bisection into a half at the
  same level increments `e`; the lower-level crossing list and last finder called
  by a crossing list keep `e`, which the level-dependent error constant absorbs.
- **Correctness and cap.** `procs_correct`: on the promise `U_q ≤ W` the crossing
  list and the finder are canonical with error `K 2^{-e}`. `procs_cost`: for
  `W ≥ k ≥ 1`, on every input, expected cost at most
  `K (e + 1)^p B^{θ/2} (ℓ W)^{1/4} (1 + log(B + 2))^c` (`finderCap`, `jf:finder-cap`).
- **Assembly.** `eligibleFinder_of_nodeDuals`: `NodeDuals k t` and `Ladder k t` give
  `DenseHost.EligibleFinder k t θ` (offset `e` with `K 2^{-e} ≤ ε`; `N ≤ 2L`).
  `levelDualOf`: the node dual of the whole host is the input `DenseHost.LevelDual`.
  `exists_transferSampler_of_nodeDuals`: `jt:sampler-transfer` from the level duals
  and the quotient families alone. `rankLossInput_of_nodeDuals` and
  `jonesSqrtBound_of_nodeDuals`: the rank-loss input, hence `JonesSqrtBound`, from
  the level-`0` step and, at every level `t ≥ 1` with the ladder through `R_t`, the
  level duals of `𝓘_t`.
- **Departure, same statement.** Successor searches and bridge tests are a single
  first-minimal-interval search of `R_q` at each candidate start (the next-level
  event at that start), instead of a successor search of `R_{q-1}`, record recovery
  and the cup-bridge rule; derivative records are not used. Leaves use the same
  search at every eligible start. Not formalized: the appended successor and the
  final event/pair/END validity labels of the finder, which the transfer does not
  use.
- **Checks.** `FinderChecks`: on `h_0 h_2 h_4` the last eligible level-one event of
  `[0, 2]` crosses the cut `1` and lies in neither half; the level-zero crossing list
  is empty; the level-two event `[0, 2]` is the event at its start, and there is no
  level-one event at the start `2`.

## Lifting the eligible-event dual

`Jones/LiftSampler`, `LiftGeometry`, `LiftNodes` and `Lifting` prove Proposition
`jl:lifting` and Lemma `jl:exponents` of `square-root-products-and-optimization.tex`
on the hosts of `NodeDuals` (the sub-hosts of the thinned dense hosts). Lemma
`js:sampler`, which the proof cites, enters as the structure `SourceSampler`; it is
constructed in "The source sampler with two simultaneous bounds".

- **Input** (`LiftSampler`). `SourceSampler k t θ δ` is the conclusion of `js:sampler`
  at source level `t`. On every sub-host whose base (the thinned dense base on the
  host's interval) is nonempty, and every eligible subset, it gives a sampler
  (`SourcePrep`, the part of `js:sampler` the lifting uses: a retained-history
  preparation with an inputwise load bound, without the native procedure or the
  products and records carried by the manuscript's labels) with:
  - labels EMPTY, target pair, nontarget pair, END and FAIL (`SourceLabel`);
  - total validity duals (`Transfer.BoolDual`);
  - soundness of valid labels (`SourceLabel.Sound`): EMPTY means no eligible
    source; a pair means consecutive level-`t` events with an eligible pivot start,
    with bridge a target or not; END means the last level-`t` event, eligible;
  - positive useful mass `g`;
  - the two simultaneous raw bounds of `js:sampler`:
    `D ≤ C g B^β (1+log(B+2))^c √(k + U_{t+1}) h(s)` on every input (`js:first-bound`,
    and `js:empty-bound` at `s = 0`) and `D ≤ C g (1+log(B+2))^c √(B k) h(s)` for `s ≥ 1`
    (`js:second-bound`). Here `β = 1/4 + θ/2`, `h(s) = (1+log(s+2))^d/(s+1)^γ` and
    `γ = min(1/4 - θ/2, δ/2)`.

  The useful labels (`SourcePrep.useful`) are valid terminals, valid sources of central
  rank `εs ≤ j ≤ (1-ε)s`, and every valid source when `s < m₁`.
- **Continuation geometry** (`LiftGeometry`).
  - At a level `t ≥ 1` events start strictly before they end (`start_lt_finish`), and
    targets are at most sources (`targets_card_le`). At level `0` the left child of a pivot
    `[i, i]` may have an empty base; a valid nontarget pair or END naming no child then has
    only empty-base children, so neither input has a target (`kids_targets_split`,
    `kids_targets_last`, `term_sign`), and the lifting holds at every source level `t`,
    `t = 0` included (`exists_liftedDual`, `nonempty_nodeDuals_succ`).
  - The children of a node whose base is the thinned base on its interval have the
    thinned base on their intervals (`leftBase_pieceBase`, `rightBase_pieceBase`). So
    the hosts of `NodeDuals` are closed under continuation.
  - At a split with pivot rank `j` the children keep `j - 1` and `s - j` sources
    (`leftChild_sources_card`, `rightChild_sources_card`), and the last source has
    rank `s` (`sourceRank_of_isEnd`).
  - Children of an eligible pivot have fewer eligible starts.
- **The system** (`LiftNodes`). On a thinned dense host, `system t` is the weighted
  continuation as a `CertificateInduction.System`:
  - nodes `LNode`: base the thinned base on the interval, nonempty;
  - `r = r_{t+1}`, `s = r_t`, `U = U_{t+1}`, `K` the weighted mass;
  - promise the weighted domain `Node.Admissible`;
  - child relation "fewer eligible starts", which is well founded.

  The public children of a label are given by `kids`: both children of a nontarget
  pair and the child of an END, each when its public conditions hold. A child with an
  empty base is omitted; it has no sources or targets. On valid labels:
  - target counts add exactly (`kids_targets`);
  - children stay in their promises (`kids_admissible`);
  - masses, volumes and sources do not increase (`kids_mass`, `kids_volume`,
    `kids_sources`);
  - useful continuations are central, `s_j + 1 ≤ ρ (s+1)` (`kids_central`, from the
    ranks; at `s < m₁` from `s_j ≤ s - 1`).

  `exists_node` makes the purified sampler (`exists_purified_vectors`) a certificate
  node when its raw charge is paid by the useful mass.
- **The lifting** (`Lifting`).
  - `exists_nodes`: the payments come from the two sampler bounds, with
    `k ≤ 2^{t+1} K` on the weighted promise and `h(s) ≤ M (s+1)^{-γ/2}`
    (`decay_le`), so `ε = γ/2`.
  - `exists_liftedDual` (`jl:lifting`): with the constants of `certificate_constants`
    and `exists_rootDual` at the depth-zero root (`K = k`), one constant `A` and, on
    every host and eligible subset, one exact dual for `r_{t+1} > 0`. Its loads are
    `A B^{θ_{t+1}} (1+log(B+2))^c √(k + U_{t+1})` when `r_{t+1} = 0` and
    `A (1+log(B+2))^c √(B k)/r_{t+1}^{δ_{t+1}}` when `r_{t+1} > 0`, with
    `θ_{t+1} = 1/4 + θ/2` and `δ_{t+1} = γ/2`. An empty base gets the zero dual.
  - `nonempty_nodeDuals_succ`: `NodeDuals k t` and the sampler give
    `NodeDuals k (t+1)` with exactly these exponents (`jl:recurrence`).
  - `exponents_explicit` (`jl:exponents`): `θ_t = 1/2 - 2^{-t}` and `δ_t = 2^{1-2t}`
    satisfy the recurrence.
  - `nodeDuals_of_samplers`: by induction on the level, from `NodeDuals k 1` and the
    samplers, the level duals at every level `t ≥ 1` whose successor rank is
    admissible (`2(t+1) + k mod 2 ≤ k`), which are the levels `RankLossInput` needs.
    The duals at the last admissible level itself follow by one more step of
    `nonempty_nodeDuals_succ`, given the sampler at the level below.
  - `rankLossInput_of_samplers`, `jonesSqrtBound_of_samplers`: with the level-`0`
    step, the rank-loss input and `JonesSqrtBound`.
- **Departures, same statement.** The hosts are those of `NodeDuals`, not every
  public scale-`b` base; this class is closed under the continuation. The sampler
  is stated on nonempty bases only, since empty bases are discarded
  (`jg:weighted-promise-use`). Its useful labels at `s < m₁` include END, whose
  child has `s - 1` sources.
- **Checks** (`LiftingChecks`).
  - In `h_0 h_2 h_0 h_2` the overlapping level-one pair `[0, 1]`, `[1, 2]` is a valid
    nontarget split of `[0, 3]` with children keeping `0` and `2` sources. On the
    thinned base `{0}` its right child has an empty base and is omitted.
  - In `h_0 h_2 h_4` the pair is a target, and `[1, 2]` is an END of rank `s`.
  - The exponents at levels two and three are `1/4, 1/8` and `3/8, 1/32`.

## The source sampler with two simultaneous bounds

`Jones/CompositeThinning`, `SubFinder`, `SourceLabels`, `OneGuess`, `OneGuessScale`,
`OneGuessLoad`, `OneGuessWindow`, `OneGuessIsolation` and `SourceSamplerBuild` prove Lemma
`js:sampler` of `square-root-products-and-optimization.tex` on the hosts of `NodeDuals`, with
the specialization of Lemma `js:one-guess` that it uses (false-EMPTY exponent `a = 1`, and the
source mass for designated sets holding at least half of the sources):
`sourceSampler_of_nodeDuals` constructs `SourceSampler k t θ_t δ_t` (the
structure of "Lifting the eligible-event dual") from the level duals of `𝓘_t`
(`NodeDuals k t`, `t ≥ 1`) and the product families of `R_0, …, R_{t+1}`
(`Ladder k (t + 1)`), with centrality fraction `1/8` and cutoff `m₁ = 4`.

- **Thinning on the global grid** (`CompositeThinning`). A fresh mask of the whole thinned
  base `P_B` at block size `B₀` is a mask of the dense base at block size `B B₀`
  (`compMask`, `selectedCarrier_fullBase`), so a thinned sub-host is again a host of
  `NodeDuals` (`pieceBase_compMask`, `thinHost`). Its sources are the selected sources
  (`thinHost_sources`) and its outgoing volume averages to `U / B₀`
  (`thinHost_volume_average`). At scale one the base of `[lo, hi]` is all of `[lo, hi)`
  (`oneMask`, `pieceBase_one`), and a sub-host of length `L` has `L < B (κ + 2)`
  (`length_lt_pieceBase`).
- **The finder on a sub-host** (`SubFinder`). The first-event procedure of
  `jf:eligible-finder` on `[lo, hi]` with eligible starts `E`: correct with probability
  `1 - ε` when `U_t ≤ W` (`subFinder_correct`), and of expected cost
  `A_ε B^{θ/2} (ℓ W)^{1/4} (1 + log(B + 2))^c` when the thinned base has at most `W` addresses
  in the closed interval `[lo, hi]` (at most one more than the sub-host's base in `[lo, hi)`;
  the sampler checks this count publicly) (`subFinder_cost`, from `procs_cost_piece`;
  `procs_cost` is now derived from it).
- **Labels** (`SourceLabels`). FAIL, EMPTY, a pair with its claimed bridge, and END. A pair
  `[a, a']`, `[c, c']` is valid when its endpoints are ordered inside the host with `a`
  eligible, both windows are rank-minimal for `p_t`, the window `[a + 1, c')` has rank above
  `p_t` (consecutivity), and the window `[a, c' + 1)` has rank at most `p_{t+1}` exactly when
  the bridge is claimed. END is valid when its window is rank-minimal and `[a + 1, hi + 1)`
  has rank above `p_t`; EMPTY when there is no eligible source. Valid labels are sound
  (`svalid_sound`). The exact validity duals (`svalidDual`) are minimal-window and
  first-window checks of the families of `R_t` and `R_{t+1}`, combined by
  `Transfer.BoolDual.band` and `bnot`, with load `8544 C √span`; EMPTY uses the level-`t`
  dual of the host itself.
- **One allowance** (`OneGuess.oneGuess`, `js:one-guess`). Count-scale estimation at block
  sizes `2^i`, `i < ⌊log₂ κ⌋ + 14`, with the descending detectors of the thinned sub-hosts,
  answering NO without queries when the thinned sub-host has an empty base (`stageTrial`)
  (negative allowance `C_F (κ + W) / 2^i`, `C_F = 2^24`, errors at most
  `2^{-6} / (B (R + 1))`); EMPTY on a NO at block size one; after a stop at `2^i`, fresh
  isolation at block size `128 · 2^i`, the finder on the thinned sub-host, the successor
  (first minimal `I_{p_t}` window of the capped start-plus-one window) and the bridge.
  - `scale_cost_le`, `isolation_charge`, `oneGuess_load` (`js:one-guess-load`): on every
    input the raw load of the non-EMPTY labels is at most
    `K B^β (κ (κ + W))^{1/4} (1 + log(B + 2))^c h(s)`.
  - `oneGuess_empty_le`: EMPTY has probability at most `1 / (B (s + 1))` when `s ≥ 1` (the
    manuscript's false-EMPTY bound `C η_b / (s + 1)^a` with `a = 1`, which is all the
    sampler needs); `oneGuess_empty_charge`: hence the weighted false-EMPTY load of one
    allowance is at most `C A_W (1 + log(B + 2))^c / (s + 1)^γ`.
  - When `U_{t+1} ≤ W`: EMPTY has probability at least `1/2` when `s = 0`
    (`oneGuess_empty_mass`); the stopping scale lies in a window of twelve stages with
    probability at least `1/2` (`scale_window_ge`); after such a stop a valid label
    displaying a source of any designated set holding at least half of the sources has
    probability at least a constant (`isolation_mass_ge`, `oneGuess_source_mass`). This is the
    specialization of the manuscript's "any fixed central positive fraction of the ranks" used
    by the lifting: the ranks in `[s/8, 7s/8]` hold at least half of `s ≥ 4` sources
    (`SourceIsolation.card_le_two_mul_central`), and all sources are designated when `s < 4`.
- **The sampler** (`OneGuess.sampler`, `SourceSamplerBuild`, `js:sampler`). With probability
  `B^{-α}/2` the one-allowance sampler on the dense base of `[lo, hi]` (scale one, the same
  eligible starts, allowance `((t + 1)(t + 2) + 1) L`); otherwise allowance `2^j κ`,
  `j < ⌊log₂ B⌋ + ⌊log₂ ((t + 1)(t + 2))⌋ + 4`, with probability proportional to `2^{-j/4}`.
  The raw load is at most `X B^β √κ (1 + log(B + 2))^c h(s)` plus, at `s = 0`, the useful
  EMPTY mass times the load of the host dual; the useful mass is at least
  `c (κ / (κ + U_{t+1}))^{1/4}` (the first adequate allowance) and, when `s ≥ 1`, at least
  `c B^{-α}` (the dense branch). This gives both bounds of `SourceSampler`.
- **The paired induction.** `nodeDuals_of_levelOne`: `NodeDuals k t` at every level `t ≥ 1`
  whose successor rank is admissible, from `NodeDuals k 1` and the ladder through `R_t`
  (`Lifting.nonempty_nodeDuals_succ` with the sampler from the ladder through `R_{t+1}`).
  `rankLossInput_of_levelOne`, `jonesSqrtBound_of_levelOne`: with the level-`0` step, the
  rank-loss input and `JonesSqrtBound`, where the level-one dual may use the ladder through
  `R_1`.
- **From an unconditional level-one dual.** On the dense host at scale one, level-`0` rank loss
  is the existence of a level-one source (`levelLoss_zero_eq`), and the level-one dual of that
  host has load `O(√n)`: so `NodeDuals k 1` gives the level-`0` step (`levelZero_of_levelDual`).
  Hence `rankLossInput_of_levelDual`, `jonesSqrtBound_of_levelDual`, and
  `nodeDuals_of_levelDual`: the level duals at every needed level from `NodeDuals k 1` alone, the
  ladders coming from the rank-loss input.
- **Departures, same statement.** The sampler thins by masks of the whole thinned base (a
  global grid) instead of the sub-host's own base, so that thinned sub-hosts stay hosts of
  the level duals. The bridge of a pair is decided and validated with the family of
  `R_{t+1}` (the rank of `[a, c' + 1)`) instead of the derivative records and the cup-bridge
  rule; `R_{t+1}` is available at this point of the paired induction, since the ladder
  through `R_{t+1}` is built from `𝓘_t`. Labels carry no records or products, which the
  lifting does not use.
- **Checks** (`SourceSamplerChecks`). In `h_0 h_2 h_0 h_2` on `[0, 3]` the pair `[0, 1]`,
  `[1, 2]` is a valid nontarget pair, the same pair claiming a target is invalid, `[2, 3]`
  is a valid END and `[1, 2]` is not; in `h_0 h_2 h_4` the pair is a valid target; constants
  at small values.

## The first eligible-event dual

`Jones/LevelZeroEvents`, `LevelZeroTools`, `LevelZeroSampler`, `LevelZeroLaws`,
`LevelZeroAfter`, `LevelZeroBounds` and `LevelOne` prove the level-one bound the induction
uses (Lemma `ja:level-one` with `θ_1 = 1/4`, `δ_1 = 1/8` in place of `θ_1 = 0`, `δ_1 = 1/2`;
see the departures below) and Corollary `ja:initial-quotient` on its admissible range
`k + 2 ≥ 4` of `square-root-products-and-optimization.tex` (section `ja:base`), with
the search primitives of Lemma `ja:search`, on the hosts of `NodeDuals`. No product family is
used: the level-one dual queries letters only.

- **Level-zero sources** (`LevelZeroEvents`). The level-zero events of a host are the singleton
  hulls of its active letters (`mem_intervalEvents_zero`), so the sources at level zero are the
  eligible active letters (`sources_zero`, `sourceCount_zero`). With only identity letters
  between two active letters their product is the product of the two hooks (`hookProd_gap`), so
  the level-zero bridge is the Jones bridge relation of the two letters, rank at most
  `p_1 = k - 2` (`bridgeR`, `rankBridge_zero_iff`); `consecutive_zero`, `last_zero`. The
  outgoing span of an active letter is the distance to the next active letter of the host, or
  to its right end (`outSpan_zero_of_next`, `outSpan_zero_of_last`), and `U_1` is their sum
  (`sourceVolume_one_eq`).
- **Tools** (`LevelZeroTools`). An all-coordinates test on `m` coordinates has an exact dual of
  cost `16 √m` (`hasDual_allOn`); one query reads a letter (`readLetter`); the geometric
  successor windows return NONE, when a successor at distance `d` exists, with probability
  small enough to pay the root length of the whole remaining window
  (`successor_none_tail`).
- **The sampler** (`LevelZeroSampler`). Marked search on the public eligible list
  (`CappedQueryVerifiedSearch.search`) for a uniform eligible active pivot `i` (`pivot`; EMPTY
  on NONE), the geometric successor windows on `[i + 1, hi]` (`succ`), and the letters read by
  one query each: labels EMPTY, a pair `(i, j)` with its two letters (a target exactly when
  they satisfy `bridgeR`), END `i` with its letter, FAIL (`ZLabel`, `zsampler`, `zkind`).
  Validity (`zvalid`): EMPTY when no eligible letter is active; a pair when `lo ≤ i < j ≤ hi`,
  `i` is eligible, the letters are the displayed ones and every letter between is the
  identity; END when `lo ≤ i ≤ hi < N`, `i` is eligible, its letter is the displayed one and
  every later letter up to `hi` is the identity. Exact validity duals of load `16 √|E|`,
  `16 √(j - i + 1)`, `16 √(hi - i + 1)` (`hasDual_zvalid`); valid labels are sound
  (`zsound`); `zprep` is a `SourcePrep k 0`.
- **Laws and charges** (`LevelZeroLaws`, `LevelZeroAfter`, `LevelZeroBounds`). The pivot is
  uniform among the eligible active letters, NONE with probability at most
  `1/(6561 (s+1)^2)` when `s ≥ 1` and with certainty when `s = 0`, cost `4096 √(|E|/(s+1))`
  (`pivot_prob_some`, `pivot_prob_none_le`, `pivot_cost_le`). With a next active letter the
  successor is correct with probability at least `1 - 1/6561`, and its cost, the root length
  of a returned pair and its false NONE are `O(√(j - i))` (`succ_correct`,
  `succ_cost_of_next`, `succ_reward_of_next`, `succ_tail_of_next`). After an active pivot the
  cost and validity load are at most `2^27 √(d_i + 1)` (`afterCharge_le`). The useful mass is
  at least `1/4` (`zuseful_ge`; centrality fraction `1/8`, cutoff `m₁ = 4`) and the raw charge
  satisfies `D √(s + 1) ≤ 2^34 √(κ + U_1)` (`zcharge_le`; Cauchy–Schwarz over the pivots).
- **`ja:level-one`** (`LevelOne`). `levelZeroSampler : SourceSampler k 0 0 (1/2)` (`β = γ =
  1/4`, no logarithm; the second bound from `U_1 ≤ hi - lo < B (κ + 2)`), and the lifting at
  source level zero from the vacuous level duals of `𝓘_0` gives `nodeDuals_levelOne`:
  `NodeDuals k 1` with `θ_1 = 1/4`, `δ_1 = 1/8`.
- **Consequences.** On `k + 2 ≥ 4` strands (hypothesis `2 + k % 2 ≤ k`, the admissible range
  of `ja:initial-quotient`): `levelZeroStep` (the level-`0` rank-loss duals of cost `A √n`, by
  `levelZero_of_levelDual`) and `initialQuotient` (`Ladder k 1`: product families of `R_0` and
  `R_1 = J_{k+2}/I_{k-2}`). With no hypothesis: `rankLossInput`,
  `BlockTriangular.jonesSqrtBound`, the block triangular theorem for every configuration
  (`BlockTriangular.productSqrtBound`) and square-root families for every finite aperiodic
  monoid (`BlockTriangular.hasRootFamily`, `cor:aperiodic`).
- **Departures, same use.** The manuscript runs the Bellman recursion of `ja:level-one`
  directly, with a ZERO terminal for fewer than `M` eligible letters and a median of
  `a_0` samples, and obtains `θ_1 = 0`, `δ_1 = 1/2`. Here the level-zero sampler feeds the
  lifting of `jl:lifting` at source level zero: small counts are continued by splits and END
  (any rank is useful when `s < 4`), a single uniform pivot suffices for centrality, and the
  exponents are `θ_1 = 1/4`, `δ_1 = 1/8` (the factor `1/2` and `B^{1/4}` of the lifting).
  `NodeDuals` needs only `θ < 1/2` and `δ > 0`. Corollary `ja:initial-quotient` is obtained
  from the level-one dual on the dense host at scale one and the rank ladder, not by the
  cup factorization of `jg:cup-bridge`.
- **Checks** (`LevelOneChecks`). `h_0 h_2`, `h_0 h_4` are bridges and `h_0 h_1`, `h_0 h_0` are
  not (from the level-one events); in `h_0 h_2 h_0 h_2` a valid target pair, pairs invalid
  across a hook or with a wrong letter, EMPTY invalid; in `h_0 h_2 1` a valid and an invalid
  END, and EMPTY valid with no eligible start.

## Status of the Jones chain

Nothing in the chain from the event lemma to `JonesSqrtBound` remains open. The rank-loss
input `JonesRankLoss` is proved (`LevelOne.rankLossInput`) from the level-one duals
(`ja:level-one`, `nodeDuals_levelOne`), which also give the level-`0` step
(`ja:initial-quotient`); everything between is proved: the source sampler `js:sampler`, the
lifting `jl:lifting`, the capped eligible finder `jf:eligible-finder`, the transfer sampler
`jt:sampler-transfer`, the transfer `jt:transfer`, the bounded count `jt:bounded-count`, the
action `jt:action`, derivative-record recovery `lem:records`, and the rank ladder of
`jt:jones` with the rank-layer reconstruction (see the sections above). Auinger's generation
theorem `thm:auinger` is proved (`auingerGeneration`, `Jones/Auinger/Generation.lean`). With
the square-root family on the hook–identity alphabet of every Jones monoid
(`BlockTriangular.jonesSqrtBound`) it gives the upper bound of `cor:aperiodic`
(`BlockTriangular.hasRootFamily`) and the block triangular theorem for every configuration
(`BlockTriangular.productSqrtBound`), with no hypothesis.

## Verification

Verified on 2026-11-20 for the first eligible-event dual: `lake build MonoidProduct
MonoidProductChecks` and `python3 scripts/export-monoid.py --check-only` pass, and
`Jones/LevelZeroEvents`, `LevelZeroTools`, `LevelZeroSampler`, `LevelZeroLaws`,
`LevelZeroAfter`, `LevelZeroBounds`, `LevelOne` and `LevelOneChecks` build without warnings.
They add 78 exact axiom guards to `MonoidProductChecks.lean` (46 theorems, 16 definitions and 1
inductive type of the seven production modules, the two new continuation lemmas
`Lifting.kids_targets_split` and `kids_targets_last`, and 11 regression theorems and 2
regression definitions). All of them use only axioms among `propext`, `Classical.choice` and
`Quot.sound`; one (`ZLabel`) uses none. In particular `levelZeroSampler`, `nodeDuals_levelOne`,
`rankLossInput`, `BlockTriangular.jonesSqrtBound`, `BlockTriangular.productSqrtBound` and
`BlockTriangular.hasRootFamily` use exactly these three axioms.

Verified on 2026-11-20 for the source sampler: `lake build MonoidProduct
MonoidProductChecks` and `python3 scripts/export-monoid.py --check-only` pass, and
`Jones/CompositeThinning`, `SubFinder`, `SourceLabels`, `OneGuess`, `OneGuessScale`,
`OneGuessLoad`, `OneGuessWindow`, `OneGuessIsolation`, `SourceSamplerBuild` and
`SourceSamplerChecks` build without warnings. They add 134 exact axiom guards to
`MonoidProductChecks.lean` (59 theorems, 63 definitions and 1 instance of the nine
production modules, `EligibleFinding.procs_cost_piece` and the shared rank count of
`SourceIsolation`, and 11 regression theorems). All of them use only axioms among `propext`,
`Classical.choice` and `Quot.sound`; 15 use none. In particular
`sourceSampler_of_nodeDuals`, `nodeDuals_of_levelOne`, `rankLossInput_of_levelOne`,
`jonesSqrtBound_of_levelOne`, `nodeDuals_of_levelDual`, `rankLossInput_of_levelDual` and
`jonesSqrtBound_of_levelDual` use exactly these three axioms.

Verified on 2026-11-20 for the lifting: `lake build MonoidProduct
MonoidProductChecks` and `python3 scripts/export-monoid.py --check-only` pass, and
`Jones/LiftSampler`, `LiftGeometry`, `LiftNodes`, `Lifting` and `LiftingChecks`
build without warnings. They add 88 exact axiom guards to `MonoidProductChecks.lean`
(53 theorems and 18 definitions of the four production modules, and 14 regression
theorems and 3 regression definitions). All of them use only axioms among
`propext`, `Classical.choice` and `Quot.sound`; one uses none. In particular
`exists_liftedDual`, `nonempty_nodeDuals_succ`, `nodeDuals_of_samplers` and
`rankLossInput_of_samplers` use exactly these three axioms.

Verified on 2026-11-19 for the capped eligible finder: `lake build
MonoidProduct MonoidProductChecks` and `python3 scripts/export-monoid.py
--check-only` pass, and `Jones/FinderGeometry`, `FinderSteps`, `FinderCorrect`,
`FinderCost`, `FinderAssembly` and `FinderChecks` build without warnings. They
add 76 exact axiom guards to `MonoidProductChecks.lean` (41 theorems and 29
definitions of the five production modules, and 5 regression theorems and 1
regression definition). All of them use only axioms among `propext`,
`Classical.choice` and `Quot.sound`; two use none. In particular
`procs_correct`, `procs_cost`, `exists_transferSampler_of_nodeDuals` and
`rankLossInput_of_nodeDuals` use exactly these three axioms.

Verified on 2026-11-19 for the Jones sampler of the transfer: `lake build
MonoidProduct MonoidProductChecks` and `python3 scripts/export-monoid.py
--check-only` pass, and `Jones/DenseHost`, `DenseSampler`, `DenseSamplerLoad`,
`DenseSamplerMass`, `DenseSamplerLedger`, `SamplerTransfer` and
`SamplerTransferChecks` build without warnings. They add 91 exact axiom guards
to `MonoidProductChecks.lean` (40 theorems and 41 definitions of the six
production modules, and 9 regression theorems and 1 regression definition),
and two for `SamplerBudget.ellog_pow_le_rpow` and `exp_neg_div_eight_le`, now
public so that the new modules reuse them. All of them use only axioms among
`propext`, `Classical.choice` and `Quot.sound`; seven use none. In particular `exists_transferSampler`,
`densePrep_load`, `densePrep_valid_mass`, `densePrep_central_mass`,
`densePrep_pivot_mass` and `rankLossInput_of_samplerInputs` use exactly these
three axioms.

Verified on 2026-11-19 for the transfer through a rank-one ideal action: `lake
build MonoidProduct MonoidProductChecks` and `python3 scripts/export-monoid.py
--check-only` pass, and `Jones/TransferStep`, `TransferEvents`,
`TransferPotential`, `Transfer`, `RankTransfer` and `TransferChecks` build
without warnings. They add 73 exact axiom guards to `MonoidProductChecks.lean`
(44 theorems and 20 definitions of the five production modules, and 7
regression theorems and 2 regression definitions). All of them use only axioms
among `propext`, `Classical.choice` and `Quot.sound`; one uses none. In
particular `transfer_hasDual`, `transfer_action_hasDual` and
`rankLossInput_of_transfer` use exactly these three axioms. `LowerAction` gains
`Fintype` and `DecidableEq` instances for `PT Q` over a finite state set.

Verified on 2026-11-18 for the bounded number of ideal events: `lake build
MonoidProduct MonoidProductChecks` and `python3 scripts/export-monoid.py
--check-only` pass, and `Jones/MinimalCollect`, `CollectSearch`, `PieceAssembly`,
`BoundedCount` and `BoundedCountChecks` build without warnings. They add 35 exact
axiom guards to `MonoidProductChecks.lean` (15 theorems and 11 definitions of the
four production modules, and 7 regression theorems and 2 regression
definitions). All of them use only axioms among `propext`, `Classical.choice`
and `Quot.sound`.

Verified on 2026-11-18 for the partial-constant Jones action: `lake build
MonoidProduct MonoidProductChecks` and `python3 scripts/export-monoid.py
--check-only` pass, and `Jones/PatternTransport`, `RankReach`, `LowerAction` and
`LowerActionChecks` build without warnings. They add 40 exact axiom guards to
`MonoidProductChecks.lean` (26 theorems and 6 definitions of the production
modules, including the two pattern-reading lemmas of `LinkPatterns` that are now
public, and 8 regression theorems). All of them use only axioms among
`propext`, `Classical.choice` and `Quot.sound`; two use none. `eq_of_patterns`
now follows from `eq_of_cups_subset`; its statement and guard are unchanged.

Verified on 2026-11-18 for link patterns and the rank ladder: `lake build
MonoidProduct MonoidProductChecks` and `python3 scripts/export-monoid.py
--check-only` pass, and `Jones/LinkPatterns`, `CrossingReconstruction`,
`DualFamilies`, `RankLayers`, `RankLadder` and `RankLadderChecks` build without
warnings. They add 55 exact axiom guards to `MonoidProductChecks.lean` (25
theorems and 18 definitions of the five production modules, and 10 regression
theorems and 2 regression definitions). All of them use only axioms among
`propext`, `Classical.choice` and `Quot.sound`. In particular
`hasRootFamily_jones_three` and `jonesSqrtBound_of_jonesRankLoss` use exactly
these three axioms, the latter with no hypothesis besides `JonesRankLoss`.

Verified on 2026-11-18 for the marker embedding and Auinger's generation theorem:
`lake build MonoidProduct MonoidProductChecks` and `python3
scripts/export-monoid.py --check-only` pass, and `Jones/Labelled/Pad`,
`CableWalk`, `Cable`, `CableProduct`, `Jones/Auinger/Generation` and
`GenerationChecks` build without warnings. They add 69 exact axiom guards to
`MonoidProductChecks.lean` (51 theorems and 6 definitions of the five production
modules, and 11 regression theorems and 1 regression definition). All of them use
only axioms among `propext`, `Classical.choice` and `Quot.sound`; six use none.
In particular `auingerGeneration` and `productSqrtBound_of_jonesSqrtBound` use
exactly these three axioms and no hypothesis besides `JonesSqrtBound` for the
latter.

Verified on 2026-11-18 for Auinger's reset gadget and the wreath step: `lake
build MonoidProduct MonoidProductChecks` and `python3 scripts/export-monoid.py
--check-only` pass, and `Jones/Auinger/ResetGadget`, `WreathStep` and
`ResetGadgetChecks` build without warnings. They add 62 exact axiom guards to
`MonoidProductChecks.lean` (41 theorems and 6 definitions of the two production
modules, and 15 regression theorems). All of them use only axioms among
`propext`, `Classical.choice` and `Quot.sound`; three use none.

Verified on 2026-11-17 for the labelled Jones monoids: `lake build MonoidProduct
MonoidProductChecks` and `python3 scripts/export-monoid.py --check-only` pass,
and `Jones/Labelled/Walk`, `Basic`, `Stack`, `Monoid` and `Checks` build without
warnings. They add 52 exact axiom guards to `MonoidProductChecks.lean` (36
theorems and 3 definitions of the four production modules, and 13 regression
theorems). All of them use only axioms among `propext`, `Classical.choice` and
`Quot.sound`; fourteen use none.

Verified on 2026-11-17 for the rotation and the cascade induction of Auinger's
theorem: `lake build MonoidProduct MonoidProductChecks` and `python3
scripts/export-monoid.py --check-only` pass, and `Jones/Rotation`,
`KrohnRhodes/ResetWreath`, `Jones/Auinger/Cascade` and their regression modules
`Jones/RotationChecks`, `KrohnRhodes/ResetWreathChecks` and
`Jones/Auinger/CascadeChecks` build without warnings. They add 80 exact axiom
guards to `MonoidProductChecks.lean` (60 theorems and 4 definitions of the three
production modules, and 16 regression theorems). All of them use only axioms
among `propext`, `Classical.choice` and `Quot.sound`; ten use none.

Verified on 2026-11-16 for the exact-certificate induction: `lake build
MonoidProduct MonoidProductChecks` and `python3 scripts/export-monoid.py
--check-only` pass, and `Jones/CertificateAssembly`, `CertificatePotential`,
`CertificateInduction` and `CertificateChecks` build without warnings. They add
16 exact axiom guards to `MonoidProductChecks.lean` (12 theorems of the three
production modules and 4 regression theorems), each depending on exactly
`propext`, `Classical.choice` and `Quot.sound`.

Verified on 2026-11-16 for the threshold detectors: `lake build MonoidProduct
MonoidProductChecks` and `python3 scripts/export-monoid.py --check-only` pass,
and `Jones/ThresholdDetector`, `SourceDetector` and `DetectorChecks` build
without warnings. They add 25 exact axiom guards to `MonoidProductChecks.lean`
(21 theorems of the two production modules and 4 regression theorems), each
depending on exactly `propext`, `Classical.choice` and `Quot.sound`.

Verified on 2026-11-16 for the source-sampler ledger: `lake build MonoidProduct
MonoidProductChecks` and `python3 scripts/export-monoid.py --check-only` pass,
and `Jones/ThresholdCascade`, `MaskChernoff`, `ScaleEstimation`, `SamplerBudget`
and `SamplerChecks` build without warnings. They add 71 exact axiom guards to
`MonoidProductChecks.lean` (61 theorems of the four production modules and 10
regression theorems). Each depends on exactly `propext`, `Classical.choice` and
`Quot.sound`, except the regression `SamplerChecks.stage_order`, which depends
only on `propext`.

Verified on 2026-11-16 for the continuation modules: `lake build MonoidProduct
MonoidProductChecks` and `python3 scripts/export-monoid.py --check-only` pass,
and `Jones/Volumes`, `SplitCounts`, `Continuation` and `ContinuationChecks`
build without warnings. They add 80 exact axiom guards to
`MonoidProductChecks.lean` (67 theorems of the three production modules and
13 regression theorems), each depending on exactly `propext`,
`Classical.choice` and `Quot.sound`.

Verified on 2026-11-16 for the derivative-record modules: `lake build
MonoidProduct MonoidProductChecks` and `python3 scripts/export-monoid.py
--check-only` pass, and `Jones/EventRecords`, `EventRecordsHook`,
`InitialQuotient`, `RecordRecovery` and `RecordsChecks` build without warnings.
They add 35 exact axiom guards to `MonoidProductChecks.lean` (24 theorems and
instances of the four production modules, the definitions `initialFamily` and
`Ladder.ofUpper`, and 9 regression theorems), each depending on a subset of
`propext`, `Classical.choice` and `Quot.sound`.

Verified on 2026-11-16 for the inflation-product, hook-generation and
aperiodicity modules: `lake build MonoidProduct MonoidProductChecks` and
`python3 scripts/export-monoid.py --check-only` pass, and `Jones/InflationProduct`,
`Flip`, `HookGeneration`, `Aperiodic` and `HookGenerationChecks` build without
warnings. They add 37 exact axiom guards to `MonoidProductChecks.lean` (26 theorems
of the four production modules and the 11 regression theorems), each depending on
exactly `propext`, `Classical.choice` and `Quot.sound`. The earlier verification
below is unchanged.

Verified on 2026-11-08 with the repository's pinned Lean 4.35.0-rc2:

- `lake build MonoidProduct.Jones.RankExactChecks`: passed (9021 jobs).
- `lake build MonoidProduct.Jones.CupDerivativeChecks`: passed (3110 jobs).
- `LEAN_NUM_THREADS=1 lake build`: passed (10018 jobs), including all thirty-five
  foundation exports, 266 permanent Jones axiom guards, 118 regression
  examples, and four named loop-erasure, idempotence, and strict-rank-loss
  regression theorems.
  Existing dependency warnings were replayed; the final integrated Jones
  modules and checks introduce no warnings.
- `python3 scripts/export-monoid.py --check-only`: passed on a 932-module
  snapshot. All thirty-five Jones production modules and ten Jones check
  modules in that snapshot are included in the root build.
- `git diff --check`: passed.
- Eighty-six Jones guards are in `MonoidProductChecks.lean`; the imported
  stacking, matching, planarity, associativity, quotient-finder, rank,
  cup-structure, last/validity, rank-exact, and derivative checks contribute
  another 180. Every guard checks the declaration's exact axiom set. Of the
  266 declarations, 254 use `propext`, `Classical.choice`, and `Quot.sound`;
  nine use only `propext` and `Quot.sound`; one uses only `propext`; and two
  use no axioms, including `boundary_connectivity_iff`. No proof placeholders
  or new axiom declarations occur in the forty-five integrated Jones source/
  check files. Separate audits of all 42 public rank declarations, all 33
  cup-structure declarations, and all 82 local cup-derivative declarations
  also found only permitted standard axioms. Two cup-index definitions are
  axiom-free.

Regression coverage includes overlap weights and pivot deletion, empty bases
and boundaries, the invalid `s≤K` inequality, vertical and rank-zero diagrams,
internal stack loops and unique partners, same-block source isolation,
all-output verification charges, sparse first/last active search, crossing
candidates, endpoint coverage, interval restriction, and initial admissibility.
The monoid regressions check the actual associative and unit instances,
the empty word, concatenated products, width-two cup idempotence, and every
positive power of that diagram. The quotient regressions cover zero-divisor
cache multiplication, overlapping minimal intervals, the canonical first pair,
singleton zero, empty/reversed windows, and full-word-to-block oracle use.
The new rank regressions add strict loss from two rank-two factors to rank
zero, exact quotient collapse/separation, and properness edge cases. The
cup-structure regressions add exact and impossible ranks, adjacent hooks and
idempotence, parity-controlled empty ideals, canonical quotient-zero laws,
and the width-zero trivial quotient. The last/validity regressions cover
last overlapping intervals, false and malformed labels, exact endpoint
reads, generic Rees lift semantics, and the depth-one error bound. Hook
generation and aperiodicity are proved (see above); a Jones quantum query bound
remains unproved.
The exact-validity regressions check concrete quotient lifts, actual rank
minimality, zero-span duals, and conditional original-diagram label duals.
The derivative regressions cover insertion/removal on the empty strip,
asymmetric cups, coincident and both adjacent/separated bridge orientations,
nonzero shifted indices, rank preservation/loss, and neighboring-hook
absorption. General inflation multiplication and arbitrary-word
factorization are proved in `Jones/InflationProduct`; their regressions are in
`Jones/HookGenerationChecks.lean`.
