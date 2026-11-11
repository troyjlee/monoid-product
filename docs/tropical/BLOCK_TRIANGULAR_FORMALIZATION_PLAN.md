# Block triangular max-plus products formalization plan

Status: planned, 11 November 2026. This document specifies new work; it does
not report a formalization of the block theorem.

The target is the standalone `MonoidProduct` project. The mathematical source
is `/Users/troylee/TEX/POSET/miklos/square-root-products-and-optimization.tex`,
especially `main:statement`, `main:block-product`, and Parts III–IV.
The inspected source has SHA-256
`926d3bcbeffba8232e417e8c7cb7a20db3cee1be302628b388a3bbd79d9e6b17`.
Use its stable LaTeX labels rather than section numbers. The checkout was
inspected at HEAD `2132727`, including its existing uncommitted developments.
Lean and Mathlib are pinned to `v4.35.0-rc2`; keep the current dependency pins.

## 1. Target and scope

Fix a positive number of blocks, positive block dimensions, and a finite
aperiodic monoid of Boolean matrices for each diagonal block. Boolean entries
are represented in max-plus arithmetic by zero and minus infinity. Strictly
upper blocks have arbitrary entries in `Trop = WithBot ℝ`; lower blocks are
minus infinity. Diagonal blocks need not be triangular internally.

Prove that the exact full product of a word of length `n` has bounded-error
quantum query complexity at most `C * Real.sqrt n`, where `C` depends only
on the fixed dimensions and diagonal monoids. A query returns one complete
input matrix. The same coefficient must work for every finite numerical
alphabet, independently of its cardinality, values, and precision.

The quantifier order is essential:

```text
for every fixed structural configuration cfg,
  there exists C >= 0,
    for every finite record alphabet S, every letter map into cfg,
    and every n,
      there exists an attained native query count q
      computing the full product with error <= 1/3,
      with q <= C * sqrt(n).
```

Use the existing physical `QueryCounts` model and a `HasDualOn` or
`HasDual` intermediate theorem. Include a zero-query empty-word theorem;
absorb the extraction theorem's additive constant only for positive lengths.
An output is the full matrix, with exact entries on a successful run.

The primary deliverable is the product theorem. Compressed optimal-path
witnesses and the Part V applications are follow-on milestones. A uniform
exponential coefficient for the scalar-diagonal unitriangular specialization
is useful but is not needed to finish the fixed-structure block theorem.
No polynomial dependence on structural size, arbitrary weighted diagonal
blocks, or gate-complexity theorem is part of this target.

## 2. Existing results and genuine prerequisites

Paths in this table are relative to `MonoidProduct/`, unless otherwise noted.

| Existing source | What can be reused | What it does not yet establish |
| --- | --- | --- |
| `Tropical/Defs.lean`, `LinProd.lean`, `Path.lean` | `Trop`, `TMat`, `tmul`, `tone`, associativity, `linProd`, and `linProd_eq_sup_tpathAll` for arbitrary matrices | Block-layer monotonicity and the block-specific path decomposition |
| `Aperiodic/Defs.lean`, `Ideals.lean` | `IsAperiodicMonoid`, interval products, principal ideals, sandwich identities | A general logarithm-free square-root product bound |
| `Aperiodic/CubeRoot/Green.lean`, `PrincipalFactor.lean` | `REq`, `LEq`, regular classes, stability, `isRegularClass_of_mul_mem`, and `PrincipalFactor.eq_of_rEq_of_lEq` | The new whole-interval hull construction and numerical reduction |
| `Stock/ColoredRecursion.lean`, `ColoredQuantumUpperBound.lean` | Unconditional `hasDual_CIP_sqrt` and native `CIP_queryCounts` on ordinary records | Colored inversion on hidden atoms with input-dependent access profiles |
| `Stock/StochasticWeights.lean`, `StochasticContinuation.lean` | Reciprocal-weight inequalities and scalar continuation estimates | The new exact-history and source geometry hypotheses |
| `Stock/Chan*.lean`, `OptimizationRoot.lean` | Budgeted randomized optimization, record counts, error coupling, and the completed stock theorem | A ready-made optimizer for arbitrary hidden-atom objectives |
| `Tropical/PurePaths.lean`, `AdjacentSaturation.lean`, `NeighborPotential.lean` | Pure-path intersection, conditional scalar saturation identities, and neighbor-load inequalities | Weighted tail switching, complete hidden OR, or the unitriangular square-root theorem |
| `Tropical/ExponentialCoefficient.lean`, `BatchedCoefficient.lean` | Numerical recurrence and enumeration estimates | A query construction satisfying the recurrence |
| `Jones/` | Concrete diagram monoid, rank quotients, derivative foundations, and conditional physical finders | The complete Jones query bound or the general finite-aperiodic square-root theorem |
| QQC `Promise/HasDual`, `Adaptive`, `ComposeShared`, `Quantum/UniformHasDual` | Promise-domain factors, exact descriptor composition, shared-query composition, and alphabet-uniform native extraction | All inputwise-profile and randomized-history variants required below |
| `Infix/Purification.lean`, `Dyck/FixedHeight/PointwisePurification.lean`, `Jones/SamplerPurification.lean` | Finite PSD purification with pointwise loads and explicit validity mass | Automatically verified implementations of the new locators |

The status records are
[the Jones report](../jones/FORMALIZATION_STATUS.md),
[the stock report](../stock-root/FORMALIZATION_STATUS.md), and
[the tropical report](EXPONENTIAL_WIDTH_STATUS.md).
The first and third explicitly leave the relevant square-root theorems open.
The older general aperiodic bound retains logarithmic factors in `n` and
cannot supply the diagonal square-root routine needed here.

Accordingly, first prove a block theorem with an explicit
`DiagonalRootFamily` hypothesis. This is an intermediate theorem, not the
final theorem. Discharge that hypothesis independently before exporting an
unconditional result.

The manuscript obtains the finite-aperiodic prerequisite through Jones
monoids and Auinger's generation theorem. No Auinger declaration was found
in the inspected project. A literal formalization of that route must prove,
or import an actually proved version of, the division/generation theorem as
well as complete the Jones query construction. A literature citation cannot
be turned into an axiom under this project's policy. An independent direct
proof for the finite diagonal monoids is an alternative prerequisite project,
not an assumption that this plan treats as already solved.

## 3. Representations and interfaces

### Matrix and diagonal data

Reuse the existing tropical arithmetic. Store matrices as `TMat d`, where
`d` is the total dimension, with an explicit equivalence between `Fin d`
and the disjoint union of the block state sets. Define a block-index map and
prove product closure and the diagonal projection homomorphism.

Represent each diagonal monoid either as a finite subtype of actual Boolean
matrices or by a faithful finite representation whose inverse on its image
is known. A queried matrix must determine its diagonal labels by free table
lookup. Do not give the algorithm an extra oracle for abstract labels.

Use the product monoid `D = ∏ r, D_r` for Green classes. A finite path has
nondecreasing block indices, at most `k-1` strict block changes, and weight
equal to the sum of the entries used at those changes. Ordinary state indices
may increase or decrease within a block. In particular, do not reuse the
unitriangular monotone-state path theorem as a block-path theorem.

A finite input alphabet gives a finite set of possible outputs for each
length, even though `Trop` itself is infinite. Use the existing arbitrary
decidable-output extraction theorem; use finite-range encodings only where a
particular intermediate API needs them. Do not assume `Fintype ℝ` or add a
coefficient depending on output-range cardinality.

### Pointwise factors and exact histories

Introduce a small reusable interface for a *single* physical factorization
with both loads bounded by a profile `T : X → ℝ`. Its filtered identity must
hold for every pair in the specified finite promise domain. It is stronger
than separately asserting a differently chosen dual on each input.

All factors retain the original `read : X → Fin n → S`. Compose exact
answers on their shared-history fibers. Retain transcripts while telescoping
their Gram differences, then apply output-disagreement masking once at the
appropriate composition boundary. Different transcripts with equal final
outputs must contribute zero to the final output factorization.

Prove the randomized-history expected-profile version as a finite orthogonal
sum over public seeds. A pointwise factor profile is not an input-dependent
running-time bound, and an exact factor call is not a zero-error query oracle.
Reuse existing purification only when its validity and load premises have
actually been constructed.

### Hidden atoms

Separate semantic partition data from query access. An input determines an
ordered partition, but access is by a public physical coordinate, not by a
hidden ordinal or a free query to the atom count.

The basic interface supplies canonical endpoints and payload of the atom
containing a point, with profile `c * sqrt(atomMass)`. The strong interface
also supplies first/last center scans in a public window of length at most
`R`, restricted to atoms of mass at most `2R`, with cost `K*c*sqrt(R)`.
Record validation requirements separately when a construction needs them.

Specify:

- positive masses, exact total host mass, endpoint ownership, and sentinels;
- original physical query filters, which may have overlapping supports;
- restrictions to whole atoms with exact shared boundary context;
- preservation of the original source map under restriction;
- clipping a window without changing its nominal scale or size cap;
- free known identity padding and a fixed coordinate refinement.

Use the project's zero-based, half-open convention, with a proved conversion
from the manuscript's right-closed convention. Integer ticks after fixed
refinement give a well-founded host-size induction; convert ticks to real
mass explicitly in cost bounds. Any further rational-coordinate access must
have a proved rounding rule preserving the containing atom.

The strong scanner is a substantive additional hypothesis. It does not follow
merely from a pointwise containing-atom locator.

## 4. Milestones and acceptance conditions

Names below are proposed module and declaration names, not existing APIs.

### M0 — Block algebra and the exact target

Suggested files: `Tropical/Block/Defs.lean`, `Paths.lean`,
`AlgebraChecks.lean`.

Construct the block monoid, Boolean diagonal embedding, projection to `D`,
and full-product function. Prove the general path formula, the block-change
bound, zero weight within blocks, and exact treatment of missing paths.
Recover ordinary unitriangular matrices when all blocks are scalar identities.

**Acceptance:** literal finite examples agree with matrix multiplication;
one-block products agree with the diagonal monoid; no state-order restriction
has been imposed within a block. The target coefficient's allowed dependencies
are explicit before any query proof begins.

### M1 — Exact physical composition and the source interface

Suggested files: `Quantum/Profile.lean`, `Quantum/ExactHistory.lean`,
`Tropical/HiddenAtoms/Interface.lean`.

Prove the profile versions of exact-history composition, promise restriction,
finite public-randomness mixing, shared-query substitution, and final-output
masking. State `DiagonalRootFamily D A` as a uniform full-product dual family
for finite physical letter alphabets, and derive window and promise variants
without inserting a new product oracle.

**Acceptance:** one shared factor family bounds both loads; the full output,
rather than its transcript, satisfies the all-pairs identity; physical
overlap is allowed. Instantiate the source interface for ordinary unit atoms.
No new axiom, proof placeholder, or unconditional inhabitant of an unproved
interface is introduced.

### M2 — Hidden OR, colored inversion, and exact optimization

Suggested files under `Tropical/HiddenAtoms/`:
`Erasure.lean`, `NeighborOR.lean`, `ColoredInversion.lean`,
`Optimization.lean`, `TwoStream.lean`.

Formalize `adv:reciprocal`, `adv:erasure`, `hid:neighbor-or`,
`hid:cip`, `hid:twostream`, and `opt:chan`.

1. Specialize the existing stochastic inequalities to exact moments.
2. Construct the recursive Gram/factor witness with budget
   `a*sqrt(L) - b*Phi/L`; prove primary and auxiliary expected charges.
3. Instantiate neighbor OR with `Phi = ∑ d_i^(3/2)`, testing the pivot's
   incident edges and deleting no untested edge. A larger neighbor is charged
   its own mass.
4. Generalize compatible-prefix geometry and guarded band erasure to weighted
   atoms, including exact prefix finding and the weighted potential loss.
5. Adapt the existing capped Chan optimizer to whole-atom children obtained
   by physical cuts and removal of cut atoms. Prove the crossing decomposition,
   strict-record expectation, first-error bound, and literal global query cap.
6. Prove the two-stream threshold encoding with blue before red at each source
   atom, including negative thresholds and finite-path existence.

The positive child in reciprocal composition must be selected before the
auxiliary randomness. Missing values require a finite-path test rather than
arithmetic with an invalid finite threshold.

**Acceptance:** `O(c*sqrt(L))` clean bounds and the optimizer's actual native
query cap; unit atoms recover the existing colored-inversion theorem.
Unknown atom boundaries and costs have not been replaced by free array access.

### M3 — Hidden unitriangular products

Suggested files: extend `Tropical/PurePaths.lean`; add
`Tropical/PureSwitching.lean`, `DyadicSaturation.lean`, and
`HiddenAtoms/Unitriangular.lean`.

Complete `hid:unitriangular` using M1–M2 and the existing partial tropical
lemmas. The remaining obligations are:

- weighted tail swapping and anti-Monge for pure paths, with missing entries
  and diagonal endpoints handled explicitly;
- widest switching, contextual deletion, and the adjacent-block reduction;
- a fixed original dyadic tree, intrinsic saturated hulls, hull-free gaps,
  canonical payloads, and paid containing/capped-center access;
- the pure width induction, with width two as an extremum and width three
  as two ordered streams;
- fixed-arity optimization for the top entry, and joint numerical full output;
- reduction of arbitrary unitriangular letters to finitely many increasing
  state paths.

Follow the newer manuscript's numerical-output route: full canonical
attaining paths are not needed inside this induction. Recover witnesses
separately after the product theorem. Ordinary scalar-diagonal products are
the first unconditional square-root product endpoint from this milestone.

**Acceptance:** the theorem works with the strong hidden-atom interface on
original physical filters. Anti-Monge is used only for pure letters; arbitrary
skip edges are handled by state-path expansion. If the exponential-width
corollary is also exported, derive its recurrence from these constructions,
including normalization of the scanner coefficients, before applying the
existing numerical recurrence lemmas.

### M4 — Green-class algebra and endpoint products

Suggested file: `Tropical/Block/Green.lean`.

Reuse the existing Green and principal-factor development to prove
`alg:green` and `alg:gap-product`. Index classes by actual principal ideals
where possible. Define the endpoint lookup table and prove that a nonempty
product staying in a single class is determined by the first factor's
R-class and the last factor's L-class.

Prove that a class is regular exactly when some product of two members stays
in it. Establish a well-founded induction measure, such as the number of
classes strictly above the current class.

**Acceptance:** the endpoint formula assumes and uses survival in the class.
It does not assert that a regular class is closed under multiplication.
Empty gaps use the identity rather than a fabricated class-table entry.

### M5 — Physical diagonal hulls and canonical macroletters

Suggested files under `Tropical/Block/`:
`DyadicHulls.lean`, `HullGapAccess.lean`, `AtomAccess.lean`,
`Nonregular.lean`.

Work conditionally on `DiagonalRootFamily D A_D` and full weighted-product
families for strictly higher classes. Prove `alg:hull-gap`,
`alg:atom-access`, and `alg:nonregular`.

Construct intrinsic dyadic hulls, allowing saturated leaves. Prove
disjointness, coverage, dyadic-cover square-root summability, and the exact
first/last whole-hull and capped-midpoint searches. Hull-free intervals are
evaluated through their higher-class cover tiles; their own total product
need not be in a higher class.

Prepare the last hull and final tail once. Construct midpoint delimiters and
macroletter payloads, prove that each macroletter's diagonal is in the
current class, and bound its physical support by a constant times its mass.
Prove both the containing locator and capped-center scanner, with inherited
boundary data. Nonregular classes must have exactly one intrinsic hull and
terminate using higher-class calls.

**Acceptance:** every call to a promised higher-class product is preceded by
a diagonal-class check in the exact history. A non-dyadic window is never
treated as containing a whole hull merely because its own product saturates.
One-hull, saturated-leaf, boundary, and final-tail cases are proved.

### M6 — Fixed-neighborhood access by mass inflation

Suggested file: `Tropical/HiddenAtoms/Neighborhood.lean`.

Prove `mass:inflation` as an independent access theorem. For radius `h`,
with global endpoint padding, define

```text
y_i = sum_{s=-h}^{h} x_{i+s}
d'_i = y_i - y_{i-1} = sum_{s=-h}^{h} d_{i+s}
L <= sum_i d'_i <= (2h+1)*L.
```

Prove the neighborhood payload charge, paid root endpoint preparation, capped
neighbor primitive, doubled-scale containing locator, and first/last derived
center scans. The initial lookup at `q/(2h+1)`, and the scanner's two anchors,
need their own completeness and endpoint proofs.

**Acceptance:** `O_h(c*sqrt(d'_i))` lookup profiles and
`O_h(c*sqrt(R))` scan costs, with no call to an irrelevant oversized
neighbor's payload. Global padding and the original source map survive
restriction. The physical implementation uses known endpoints and bounded
relative neighbor steps, never an oracle for absolute macroindices.

This and M1 are early proof-risk checkpoints: the cost inequalities alone do
not establish implementable source access.

### M7 — Finite local stream reduction

Suggested file: `Tropical/Block/StreamReduction.lean`.

Formalize `alg:stream-reduction` first as an exact algebraic equality on a
visible list of macroletters. Enumerate the bounded number of block jumps,
ordinary endpoint states, class labels, consecutive-selection clusters, and
prefix/suffix flags. Prove both directions between paths and valid selections.

For cluster lengths `ell_r`, use
`sigma_r = sum of earlier cluster lengths` and `j_r = i_r - sigma_r`.
Prove that a nonempty gap between clusters is equivalent to strict order of
the shifted indices. Use integer arithmetic or explicit lower bounds before
natural-number subtraction. Prove that each stream needs only a fixed-radius
neighborhood and known sentinels.

**Acceptance:** pattern count and neighborhood radius depend only on the
fixed configuration, not on word length or numerical values. Adjacent selected
letters impose identity evolution; a one-letter gap imposes both endpoint
labels on the same letter. Combine M6 and M3 only after these semantics are
proved, thereby giving a paid implementation on hidden macroletters.

### M8 — Conditional block theorem and native extraction

Suggested files: `Tropical/Block/Induction.lean`, `RootQuery.lean`.

Assemble M0–M7 with the explicit diagonal-root hypothesis. For each J-class
derive a coefficient of the form

```text
C_J <= K_cfg * (1 + P_cfg * T_k) * (A_D + C_above_J).
```

Here `P_cfg` counts the fixed stream patterns and output entries,
`T_k` bounds the required hidden ordered-selection routines, and
`C_above_J` is the maximum of one and the already constructed higher-class
coefficients, including the case where there are no higher classes. Resolve the
finite class induction using the measure from M4. Charge initial class and
boundary preparation, mass inflation, every pattern, and joint output.

Proposed intermediate endpoints in namespace `MonoidProduct.BlockTriangular`:

- `hasDual_product_sqrt_of_diagonalRoot`;
- `product_queryCounts_of_diagonalRoot`;
- `product_qQuery_sqrt_of_diagonalRoot`.

**Acceptance:** no hidden-product, local-stream, or scanner premise remains
except the declared diagonal prerequisite. The attained query theorem has a
literal cap and whole-output success probability. Constants are fixed before
the alphabet and length are quantified. The induction adds no length-dependent
logarithm.

### M9 — Discharge the diagonal prerequisite

Complete an independent square-root full-product theorem for the fixed finite
aperiodic monoid `D`. If following the manuscript, finish the open Jones
development, its native/dual endpoint, the formal algebraic generation theorem,
and closure under finite products, submonoids, and quotients. Reuse existing
division machinery where its oracle and output conventions match.

Construct `DiagonalRootFamily D A_D` on the actual matrix-query filters by
free diagonal projection and physical source simulation. A coefficient may
depend on the fixed diagonal monoid and its representation.

**Acceptance:** export unconditional `hasDual_product_sqrt`,
`product_queryCounts`, and `product_qQuery_sqrt`, plus the Big-O wrapper.
No hypothesis assumes the conclusion, an unconstructed oracle family, or a
literature theorem. The block theorem is not used to establish the diagonal
prerequisite on which its own proof depends.

## 5. Execution order and useful intermediate endpoints

Start with M0 and M4, which reuse substantial existing algebra, and M1's
precise factor/source contracts. Establish M6's geometry early against those
contracts. M2–M3 complete the numerical prerequisite; M5 builds the concrete
diagonal-controlled access. M7 has an algebraic portion independent of the
query constructions. M8 joins the results.

M9 is a separate substantial prerequisite, not a final routine cleanup.
It can be advanced independently of the new numerical and block arguments.
Keep its outstanding obligations in the existing Jones status record.

The useful release boundaries are:

1. Block path semantics and the finite local stream identity.
2. Proved hidden-atom access, neighborhood closure, and numerical primitives.
3. Unconditional scalar-diagonal unitriangular square-root products.
4. The general block theorem conditional only on the diagonal root family.
5. The unconditional general theorem after M9.

Record the exact status at each boundary. Constructing a structure whose
fields contain the desired bound does not complete the bound.

An additional early instance can use the already proved fixed-height
partial-translation product bound in `Dyck/FixedHeight/RootQuery.lean`
(`FixedHeight.exists_nativeProduct_exp_cubic`). After constructing its
faithful Boolean representation and the required physical dual adapter, it
can discharge the diagonal hypothesis for that specific family before the
general Jones prerequisite is finished. The adapter and representation are
still obligations; the native endpoint alone is not the hidden-source contract.

## 6. Validation and integration

For each milestone, add mathematical regressions that target its boundary
conditions. Essential cases are:

- zero and one input letter, one block, identity words, and all-missing paths;
- a Boolean diagonal transition that moves downward in ordinary state index;
- a regular-class product that falls into a lower class;
- empty, singleton, and nonempty gaps, adjacent selected clusters, and endpoints;
- saturated leaves, a window cutting a larger hull, and the final hull/tail;
- highly unequal neighboring masses, a huge excluded neighbor, exact cut
  coordinates, clipped windows with unchanged caps, and radius zero;
- arbitrary skip edges that violate pure anti-Monge;
- negative numerical thresholds, absent finite paths, and tied optima;
- several finite value alphabets with one unchanged structural coefficient.

Include deterministic finite examples and theorem-level regressions.
Keep computable examples axiom-auditable; do not use an evaluation mechanism
that adds an axiom outside the repository's permitted set.

Build affected modules as they land, then run the integration checks:

```sh
LEAN_NUM_THREADS=1 lake build
python3 scripts/export-monoid.py --check-only
git diff --check
```

Add the completed production imports to `MonoidProduct.lean`. Add headline
theorems to `MonoidProductChecks.lean` with guarded `#print axioms`, allowing
only `propext`, `Classical.choice`, and `Quot.sound`. Inspect theorem
hypotheses as well as axiom output: a conditional theorem can be sorry-free
while still assuming the missing mathematical step.

For each implemented result update
`docs/monoid-product/PAPER_CORRESPONDENCE.md` with its source label,
declaration, hypotheses, coefficient dependencies, and scope. Maintain a
separate block formalization status alongside this plan and update
`CHANGELOG.md` when code milestones land. Preserve the existing tropical,
stock, and Jones APIs. Work in project source files; do not patch installed
dependencies under `.lake/packages`.

Completion means that the unconditional native endpoint builds under the
current pins, its statement matches the full-record alphabet-uniform theorem,
its dependency chain has no unproved theorem premises, and the project checks
pass.

## 7. Follow-on witnesses and applications

After the product endpoint, prove `app:witness`: return only the at most
`k-1` strict block transitions of an attaining path. Split physical intervals,
select an attaining midpoint state from exact subproducts, and recurse only
on pieces containing a strict block change. Prove the total square-root
charge and use exact-history composition. Do not promise an explicit list of
all intermediate states.

Then add separate reductions, each with original-query simulation and witness
semantics:

- `app:automata-theorem` and `app:automata-gaps`: bounded scored transitions
  and aperiodic constraints on gaps;
- `app:factor-theorem`: longest accepted factor with endpoints, using the
  position-dependent reward encoding and its one-letter case;
- `app:repair`: minimum-cost bounded substitution repair;
- `app:trade-theorem`: bounded trading with fixed waiting periods.

Use the existing position-dependent oracle machinery for rewards involving
the index. These applications preserve fixed structural parameters and
uniformity in the numerical alphabet. They are not prerequisites for the
main block theorem.

