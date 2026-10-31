# Paper correspondence

Part of the [MonoidProduct guide](README.md).

This record compares the Lean statements of the MonoidProduct library with
the results of *The quantum query complexity of the semigroup product
problem* (Troy Lee and Miklos Santha). For each paper result it lists the
corresponding Lean declaration, its source file, and any difference in
hypotheses, constants or scope.

<!-- Paper link: add the arXiv URL or DOI of the paper once available. -->

Paper results are cited by their numbers in the version of the paper
accompanying this release, with the LaTeX label from the paper's source in
parentheses in the first column (the labels are stable across revisions;
the numbers may not be). "(text)" marks a claim made in the running text.
Declarations are fully qualified. File paths are
relative to the repository root, except that a path beginning with
`QuantumQueryComplexity/` refers to the
[QuantumQueryComplexity](https://github.com/troyjlee/quantum-query-complexity)
dependency, which provides the general adversary, duality and composition
machinery.

Lean checks the encoded statements and proofs; comparing those statements
and definitions with the paper also requires mathematical interpretation.

## Conventions

- **Problem.** `Prod_{M,G,n}` is `fun x : Fin n → σ => wordProd letter x`
  (written `∏ i, m (x i)` in the commutative files) for a letter map
  `letter : σ → M` from a finite type `σ`; the paper's alphabet `G` is the
  image of `letter`, and the full alphabet is `letter = id`. Products of
  nonempty words in a semigroup are `semigroupProd n : (Fin (n + 1) → S) → S`.
- **Product breadth.** `MonoidProduct.IsBreadthBound letter b` says that
  every word has a product core of at most `b` positions, and
  `MonoidProduct.breadth letter` is the least such `b` (the paper's
  `β_G(M)`, Eq. (1)). It is `0` when no bound exists, so theorems
  about monoids that may have infinite breadth take a bound `b` as a
  hypothesis.
- **Strong certificates.** For `f : Finset U → O`, the paper's `b_f(U)`
  (Eq. (33)) is `MonoidProduct.Certificates.strongCertificateSize f` and the
  extension monoid `M_f` is `MonoidProduct.Certificates.ExtensionMonoid f`.
  A record `x_i ∈ U ∪ {⊥}` is an `Option U`, with `none` the null record
  `⊥`.
- **Graphs.** A graph on the known vertex set `V` is its edge set, a
  `Finset (MonoidProduct.Graph.Edge V)`. `Edge V` is the set of unordered
  pairs of distinct vertices (`Sym2 V` without its diagonal), and
  `MonoidProduct.Graph.toGraph` turns an edge set into a Mathlib
  `SimpleGraph V` on all of `V`, so isolated vertices are kept. The paper's
  `b_f` for graphs is `strongCertificateSize f` over this universe.
- **Adversary bound and duals.** `ADV±` is `QuantumQueryComplexity.advPM`
  (`advPMOn` on a promise). An all-pairs dual of cost `T`
  (Eq. (3)) is `HasDual f T` (`HasDualOn` on a promise).
- **Query models.** `qQuery f ε` is the bounded-error query complexity with
  the library's native oracle, which swaps a blank answer register with the
  queried letter. `oneHotQQuery f ε` uses the whole-element XOR value oracle
  of the paper. The two agree up to a factor two in each direction; results
  whose constant depends on the model are stated in both.
- **Constants.** Each `O(·)`, `Ω(·)` and "absolute constant" of the paper is
  an explicit numeral in Lean. Recurring ones: a cost-`T` dual gives
  `Q_{1/3} ≤ 8192·(1 + T)` (`uniformExtractionConstant`), whose absorbed
  form for `√(n·min{n,b})` bounds is `2^18·√(n·min{n,b})`; and
  `(7/1376)·ADV± ≤ Q_{1/3}`.
- **Logarithms.** `Real.log` is natural, `Real.logb 2` is binary and
  `Nat.clog 2` is the ceiling of `log₂`. The paper's `L(n) = 2 + log₂(n+2)`
  is `MonoidProduct.paperLog n`, and `L_n = ⌈log₂(n+1)⌉` in the ordered
  results.

## Main results

| Paper | Statement | Lean declaration(s) | File | Notes |
| --- | --- | --- | --- | --- |
| Result 1 (`res:commutative`), Theorem 18 (`thm:commutative-beta`) | `ADV± ≤ 16√(n·min{n,β_G})`; `Q_{1/3} = Θ(min{n,√(nβ_G)})` when `1 ∈ G` | `MonoidProduct.advPM_prodFun_le_breadth`, `MonoidProduct.commutative_qQuery_sandwich`, `MonoidProduct.commutative_qQuery_lower_total`, `MonoidProduct.qQuery_prodFun_le_min_of_breadth_le` | `MonoidProduct/Width/Breadth.lean`, `MonoidProduct/Quantum/CommutativeLower.lean`, `MonoidProduct/Width/PaperForms.lean` | Explicit sandwich `√(n·min{n,β})/72 ≤ Q_{1/3} ≤ min{n, 2^18·√(n·min{n,β})}` for `n, β ≥ 1`, given a letter mapped to `1`. The full-alphabet lower bound assumes `Nontrivial M`. |
| Definition 1 (`def:stable-least-order`) | Stable partial order whose minimum is the identity | `MonoidProduct.IsStableOrder`, `MonoidProduct.IsStableOrder.stable` | `MonoidProduct/Width/StableOrder.lean` | Defined by left and right monotonicity, equivalent to two-sided stability. |
| Result 2 (`res:ordered`), Theorem 46 (`thm:ordered-beta-log-product`), Eq. (57) (`eq:beta-log-product`) | `Q_{1/3} ≤ min{n, √(n+1)·(C(β+2)log(n+2))^{C log(β+2)}}` for stably ordered monoids | `MonoidProduct.ordered_qQuery_third_le_quasipoly`, `MonoidProduct.quasipolyBound`, `MonoidProduct.ordered_qQuery_le_quasipoly_breadth`, `MonoidProduct.ordered_exists_core_alg_quasipoly`, `MonoidProduct.ordered_exists_verified_core_alg_quasipoly`, `MonoidProduct.ordered_truthful_core_alg_quasipoly` | `MonoidProduct/Quantum/OrderedLogApplications.lean`, `MonoidProduct/Quantum/OrderedVerified.lean`, `MonoidProduct/Quantum/OrderedTruthful.lean` | `C = 2^17`, natural logarithms, real exponent. `M` may be infinite (with finite `σ`) and `β ≥ 1` is not needed for the bound. The core algorithm (success `9/10`, at most `β` positions) assumes `1 ≤ β < n`. Truthfulness on every branch costs `+β` queries at `C = 2^17`, or fits the displayed bound at `C = 2^18`. |
| Result 3 (`res:aperiodic-size`), Theorem 77 (`thm:ags-cuberoot-size`), Eq. (70) (`eq:ags-cuberoot-final`) | `Q_{1/3} ≤ min{n, √n·L(n)^{C(N log(N+2))^{1/3}}}` for aperiodic `M` of order `N` | `MonoidProduct.aperiodic_qQuery_final_exact`, `MonoidProduct.aperiodic_oneHotQQuery_final_exact`, `MonoidProduct.aperiodic_qQuery_intro`, `MonoidProduct.aperiodic_oneHotQQuery_intro` | `MonoidProduct/Quantum/CubeRootApplications.lean` | `C = 2^18` in the `L(n)` form; the introduction's `log(n+2)` form (natural logarithm) has `C = 2^20`. Both oracle models; `n ≥ 1`. |
| Eq. (71) (`eq:ags-cuberoot-unabsorbed`) | `Q_{1/3} ≤ √n·(N L(n))^{C(N log(N+2))^{1/3}}` | `MonoidProduct.aperiodic_qQuery_paper_real` | `MonoidProduct/Quantum/CubeRootApplications.lean` | `C = 16384`, native model. The exponent is written with `(N·L(N))^{1/3}`, which is within a constant factor of `(N log(N+2))^{1/3}`. |
| Theorem 77 (`thm:ags-cuberoot-size`), semigroup clause | The same bounds with `N = \|S\|+1` | `MonoidProduct.aperiodic_semigroup_oneHotQQuery_final_exact`, `MonoidProduct.aperiodic_semigroup_oneHotQQuery_intro` | `MonoidProduct/Quantum/CubeRootApplications.lean` | One-hot model, words `Fin (n + 1) → S`. |

## 1. Introduction

| Paper | Statement | Lean declaration(s) | File | Notes |
| --- | --- | --- | --- | --- |
| Eq. (1) (`eq:monoid-beta`) | Product breadth | `MonoidProduct.IsBreadthBound`, `MonoidProduct.breadth`, `MonoidProduct.exists_isBreadthBound` | `MonoidProduct/Width/Breadth.lean` | See Conventions. |
| (text) | `β ≥ ι` for nontrivial `M` | `MonoidProduct.aperiodicIndex_le_breadth`, `MonoidProduct.aperiodicIndex_le_breadth_comm` | `MonoidProduct/Width/SmallClauses.lean` | Assumes a surjective letter map and a finite breadth. |
| (text) | A finite monoid is aperiodic iff it has no nontrivial subgroup | `MonoidProduct.isAperiodicMonoid_iff_not_hasNontrivialSubgroup` | `MonoidProduct/Width/SmallClauses.lean` | |
| Example 1 (`ex:max`) | `(ℕ, max)` has `β = 1`; `O(√n)` queries | `MonoidProduct.MaxNat.breadth_eq_one`, `MonoidProduct.MaxNat.breadth_id_eq_one`, `MonoidProduct.advPM_maxFun_le_of_summary` | `MonoidProduct/Width/SmallClauses.lean`, `MonoidProduct/Width/Instances.lean` | `ADV± ≤ 16√n` for maximum over any finite alphabet. |
| Example 2 (`ex:union`) | `β = m = log₂\|M\|` for `(2^{[m]}, ∪)` | `MonoidProduct.UnionSet.breadth_id_eq`, `MonoidProduct.UnionSet.breadth_id_eq_log` | `MonoidProduct/Width/SmallClauses.lean` | The query upper bound is Theorem 22. |
| Example 3 (`ex:spanning-forest`) | Minimum spanning forests: `β = v−1`, `O(√(nβ))` | `MonoidProduct.Matroid.ex_spanning_forest`, `MonoidProduct.Matroid.weightedSpanningForest_breadth_eq`, `MonoidProduct.Matroid.eRank_graphicMatroid`, `MonoidProduct.Matroid.minSpanningForest_minWeight_and_qQuery`, `MonoidProduct.Matroid.adjacencyArray_minSpanningForest` | `MonoidProduct/Matroid/GraphicRank.lean`, `MonoidProduct/Matroid/Graphic.lean` | Through the graphic matroid of Section 6; the rank is exactly `v−1`, so `β = v−1` for weighted edge letters (weight first, then the edge order). The query bound is `min{m, 2^18·√(m(v−1))}` with `m = Σ deg`. |
| Example 4 (`ex:capped-addition`) | Capped addition: `ι = β = m`, `Θ(min{n,√(mn)})` | `MonoidProduct.Capped.aperiodicIndex_eq`, `MonoidProduct.breadth_capped_eq`, `MonoidProduct.cappedLen_qQuery_theta` | `MonoidProduct/Width/SmallClauses.lean`, `MonoidProduct/Capped/Breadth.lean`, `MonoidProduct/Capped/LengthBreadth.lean` | The case `r = 1` of Theorem 27. |
| Example 5 (`ex:btbs-breadth`) | BTBS monoid: `s² = s³`, noncommutative, `β_G = 4`, attained by `(10,2,5,0)` | `MonoidProduct.StrictStock.strictStock_pow_two_eq_pow_three`, `MonoidProduct.StrictStock.strictStock_not_commutative`, `MonoidProduct.StrictStock.isBreadthBound_strict`, `MonoidProduct.GenStock.gstock_sharp_int` | `MonoidProduct/Stock/Aperiodic.lean`, `MonoidProduct/Stock/Strict.lean`, `MonoidProduct/Stock/GeneralPrices.lean` | Integer prices; Proposition 48 covers general prices. |
| Example 6 (`ex:dyck-breadth`) | Dyck monoid: `β = Θ(k)`, yet `Ω(c^k√n)` queries | `MonoidProduct.breadth_dyck`, `MonoidProduct.dyckLB_qQuery` | `MonoidProduct/Dyck/Breadth.lean`, `MonoidProduct/Quantum/DyckLanguageLower.lean` | See Proposition 64 and Theorem 61. |

## 3. Algebraic preliminaries and basic lower bounds

| Paper | Statement | Lean declaration(s) | File | Notes |
| --- | --- | --- | --- | --- |
| Proposition 7 (`prop:division-monotonicity`) | `Q(Prod_R) ≤ 2Q(Prod_S)` when `R ≺ S`, and the section form | `MonoidProduct.qQuery_semigroupProd_le_of_division_lift`, `MonoidProduct.qQuery_semigroupProd_le_of_division_letters_inf`, `MonoidProduct.qQuery_prodFun_le_of_division` | `MonoidProduct/Quantum/DivisionInfinite.lean`, `MonoidProduct/Quantum/Division.lean` | Arbitrary semigroups with finite letter alphabets, every error `ε ≥ 0`. With the same letters on both sides the factor is one. |
| Proposition 8 (`prop:rank-mono`) | `ρ(p), ρ(q) ≤ ρ(pq)` | `MonoidProduct.idealRank_mono`, `MonoidProduct.idealRank`, `MonoidProduct.twoIdeal_mul_subset_left`, `MonoidProduct.twoIdeal_mul_subset_right` | `MonoidProduct/Trichotomy/PaperForms.lean`, `MonoidProduct/Aperiodic/Ideals.lean` | `idealRank m = \|M\| − \|MmM\|`. |
| Lemma 9 (`lem:sandwich`) | `pqr = q ⇒ q = pq = qr` | `MonoidProduct.sandwich_left`, `MonoidProduct.sandwich_right` | `MonoidProduct/Aperiodic/Defs.lean` | |
| Proposition 10 (`prop:identity`) | `p₁⋯pₙ = 1 ⇒ pᵢ = 1`; `ρ(m) = 0 ⇔ m = 1` | `MonoidProduct.prop_identity`, `MonoidProduct.idealRank_eq_zero_iff`, `MonoidProduct.mul_eq_one_iff'`, `MonoidProduct.orderedProd_eq_one_iff` | `MonoidProduct/Trichotomy/PaperForms.lean`, `MonoidProduct/Aperiodic/Defs.lean` | |
| Lemma 11 (`lem:singleton`) | `{m} = (mM ∩ Mm) \ J_m` | `MonoidProduct.eq_iff_mem_ideals` | `MonoidProduct/Aperiodic/Ideals.lean` | |
| Eq. (2) (`eq:adversary-tightness`), Eq. (3) (`eq:all-pairs-dual`) | `Q_{1/3} = Θ(ADV±)`; duals of cost about `2·ADV±` | `QuantumQueryComplexity.mul_advPMOn_le_qQueryOn_third_finiteOutput`, `QuantumQueryComplexity.hasDualOn_of_two_mul_advPMOn_lt`, `QuantumQueryComplexity.qQueryOn_third_le_of_hasDualOn_uniform` | `QuantumQueryComplexity/Quantum/Plurality.lean`, `QuantumQueryComplexity/Duality/FiniteOutputOn.lean`, `QuantumQueryComplexity/Quantum/UniformHasDual.lean` | `(7/1376)·ADV± ≤ Q_{1/3}`; a dual of every cost above `2·ADV±`; a cost-`T` dual gives `Q_{1/3} ≤ 8192(1+T)`. |
| Theorem 12 (`thm:fixed-monoid-trichotomy`) | Nonaperiodic semigroups need `Θ_S(n)`; trichotomy for fixed finite monoids | `MonoidProduct.fixed_monoid_trichotomy_qQuery`, `MonoidProduct.fixed_semigroup_trichotomy_qQuery`, `MonoidProduct.qQuery_prodFun_of_subsingleton`, `MonoidProduct.qQuery_semigroupProd_lower_of_not_aperiodic`, `MonoidProduct.nonaperiodic_semigroup_qQuery_upper`, `MonoidProduct.half_le_advPM_semigroupProd_of_not_aperiodic`, `MonoidProduct.trichotomy_lower_bounds`, `MonoidProduct.qQuery_lower_of_not_aperiodic`, `MonoidProduct.qQuery_lower_of_not_subsingleton` | `MonoidProduct/Trichotomy/PaperForms.lean`, `MonoidProduct/Quantum/Applications.lean`, `MonoidProduct/Trichotomy/Semigroup.lean`, `MonoidProduct/Trichotomy/Main.lean` | Lower constants `(1/36)·(n/2)` and `(1/36)·√n`. The aperiodic upper bound is Theorem 58 or Theorem 77. The Boolean-postprocessing lower bounds are the `advPMOn` statements of `Trichotomy/Main.lean`. `fixed_monoid_trichotomy_qQuery` assembles the three monoid regimes at `ε = 1/3` (`Q = 0` for `\|M\| = 1`); semigroup words are indexed by `Fin (n+1)`. |
| Theorem 13 (`thm:aperiodicity-index-lower`) | `Q_{1/3} = Ω(√(n·min{n,ι}))` | `MonoidProduct.aperiodicIndex`, `MonoidProduct.sqrt_index_le_advPM_prodFun`, `MonoidProduct.sqrt_index_le_advPMOn_prodFun`, `MonoidProduct.index_qQuery_lower` | `MonoidProduct/Trichotomy/Index.lean`, `MonoidProduct/Quantum/Applications.lean` | `ADV± ≥ √(n·min{n,ι})/2` and `Q_{1/3} ≥ (1/72)·√(n·min{n,ι})`. |

## 4. General techniques for adversary upper bounds

| Paper | Statement | Lean declaration(s) | File | Notes |
| --- | --- | --- | --- | --- |
| Definition 2 (`def:essential-width`) | Incremental summary and essential width | `MonoidProduct.IncrementalSummary`, `MonoidProduct.PromiseSummary` | `MonoidProduct/Width/Summary.lean`, `MonoidProduct/Width/PromiseWidth.lean` | `IncrementalSummary` is the total-input case; `PromiseSummary` has a promise domain `D`. |
| Theorem 14 (`thm:essential-width`) | `ADV± ≤ 16√(nB)`; width `0` gives a constant function | `MonoidProduct.advPM_le_of_summary_nonneg`, `MonoidProduct.PromiseSummary.advPMOn_le_of_width`, `MonoidProduct.PromiseSummary.qQueryOn_third_le_of_width`, `MonoidProduct.PromiseSummary.out_const_of_width_zero`, `MonoidProduct.summary_qQuery_le_min_sqrt` | `MonoidProduct/Width/Main.lean`, `MonoidProduct/Width/PromiseWidth.lean`, `MonoidProduct/Quantum/WidthApplications.lean` | |
| Eq. (13) (`eq:weighted-width`) | Weighted essential width | `MonoidProduct.PromiseSummary.exists_dualPairOn_isWeightedCostLe`, `MonoidProduct.PromiseSummary.exists_weightedDualOn`, `MonoidProduct.exists_summary_dual_isWeightedCostLe` | `MonoidProduct/Width/PromiseWidth.lean`, `MonoidProduct/Width/Main.lean` | |
| Lemma 15 (`lem:bounded-change-scan`) | `ADV± ≤ 8√(nC)` for at most `C` state changes | `QuantumQueryComplexity.hasDualOn_scan` | `QuantumQueryComplexity/Scan/Bounded.lean` | |
| Theorem 16 (`thm:bt-subroutine-composition`) | Decision trees with subroutine calls: dual of cost `O(T√(qG))` | `QuantumQueryComplexity.PredTree.hasDualOn_compose`, `QuantumQueryComplexity.PredTree.hasDualOn_compose_of_advPMOn`, `QuantumQueryComplexity.PredTree.qQueryOn_third_compose_le_of_advPMOn` | `QuantumQueryComplexity/Promise/PredictionTreeCompose.lean`, `QuantumQueryComplexity/PredictionTreeAdversary.lean`, `QuantumQueryComplexity/Quantum/PredictionTreeCompose.lean` | `8A√(qG)` from cost-`A` duals; `24T√(qG)` from adversary values. |
| Theorem 17 (`thm:rtrivial`) | `ADV± ≤ 8√(n·min{n,d_R})` for `R`-trivial `M`; the promise form | `MonoidProduct.rtrivial_qQuery_le_paper`, `MonoidProduct.advPM_wordProd_le_of_isRTrivial`, `MonoidProduct.advPMOn_wordProd_le_of_changeCount`, `MonoidProduct.rtrivial_qQuery_le_min`, `MonoidProduct.isAperiodicMonoid_of_isRTrivial` | `MonoidProduct/Quantum/RTrivialPaper.lean`, `MonoidProduct/Aperiodic/RTrivial.lean`, `MonoidProduct/Quantum/RTrivialApplications.lean` | `Q_{1/3} ≤ min{n, 8192(1 + 8√(n·min{n,d_R}))}`. As displayed: `Q_{1/3} ≤ 73728·min{n, √(n·d_R)}` (`rtrivial_qQuery_le_paper`). |

## 5. Commutative monoids

| Paper | Statement | Lean declaration(s) | File | Notes |
| --- | --- | --- | --- | --- |
| Theorem 18 (`thm:commutative-beta`), Eq. (14) (`eq:comm-width`) | See Main results | `MonoidProduct.advPM_prodFun_le_breadth`, `MonoidProduct.advPM_prodFun_le_of_breadth_le`, `MonoidProduct.commutative_qQuery_sandwich` | `MonoidProduct/Width/Breadth.lean`, `MonoidProduct/Width/PaperForms.lean`, `MonoidProduct/Quantum/CommutativeLower.lean` | |
| Proposition 19 (`prop:comm-jtrivial`) | Finite commutative aperiodic ⇒ `J`-, `R`- and `L`-trivial | `MonoidProduct.isJTrivialMonoid_of_comm`, `MonoidProduct.isRTrivialMonoid_of_comm`, `MonoidProduct.leftIdeal_injective_of_comm` | `MonoidProduct/Aperiodic/CommJTrivial.lean`, `MonoidProduct/Width/PaperForms.lean` | `L`-triviality is stated as injectivity of principal left ideals. |
| Lemma 20 (`lem:comm-beta-width`), Eq. (17) (`eq:monoid-width`) | `κ_G(M) = β_G(M)` | `MonoidProduct.isWidthBound_iff_isBreadthBound`, `MonoidProduct.prodEss_subset_of_prod_eq` | `MonoidProduct/Width/Breadth.lean` | |
| Lemma 21 (`lem:critical`) | The subset joins of a shortest preserving word are distinct | `MonoidProduct.two_pow_card_prodEss_le_joinClosure`, `MonoidProduct.two_pow_card_prodEss_le_of_idem`, `MonoidProduct.two_pow_card_criticalSet_le` | `MonoidProduct/Width/PaperForms.lean`, `MonoidProduct/Width/BreadthBounds.lean`, `MonoidProduct/Semilattice/Critical.lean` | Stated through its counting consequence `2^B ≤ \|L_G\| + 1`. |
| Theorem 22 (`thm:semilattice-product`), Eq. (19) (`eq:semilattice-beta`), Eq. (20) (`eq:semilattice-adv`) | `β_G ≤ ⌊log₂(\|L_G\|+1)⌋`, with the `ADV±` and query bounds | `MonoidProduct.breadth_le_log_joinClosure`, `MonoidProduct.advPM_prodFun_le_joinClosure`, `MonoidProduct.qQuery_prodFun_le_joinClosure`, `MonoidProduct.breadth_le_log_of_idem` | `MonoidProduct/Width/PaperForms.lean`, `MonoidProduct/Width/BreadthBounds.lean` | `L_G` is `joinClosureFin m`; query constant `2^18`. |
| (remark after Theorem 22 (`thm:semilattice-product`)) | At most `K` joins on a promise | `MonoidProduct.advPMOn_joinMap_le_of_joinCount`, `MonoidProduct.advPMOn_joinMap_le_of_bound` | `MonoidProduct/Width/PaperForms.lean`, `MonoidProduct/Promise/Semilattice.lean` | Stated for semilattice joins. |
| Theorem 23 (`thm:index-two-width`), Eq. (21) (`eq:index-two-width`), Eq. (22) (`eq:index-two-adv`) | Under `x³ = x²`: `β_G ≤ 5 log₂\|M\|`, strict when `\|M\| ≥ 2` | `MonoidProduct.breadth_le_five_logb`, `MonoidProduct.breadth_lt_five_logb`, `MonoidProduct.advPM_prodFun_le_indexTwo_min`, `MonoidProduct.qQuery_prodFun_le_indexTwo_min` | `MonoidProduct/Width/PaperForms.lean`, `MonoidProduct/Width/BreadthBounds.lean` | Query form `min{n, 2^18·√(n·min{n, 5 log₂\|M\|})}`. |
| Lemma 24 (`lem:no-product-sunflower`) | Product fibers contain no `(k+1)`-sunflower | `MonoidProduct.not_isSunflower_of_subset_fullProdFiber` | `MonoidProduct/Width/ProductSunflower.lean` | |
| Theorem 25 (`thm:index-k-width`), Eq. (27) (`eq:index-k-width`), Eq. (28) (`eq:index-k-adv`) | Under `x^{k+1} = x^k`: `β_G ≤ C(k+1)(log₂\|M\|+1)log(log₂\|M\|+2)` | `MonoidProduct.breadth_le_indexK_paper`, `MonoidProduct.breadth_le_bcw`, `MonoidProduct.advPM_prodFun_le_indexK_min`, `MonoidProduct.qQuery_prodFun_le_indexK_min` | `MonoidProduct/Width/PaperForms.lean`, `MonoidProduct/Width/BreadthBounds.lean` | `C = 2^64` with a natural outer logarithm; `k ≥ 1`. The sunflower bound is `Sunflower.RaoBCW`. |
| Eq. (29) (`eq:elementary-index-k`) | Erdős–Rado comparison: `β < 2k(log₂\|M\|+1)²` | `MonoidProduct.erdosRado_breadth_lt`, `MonoidProduct.erdosRado_card_le` | `MonoidProduct/Width/ErdosRadoComparison.lean` | |
| Remark 26 (`rem:scope-records`) | The capped counter of height `K` needs `K` copies of its generator | `MonoidProduct.breadth_capped_eq` | `MonoidProduct/Capped/Breadth.lean` | One-coordinate case. |
| Theorem 27 (`thm:capped-counter-product`), Eq. (30) (`eq:capped-counter-theta`), Eq. (31) (`eq:capped-counter-size`) | `β(M_{k,r}) = kr`; largest shortest core among length-`n` words is `min{n,kr}`; `Q = Θ(√(n·min{n,kr}))` | `MonoidProduct.cappedLen_qQuery_size`, `MonoidProduct.breadth_capped_eq`, `MonoidProduct.cappedLen_isGreatest`, `MonoidProduct.cappedLen_qQuery_theta`, `MonoidProduct.advPM_cappedProd_sandwich` | `MonoidProduct/Capped/Breadth.lean`, `MonoidProduct/Capped/LengthBreadth.lean`, `MonoidProduct/Capped/Theta.lean` | `M_{k,r}` is `ρ → Capped k` with `r = \|ρ\|`. `ADV±` sandwich with constants `1/4` and `16`. |
| Proposition 28 (`prop:jtrivial-log-fails`) | Capped counter `C_{K+1}`: `d_R = K`, `Ω(√(nK))` on binary inputs | `MonoidProduct.Capped.rDepth_eq`, `MonoidProduct.capped_binary_qQuery_lower`, `MonoidProduct.capped_qQuery_lower_total` | `MonoidProduct/Capped/RTrivial.lean`, `MonoidProduct/Quantum/RTrivialApplications.lean`, `MonoidProduct/Quantum/Envelope.lean` | `(7/1376)·√(n·min{n,K})/4 ≤ Q_{1/3}` for every `n`. |

## 6. Applications: matroid bases and graph certificates

Sections 6.1 and 6.2 are formalized. Section 6.3 is formalized in part:
- **Done:** the representation of graphs, the strong-certificate sizes for
  the component partition, two-colourings and cycle detection, and
  Proposition 34.
- **Not yet:** the query models and query bounds of Section 6.3, and planarity
  and the further sparse classes.

Section 6.4 is not yet formalized. The open parts are listed under
[Not formalized in this release](#not-formalized-in-this-release).

| Paper | Statement | Lean declaration(s) | File | Notes |
| --- | --- | --- | --- | --- |
| Definition 3 (`def:extension-monoid`), Eq. (32) (`eq:certificate-equivalence`) | `S ∼_f T` iff `f(S ∪ K) = f(T ∪ K)` for every `K ⊆ U`; the extension monoid `M_f = 2^U/∼_f`, `[S][T] = [S ∪ T]`, `1 = [∅]` | `MonoidProduct.Certificates.ExtensionEquiv`, `MonoidProduct.Certificates.ExtensionEquiv.union`, `MonoidProduct.Certificates.ExtensionMonoid`, `MonoidProduct.Certificates.ExtensionMonoid.mk_eq_mk`, `MonoidProduct.Certificates.ExtensionMonoid.mk_mul_mk`, `MonoidProduct.Certificates.ExtensionMonoid.mul_self`, `MonoidProduct.Certificates.ExtensionMonoid.readout` | `MonoidProduct/Certificates/Basic.lean`, `MonoidProduct/Certificates/ExtensionMonoid.lean` | `ExtensionMonoid f` is a quotient type of `Finset U` carrying its own `CommMonoid` and `IsAperiodicMonoid` instances; no instance is put on `Finset U`. It is a `Fintype` for finite `U`, with classical decidable equality. |
| Definition 4 (`def:strong-certificate`), Eq. (33) (`eq:strong-certificate-size`) | Strong certificates `C ⊆ S`, `C ∼_f S`; `b_f(U) = max_S min{\|C\| : C ⊆ S, C ∼_f S}` | `MonoidProduct.Certificates.IsStrongCertificate`, `MonoidProduct.Certificates.HasStrongCertificateBound`, `MonoidProduct.Certificates.strongCertificateSize`, `MonoidProduct.Certificates.minStrongCertificateSize`, `MonoidProduct.Certificates.strongCertificateSize_eq_sup` | `MonoidProduct/Certificates/Basic.lean` | `strongCertificateSize f` is defined as the least uniform bound, like `breadth`, and `strongCertificateSize_eq_sup` proves it equal to the displayed maximum of minima. Supporting facts: the interval lemma (`IsStrongCertificate.of_subset`), `b_f(U) ≤ \|U\|`, `b_{g∘f} ≤ b_f` (`strongCertificateSize_postcomp_le`), `b_f = 0` exactly for constant `f`, and `∼_f` is equality of values when outputs merge (`extensionEquiv_iff_of_merge`). |
| Theorem 29 (`thm:certificate-breadth`) | `β_{A_f}(M_f) = β(M_f) = b_f(U)` | `MonoidProduct.Certificates.certificate_breadth`, `MonoidProduct.Certificates.extensionLetter_breadth_eq`, `MonoidProduct.Certificates.extensionMonoid_breadth_eq`, `MonoidProduct.Certificates.isBreadthBound_extensionLetter_iff`, `MonoidProduct.Certificates.isBreadthBound_id_iff` | `MonoidProduct/Certificates/Breadth.lean` | `A_f` is the image of `extensionLetter f : Option U → M_f`, with `none ↦ [∅]` and `some u ↦ [{u}]`; the full alphabet is `id`. The breadth bounds and the certificate bounds coincide for every `b`, so the equalities need no finiteness hypothesis. |
| Corollary 30 (`cor:certificate-queries`) | `f({x_i : x_i ≠ ⊥})` from `n` records with `O(min{n,√(n·b_f(U))})` queries | `MonoidProduct.Certificates.strongCertificate_qQuery_le_min_sqrt`, `MonoidProduct.Certificates.strongCertificate_qQuery_le_min_sqrt_of_bound`, `MonoidProduct.Certificates.strongCertificate_qQuery_le_min_sqrt_fintype`, `MonoidProduct.Certificates.strongCertificate_qQuery_eq_zero` | `MonoidProduct/Certificates/Quantum.lean` | `Q_{1/3} ≤ min{n, 2^18·√(n·b_f(U))}` for every `n ≥ 0`, with records `x : Fin n → Option U` (`none` is `⊥`) and `recordSet x` the set of nonnull records. Proved as in the paper, from `thm:commutative-beta` (`qQuery_prodFun_le_min_of_breadth_le`) for `extensionLetter f`, Theorem 29, and a free readout. Certificate size zero needs no query. |
| (text after Corollary 30) | `\|M_f\| ≤ Σ_{j=0}^{b_f(U)} C(\|U\|, j)` | `MonoidProduct.Certificates.card_extensionMonoid_le_sum_choose` | `MonoidProduct/Certificates/ExtensionMonoid.lean` | Every class has a representative with at most `b_f(U)` elements. |
| (position-dependent encodings) | Corollary 30 when position `i` of `y : ι → A` encodes the record `enc i (y i)` | `MonoidProduct.Certificates.encodedCertificate_qQuery_le_min_sqrt`, `MonoidProduct.Certificates.encodedCertificate_qQuery_le_min_sqrt_of_bound`, `MonoidProduct.Certificates.encodedCertificate_qQuery_eq_zero` | `MonoidProduct/Certificates/Quantum.lean` | Not a separate statement of the paper; it supplies the constant-cost record queries of the proof of Theorem 33. Same constant `2^18`, through the essential-width theorem for the summary `encodedSummary`. |
| Eq. (34) (`eq:matroid-prefix-closure`) | Greedy keeps a basis of every order prefix | `MonoidProduct.Matroid.isBasis_greedy_inter`, `MonoidProduct.Matroid.closure_greedy_inter` | `MonoidProduct/Matroid/Greedy.lean` | Mathlib's `Matroid` on a finite linearly ordered ground type. |
| Lemma 31 (`lem:matroid-greedy-merge`) | `B(S ∪ T) = B(B(S) ∪ B(T))` | `MonoidProduct.Matroid.greedy_union_eq_greedy_union_greedy` | `MonoidProduct/Matroid/Greedy.lean` | The ground set is the whole type (`M.E = univ`). |
| (text after Lemma 31) | `S ∼_B T ⇔ B(S) = B(T)`, so `B(S)` is a strong certificate for `S`; `M_B` is the monoid of independent sets | `MonoidProduct.Matroid.extensionEquiv_greedy_iff`, `MonoidProduct.Matroid.greedy_isStrongCertificate`, `MonoidProduct.Matroid.greedy_strongCertificateSize_le_rank`, `MonoidProduct.Matroid.greedy_strongCertificateSize_eq_rank`, `MonoidProduct.Matroid.extensionMonoidGreedyMulEquiv` | `MonoidProduct/Matroid/Certificates.lean` | `b_B ≤ r` when `M.eRank ≤ r`, with equality at rank exactly `r`. The isomorphism `M_B ≃* H` sends `[S]` to `B(S)` and the alphabet `A_B` to `G` (`extensionMonoidGreedyMulEquiv_extensionLetter`). |
| Proposition 32 (`prop:matroid-greedy-monoid`) | The greedy-basis monoid is commutative and idempotent; `β_G(H) = r` | `MonoidProduct.Matroid.GreedyBasisMonoid`, `MonoidProduct.Matroid.GreedyBasisMonoid.mul_self_greedyBasis`, `MonoidProduct.Matroid.greedyBasis_breadth_eq_rank`, `MonoidProduct.Matroid.greedyBasis_qQuery_le_min` | `MonoidProduct/Matroid/GreedyMonoid.lean` | The alphabet is `Option E`, with `none` the identity letter. |
| Theorem 33 (`thm:matroid-basis-query`) | Canonical minimum-weight basis with `O(min{n,√(nr)})` queries; `r = 0` needs none | `MonoidProduct.Matroid.matroidBasis_minWeight_and_qQuery`, `MonoidProduct.Matroid.matroidBasisRecords_qQuery_le_min_sqrt`, `MonoidProduct.Matroid.matroidBasisIndices_qQuery_le_min_sqrt`, `MonoidProduct.Matroid.matroidBasisIndices_qQuery_eq_zero`, `MonoidProduct.Matroid.basisRecords_isMinimumWeightBasis`, `MonoidProduct.Matroid.matroidBasisRecords_qQuery_le_min_sqrt_of_certificates`, `MonoidProduct.Matroid.matroidBasisIndices_qQuery_le_min_sqrt_of_certificates`, `MonoidProduct.Matroid.matroidBasisRecords_qQuery_eq_zero_of_certificates` | `MonoidProduct/Matroid/Quantum.lean`, `MonoidProduct/Matroid/Records.lean`, `MonoidProduct/Matroid/Certificates.lean` | Constant `2^18`. Records are `Option (E × W)`, with weights in a finite linearly ordered type that embeds order-preservingly in `ℝ`. The `_of_certificates` forms follow the paper's proof: the record matroid's greedy bases give the certificate bound `r` (`recordMatroid_strongCertificateSize_le`), and position tagging is a public encoding (`tagEncoding`). The other query forms use the essential-width summary of the canonical basis directly. |
| (examples) | Uniform matroid: the `r` smallest weights; partition matroid: a lightest record of each type; truncated partition matroid: the `r` cheapest types | `MonoidProduct.Matroid.smallestWeights_select_and_qQuery`, `MonoidProduct.Matroid.lightestPerType_select_and_qQuery`, `MonoidProduct.Matroid.cheapestTypes_select_and_qQuery` | `MonoidProduct/Matroid/Selection.lean` | |
| (examples) | Minimum spanning forests: `O(min{n,√(nv)})` record queries, `O(v^{3/2})` in the adjacency-matrix model, `O(√(vm))` in the adjacency-array model | `MonoidProduct.Matroid.minSpanningForest_minWeight_and_qQuery`, `MonoidProduct.Matroid.adjacencyMatrix_minSpanningForest`, `MonoidProduct.Matroid.adjacencyArray_minSpanningForest` | `MonoidProduct/Matroid/Graphic.lean` | Query counts, as in the paper. |
| (examples) | Vector matroid on `𝔽_q^d`: `O(min{n,√(nd)})`, uniformly in `q`; spans | `MonoidProduct.Matroid.vectorBasis_minWeight_and_qQuery`, `MonoidProduct.Matroid.spanBasis_isBasis_and_qQuery` | `MonoidProduct/Matroid/Vector.lean` | |
| (`sec:graph-certificates`, opening paragraph) | Graphs on a known labelled vertex set `V` are their edge sets `G ⊆ binom(V, 2)`; extensions add edges on the same vertex set, including isolated vertices | `MonoidProduct.Graph.Edge`, `MonoidProduct.Graph.card_edge`, `MonoidProduct.Graph.toGraph`, `MonoidProduct.Graph.toGraph_adj`, `MonoidProduct.Graph.ofGraph`, `MonoidProduct.Graph.graphOrderIso`, `MonoidProduct.Graph.toGraph_union`, `MonoidProduct.Graph.toGraph_sdiff`, `MonoidProduct.Graph.ncard_edgeSet_toGraph` | `MonoidProduct/Graph/Basic.lean` | `Edge V` is `Sym2 V` without its diagonal and has `C(v, 2)` elements. `toGraph S` is the Mathlib `SimpleGraph` on all of `V` with edge set `S`, and `ofGraph` inverts it as an order isomorphism. The paper's `v ≥ 1` is not needed: with no vertices every certificate size is `0`. |
| (paragraph "Connected components") | Partitions combine by their join; a spanning forest `H ⊆ G` preserves `π` after every extension, so `b_π ≤ v - 1`; connectivity and `s`–`t` connectivity | `MonoidProduct.Graph.connectedComponents`, `MonoidProduct.Graph.mem_connectedComponents`, `MonoidProduct.Graph.extensionEquiv_connectedComponents_iff`, `MonoidProduct.Graph.isStrongCertificate_connectedComponents`, `MonoidProduct.Graph.hasStrongCertificateBound_connectedComponents`, `MonoidProduct.Graph.connectedComponents_strongCertificateSize_le`, `MonoidProduct.Graph.connectivity_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_isConnected`, `MonoidProduct.Graph.stConnectivity_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_isSTConnected` | `MonoidProduct/Graph/Components.lean` | `π(S)` is recorded by its labelled reachability relation, a `Finset (V × V)`. Spanning forests come from Mathlib (`exists_isAcyclic_reachable_eq_le`), and a forest has at most `v - 1` edges (`card_le_of_isAcyclic`). Connectivity is Mathlib's `Connected`, which is false on the empty vertex set. The query bounds of the paragraph are not yet formalized. |
| (paragraph "Bipartiteness") | `𝒞(G ∪ H) = 𝒞(G) ∩ 𝒞(H)`; `b_𝒞 ≤ v`; the output decides bipartiteness and supplies a proper two-colouring | `MonoidProduct.Graph.twoColorings`, `MonoidProduct.Graph.mem_twoColorings`, `MonoidProduct.Graph.twoColorings_union`, `MonoidProduct.Graph.extensionEquiv_twoColorings_iff`, `MonoidProduct.Graph.hasStrongCertificateBound_twoColorings`, `MonoidProduct.Graph.twoColorings_strongCertificateSize_le`, `MonoidProduct.Graph.bipartite_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_isBipartite`, `MonoidProduct.Graph.properTwoColoring_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_properTwoColoring` | `MonoidProduct/Graph/TwoColorings.lean` | `twoColorings S` is the set of all proper maps `V → Fin 2`; bipartiteness is Mathlib's `IsBipartite`. For a nonbipartite graph, the certificate is a spanning forest plus one edge that violates a colouring of the forest, rather than an odd cycle, because Mathlib does not yet characterize bipartite graphs by odd cycles. Both certificates have at most `v` edges. `properTwoColoring` is a fixed choice from `𝒞(S)`, or `none`. The query bounds are not yet formalized. |
| (paragraph "Cycle detection") | Strong certificates of at most `v` edges | `MonoidProduct.Graph.hasCycle`, `MonoidProduct.Graph.hasCycle_eq_true_iff`, `MonoidProduct.Graph.isAcyclic_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_isAcyclic`, `MonoidProduct.Graph.cycle_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_hasCycle` | `MonoidProduct/Graph/Sparse.lean` | Proved by Proposition 34 for acyclicity with the forest bound `L = v - 1`, then negation. A graph of at most `v - 1` edges certifies itself, and any `v` edges of a larger graph certify it. The paper retains a simple cycle instead; both certificates have at most `v` edges. The query bound is not yet formalized. |
| Proposition 34 (`prop:sparse-certificates`) | If every graph satisfying `P` has at most `L` edges, `0 ≤ L < C(v, 2)`, then `b_P ≤ L + 1`, with no closure or monotonicity assumption | `MonoidProduct.Graph.sparseYes_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_of_sparseYes`, `MonoidProduct.Certificates.sparseYes_strongCertificateSize_le`, `MonoidProduct.Certificates.hasStrongCertificateBound_min_of_sparseYes`, `MonoidProduct.Certificates.hasStrongCertificateBound_of_sparseYes` | `MonoidProduct/Graph/Sparse.lean`, `MonoidProduct/Certificates/Sparse.lean` | For a decidable property of `SimpleGraph V`, Lean proves `b_P ≤ min(C(v, 2), L + 1)` with no hypothesis on `L`; the paper's form follows. The generic form holds over any finite universe `U`: `b_P ≤ min(\|U\|, L + 1)`. |

## 7. Product breadth and ordered monoid products

| Paper | Statement | Lean declaration(s) | File | Notes |
| --- | --- | --- | --- | --- |
| (two elementary observations) | Monotonicity of subword products, sandwiching, compression | `MonoidProduct.IsStableOrder.subwordProd_mono`, `MonoidProduct.subwordProd_eq_of_sandwich`, `MonoidProduct.exists_compress` | `MonoidProduct/Width/StableOrder.lean`, `MonoidProduct/Ordered/Records.lean` | |
| Lemma 36 (`lem:beta-essential-subword-list`) | At most `β` members of a list are essential | `MonoidProduct.card_essential_le` | `MonoidProduct/Ordered/Records.lean` | |
| Lemma 37 (`lem:beta-rejection-dual`) | Bounded rejection sampling has a dual of cost `O(TD√k)` | `QuantumQueryComplexity.DrawProgram.hasDual_run` | `QuantumQueryComplexity/RejectionTree.lean` | Cost `8TD√k`. |
| Lemma 38 (`lem:beta-sampling`), Eq. (43) (`eq:beta-small-mass`) | A short record dominating almost all samples | `MonoidProduct.Seeded.hasDual_mergeK_seeded`, `MonoidProduct.Seeded.seeded_small_mass`, `MonoidProduct.halving`, `MonoidProduct.merge_small_mass` | `MonoidProduct/Ordered/MergeSeeded.lean`, `MonoidProduct/Ordered/Merge.lean` | Separate cost and probability statements with explicit parameters. |
| Theorem 39 (`thm:ordered-beta-product`) | `Q_{1/3} ≤ min{n, (Cβ)^β√n·L^{5β/2}}`; core algorithm; `β = 0` is query-free | `MonoidProduct.ordered_qQuery_third_le_five_halves`, `MonoidProduct.ordered_exists_core_alg`, `MonoidProduct.ordered_truthful_core_alg_five_halves`, `MonoidProduct.qQuery_wordProd_zero_breadth` | `MonoidProduct/Quantum/OrderedApplications.lean`, `MonoidProduct/Quantum/OrderedTruthful.lean` | `C = 2^27` with `L = L_n = ⌈log₂(n+1)⌉`, as recorded in Remark 47; the core algorithm is stated with exponent `3β`; `C = 2^28` with truthfulness on every branch. |
| Lemma 40 (`lem:beta-median-frontier`) | Median-frontier coverage | `MonoidProduct.median_frontier_covers` | `MonoidProduct/Ordered/MedianFrontier.lean` | |
| Lemma 41 (`lem:beta-adaptive-sum`) | Dual costs of adaptive calls add | `QuantumQueryComplexity.hasDual_chain`, `QuantumQueryComplexity.HasDual.adaptiveCall`, `QuantumQueryComplexity.HasDual.postcomp_of_determined` | `QuantumQueryComplexity/Chain.lean`, `QuantumQueryComplexity/Adaptive.lean`, `QuantumQueryComplexity/HasDual.lean` | |
| Theorem 42 (`thm:weighted-tree-search`), Eq. (48) (`eq:tree-recursive-cost`) | Tree search with dual cost `C_ρ`, `C_v = t_v + √(Σ C_u²)` | `QuantumQueryComplexity.AncTree.hasWeightedDual_treeSearch_recCost`, `QuantumQueryComplexity.AncTree.optValue_eq`, `QuantumQueryComplexity.AncTree.qQuery_third_treeSearch`, `MonoidProduct.hasDual_tsDec_recCost` | `QuantumQueryComplexity/TreeSearch/Optimal.lean`, `MonoidProduct/Ordered/TreeSampling.lean` | Query form `≤ 16384·C_ρ` in `QuantumQueryComplexity/Quantum/TreeSearch.lean`. |
| Corollary 43 (`cor:beta-tree-search-depth`), Eq. (51) (`eq:beta-tree-budget`) | `C_ρ ≤ √((d+1)Σ t_v²)` | `QuantumQueryComplexity.AncTree.recCost_le_sqrt_depth_sqSum` | `QuantumQueryComplexity/TreeSearch/Optimal.lean` | |
| Lemma 44 (`lem:beta-tree-sampling`), Eq. (52) (`eq:beta-tree-combine`) | Seeded batch sampling on a tree | `MonoidProduct.tree_sampling` | `MonoidProduct/Ordered/TreeSampling.lean` | Dual cost `40·β·R·B·log(q+2)`. |
| Lemma 45 (`lem:beta-rank-doubling`) | Rank doubling | `MonoidProduct.hasDual_dblOut`, `MonoidProduct.costB_le`, `MonoidProduct.summary2_correct`, `MonoidProduct.amp_fail_le` | `MonoidProduct/Ordered/RankDoubling.lean`, `MonoidProduct/Ordered/LogRankCost.lean`, `MonoidProduct/Ordered/LogRankCorrect.lean`, `MonoidProduct/Ordered/LogRank.lean` | Formalized as the induction step of the cost and failure-probability recurrences rather than as one standalone lemma. |
| Eq. (58) (`eq:beta-doubling-iterated`) | `(C₂(β+2)L_n⁴)^{⌈log₂(β+2)⌉+2}√n` | `MonoidProduct.ordered_qQuery_third_le_logrank`, `MonoidProduct.ordered_qQuery_le_logrank` | `MonoidProduct/Quantum/OrderedLogApplications.lean` | `C₂ = 2^15`. |
| Theorem 46 (`thm:ordered-beta-log-product`) | See Main results | `MonoidProduct.ordered_qQuery_third_le_quasipoly`, `MonoidProduct.ordered_truthful_core_alg_quasipoly` | `MonoidProduct/Quantum/OrderedLogApplications.lean`, `MonoidProduct/Quantum/OrderedTruthful.lean` | |
| Remark 47 (`rem:ordered-formalization`) | Constants, oracle and error conventions of the formalization | `MonoidProduct.ordered_qQuery_le_five_halves`, `MonoidProduct.ordered_qQuery_le_logrank`, `MonoidProduct.ordered_exists_verified_core_alg_quasipoly` | `MonoidProduct/Quantum/OrderedApplications.lean`, `MonoidProduct/Quantum/OrderedLogApplications.lean`, `MonoidProduct/Quantum/OrderedVerified.lean` | Error-`1/10` forms, and the `β` verification queries. |

## 8. Applications: stock and unitriangular products

| Paper | Statement | Lean declaration(s) | File | Notes |
| --- | --- | --- | --- | --- |
| Proposition 48 (`prop:stock-beta`) | `M_P` is stably ordered, `β_{G_P} ≤ 4`, `O(√n log^{10}(n+2))` queries | `MonoidProduct.GenStock.gstock_isStableOrder`, `MonoidProduct.GenStock.gstock_isBreadthBound`, `MonoidProduct.GenStock.gstock_qQuery_third_le`, `MonoidProduct.GenStock.gstockProfit_qQuery_third_le`, `MonoidProduct.GenStock.gstock_sharp` | `MonoidProduct/Stock/GeneralPrices.lean` | Prices in any linearly ordered additive commutative group; bound `min{n, (2^29)^4·√n·L_n^{10}}`. The integer case is `MonoidProduct.StrictStock.strictProfit_qQuery_third_le` in `MonoidProduct/Quantum/StrictStockApplications.lean`. |
| Lemma 49 (`lem:path`) | Path formula for unitriangular tropical products; at most `t−s` strict transitions | `MonoidProduct.linProd_eq_sup_tpathMono`, `MonoidProduct.card_tpathStrict_le`, `MonoidProduct.exists_optimal_tpath`, `MonoidProduct.UTrop.wordProd_val_apply_eq_sup_tpath` | `MonoidProduct/Tropical/Path.lean` | |
| Corollary 50 (`cor:unitriangular-beta`) | `⟨G⟩` is finite; `β_G ≤ C(k+1,3)`; the quasipolynomial bound; `k = 1` is query-free | `MonoidProduct.utrop_closure_finite`, `MonoidProduct.utrop_isStableOrder`, `MonoidProduct.utrop_isBreadthBound_choose`, `MonoidProduct.utrop_qQuery_third_le_paper`, `MonoidProduct.utrop_qQuery_eq_zero` | `MonoidProduct/Tropical/Unitriangular.lean` | `C = 2^17`. The stock and signed-sum encodings of the surrounding text are `MonoidProduct.utropStockHom` and `MonoidProduct.utropSignedChain_wordProd`. |

## 9. Boolean unitriangular products

| Paper | Statement | Lean declaration(s) | File | Notes |
| --- | --- | --- | --- | --- |
| Theorem 51 (`thm:boolean-unitriangular`) | `β = C(k,2)`; the `ADV±` sandwich; `Q = Θ(min{n,k√n})`, and `0` at `k = 1` | `MonoidProduct.but_breadth_id`, `MonoidProduct.advPM_wordProd_but_sandwich`, `MonoidProduct.ut_qQuery_sandwich`, `MonoidProduct.but_qQuery_theta`, `MonoidProduct.ut_qQuery_eq_zero_dim_one`, `MonoidProduct.ut_oneHotQQuery_sandwich` | `MonoidProduct/UT/Breadth.lean`, `MonoidProduct/UT/Main.lean`, `MonoidProduct/Quantum/Applications.lean`, `MonoidProduct/Quantum/OneHotApplications.lean` | `min{n,k√n}/144 ≤ Q_{1/3} ≤ 73728·min{n,k√n}` for `k ≥ 2`, `n ≥ 1`. |
| Corollary 52 (`cor:jtrivial-division`) | `Q = O(√(n·min{n,C(τ,2)})) = O(min{n,τ√n})` for `J`-trivial `M` | `MonoidProduct.tau`, `MonoidProduct.jtrivial_qQuery_le_min`, `MonoidProduct.jtrivial_qQuery_le_min_tau` | `MonoidProduct/Simon/Main.lean`, `MonoidProduct/Quantum/Applications.lean`, `MonoidProduct/Width/PaperForms.lean` | Constant `147456`. Simon's theorem is formalized in `MonoidProduct/Simon/`. |

## 10. General aperiodic monoids: the AGS bound and Dyck obstruction

| Paper | Statement | Lean declaration(s) | File | Notes |
| --- | --- | --- | --- | --- |
| Theorem 53 (`thm:decomp`) | `x ∈ P_m` iff (U), (V), (C) and (W); the strict ideal drops | `MonoidProduct.orderedProd_eq_iff`, `MonoidProduct.twoIdeal_lt_of_mem_setE`, `MonoidProduct.twoIdeal_lt_of_mem_setF`, `MonoidProduct.twoIdeal_lt_of_mem_setG` | `MonoidProduct/Aperiodic/Decomposition.lean` | |
| Lemma 54 (`lem:prefix`) | Prefix search, cost `O(\|M\|·T(n)·λ·H_n)` for all `n ≥ 0` | `MonoidProduct.hasDual_prefixEvent`, `MonoidProduct.hasDual_suffixEvent` | `MonoidProduct/Aperiodic/Prefix.lean`, `MonoidProduct/Aperiodic/Suffix.lean` | Dual-cost form: cost `2H_n·(24√(\|M\|+1)·Q+2)`, `H_n = ⌈log₂(n+1)⌉+2`, from tests of dual cost `Q` for every `s` with `r ∈ sM` at every length `≤ n`. Valid for all `n` (including `n = 0, 1`), with `√\|M\|` in place of `\|M\|` and no amplification factor. |
| Proposition 55 (`prop:split`) | Splitting a word; at most `\|M\|²` pairs | `MonoidProduct.splitPairs`, `MonoidProduct.card_splitPairs_le`, `MonoidProduct.twoIdeal_lt_of_split_left`, `MonoidProduct.twoIdeal_lt_of_split_right` | `MonoidProduct/Aperiodic/Split.lean` | |
| Lemma 56 (`lem:infix`) | Infix search, cost `O(\|M\|³·B√n·λ²·H_n²)` for all `n ≥ 0` | `MonoidProduct.hasDual_badInfixFor_paper`, `MonoidProduct.hasDual_badInfixFor_strict`, `MonoidProduct.hasDual_badInfixFor`, `MonoidProduct.infixCost` | `MonoidProduct/Aperiodic/InfixPaper.lean`, `MonoidProduct/Aperiodic/InfixCost.lean` | Dual-cost form. `hasDual_badInfixFor_paper` has the paper's hypothesis (tests `P_s` of dual cost `B√ℓ` for every `s` with `MrM ⊆ MsM` and every length `ℓ ≤ n`) and cost `infixCost n M B = 8(⌈log₂(n+1)⌉+2)·24(24B√(\|M\|+1)·√(68n) + 2√(n+2))·24√(\|M\|²+1)·24√(⌊log₂ n⌋+1) = O(\|M\|^{3/2}·B√n·H_n^{3/2})` (using `B ≥ 1`, which holds since the test for `s = 1` at length one is nonconstant), valid for all `n`, with no amplification factor. The `_strict` form, used in the induction, asks for every strict parent of `m` instead. |
| Lemma 57 (`lem:ags-local-step`) | Localized AGS step with `A_{n₀} = 2^40(q+1)^5H²` | `MonoidProduct.hasDual_eqProd_localStep`, `MonoidProduct.qQuery_eqProd_localStep`, `MonoidProduct.qQuery_eqProd_localStep_paper`, `MonoidProduct.hasDual_eqProd_step_strict`, `MonoidProduct.agsStep` | `MonoidProduct/Quantum/PaperForms.lean`, `MonoidProduct/Aperiodic/Induction.lean` | Dual clause exactly with `A_{n₀}`; query clause with `c₀ = 37` (sharper: `294912·A_{n₀}·(B+1)·√n`), native model. |
| Theorem 58 (`thm:main-ags`) | `Q_{1/3} ≤ min{n, √n·((\|M\|+1)·log(n+2))^{O(d_J+1)}}`, absolute exponent constant | `MonoidProduct.ags_oneHotQQuery_le_paper`, `MonoidProduct.ags_qQuery_le_paper`, `MonoidProduct.ags_oneHotQQuery_le_display_logb`, `MonoidProduct.ags_qQuery_le_display_logb`, `MonoidProduct.ags_qQuery_le_min`, `MonoidProduct.advPM_wordProd_le`, `MonoidProduct.hasDual_eqProd` | `MonoidProduct/Quantum/AGSPaper.lean`, `MonoidProduct/Quantum/AGSApplications.lean`, `MonoidProduct/Aperiodic/Induction.lean` | Exponent constant `69` with the natural logarithm, every `n`, both oracle models (`…_le_paper`). The sharper explicit form `√n·(2^55(\|M\|+1)^6(log₂(n+1)+3)²)^{d_J+1}` (one-hot; `2^54` native) is `…_le_display_logb`. |
| (remark after Theorem 58 (`thm:main-ags`)) | `d_J = m` for the union semilattice | `MonoidProduct.UnionSet.jDepth_eq` | `MonoidProduct/Width/SmallClauses.lean` | |
| Theorem 61 (`thm:dyck-lb`) | `Q(Dyck_{k,n}) = Ω(c^k√n)`, and `Ω(n^{1−ε})` for `k ≥ c'_ε log₂ n` | `MonoidProduct.dyckLB_qQuery`, `MonoidProduct.sqrt_mul_sqrt_two_pow_le_advPM_dyck` | `MonoidProduct/Quantum/DyckLanguageLower.lean`, `MonoidProduct/Dyck/Lower.lean` | Proved in the library, not assumed: `c = 2^{1/20}`, even `n`, and `k ≥ 1` in the first part. |
| Proposition 62 (`prop:dyck-monoid`) | Normal form of `M_k`; `\|M_k\| = Θ(k³)`; aperiodic; `d_J = k+1`; neither `R`- nor `L`-trivial | `MonoidProduct.DyckTriple`, `MonoidProduct.DyckNF.toEnd_injective`, `MonoidProduct.card_dyckNF_closed`, `MonoidProduct.card_dyckNF_theta`, `MonoidProduct.jDepth_dyckNF`, `MonoidProduct.not_isRTrivialMonoid_dyckNF`, `MonoidProduct.not_isLTrivial_dyckNF`, `MonoidProduct.dyckNF_not_commutative` | `MonoidProduct/Dyck/Monoid/NormalForm.lean`, `MonoidProduct/Dyck/Monoid/Green.lean`, `MonoidProduct/Dyck/Breadth.lean` | The aperiodicity instance is in `Dyck/Monoid/Green.lean`. |
| Corollary 63 (`cor:dyck`) | `Q(Prod_{M_k,n}) = Ω(√n·c^{d_J})`; (i) no bound `f(\|M\|)√n` with `f = exp(o(\|M\|^{1/3}))`; (iii) `Ω(n^{1−ε})` at size `O(log³ n)` | `MonoidProduct.envD_dyck_qQuery_lower`, `MonoidProduct.envD_dyck_qQuery_lower_card`, `MonoidProduct.envD_dyck_no_subexp_bound`, `MonoidProduct.dyckNL_nearLinear_lower`, `MonoidProduct.dyck_qQuery_sandwich` | `MonoidProduct/Quantum/EnvelopeDisplays.lean`, `MonoidProduct/Quantum/DyckNearLinear.lean`, `MonoidProduct/Quantum/DyckApplications.lean` | Base `2^{1/20}` with leading constant `7/(11008·2^{1/20})`, every `n`. Clause (ii) compares this bound with Theorem 58. |
| Proposition 64 (`prop:dyck-breadth`) | `β_G(M_k) = β_{M_k}(M_k) = max{2k,3k−2}` | `MonoidProduct.breadth_dyck` | `MonoidProduct/Dyck/Breadth.lean` | |

## 11. A cube-root bound in terms of monoid size

The cube-root construction works with dual adversary costs throughout. A
lemma the paper phrases with query costs appears in Lean with the cost of an
all-pairs dual, or with the length- and alphabet-uniform contract
`HasWordProdDualPoly`, and is converted to a query bound once, at the end.

| Paper | Statement | Lean declaration(s) | File | Notes |
| --- | --- | --- | --- | --- |
| Lemma 65 (`lem:ags-green-stability`) | `a J b` and `aH ⊆ bH` ⇒ `a R b`, and dually | `MonoidProduct.rEq_of_twoIdeal_eq_of_rLe`, `MonoidProduct.lEq_of_twoIdeal_eq_of_lLe` | `MonoidProduct/Aperiodic/CubeRoot/Green.lean` | |
| Lemma 66 (`lem:ags-owner-cover`) | The regular-owner cover is onto and intertwines the actions | `MonoidProduct.exists_minimalOwner`, `MonoidProduct.ownerCover_surjective`, `MonoidProduct.ownerCover_intertwine` | `MonoidProduct/Aperiodic/CubeRoot/FiniteAction.lean` | |
| Lemma 67 (`lem:ags-action-compiler`) | Orbit endpoint and first death | `MonoidProduct.hasDual_actionPacket` | `MonoidProduct/Aperiodic/CubeRoot/ActionCompiler.lean` | Dual cost `2\|M\|(B√n + 2)`. |
| Lemma 68 (`lem:ags-target-action`) | The target-reachability action; `MtM ⊆ MpM ⊆ MeM` | `MonoidProduct.targetAction`, `MonoidProduct.targetAction_run_eq_iff`, `MonoidProduct.regHeight_drop` | `MonoidProduct/Aperiodic/CubeRoot/TargetAction.lean` | The owner is taken at the chosen point `p` of the component. |
| Proposition 69 (`prop:ags-axis-recurrence`), Eq. (†), p. 82 (`eq:ags-axis-solved`) | The regular-axis recurrence and its solution | `MonoidProduct.axisBoundUpTo_zero`, `MonoidProduct.axisBoundUpTo_succ`, `MonoidProduct.axisBoundUpTo_pow` | `MonoidProduct/Aperiodic/CubeRoot/AxisRecurrence.lean` | Under a horizon budget `ℓ + h ≤ H`. |
| Proposition 70 (`prop:ags-action-height`) | Action compiler by regular height | `MonoidProduct.hasDual_actionPacket_of_regHeight` | `MonoidProduct/Aperiodic/CubeRoot/AxisRecurrence.lean` | |
| Lemma 71 (`lem:ags-matrix-rank-ceiling`) | Equal rank ⇒ `J`-equivalent; strict regular chains have at most `d` steps | `MonoidProduct.twoIdeal_eq_of_mrank_eq`, `MonoidProduct.regHeight_le_deg` | `MonoidProduct/Aperiodic/CubeRoot/MatrixRank.lean` | |
| (matrix-image compiler) | Products in a faithful matrix image | `MonoidProduct.hasWordProdDualUpTo_of_faithful` | `MonoidProduct/Aperiodic/CubeRoot/MatrixWord.lean` | |
| Lemma 72 (`lem:ags-munn-decomposition`) | Surjective simple coordinates, nilpotent kernel, `d_J² ≤ \|J\|` | `MonoidProduct.PrincipalFactor.coordAlgHom_surjective`, `MonoidProduct.PrincipalFactor.ker_jointAlgHom_pow_card`, `MonoidProduct.PrincipalFactor.rank_sq_le_card_jClass` | `MonoidProduct/Aperiodic/CubeRoot/PrincipalMatrix.lean`, `MonoidProduct/Aperiodic/CubeRoot/MunnPackage.lean` | Over the full rational monoid algebra rather than the contracted one. |
| (small-coordinate assembly) | Assembly over the simple coordinates | `MonoidProduct.hasWordProdDualPoly_mrange`, `MonoidProduct.ApexPackage.bottomCoord_injective` | `MonoidProduct/Aperiodic/CubeRoot/Assembly.lean` | |
| Lemma 73 (`lem:ags-fixed-apex-peel`), Eq. (64) (`eq:ags-fixed-apex-drop`) | Fixed-apex Rees peel; `\|M/I_J\| ≤ \|M\| − d_J² + 1` | `MonoidProduct.ApexAdapter.hasWordProdDualPoly_apexCoord`, `MonoidProduct.ReesQuot.card_reesQuot_add_sq_le`, `MonoidProduct.ReesQuot.card_reesQuot_lt` | `MonoidProduct/Aperiodic/CubeRoot/ApexAdapter.lean`, `MonoidProduct/Aperiodic/CubeRoot/Rees.lean` | |
| Lemma 75 (`lem:ags-square-zero-lift`) | Square-zero product lift | `MonoidProduct.LocallyThin.liftsWordProd_of_locallyThin`, `MonoidProduct.LocallyThin.locallyThinKernel_of_squareZero` | `MonoidProduct/Aperiodic/CubeRoot/LocallyThinCompiler.lean`, `MonoidProduct/Aperiodic/CubeRoot/LocallyThin.lean` | No characteristic-zero hypothesis is needed. |
| (radical lift) | Lifting through the radical | `MonoidProduct.ApexPackage.radical_lift'`, `MonoidProduct.ApexPackage.hasWordProdDualPoly_tower` | `MonoidProduct/Aperiodic/CubeRoot/RadicalTower.lean` | |
| Proposition 76 (`prop:ags-cuberoot-recurrence`), Eq. (69) (`eq:ags-cuberoot-recurrence-solved`) | `C_N ≤ (NL)^{O(t + (N/t²+1)log N)}` for every `t ≥ 2` | `MonoidProduct.solvRec_hasWordProdDualPoly`, `MonoidProduct.solvRec_qQuery_le`, `MonoidProduct.ApexPackage.hasWordProdDualPoly_step`, `MonoidProduct.hasWordProdDualPoly_rec` | `MonoidProduct/Aperiodic/CubeRoot/SolvedRecurrence.lean`, `MonoidProduct/Aperiodic/CubeRoot/Assembly.lean`, `MonoidProduct/Aperiodic/CubeRoot/Main.lean` | The induction runs over monoids of bounded order rather than through a maximum `C_s`; explicit exponent `256·(t + (s/t²+1)⌈log₂(s+2)⌉)`. |
| Theorem 77 (`thm:ags-cuberoot-size`) | See Main results | `MonoidProduct.aperiodic_qQuery_final_exact`, `MonoidProduct.aperiodic_qQuery_paper_real` | `MonoidProduct/Quantum/CubeRootApplications.lean` | |
| Proposition 78 (`prop:dyck-munn-peel`) | (i) inverse monoid; (ii) Brandt principal factors, `d_{J_s} = s+1`; (iii) `ℚ₀[M_k] ≅ ⊕ M_{s+1}(ℚ)` with zero radical; (iv) `M_k/I_k ≅ M_{k−1}` | `MonoidProduct.DyckNF.inv`, `MonoidProduct.mul_inv_mul`, `MonoidProduct.live_mul_live_of_eq`, `MonoidProduct.dyck_sandwichMat_rank`, `MonoidProduct.dyck_card_jClass`, `MonoidProduct.dyckContractedEquiv`, `MonoidProduct.jacobson_dyckContracted`, `MonoidProduct.peelHom`, `MonoidProduct.peel_injOn`, `MonoidProduct.card_dyckNF_succ` | `MonoidProduct/Dyck/Monoid/Peel.lean`, `MonoidProduct/Dyck/Monoid/Sandwich.lean`, `MonoidProduct/Dyck/Monoid/Algebra.lean` | |
| Proposition 79 (`prop:brandt-two-colour`) | `q₂ ≤ q_k ≤ C(q₂ + √n)`; `Ω(√n) ≤ Q ≤ O(√n log^A(n+2))` | `MonoidProduct.Infix.brandt_two_colour`, `MonoidProduct.Infix.brandt_qQuery_theta`, `MonoidProduct.Infix.brandt_qQuery_sqrt_log` | `MonoidProduct/Quantum/BrandtTwoColour.lean` | `C = 10^8`; the final display holds with `A = 1`. |
| Theorem 80 (`thm:aperiodic-envelope`) | `𝒬_ap(N,n) ≤ min{n, √n·2^{CN^{1/3}}L(n)^{CN^{1/3}log^{1/3}(N+2)}}`; `𝒬_ap(N,n) ≥ √n·2^{bN^{1/3}}` for `N₀ ≤ N ≤ a log³(n+2)` | `MonoidProduct.aperiodicEnvelope`, `MonoidProduct.envD_aperiodic_envelope`, `MonoidProduct.envD_aperiodicEnvelope_le_display`, `MonoidProduct.envD_aperiodicEnvelope_lower_paper` | `MonoidProduct/Quantum/Envelope.lean`, `MonoidProduct/Quantum/EnvelopeDisplays.lean` | `aperiodicEnvelope N n` is the supremum over aperiodic monoids of order at most `N`, in the native model. |
| Corollary 81 (`cor:aperiodic-envelope-transition`) | `N ≥ C_ε log³(n+2) ⇒ Ω(n^{1−ε})`; `N ≥ ⌊n/2⌋+1 ⇒ Θ(n)` | `MonoidProduct.dyckNL_aperiodicEnvelope_nearLinear`, `MonoidProduct.aperiodic_envelope_linear` | `MonoidProduct/Quantum/DyckNearLinear.lean`, `MonoidProduct/Quantum/Envelope.lean` | `(7/11008)·n ≤ 𝒬_ap(N,n) ≤ n` in the linear regime. |

## Not formalized in this release

Parts of Section 6.3 and all of Section 6.4 are not yet formalized:

- Section 6.3 (`sec:graph-certificates`):
  - the model comparisons Eq. (35) (`eq:graph-model-comparison`), Eq. (36)
    (`eq:graph-certificate-list`) and Eq. (37) (`eq:graph-certificate-matrix`);
  - the query bounds of Table 1 (`tab:graph-certificates`) and of the
    surrounding paragraphs;
  - the certificate sizes for planarity, proper minor-closed classes,
    outerplanarity, embeddability in a fixed surface and bounded treewidth.

  The certificate sizes for the component partition, connectivity, `s`–`t`
  connectivity, two-colourings, bipartiteness and cycle detection, and
  Proposition 34, are formalized (see Section 6 above).
- Section 6.4 (`sec:failure-profiles`): the edge- and vertex-failure
  profiles, Eq. (38) (`eq:edge-failure-profile`) and Eq. (39)
  (`eq:vertex-failure-profile`), their query bounds Eq. (40)
  (`eq:failure-profile-queries`) with the bridge, articulation-point and
  `k`-connectivity readouts, Proposition 35
  (`prop:failure-profile-complexity`), and Eq. (41)
  (`eq:profile-enumeration-lower`).

Every other numbered theorem, lemma, proposition and corollary of the paper
has a Lean counterpart above. The following parts of examples are cited
from the literature and are not formalized:

- Example 1: the maximum-finding lower bound;
- Example 2: the query lower bound `Ω(min{n,√(nm)})`.

Some statements are formalized in a slightly different form:

- Lemma 38, Lemma 45: every clause is proved for
  general parameters; the packaged cost bounds are proved in the iterated
  form used by Theorem 46 (see Remark 47).
- Several intermediate lemmas of Section 4 and Section 10 are stated for
  adversary duals (`HasDual`); the query forms follow from the library's
  conversions.
