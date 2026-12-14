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
  `b_f` for graphs is `strongCertificateSize f` over this universe. The
  graph query models are `qList f n` (edge lists `Fin n → Option (Edge V)`),
  `qMatrix f` (one bit per pair, `Edge V → Bool`) and `qAdj f deg` (valid
  adjacency arrays with the public degree vector `deg`); `qAdjEdges f m` is
  the worst case of `qAdj` over the degree vectors of graphs with `m`
  edges, the paper's `Q_adj(f; m)`.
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

Section 6 (`sec:commutative-applications`) is formalized. Sections 6.1
(`sec:strong-certificates`), 6.2 (`sec:matroid-bases`) and 6.3
(`sec:graph-certificates`) are formalized: the representation of graphs,
the three query models and their comparison, the strong-certificate sizes
and query bounds for the component partition, two-colourings and cycle
detection, Proposition 34, planarity, every fixed proper minor-closed class
(through graph minors and Mader's theorem), outerplanarity, embeddability in
a fixed surface and bounded treewidth.

Some of these notions are defined combinatorially, with their equivalence to
the topological notions cited, not formalized:
- planarity, by a rotation system (a cyclic order of the edges at each
  vertex) whose faces satisfy Euler's formula in every component with an
  edge, a combinatorial embedding of genus `0`;
- outerplanarity, by planarity of the graph with a new vertex adjacent to
  every vertex (Chartrand–Harary);
- embeddability in a surface, by embedding schemes (rotation systems with
  twisted edges) and the Euler genus of their traced faces.

Graph minors (by minor models) and tree decompositions are the usual
combinatorial definitions.

Some statements are generic infrastructure whose hypotheses assume a
certificate or edge bound: the `_of_le` and `_of_bound` query forms,
`sparseYes_strongCertificateSize_le` and
`strongCertificateSize_le_mul_of_linear`. Every application also has an
unconditional endpoint about its actual property or output, listed in its
own row.

Section 6.4 (`sec:failure-profiles`) is formalized: both failure profiles, their certificates and
query bounds, the bridge, articulation-point and connectivity readouts, the
enumeration lower bound Eq. (41), and Proposition 35 with both halves for
both profiles. The paper cites the sparse vertex-connectivity certificate
(Nagamochi–Ibaraki); here it is proved, with at most `2kv` edges, by a
greedy construction and a Mader-type count rather than by
Nagamochi–Ibaraki's scan-first search.

The open parts are listed under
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
| (paragraph "Query models") | `Q_list(f; n)`: a list of `n` entries in `binom(V, 2) ∪ {⊥}`, in any order, with nulls and repetitions; `Q_matrix(f)`: one adjacency bit per pair of distinct vertices; `Q_adj(f; m)`: public degrees, a query to `(u, j)` returns the `j`th neighbour of `u` | `MonoidProduct.Graph.qList`, `MonoidProduct.Graph.qMatrix`, `MonoidProduct.Graph.matrixGraph`, `MonoidProduct.Graph.mem_matrixGraph`, `MonoidProduct.Graph.matrixGraph_indicator`, `MonoidProduct.Graph.matrixGraph_injective`, `MonoidProduct.Graph.IsAdjArray`, `MonoidProduct.Graph.adjGraph`, `MonoidProduct.Graph.adjGraph_adj`, `MonoidProduct.Graph.sum_deg_eq_two_mul_card_adjGraph`, `MonoidProduct.Graph.exists_adjArray`, `MonoidProduct.Graph.qAdj`, `MonoidProduct.Graph.qAdjEdges`, `MonoidProduct.Graph.qAdj_le_qAdjEdges`, `MonoidProduct.Graph.qQuery_recordSet_eq_qList` | `MonoidProduct/Graph/QueryModels.lean` | Error `1/3`, native oracle. A valid adjacency array (`IsAdjArray`) has no loops, no repeated neighbour in a row and symmetric adjacency, and the rows may be in any order; `qAdj f deg` is `qQueryOn` on this promise. Row `u` is the neighbourhood of `u` (`adjGraph_adj`), and `∑ u, deg u = 2m` (`sum_deg_eq_two_mul_card_adjGraph`). Every graph has exactly one matrix and at least one array. The read-all caps are `qList_le`, `qMatrix_le` and `qAdj_le`. `qAdjEdges f m` is the supremum of `qAdj f deg` over `∑ u, deg u = 2m`. |
| Eq. (35) (`eq:graph-model-comparison`) | `Q_matrix(f) ≤ 2·Q_list(f; C(v, 2))` and `Q_adj(f; m) ≤ 2·Q_list(f; 2m)` | `MonoidProduct.Graph.qMatrix_le_two_mul_qList`, `MonoidProduct.Graph.qAdj_le_two_mul_qList`, `MonoidProduct.Graph.qAdjEdges_le_two_mul_qList`, `MonoidProduct.qQueryOn_positionAlphabetMap_le`, `MonoidProduct.qQueryOn_reindex`, `MonoidProduct.qQuery_comp_reindex` | `MonoidProduct/Graph/QueryModels.lean`, `MonoidProduct/Quantum/PositionAlphabet.lean`, `MonoidProduct/Quantum/Reindex.lean` | In `ℕ`, for every `f`. The virtual list entry at a position is a public function of the position and the one answer there (`matrixEntry`, `adjEdge`). A query to it costs two queries, including the uncomputation (`qQueryOn_positionAlphabetMap_le`, a position-dependent form of QuantumQueryComplexity's `qQueryOn_alphabetMap_le`). Renaming the positions to `Fin C(v, 2)` or `Fin (∑ u, deg u)` is free (`qQueryOn_reindex`). The form for a fixed degree vector, `qAdj f deg ≤ 2·qList f (∑ u, deg u)`, implies the paper's. |
| Eq. (36) (`eq:graph-certificate-list`) | `Q_list(f; n) = O(min{n, √(n·b_f)})` | `MonoidProduct.Graph.qList_le_min_sqrt`, `MonoidProduct.Graph.qList_le_min_sqrt_of_le` | `MonoidProduct/Graph/Quantum.lean` | `Q_list(f; n) ≤ min{n, 2^18·√(n·b_f)}` for every `n`: Corollary 30 with the universe `Edge V`. |
| Eq. (37) (`eq:graph-certificate-matrix`) | `Q_matrix(f) = O(v·√b_f)` and `Q_adj(f; m) = O(min{m, √(m·b_f)})` | `MonoidProduct.Graph.qMatrix_le_min_sqrt`, `MonoidProduct.Graph.qMatrix_le_mul_sqrt`, `MonoidProduct.Graph.qAdj_le_min_sqrt`, `MonoidProduct.Graph.qAdjEdges_le_min_sqrt`, `MonoidProduct.Graph.qAdjEdges_le_mul_min`, `MonoidProduct.Graph.qMatrix_le_min_sqrt_of_le`, `MonoidProduct.Graph.qMatrix_le_mul_sqrt_of_le`, `MonoidProduct.Graph.qAdj_le_min_sqrt_of_le`, `MonoidProduct.Graph.qAdjEdges_le_min_sqrt_of_le` | `MonoidProduct/Graph/Quantum.lean` | `Q_matrix(f) ≤ min{C(v, 2), 2^18·√(C(v, 2)·b_f)} ≤ 2^18·v·√b_f`; `qAdj f deg ≤ min{∑ u, deg u, 2^18·√((∑ u, deg u)·b_f)}`, hence `Q_adj(f; m) ≤ min{2m, 2^19·√(m·b_f)} ≤ 2^19·min{m, √(m·b_f)}`. These apply the encoded form of Corollary 30 to the virtual lists directly, so they keep the constant `2^18` rather than paying the factor two of Eq. (35). The `_of_le` forms take any bound `b_f ≤ b`. |
| Table 1 (`tab:graph-certificates`), first three rows | `Q_matrix = O(v^{3/2})` for connected components, bipartiteness and proper two-colourings, and cycle detection | `MonoidProduct.Graph.connectedComponents_qMatrix_le_mul_sqrt`, `MonoidProduct.Graph.twoColorings_qMatrix_le_mul_sqrt`, `MonoidProduct.Graph.cycle_qMatrix_le_mul_sqrt`, `MonoidProduct.Graph.connectivity_qMatrix_le_mul_sqrt`, `MonoidProduct.Graph.stConnectivity_qMatrix_le_mul_sqrt`, `MonoidProduct.Graph.bipartite_qMatrix_le_mul_sqrt`, `MonoidProduct.Graph.properTwoColoring_qMatrix_le_mul_sqrt` | `MonoidProduct/Graph/Quantum.lean` | `≤ 2^18·v·√v` for the full outputs (the component partition and the set of all proper two-colourings) and their readouts. The certificate-size column is in the rows below. The planarity and minor-closed rows are in the rows below. |
| (paragraph "Connected components") | Partitions combine by their join; a spanning forest `H ⊆ G` preserves `π` after every extension, so `b_π ≤ v - 1`; connectivity and `s`–`t` connectivity | `MonoidProduct.Graph.connectedComponents`, `MonoidProduct.Graph.mem_connectedComponents`, `MonoidProduct.Graph.extensionEquiv_connectedComponents_iff`, `MonoidProduct.Graph.isStrongCertificate_connectedComponents`, `MonoidProduct.Graph.hasStrongCertificateBound_connectedComponents`, `MonoidProduct.Graph.connectedComponents_strongCertificateSize_le`, `MonoidProduct.Graph.connectivity_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_isConnected`, `MonoidProduct.Graph.stConnectivity_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_isSTConnected` | `MonoidProduct/Graph/Components.lean` | `π(S)` is recorded by its labelled reachability relation, a `Finset (V × V)`. Spanning forests come from Mathlib (`exists_isAcyclic_reachable_eq_le`), and a forest has at most `v - 1` edges (`card_le_of_isAcyclic`). Connectivity is Mathlib's `Connected`, which is false on the empty vertex set. Query bounds `Q_list ≤ min{n, 2^18·√(n(v−1))}`, `Q_matrix ≤ min{C(v, 2), 2^18·√(C(v, 2)(v−1))}` and `Q_adj(·; m) ≤ min{2m, 2^19·√(m(v−1))}`: `connectedComponents_qList_le`, `connectedComponents_qMatrix_le`, `connectedComponents_qAdjEdges_le`, and the same with `connectivity_` and `stConnectivity_` (`MonoidProduct/Graph/Quantum.lean`). |
| (paragraph "Bipartiteness") | `𝒞(G ∪ H) = 𝒞(G) ∩ 𝒞(H)`; `b_𝒞 ≤ v`; the output decides bipartiteness and supplies a proper two-colouring | `MonoidProduct.Graph.twoColorings`, `MonoidProduct.Graph.mem_twoColorings`, `MonoidProduct.Graph.twoColorings_union`, `MonoidProduct.Graph.extensionEquiv_twoColorings_iff`, `MonoidProduct.Graph.hasStrongCertificateBound_twoColorings`, `MonoidProduct.Graph.twoColorings_strongCertificateSize_le`, `MonoidProduct.Graph.bipartite_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_isBipartite`, `MonoidProduct.Graph.properTwoColoring_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_properTwoColoring` | `MonoidProduct/Graph/TwoColorings.lean` | `twoColorings S` is the set of all proper maps `V → Fin 2`; bipartiteness is Mathlib's `IsBipartite`. For a nonbipartite graph, the certificate is a spanning forest plus one edge that violates a colouring of the forest, rather than an odd cycle, because Mathlib does not yet characterize bipartite graphs by odd cycles. Both certificates have at most `v` edges. `properTwoColoring` is a fixed choice from `𝒞(S)`, or `none`. Query bounds with `v` in place of `v−1`: `twoColorings_qList_le`, `twoColorings_qMatrix_le`, `twoColorings_qAdjEdges_le`, and the same with `bipartite_` and `properTwoColoring_` (`MonoidProduct/Graph/Quantum.lean`). |
| (paragraph "Cycle detection") | Strong certificates of at most `v` edges | `MonoidProduct.Graph.hasCycle`, `MonoidProduct.Graph.hasCycle_eq_true_iff`, `MonoidProduct.Graph.isAcyclic_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_isAcyclic`, `MonoidProduct.Graph.cycle_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_hasCycle` | `MonoidProduct/Graph/Sparse.lean` | Proved by Proposition 34 for acyclicity with the forest bound `L = v - 1`, then negation. A graph of at most `v - 1` edges certifies itself, and any `v` edges of a larger graph certify it. The paper retains a simple cycle instead; both certificates have at most `v` edges. Query bounds: `cycle_qList_le`, `cycle_qMatrix_le`, `cycle_qAdjEdges_le` (`MonoidProduct/Graph/Quantum.lean`). |
| Proposition 34 (`prop:sparse-certificates`) | If every graph satisfying `P` has at most `L` edges, `0 ≤ L < C(v, 2)`, then `b_P ≤ L + 1`, with no closure or monotonicity assumption | `MonoidProduct.Graph.sparseYes_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_of_sparseYes`, `MonoidProduct.Certificates.sparseYes_strongCertificateSize_le`, `MonoidProduct.Certificates.hasStrongCertificateBound_min_of_sparseYes`, `MonoidProduct.Certificates.hasStrongCertificateBound_of_sparseYes` | `MonoidProduct/Graph/Sparse.lean`, `MonoidProduct/Certificates/Sparse.lean` | For a decidable property of `SimpleGraph V`, Lean proves `b_P ≤ min(C(v, 2), L + 1)` with no hypothesis on `L`; the paper's form follows. The generic form holds over any finite universe `U`: `b_P ≤ min(\|U\|, L + 1)`. Query bounds with `L + 1`: `sparseYes_qList_le`, `sparseYes_qMatrix_le`, `sparseYes_qMatrix_le_mul_sqrt`, `sparseYes_qAdjEdges_le` (`MonoidProduct/Graph/Quantum.lean`). |
| (paragraph "Planarity and minor-closed properties"), the definition | Planar graphs | `MonoidProduct.Graph.RotationSystem`, `MonoidProduct.Graph.dartReverse`, `MonoidProduct.Graph.RotationSystem.face`, `MonoidProduct.Graph.RotationSystem.Face`, `MonoidProduct.Graph.RotationSystem.Face.component`, `MonoidProduct.Graph.RotationSystem.facesIn`, `MonoidProduct.Graph.componentEdges`, `MonoidProduct.Graph.dartsIn`, `MonoidProduct.Graph.RotationSystem.IsSpherical`, `MonoidProduct.Graph.IsPlanar`, `MonoidProduct.Graph.isPlanar`, `MonoidProduct.Graph.isPlanar_eq_true_iff`, `MonoidProduct.Graph.isPlanar_bot`, `MonoidProduct.Graph.k4Rotation`, `MonoidProduct.Graph.isPlanar_top_four`, `MonoidProduct.Graph.natCard_k4Face`, `MonoidProduct.Graph.not_isPlanar_top_five`, `MonoidProduct.Graph.not_isPlanar_completeBipartite_three_three` | `MonoidProduct/Graph/Planar.lean`, `MonoidProduct/Graph/PlanarExamples.lean`, `MonoidProduct/Graph/PlanarCertificate.lean` | Mathlib has no planar graphs. A rotation system is a permutation of Mathlib's darts that keeps each dart's tail and is one cycle on the darts at every vertex; its faces are the cycles of `d ↦ rot (d.symm)`. `IsPlanar G` asks for a rotation system with `V + F = E + 2` in every connected component with an edge, counting that component's vertices, faces and edges: a combinatorial embedding of genus `0` of each component (Mohar–Thomassen, Gross–Tucker; Gonthier's Four Colour Theorem defines planar maps by the same Euler condition). Its equivalence with drawings in the plane (the Heffter–Edmonds rotation principle and Euler's formula for surfaces) is cited, not formalized. Sanity checks: graphs without edges and `K₄` are planar (an explicit rotation system with four triangular faces), `K₅` and `K₃,₃` are not; `K₃,₃` has only `9 ≤ 3·6 − 6` edges. |
| (paragraph "Planarity and minor-closed properties") | A simple planar graph on `v ≥ 3` vertices has at most `3v − 6` edges, so `b_planar ≤ min{C(v, 2), 3v − 5}` and `Q_list(planar; n) = O(min{n, √(nv)})`; Table 1 (`tab:graph-certificates`), planarity row: `Q_matrix = O(v^{3/2})` | `MonoidProduct.Graph.IsPlanar.ncard_edgeSet_le`, `MonoidProduct.Graph.IsPlanar.ncard_edgeSet_le_of_colorable`, `MonoidProduct.Graph.RotationSystem.three_le_ncard_sameCycle`, `MonoidProduct.Graph.RotationSystem.four_le_ncard_sameCycle`, `MonoidProduct.Graph.RotationSystem.mul_ncard_facesIn_le`, `MonoidProduct.Graph.ncard_dartsIn_eq`, `MonoidProduct.Graph.RotationSystem.IsSpherical.mul_le_of_faces`, `MonoidProduct.Graph.mul_ncard_edgeSet_add_le`, `MonoidProduct.Graph.card_le_of_isPlanar`, `MonoidProduct.Graph.planarity_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_isPlanar`, `MonoidProduct.Graph.planarity_qList_le`, `MonoidProduct.Graph.planarity_qMatrix_le`, `MonoidProduct.Graph.planarity_qMatrix_le_mul_sqrt`, `MonoidProduct.Graph.planarity_qAdjEdges_le`, `MonoidProduct.Graph.ncard_edgeSet_top_four` | `MonoidProduct/Graph/Planar.lean`, `MonoidProduct/Graph/PlanarCertificate.lean` | The edge bound counts face lengths. In a component with at least three vertices every face has at least three darts (a face of length two is an isolated edge), so Euler's formula gives `E ≤ 3V − 6` there; summing over the components, with those of one or two vertices counted separately, gives `\|E\| ≤ 3v − 6` for every planar graph on `v ≥ 3` vertices, connected or not. Two-colourable planar graphs have at most `2v − 4` edges, since their faces have at least four darts. `K₄` attains `3v − 6`. The certificate bound holds for every `v`: for `v ≥ 3` it is Proposition 34 with `L = 3v − 6`, and for `v ≤ 2` it is the cap `C(v, 2)`, then equal to `3v − 5` in `ℕ`. `Q_list ≤ min{n, 2^18·√(n(3v − 5))}` and `Q_matrix ≤ 2^19·v·√v`. The certificate argument does not need planarity to be closed under subgraphs; that closure is proved separately (next row). |
| (paragraph "Planarity and minor-closed properties"), planar subgraphs | Not a statement of the paper: Euler's inequality `V_c + F_c ≤ E_c + 2` in every component with an edge, for every rotation system, and planarity is closed under subgraphs and induced subgraphs | `MonoidProduct.Graph.cycleCount`, `MonoidProduct.Graph.cycleCount_mul_swap_of_sameCycle`, `MonoidProduct.Graph.cycleCount_mul_swap_of_not_sameCycle`, `MonoidProduct.Graph.bypass`, `MonoidProduct.Graph.eraseOne`, `MonoidProduct.Graph.cycleCount_eraseOne`, `MonoidProduct.Graph.eraseTwo`, `MonoidProduct.Graph.cycleCount_eraseTwo_add`, `MonoidProduct.Graph.cycleCount_permCongr`, `MonoidProduct.Graph.RotationSystem.eulerDefect`, `MonoidProduct.Graph.RotationSystem.completedFaceCount`, `MonoidProduct.Graph.RotationSystem.deleteEdge`, `MonoidProduct.Graph.RotationSystem.deleteEdge_face`, `MonoidProduct.Graph.RotationSystem.sameCycle_face_of_isBridge`, `MonoidProduct.Graph.natCard_connectedComponent_deleteEdges_of_isBridge`, `MonoidProduct.Graph.RotationSystem.eulerDefect_deleteEdge_of_sameCycle`, `MonoidProduct.Graph.RotationSystem.eulerDefect_deleteEdge_le`, `MonoidProduct.Graph.RotationSystem.eulerDefect_nonneg`, `MonoidProduct.Graph.RotationSystem.componentDefect`, `MonoidProduct.Graph.RotationSystem.eulerDefect_eq_finsum`, `MonoidProduct.Graph.RotationSystem.ncard_supp_add_ncard_facesIn_le`, `MonoidProduct.Graph.RotationSystem.isSpherical_iff_eulerDefect_eq_zero`, `MonoidProduct.Graph.RotationSystem.IsSpherical.deleteEdge`, `MonoidProduct.Graph.RotationSystem.IsSpherical.sameCycle_face_iff`, `MonoidProduct.Graph.RotationSystem.restrict`, `MonoidProduct.Graph.RotationSystem.IsSpherical.restrict`, `MonoidProduct.Graph.RotationSystem.IsSpherical.of_isAcyclic`, `MonoidProduct.Graph.IsPlanar.mono`, `MonoidProduct.Graph.IsPlanar.deleteEdges`, `MonoidProduct.Graph.IsPlanar.induce` | `MonoidProduct/Graph/RotationPermutation.lean`, `MonoidProduct/Graph/RotationDeletion.lean`, `MonoidProduct/Graph/PlanarSubgraph.lean` | The Euler defect `Δ = 2C − V + E − F̂` counts the components `C`, isolated vertices included, and the completed faces `F̂`, with one extra face for each isolated vertex. Deleting an edge erases its two darts from the rotation, and the faces become those of `face * swap a a.symm` with the two darts erased. The darts of a bridge lie on one face, so `Δ` does not change when deleting a bridge or an edge whose darts lie on two faces, and drops by two otherwise; from the edgeless graph, `Δ ≥ 0` for every rotation system, and in every component, by restricting to the component. A rotation system is spherical exactly when `Δ = 0`, and deleting an edge keeps it spherical. Subgraphs follow by deleting edges one at a time, and induced subgraphs by deleting the edges leaving the set and restricting to it. No topology is used. Sanity checks: the rotation system of `K₄` has defect zero and stays spherical after deleting an edge on a cycle, and after deleting a bridge; deleting the edge of `K₂` isolates both ends; every rotation system of `K₅` has positive defect. |
| (paragraph "Planarity and minor-closed properties"), planar minors | Not a statement of the paper: planarity is closed under edge contraction and minors, so a planar graph has no `K₅` minor and no `K₃,₃` minor (the easy direction of Wagner's theorem); planarity is a proper minor-closed class | `MonoidProduct.Graph.contractVertex`, `MonoidProduct.Graph.contractVertex_eq_iff`, `MonoidProduct.Graph.contractEdge_adj_contractVertex`, `MonoidProduct.Graph.natCard_connectedComponent_contractEdge`, `MonoidProduct.Graph.IsConnectedSet.image_of_eq_or_adj`, `MonoidProduct.Graph.IsConnectedSet.exists_adj_of_ne`, `MonoidProduct.Graph.MinorModel.contractEdge`, `MonoidProduct.Graph.contractDart`, `MonoidProduct.Graph.contractDartEquiv`, `MonoidProduct.Graph.RotationSystem.contract`, `MonoidProduct.Graph.RotationSystem.contract_face`, `MonoidProduct.Graph.RotationSystem.completedFaceCount_contract`, `MonoidProduct.Graph.RotationSystem.eulerDefect_contract`, `MonoidProduct.Graph.RotationSystem.IsSpherical.contract`, `MonoidProduct.Graph.thinEdges`, `MonoidProduct.Graph.contractEdge_deleteEdges_thinEdges`, `MonoidProduct.Graph.IsPlanar.contractEdge`, `MonoidProduct.Graph.IsPlanar.of_injective`, `MonoidProduct.Graph.IsPlanar.of_minor`, `MonoidProduct.Graph.IsPlanar.not_isMinor_top_five`, `MonoidProduct.Graph.IsPlanar.not_isMinor_completeBipartite_three_three`, `MonoidProduct.Graph.IsPlanar.wagner_easy`, `MonoidProduct.Graph.isMinorClosed_isPlanar`, `MonoidProduct.Graph.isProperClass_isPlanar` | `MonoidProduct/Graph/MinorContraction.lean`, `MonoidProduct/Graph/PlanarContraction.lean`, `MonoidProduct/Graph/PlanarMinor.lean`, `MonoidProduct/Graph/Wagner.lean` | Contracting an edge whose ends have no common neighbour maps the other darts one to one onto the darts of the contraction; the rotation splices the cycles around the two ends by the transposition of the edge's darts and erases both, and the faces are the old faces with the two darts erased. One vertex and one edge are lost, the components stay, and the completed faces stay (a single-edge component loses its face and gains an isolated vertex), so the Euler defect does not change. Common neighbours are thinned away first by deleting the edges from one end to them, which does not change the contraction. Minor models pass through the contraction of an edge inside a branch set; by induction on the number of vertices, a model with single-vertex branch sets remains, an injective homomorphism, whose domain is planar by the subgraph and induced-subgraph closure. The converse, that graphs without these minors are planar (Wagner, Kuratowski), is not formalized. Sanity checks: contracting `K₂`, a leaf edge of a star, an edge of a `4`-cycle and an edge of `K₄` (with two common neighbours) keeps explicit spherical rotation systems spherical; the Petersen graph, with `15 ≤ 3·10 − 6` edges, is not planar since it has a `K₅` minor. |
| (graph connectivity and separations) | Not a statement of the paper: `k`-connectivity, proper separations and their marker-edge minors, and arcs of cyclic lists | `MonoidProduct.Graph.IsKConnected`, `MonoidProduct.Graph.isVertexConnected_eq_true_iff_isKConnected`, `MonoidProduct.Graph.IsKConnected.mono`, `MonoidProduct.Graph.IsKConnected.le_ncard_neighborSet`, `MonoidProduct.Graph.IsKConnected.induce_ne`, `MonoidProduct.Graph.induceInduceIso`, `MonoidProduct.Graph.exists_minimum_separator`, `MonoidProduct.Graph.IsProperSeparation`, `MonoidProduct.Graph.exists_isProperSeparation`, `MonoidProduct.Graph.IsProperSeparation.natCard_lt_left`, `MonoidProduct.Graph.exists_adj_reachable`, `MonoidProduct.Graph.isMinor_sup_edge_induce_left`, `MonoidProduct.Graph.isMinor_sup_edge_induce_right`, `MonoidProduct.Graph.NoKuratowskiMinor`, `MonoidProduct.Graph.NoKuratowskiMinor.of_isMinor`, `MonoidProduct.Graph.IsCycleList`, `MonoidProduct.Graph.startAt`, `MonoidProduct.Graph.cycDist`, `MonoidProduct.Graph.arc`, `MonoidProduct.Graph.closedArc`, `MonoidProduct.Graph.mem_arc_iff`, `MonoidProduct.Graph.arc_rotate`, `MonoidProduct.Graph.arc_append_arc`, `MonoidProduct.Graph.arc_append_arc_self`, `MonoidProduct.Graph.IsConsecutive`, `MonoidProduct.Graph.exists_isConsecutive_mem_arc`, `MonoidProduct.Graph.IsCycleList.isConnectedSet_arc` | `MonoidProduct/Graph/WagnerConnectivity.lean`, `MonoidProduct/Graph/CycleArcs.lean` | `IsKConnected G k` asks for more than `k` vertices and connectivity after deleting any fewer than `k`, as the readout `isVertexConnected` does. A proper separation has sides covering the vertices, no edge between the parts outside the other side, and both those parts nonempty; a minimum separator gives one, with one component of the rest on one side. For a separator `{x, y}` of a `2`-connected graph, adding the edge `xy` to either side gives a minor of the graph, even when `xy` is not an edge: the branch set of `x` absorbs a component on the other side. Arcs of a cyclic list run from a vertex, included, forward to another, excluded, and are read from the rotation starting at the first; they do not depend on that rotation. Sanity checks: `C₄` is `2`-connected but not `3`-connected, and its separator `{0, 2}` gives triangle minors; `K₄` is `3`-connected. |
| (rotation systems: face walks) | Not a statement of the paper: the faces of a rotation system read as walks, and rotation systems carried along isomorphisms | `MonoidProduct.Graph.orbitList`, `MonoidProduct.Graph.nodup_orbitList`, `MonoidProduct.Graph.mem_orbitList_iff`, `MonoidProduct.Graph.getElem_orbitList_succ_mod`, `MonoidProduct.Graph.orbitList_pow_apply`, `MonoidProduct.Graph.isRotated_orbitList`, `MonoidProduct.Graph.orbitList_eq_of_getElem`, `MonoidProduct.Graph.isRotated_orbitList_of_mem`, `MonoidProduct.Graph.orbitList_permCongr`, `MonoidProduct.Graph.RotationSystem.faceDarts`, `MonoidProduct.Graph.RotationSystem.faceWalk`, `MonoidProduct.Graph.RotationSystem.two_le_length_faceDarts`, `MonoidProduct.Graph.RotationSystem.mem_faceWalk_iff`, `MonoidProduct.Graph.RotationSystem.adj_getElem_faceWalk`, `MonoidProduct.Graph.RotationSystem.isCycleList_faceWalk`, `MonoidProduct.Graph.RotationSystem.nodup_faceWalk_iff`, `MonoidProduct.Graph.RotationSystem.isRotated_faceWalk`, `MonoidProduct.Graph.RotationSystem.mapIso`, `MonoidProduct.Graph.RotationSystem.face_mapIso`, `MonoidProduct.Graph.RotationSystem.IsSpherical.mapIso`, `MonoidProduct.Graph.RotationSystem.faceWalk_mapIso`, `MonoidProduct.Graph.IsPlanar.of_iso` | `MonoidProduct/Graph/FaceWalk.lean`, `MonoidProduct/Graph/PlanarIso.lean` | The face through a dart `d` is read as the list of its darts `d, face d, face² d, …` for one period (`orbitList`), and its walk as their tails; consecutive vertices of a walk are adjacent, the last and the first too, and a walk without repeated vertices is a cycle of the graph. A list of distinct darts that the face permutation shifts cyclically is the face of its first dart, which identifies the faces of a modified rotation system. An isomorphism carries a rotation system to one of the image graph, with the conjugated rotation and face permutation; it stays spherical, and its face walks are the images of the old ones. Sanity checks: the orbit of `0` under the rotation of `Fin 3`, and the face of `K₂`, whose walk `[0, 1]` runs along the edge and back. |
| (obstructions on a cycle) | Not a statement of the paper: an edge attached to a cycle at three common vertices gives a `K₅` minor, and at four alternating vertices a `K₃,₃` minor; so in a graph with neither minor, if each end of an edge has at least two neighbours on a cycle avoiding it, the neighbours of one end lie between two consecutive neighbours of the other end | `MonoidProduct.Graph.MinorModel.ofPairwise`, `MonoidProduct.Graph.MinorModel.ofBipartite`, `MonoidProduct.Graph.MinorModel.ofThreeCommon`, `MonoidProduct.Graph.MinorModel.ofAlternating`, `MonoidProduct.Graph.isMinor_top_five_of_three_common`, `MonoidProduct.Graph.isMinor_top_five_of_three_common'`, `MonoidProduct.Graph.isMinor_completeBipartite_of_alternating`, `MonoidProduct.Graph.mem_arc_iff_of_cycDist_le`, `MonoidProduct.Graph.mem_arc_iff_cycDist_le`, `MonoidProduct.Graph.exists_isConsecutive_subset_closedArc_of_cyclic`, `MonoidProduct.Graph.exists_isConsecutive_subset_closedArc` | `MonoidProduct/Graph/WagnerObstructions.lean` | The edge `xy` and the cycle `C` avoid each other; `X` and `Y` are the neighbours of `x` and `y` on `C`. Three common neighbours `u, v, w` in cyclic order give branch sets `{x}`, `{y}` and the arcs from `u` to `v`, from `v` to `w` and from `w` to `u`; four distinct neighbours `x₁, y₁, x₂, y₂` in cyclic order, `x₁, x₂` of `x` and `y₁, y₂` of `y`, give branch sets `{x}`, `arc C y₁ x₂`, `arc C y₂ x₁` against `{y}`, `arc C x₁ y₁`, `arc C x₂ y₂`. The interval lemma assumes `|X|, |Y| ≥ 2` and covers `Y ⊆ X` and `|X| = 2`; it rests on a statement about marks on a cyclic list. Sanity checks: `K₅` and `K₃,₃` from their own vertex sets, and the hexagon with several mark patterns, including both excluded ones. |
| (contractible edges) | Not a statement of the paper: every `3`-connected graph on at least five vertices has an edge whose contraction is `3`-connected | `MonoidProduct.Graph.contractEdgeInduceIso`, `MonoidProduct.Graph.connected_induce_contractEdge`, `MonoidProduct.Graph.isKConnected_contractEdge`, `MonoidProduct.Graph.isKConnected_contractEdge_three_iff`, `MonoidProduct.Graph.exists_separating_triple`, `MonoidProduct.Graph.setOf_reachable_subset`, `MonoidProduct.Graph.exists_ncard_setOf_reachable_lt`, `MonoidProduct.Graph.exists_contractEdge_isKConnected_three` | `MonoidProduct/Graph/WagnerContractible.lean` | The contraction is `contractEdge G x y`, in which common neighbours of `x` and `y` give one edge. Contracting an edge of a `(k + 1)`-connected graph leaves a `k`-connected graph; for a `3`-connected graph on at least five vertices, contracting `xy` keeps `3`-connectivity exactly when no third vertex `z` makes `{x, y, z}` a separator. The proof takes such a triple and a component of least size of the rest, and finds a separating triple with a smaller component. Sanity checks: `K₅`, the wheel with four spokes (contracting a rim edge works, a spoke does not), and `K₄`, none of whose contractions is `3`-connected. |
| (faces of `2`-connected embeddings, and vertex deletion) | Not a statement of the paper: in a spherical rotation system of a `2`-connected graph every face is a cycle of the graph; deleting a vertex of a spherical rotation system leaves one, and for a `2`-connected graph it has a face through all the neighbours of the deleted vertex | `MonoidProduct.Graph.dartGraph`, `MonoidProduct.Graph.dartGraphEquiv`, `MonoidProduct.Graph.RotationSystem.ofDartGraph`, `MonoidProduct.Graph.RotationSystem.splitGraph`, `MonoidProduct.Graph.RotationSystem.splitRotation`, `MonoidProduct.Graph.RotationSystem.splitGraph_connected`, `MonoidProduct.Graph.RotationSystem.natCard_face_splitRotation`, `MonoidProduct.Graph.RotationSystem.eulerDefect_splitRotation`, `MonoidProduct.Graph.RotationSystem.fst_injective_on_face`, `MonoidProduct.Graph.RotationSystem.nodup_faceWalk_of_isKConnected`, `MonoidProduct.Graph.RotationSystem.isCycleList_faceWalk_of_isKConnected`, `MonoidProduct.Graph.ofInduceDart`, `MonoidProduct.Graph.exists_rotationSystem_induce_ne`, `MonoidProduct.Graph.exists_mem_faceWalk_induce_ne`, `MonoidProduct.Graph.exists_induce_ne_faceWalk`, `MonoidProduct.Graph.exists_induce_ne_isCycleList_faceWalk` | `MonoidProduct/Graph/RotationSplit.lean`, `MonoidProduct/Graph/RotationFaces.lean` | Two distinct darts of one face with a common tail `z` would let `z` split into two vertices: the transposition of the two darts, multiplied on the left, splits the rotation at `z` and the face, and is the rotation of the split graph, which stays connected; one more vertex and one more face give Euler defect `-2`, against its nonnegativity. Deleting a vertex deletes its edges one at a time and restricts to the other vertices; at a surviving vertex the rotation skips the dart to `z`. The face of a dart leaving `z` meets `z` only there and in the dart before it, so the faces after the darts leaving `z` become one face, which may repeat vertices; for a `3`-connected graph it is a cycle. Sanity checks: every face of `K₄` is a cycle, and deleting a vertex of `K₄` leaves the triangle with a face through the other three vertices. |
| (insertions into faces) | Not a statement of the paper: a chord between two corners of one face, a leaf at a corner, and a new vertex joined to vertices of one face keep a rotation system spherical, with the new faces explicit; in particular the new vertex can keep a face through a whole interval of the old face | `MonoidProduct.Graph.IsAddEdge`, `MonoidProduct.Graph.isAddEdge_sup_edge`, `MonoidProduct.Graph.IsAddEdge.dartEquiv`, `MonoidProduct.Graph.RotationSystem.insertChord`, `MonoidProduct.Graph.RotationSystem.faceDarts_insertChord`, `MonoidProduct.Graph.RotationSystem.faceWalk_insertChord`, `MonoidProduct.Graph.RotationSystem.faceDarts_insertChord_of_not_sameCycle`, `MonoidProduct.Graph.RotationSystem.eulerDefect_insertChord`, `MonoidProduct.Graph.RotationSystem.IsSpherical.insertChord`, `MonoidProduct.Graph.isPlanar_sup_edge_of_sameCycle`, `MonoidProduct.Graph.attachVertex`, `MonoidProduct.Graph.attachVertex_insert`, `MonoidProduct.Graph.RotationSystem.insertLeaf`, `MonoidProduct.Graph.RotationSystem.faceDarts_insertLeaf`, `MonoidProduct.Graph.RotationSystem.IsSpherical.insertLeaf`, `MonoidProduct.Graph.RotationSystem.exists_fan_aux`, `MonoidProduct.Graph.exists_isSpherical_attachVertex_faceWalk`, `MonoidProduct.Graph.isPlanar_attachVertex_of_subset_faceWalk` | `MonoidProduct/Graph/RotationChord.lean`, `MonoidProduct/Graph/RotationInsert.lean` | A chord from the tail of `a` to the tail of `b`, two darts of one face with nonadjacent tails, puts its darts just before `a` and `b` around their tails; a face read `a :: P ++ b :: Q` becomes the faces `c.symm :: a :: P` and `c :: b :: Q`, on tails `[u] ++ P′ ++ [v] ++ Q′` into `[v, u] ++ P′` and `[u, v] ++ Q′`, and the other faces keep their darts. Faces are lists of darts, so walks may repeat vertices. A leaf at a corner adds the excursion `u`, new vertex, `u`. The marked fan: for a face walk `C` without repetition, a set `A` of at least two of its vertices and consecutive `p, q` of `A`, a spherical rotation system of the graph with a new vertex joined to `A` has a face whose walk is, up to rotation, the new vertex followed by `closedArc C p q`; the leaf comes at `p`, then chords to the other vertices of `A` in reverse cyclic order, ending with `q`. Sanity check: the leaf and chord that make a triangle from `K₂`. |
| (gluing across small separators) | Not a statement of the paper: if `A ∪ B` covers the vertices, no edge joins `A \ B` to `B \ A`, and `G.induce A` and `G.induce B` are planar, then `G` is planar when `A ∩ B` is empty, one vertex, or the two ends of an edge of `G` | `MonoidProduct.Graph.sumDartEquiv`, `MonoidProduct.Graph.RotationSystem.sum`, `MonoidProduct.Graph.RotationSystem.eulerDefect_sum`, `MonoidProduct.Graph.RotationSystem.IsSpherical.sum`, `MonoidProduct.Graph.IsPlanar.sum`, `MonoidProduct.Graph.identifyDartEquiv`, `MonoidProduct.Graph.natCard_connectedComponent_contractEdge_add_one_of_not_reachable`, `MonoidProduct.Graph.RotationSystem.identifySplice`, `MonoidProduct.Graph.RotationSystem.sameCycle_identifySplice_face`, `MonoidProduct.Graph.RotationSystem.eulerDefect_identifySplice`, `MonoidProduct.Graph.RotationSystem.identifyPlain`, `MonoidProduct.Graph.RotationSystem.eulerDefect_identifyPlain`, `MonoidProduct.Graph.exists_isSpherical_glueVertex`, `MonoidProduct.Graph.IsPlanar.glueVertex`, `MonoidProduct.Graph.glueSide`, `MonoidProduct.Graph.glueVertexMap`, `MonoidProduct.Graph.isPlanar_of_induce_of_inter_eq_empty`, `MonoidProduct.Graph.isPlanar_of_induce_of_inter_eq_singleton`, `MonoidProduct.Graph.isPlanar_of_induce_of_inter_eq_pair` | `MonoidProduct/Graph/PlanarGlueVertex.lean`, `MonoidProduct/Graph/PlanarGlue.lean` | Disjoint unions take the two rotations side by side, and their Euler defects add. Identifying two vertices in different components is `contractEdge` without an edge; the transposition of a dart at each, multiplied on the left, merges the two vertex cycles and the two faces through the darts, so the defect is kept, and an isolated identified vertex is handled separately. The marked one-vertex gluing keeps the faces of two chosen darts in one face. Along an edge `xy`: glue the two sides at their copies of `x`, keeping the faces of the two copies of the dart from `x` to `y` together; that face contains darts at the two copies of `y`, which are not adjacent, so the chord between them keeps planarity, and contracting it makes the two copies of `xy` one edge. `G` maps into each glued graph by an injective homomorphism. Sanity checks: two `K₂`s glued at a vertex, two disjoint triangles, the bowtie, and two `K₄`s sharing an edge. |
| (Wagner's theorem) | Not a statement of the paper: a graph on a finite vertex type is planar exactly when it has neither a `K₅` minor nor a `K₃,₃` minor | `MonoidProduct.Graph.wagner_iff`, `MonoidProduct.Graph.wagner_hard`, `MonoidProduct.Graph.wagner_threeConnected`, `MonoidProduct.Graph.isPlanar_of_natCard_le_four`, `MonoidProduct.Graph.attachVertexAttachVertexIso`, `MonoidProduct.Graph.idxOf_map_of_injective`, `MonoidProduct.Graph.startAt_map_of_injective`, `MonoidProduct.Graph.cycDist_map_of_injective`, `MonoidProduct.Graph.arc_map_of_injective`, `MonoidProduct.Graph.closedArc_map_of_injective`, `MonoidProduct.Graph.isConsecutive_map_iff`, `MonoidProduct.Graph.IsCycleList.map_of_injective` | `MonoidProduct/Graph/WagnerConverse.lean`, `MonoidProduct/Graph/Wagner.lean`, `MonoidProduct/Graph/WagnerAcceptance.lean` | Planarity is the combinatorial `IsPlanar` (a rotation system satisfying Euler's formula in every component with an edge); its equivalence with drawings in the plane is the cited rotation principle. The forward direction is `IsPlanar.wagner_easy`. The converse (`wagner_hard`, only `[Finite V]`; the graph may be disconnected or have isolated vertices) is two inductions on the number of vertices, following Doczkal (ITP 2021). A `3`-connected graph with no Kuratowski minor (`wagner_threeConnected`): contract an edge keeping `3`-connectivity, embed the contraction, delete the merged vertex to get a face cycle through all the neighbours of `x` and `y`, place the neighbours of `y` between two consecutive neighbours of `x` by the interval lemma, attach `x` keeping a face through that whole interval, attach `y` inside it, and recover `G` up to isomorphism. In general: at most four vertices embed in `K₄`; otherwise a minimum separator of at most two vertices, with the marker edge for two, splits `G` into smaller minors, glued back by the separator theorems. Sanity checks: graphs on an empty type and edgeless graphs, `K₄` next to two isolated vertices, deleting a vertex of the triangle (a face of two darts) against `K₄` (a cycle), a leaf and then a chord on `K₂`, a fan on a face of `K₄` keeping an interval across the end of the face list, gluing at an isolated vertex and along an edge (the diamond), and `K₅` minus an edge, planar by both converses. |
| (paragraph "Planarity and minor-closed properties"), minors | Every fixed proper minor-closed graph class has a linear edge bound | `MonoidProduct.Graph.IsConnectedSet`, `MonoidProduct.Graph.isConnectedSet_iff`, `MonoidProduct.Graph.MinorModel`, `MonoidProduct.Graph.IsMinor`, `MonoidProduct.Graph.MinorModel.trans`, `MonoidProduct.Graph.IsMinor.trans`, `MonoidProduct.Graph.isMinor_of_le`, `MonoidProduct.Graph.isMinor_induce`, `MonoidProduct.Graph.contractEdge`, `MonoidProduct.Graph.isMinor_contractEdge`, `MonoidProduct.Graph.ncard_edgeSet_le_contractEdge`, `MonoidProduct.Graph.isMinor_top_succ_of_induce_neighborSet`, `MonoidProduct.Graph.isMinor_top_of_le`, `MonoidProduct.Graph.ncard_edgeSet_le_of_not_isMinor`, `MonoidProduct.Graph.IsMinorClosed`, `MonoidProduct.Graph.IsProperClass`, `MonoidProduct.Graph.IsMinorClosed.exists_ncard_edgeSet_le`, `MonoidProduct.Graph.isMinorClosed_not_isMinor_top`, `MonoidProduct.Graph.isProperClass_not_isMinor_top` | `MonoidProduct/Graph/Minor.lean`, `MonoidProduct/Graph/Mader.lean`, `MonoidProduct/Graph/SparseClasses.lean` | Mathlib has no graph minors. `H` is a minor of `G` when it has a minor model: disjoint branch sets inducing connected subgraphs, one per vertex of `H`, with an edge of `G` between the branch sets of adjacent vertices (Diestel, Section 1.7). A class is a property of graphs on finite vertex types closed under minors (hence under isomorphism), and proper when some finite graph is not in it. Mader's theorem (Diestel, Proposition 7.2.1) is proved: average degree at least `2^(r−2)` forces a `K_r` minor. A graph outside the class on `t` vertices is a minor of `K_t`, so members have at most `2^t·v` edges. |
| (paragraph "Planarity and minor-closed properties") | `b_P = O_P(v)` and `Q_list(P; n) = O_P(min{n, √(nv)})` for every fixed proper minor-closed class; Table 1 (`tab:graph-certificates`), minor-closed row: `O_P(v)` and `Q_matrix = O_P(v^{3/2})` | `MonoidProduct.Graph.classIndicator`, `MonoidProduct.Graph.strongCertificateSize_le_mul_of_linear`, `MonoidProduct.Graph.minorClosed_strongCertificateSize_le_linear`, `MonoidProduct.Graph.minorClosed_query_le` | `MonoidProduct/Graph/SparseClasses.lean` | A constant `C` depending only on the class, with `b_P ≤ C·v` on every finite vertex type (`C = 2^t + 1` for an excluded graph on `t` vertices), `Q_list ≤ min{n, 2^18·√(n·C·v)}` and `Q_matrix ≤ 2^18·√C·v·√v`. |
| (paragraph "Planarity and minor-closed properties"), examples: outerplanarity | Outerplanar graphs | `MonoidProduct.Graph.apex`, `MonoidProduct.Graph.edgeSet_apex`, `MonoidProduct.Graph.ncard_edgeSet_apex`, `MonoidProduct.Graph.IsOuterplanar`, `MonoidProduct.Graph.IsOuterplanar.ncard_edgeSet_le`, `MonoidProduct.Graph.isOuterplanar`, `MonoidProduct.Graph.outerplanarity_strongCertificateSize_le`, `MonoidProduct.Graph.outerplanarity_strongCertificateSize_le_linear`, `MonoidProduct.Graph.outerplanarity_query_le`, `MonoidProduct.Graph.isOuterplanar_top_three`, `MonoidProduct.Graph.not_isOuterplanar_top_four`, `MonoidProduct.Graph.IsPlanar.of_iso`, `MonoidProduct.Graph.isPlanar_iff_of_iso` | `MonoidProduct/Graph/Outerplanar.lean`, `MonoidProduct/Graph/PlanarIso.lean`, `MonoidProduct/Graph/SparseClasses.lean` | Outerplanar means planar after adding a vertex adjacent to every vertex (Chartrand–Harary's characterization, used as the definition). At most `2v − 3` edges for `v ≥ 2`, so `b ≤ min{C(v, 2), 2v − 2} ≤ 2v`; `Q_matrix ≤ 2^18·√2·v·√v`. The triangle is outerplanar (its apex graph is `K₄`, using that planarity is invariant under isomorphism) and attains `2v − 3`; `K₄` is not outerplanar. |
| (paragraph "Planarity and minor-closed properties"), examples: surfaces | Graphs embeddable in a fixed surface | `MonoidProduct.Graph.EmbeddingScheme`, `MonoidProduct.Graph.EmbeddingScheme.trace`, `MonoidProduct.Graph.EmbeddingScheme.Orbit`, `MonoidProduct.Graph.EmbeddingScheme.twiceEulerGenus`, `MonoidProduct.Graph.EulerGenusLE`, `MonoidProduct.Graph.GenusLE`, `MonoidProduct.Graph.EmbeddingScheme.three_le_ncard_sameCycle_trace`, `MonoidProduct.Graph.EmbeddingScheme.edges_le`, `MonoidProduct.Graph.mul_ncard_edgeSet_add_le_add`, `MonoidProduct.Graph.EulerGenusLE.ncard_edgeSet_le`, `MonoidProduct.Graph.GenusLE.ncard_edgeSet_le`, `MonoidProduct.Graph.IsPlanar.genusLE_zero`, `MonoidProduct.Graph.hasEulerGenusLE`, `MonoidProduct.Graph.hasGenusLE`, `MonoidProduct.Graph.surfaceEmbedding_strongCertificateSize_le`, `MonoidProduct.Graph.genus_strongCertificateSize_le`, `MonoidProduct.Graph.surfaceEmbedding_query_le`, `MonoidProduct.Graph.genusLE_zero_top_four`, `MonoidProduct.Graph.not_eulerGenusLE_zero_top_five`, `MonoidProduct.Graph.k7Rotation`, `MonoidProduct.Graph.genusLE_one_top_seven`, `MonoidProduct.Graph.not_eulerGenusLE_one_top_seven` | `MonoidProduct/Graph/Surface.lean`, `MonoidProduct/Graph/SurfaceExamples.lean`, `MonoidProduct/Graph/SparseClasses.lean` | An embedding scheme is a rotation system with twisted edges (Mohar–Thomassen, Section 3.3); face tracing on darts with a local orientation traces each face twice. `EulerGenusLE G k`: a scheme whose components have Euler genera `2 − V + E − F` summing to at most `k`; this covers every surface of Euler genus at most `k`, orientable (`2g`) or not. `GenusLE G g`: the same without twisted edges, for the orientable surface of genus `g`. That these are the graphs embeddable in such surfaces is cited, not formalized. `\|E\| ≤ 3v − 6 + 3k` for `v ≥ 3`, so `b ≤ (3k + 4)·v`, and `(6g + 4)·v` for genus `g`. Planar graphs have genus `0`; `K₅` does not have Euler genus `0`; `K₇` has genus at most `1` (an explicit torus rotation with `14` triangular faces) but not Euler genus at most `1`. |
| (paragraph "Planarity and minor-closed properties"), examples: treewidth | Graphs of treewidth at most a fixed `t` | `MonoidProduct.Graph.TreeDecomposition`, `MonoidProduct.Graph.TreewidthLE`, `MonoidProduct.Graph.ncard_edgeSet_le_of_decomposition`, `MonoidProduct.Graph.TreewidthLE.ncard_edgeSet_le`, `MonoidProduct.Graph.hasTreewidthLE`, `MonoidProduct.Graph.treewidth_strongCertificateSize_le`, `MonoidProduct.Graph.treewidth_strongCertificateSize_le_linear`, `MonoidProduct.Graph.treewidth_query_le`, `MonoidProduct.Graph.treewidthLE_top`, `MonoidProduct.Graph.treewidthLE_one_path3` | `MonoidProduct/Graph/Treewidth.lean`, `MonoidProduct/Graph/SparseClasses.lean` | Tree decompositions as in Diestel, Section 12.3: bags covering every vertex and edge, with `X i ∩ X k ⊆ X j` whenever `j` lies on the `i`–`k` path. Treewidth at most `t` gives at most `t·v` edges (a leaf of the tree is redundant or has a private vertex of degree at most `t`), so `b ≤ min{C(v, 2), t·v + 1} ≤ (t + 1)·v`. `K_(t+1)` has treewidth at most `t`, and the path on three vertices at most `1`. |
| (paragraph "Planarity and minor-closed properties"), the examples are minor-closed | Outerplanarity, embeddability in a fixed surface and treewidth at most `t` are proper minor-closed properties | — | — | Not formalized: their linear bounds are proved directly from their edge bounds, so the minor-closedness of these classes is not needed. |
| Eq. (38) (`eq:edge-failure-profile`), with the text after Eq. (39) | `Σ^E_k(G) = (π(G \ F))_{F ⊆ binom(V,2), \|F\| < k}`, over all possible edges including absent ones; profiles combine under union coordinatewise, so a subgraph with the same profile is a strong certificate | `MonoidProduct.Graph.EdgeFailureSet`, `MonoidProduct.Graph.edgeFailureProfile`, `MonoidProduct.Graph.mem_edgeFailureProfile`, `MonoidProduct.Graph.edgeFailureProfile_union_congr`, `MonoidProduct.Graph.extensionEquiv_edgeFailureProfile_iff`, `MonoidProduct.Graph.isStrongCertificate_edgeFailureProfile`, `MonoidProduct.Graph.edgeFailureProfile_of_le`, `MonoidProduct.Graph.edgeFailureProfile_strongCertificateSize_mono`, `MonoidProduct.Graph.edgeFailureProfile_zero_strongCertificateSize`, `MonoidProduct.Graph.edgeFailureProfile_one`, `MonoidProduct.Graph.edgeFailureProfile_one_eq_iff`, `MonoidProduct.Graph.edgeFailureProfile_one_strongCertificateSize` | `MonoidProduct/Graph/EdgeFaults.lean` | The profile is one output of type `EdgeFailureSet V k → Finset (V × V)`; each coordinate is the full partition of `toGraph (S \ F)`. Any `k : ℕ` is allowed: `k = 0` gives the constant empty family, `k = 1` the component partition, and the profile for `k' ≤ k` is a restriction of the one for `k`. |
| (paragraph "Edge failures") | `k` successive spanning forests `H = F_1 ∪ ⋯ ∪ F_k` give `π(H \ F) = π(G \ F)` for `\|F\| < k`, so `b_{Σ^E_k} ≤ k(v−1)` | `MonoidProduct.Graph.forestStack`, `MonoidProduct.Graph.forestLayer`, `MonoidProduct.Graph.forestStack_eq_biUnion`, `MonoidProduct.Graph.reachable_forestLayer`, `MonoidProduct.Graph.disjoint_forestLayer`, `MonoidProduct.Graph.exists_disjoint_forestLayer`, `MonoidProduct.Graph.card_forestStack_le`, `MonoidProduct.Graph.connectedComponents_forestStack_sdiff`, `MonoidProduct.Graph.isStrongCertificate_forestStack`, `MonoidProduct.Graph.hasStrongCertificateBound_edgeFailureProfile`, `MonoidProduct.Graph.edgeFailureProfile_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_min_edgeFailureProfile` | `MonoidProduct/Graph/EdgeFaults.lean` | `b_{Σ^E_k} ≤ min{C(v, 2), k(v−1)}`. The forests are pairwise disjoint, so a set of fewer than `k` edges misses one of them; the endpoints of an omitted edge are connected in every forest. This replaces the paper's `k` edge-disjoint paths by the forests that contain them. |
| Eq. (40) (`eq:failure-profile-queries`) | `max{Q_list(Σ^E_k; n), Q_list(Σ^V_k; n)} = O(min{n, √(nkv)})` | `MonoidProduct.Graph.edgeFailureProfile_qList_le`, `MonoidProduct.Graph.edgeFailureProfile_qMatrix_le`, `MonoidProduct.Graph.edgeFailureProfile_qAdjEdges_le`, `MonoidProduct.Graph.vertexFailureProfile_qList_le`, `MonoidProduct.Graph.vertexFailureProfile_qMatrix_le`, `MonoidProduct.Graph.vertexFailureProfile_qAdjEdges_le`, `MonoidProduct.Graph.failureProfiles_qList_le` | `MonoidProduct/Graph/FailureQueries.lean`, `MonoidProduct/Graph/VertexQueries.lean` | `Q_list(Σ^E_k; n) ≤ min{n, 2^18·√(n·k(v−1))}` and `Q_list(Σ^V_k; n) ≤ min{n, 2^18·√(n·2kv)}`, so the larger of the two is at most `min{n, 2^18·√(n·2kv)}`; each has matrix and adjacency-list forms. |
| (text after Eq. (40)) | For `k = 2` the edge profile identifies all bridges and the partitions after their deletion, with `O(min{n, √(nv)})` list and `O(v^{3/2})` matrix queries; an edge is a bridge exactly when its deletion increases the number of components; the profiles decide `k`-edge-connectivity | `MonoidProduct.Graph.bridges`, `MonoidProduct.Graph.mem_bridges`, `MonoidProduct.Graph.mem_bridges_iff_card_lt`, `MonoidProduct.Graph.mem_bridges_iff_edgeFailureProfile`, `MonoidProduct.Graph.bridges_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_bridges`, `MonoidProduct.Graph.bridgePartitions`, `MonoidProduct.Graph.bridgePartitions_eq_some_iff`, `MonoidProduct.Graph.bridgePartitions_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_bridgePartitions`, `MonoidProduct.Graph.isEdgeConnected`, `MonoidProduct.Graph.isEdgeConnected_iff_edgeFailureProfile`, `MonoidProduct.Graph.edgeConnectivity_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_isEdgeConnected`, `MonoidProduct.Graph.bridges_qList_le`, `MonoidProduct.Graph.bridges_qMatrix_le_mul_sqrt`, `MonoidProduct.Graph.bridges_qAdjEdges_le`, `MonoidProduct.Graph.bridgePartitions_qList_le`, `MonoidProduct.Graph.bridgePartitions_qMatrix_le_mul_sqrt`, `MonoidProduct.Graph.bridgePartitions_qAdjEdges_le`, `MonoidProduct.Graph.edgeConnectivity_qList_le`, `MonoidProduct.Graph.edgeConnectivity_qMatrix_le_min`, `MonoidProduct.Graph.edgeConnectivity_qAdjEdges_le` | `MonoidProduct/Graph/EdgeFaults.lean`, `MonoidProduct/Graph/FailureQueries.lean` | Bridges are the edges of `S` that are bridges in Mathlib's sense (`IsBridge`: deleting the edge disconnects its endpoints), and `mem_bridges_iff_card_lt` proves the paper's characterization by the number of components. `bridgePartitions S e` is `some π(S \ {e})` for a bridge and `none` otherwise. Certificate sizes `≤ min{C(v, 2), 2(v−1)}` through the profile for `k = 2` (`strongCertificateSize_le_of_determined`); `Q_list ≤ min{n, 2^18·√(n·2(v−1))}` and `Q_matrix ≤ 2^19·v·√v`. `k`-edge-connectivity is Mathlib's `IsEdgeConnected`, with the bounds of the profile. Articulation points and `k`-vertex-connectivity are in the next row. |
| (text after Eq. (40)), vertex failures | For `k = 2` the vertex profile identifies all articulation points and the partitions after their deletion, with `O(min{n, √(nv)})` list and `O(v^{3/2})` matrix queries; a vertex is an articulation point exactly when its deletion increases the number of components; for `v > k` the profile decides `k`-vertex-connectivity | `MonoidProduct.Graph.articulationPoints`, `MonoidProduct.Graph.mem_articulationPoints`, `MonoidProduct.Graph.mem_articulationPoints_iff_separates`, `MonoidProduct.Graph.mem_articulationPoints_iff_vertexFailureProfile`, `MonoidProduct.Graph.articulationPoints_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_articulationPoints`, `MonoidProduct.Graph.deletionPartition`, `MonoidProduct.Graph.deletionPartition_eq_vertexFailureProfile`, `MonoidProduct.Graph.articulationPartitions`, `MonoidProduct.Graph.articulationPartitions_eq_some_iff`, `MonoidProduct.Graph.articulationPartitions_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_articulationPartitions`, `MonoidProduct.Graph.isVertexConnected`, `MonoidProduct.Graph.isVertexConnected_eq_true_iff`, `MonoidProduct.Graph.isVertexConnected_iff_vertexFailureProfile`, `MonoidProduct.Graph.isVertexConnected_one_iff`, `MonoidProduct.Graph.vertexConnectivity_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_isVertexConnected`, `MonoidProduct.Graph.articulationPoints_qList_le`, `MonoidProduct.Graph.articulationPoints_qMatrix_le_mul_sqrt`, `MonoidProduct.Graph.articulationPoints_qAdjEdges_le`, `MonoidProduct.Graph.articulationPartitions_qList_le`, `MonoidProduct.Graph.articulationPartitions_qMatrix_le_mul_sqrt`, `MonoidProduct.Graph.articulationPartitions_qAdjEdges_le`, `MonoidProduct.Graph.vertexConnectivity_qList_le`, `MonoidProduct.Graph.vertexConnectivity_qMatrix_le_min`, `MonoidProduct.Graph.vertexConnectivity_qAdjEdges_le` | `MonoidProduct/Graph/VertexReadouts.lean`, `MonoidProduct/Graph/VertexQueries.lean` | Mathlib has neither notion. An articulation point is defined by the paper's characterization, deletion increasing `Nat.card` of Mathlib's `ConnectedComponent` (deleting `x` leaves the graph induced on `V \ {x}`), and `mem_articulationPoints_iff_separates` proves it equivalent to separating two other vertices of one component. `articulationPartitions S x` is `some π(G − x)` on `V \ {x}` for an articulation point and `none` otherwise. `k`-vertex-connectivity is `k < v` and `G − X` connected for every `\|X\| < k`; the paper's `v > k` is part of the definition, so it is decided for every `k`, and for `k = 1` it is connectivity on at least two vertices. Certificate sizes `≤ min{C(v, 2), 4v}` through the profile for `k = 2`, and `≤ min{C(v, 2), 2kv}`; `Q_list ≤ min{n, 2^18·√(n·4v)}` and `Q_matrix ≤ 2^19·v·√v` for the articulation readouts. |
| Proposition 35 (`prop:failure-profile-complexity`), upper bounds | `Q_matrix(Σ^E_k), Q_matrix(Σ^V_k) = O(min{v², v^{3/2}√k})` | `MonoidProduct.Graph.edgeFailureProfile_qMatrix_le_min`, `MonoidProduct.Graph.vertexFailureProfile_qMatrix_le_min`, `MonoidProduct.Graph.qMatrix_le_mul_min_of_le_two_mul` | `MonoidProduct/Graph/FailureQueries.lean`, `MonoidProduct/Graph/VertexQueries.lean` | `Q_matrix ≤ 2^18·min{v², v·√(v·k)}` for both profiles, every `v` and every `k`; it applies the direct matrix bound of Eq. (37) rather than Eq. (35) with `n = C(v, 2)`, which costs a further factor two. The vertex bound uses `2·C(v, 2) ≤ v²` with the certificate size `2kv`. The lower bounds are in the row below. |
| Eq. (39) (`eq:vertex-failure-profile`), with the text after it | `Σ^V_k(G) = (π(G − X))_{X ⊆ V, \|X\| < k}`, with `G − X` deleting `X` and its incident edges and its partition on `V \ X`; profiles combine under union coordinatewise, so a subgraph with the same profile is a strong certificate | `MonoidProduct.Graph.VertexFailureSet`, `MonoidProduct.Graph.vertexFailureProfile`, `MonoidProduct.Graph.mem_vertexFailureProfile`, `MonoidProduct.Graph.fst_notMem_of_mem_vertexFailureProfile`, `MonoidProduct.Graph.vertexFailureProfile_of_le`, `MonoidProduct.Graph.mem_vertexFailureProfile_empty`, `MonoidProduct.Graph.vertexFailureProfile_one_eq_iff`, `MonoidProduct.Graph.vertexFailureProfile_zero`, `MonoidProduct.Graph.edgesWithin`, `MonoidProduct.Graph.mem_vertexFailureProfile_iff_edgesWithin`, `MonoidProduct.Graph.vertexFailureProfile_eq_iff`, `MonoidProduct.Graph.vertexFailureProfile_union_congr`, `MonoidProduct.Graph.extensionEquiv_vertexFailureProfile_iff`, `MonoidProduct.Graph.isStrongCertificate_vertexFailureProfile`, `MonoidProduct.Graph.vertexFailureProfile_strongCertificateSize_mono`, `MonoidProduct.Graph.vertexFailureProfile_zero_strongCertificateSize`, `MonoidProduct.Graph.vertexFailureProfile_one_strongCertificateSize` | `MonoidProduct/Graph/VertexFaults.lean`, `MonoidProduct/Graph/VertexCertificate.lean` | The coordinate at `X` relates two vertices exactly when both survive and they are connected in Mathlib's induced graph `(toGraph S).induce {z \| z ∉ X}`; deleted vertices are in no pair. One output of type `VertexFailureSet V k → Finset (V × V)`. Through edge sets, the coordinate at `X` relates `u` and `w` exactly when both survive and they are connected using the edges of `S` avoiding `X` (`edgesWithin Xᶜ S`), so the profile of a union is determined by those of its parts. |
| (paragraph "Vertex failures") | The sparse connectivity-certificate theorem gives `H ⊆ G` with `O(kv)` edges and `π(H − X) = π(G − X)` for every `\|X\| < k`, so `b_{Σ^V_k} = O(kv)` | `MonoidProduct.Graph.exists_vertexFailureCertificate`, `MonoidProduct.Graph.Separable`, `MonoidProduct.Graph.Blocking`, `MonoidProduct.Graph.greedyStep`, `MonoidProduct.Graph.greedyCert`, `MonoidProduct.Graph.greedyCert_subset`, `MonoidProduct.Graph.vertexFailureProfile_greedyCert`, `MonoidProduct.Graph.blocking_greedyCert`, `MonoidProduct.Graph.card_edgesWithin_le_of_blocking`, `MonoidProduct.Graph.card_le_of_blocking`, `MonoidProduct.Graph.card_greedyCert_le`, `MonoidProduct.Graph.isStrongCertificate_greedyCert`, `MonoidProduct.Graph.hasStrongCertificateBound_vertexFailureProfile`, `MonoidProduct.Graph.vertexFailureProfile_strongCertificateSize_le`, `MonoidProduct.Graph.hasStrongCertificateBound_min_vertexFailureProfile` | `MonoidProduct/Graph/VertexCertificate.lean` | `\|H\| ≤ 2kv` for every `k`, so `b_{Σ^V_k} ≤ min{C(v, 2), 2kv}`. The paper cites Nagamochi–Ibaraki and Parter–Tzalik; this proves the cited statement with a different construction. The edges are processed in a fixed order, and an edge is kept exactly when fewer than `k` vertices, avoiding its ends, separate them in the edges kept so far; every edge left out has its ends connected after each such deletion, so the profile is preserved. Every nonempty set of kept edges then contains an edge separable without it (`Blocking`), and the counting argument of Diestel's proof of Mader's theorem bounds such edge sets by `2kv` edges (`card_edgesWithin_le_of_blocking`: at most `2k(\|W\| − k)` edges inside every `W` with `\|W\| ≥ 2k`). The paper's remark that arbitrary successive forests do not suffice is not formalized. |
| Eq. (41) (`eq:profile-enumeration-lower`) | Identifying `r` independent `d`-element subsets of a `q`-element set from their membership bits needs `Ω(r√(d(q−d)))` queries; the adversary matrix joins inputs that differ by one exchange in one row | `MonoidProduct.Graph.JTuple`, `MonoidProduct.Graph.Exch`, `MonoidProduct.Graph.johnsonΓ`, `MonoidProduct.Graph.card_exch_ge`, `MonoidProduct.Graph.johnsonΓ_norm_ge`, `MonoidProduct.Graph.johnsonΓ_hadamard_le`, `MonoidProduct.Graph.l2_opNorm_le_of_weighted`, `MonoidProduct.Graph.enumeration_advPMOn_ge`, `MonoidProduct.Graph.enumRead`, `MonoidProduct.Graph.enumeration_qQuery_ge`, `MonoidProduct.Graph.one_le_advPMOn_of_ne` | `MonoidProduct/Graph/Enumeration.lean` | For `1 ≤ d < q`: `r√(d(q−d)) ≤ ADV±`, and `Q_{1/3} ≥ (7/1376)·r√(d(q−d))` with the whole tuple as output. The numerator comes from the all-ones vector and a lower bound on the degrees, so the Johnson spectrum is not needed; the masks are bounded by a weighted Schur test. Error `1/3` uses QuantumQueryComplexity's general-output bound (43-fold amplification of the error-`1/16` adversary theorem), with no output-size logarithm. |
| Proposition 35 (`prop:failure-profile-complexity`), lower bounds | `Q_matrix(Σ^E_k), Q_matrix(Σ^V_k) = Ω(min{v², v^{3/2}√k})` for `v ≥ 2`, `1 ≤ k ≤ v`; with the upper bounds, `Θ` for both profiles | `MonoidProduct.Graph.edgeFailureProfile_qMatrix_ge`, `MonoidProduct.Graph.vertexFailureProfile_qMatrix_ge`, `MonoidProduct.Graph.edgeFailureProfile_qMatrix_theta`, `MonoidProduct.Graph.vertexFailureProfile_qMatrix_theta`, `MonoidProduct.Graph.failureProfiles_qMatrix_theta`, `MonoidProduct.Graph.qMatrix_ge_of_enumeration`, `MonoidProduct.Graph.qMatrix_ge_of_ne`, `MonoidProduct.Graph.qMatrix_ge_clique`, `MonoidProduct.Graph.qMatrix_ge_star`, `MonoidProduct.Graph.FailureLower.edgeFailureProfile_baseGraph_injective`, `MonoidProduct.Graph.FailureLower.vertexFailureProfile_baseGraph_injective`, `MonoidProduct.Graph.FailureLower.connectedComponents_starGraph_injective` | `MonoidProduct/Graph/FailureLower.lean`, `MonoidProduct/Graph/VertexQueries.lean` | `(1/10000)·min{v², v√(vk)} ≤ Q_matrix` for every `v ≥ 2` and every `k`, which contains the paper's range. For `2 ≤ k ≤ v/4` the paper's construction (a known clique `B`, an independent `A`, unknown `(k−1)`-element neighbourhoods), with the profile determining every neighbourhood through the isolation tests. For `k = 1` both sides are independent and each vertex of `A` has one unknown neighbour, so the component partition determines the input; this replaces the cited connectivity lower bound. Larger `k` reduce to `⌊v/4⌋` by truncation, and `2 ≤ v ≤ 7` uses two graphs. With the upper bounds, `Θ(min{v², v^{3/2}√k})` for both profiles (`vertexFailureProfile_qMatrix_theta`, `failureProfiles_qMatrix_theta`). |

## 7. Product breadth and ordered monoid products

| Paper | Statement | Lean declaration(s) | File | Notes |
| --- | --- | --- | --- | --- |
| (two elementary observations) | Monotonicity of subword products, sandwiching, compression | `MonoidProduct.IsStableOrder.subwordProd_mono`, `MonoidProduct.subwordProd_eq_of_sandwich`, `MonoidProduct.exists_compress` | `MonoidProduct/Width/StableOrder.lean`, `MonoidProduct/Ordered/Records.lean` | |
| Lemma 36 (`lem:beta-essential-subword-list`) | At most `β` members of a list are essential | `MonoidProduct.card_essential_le` | `MonoidProduct/Ordered/Records.lean` | |
| Lemma 37 (`lem:beta-rejection-dual`) | Bounded rejection sampling has a dual of cost `O(TD√k)` | `QuantumQueryComplexity.DrawProgram.hasDual_run` | `QuantumQueryComplexity/RejectionTree.lean` | Cost `8TD√k`. |
| Lemma 38 (`lem:beta-sampling`), Eq. (43) (`eq:beta-small-mass`) | A short record dominating almost all samples | `MonoidProduct.beta_sampling`, `MonoidProduct.beta_sampling_explicit`, `MonoidProduct.betaSampleK`, `MonoidProduct.Seeded.hasDual_mergeK_seeded`, `MonoidProduct.Seeded.seeded_small_mass`, `MonoidProduct.halving`, `MonoidProduct.merge_small_mass` | `MonoidProduct/Ordered/BetaSampling.lean`, `MonoidProduct/Ordered/MergeSeeded.lean`, `MonoidProduct/Ordered/Merge.lean` | The lemma as stated (`beta_sampling`), for `N = 2^L` (so the paper's `L` is `L + 1`), with the cost `768·β·T·√h·L^{3/2}` for every seed and `eq:beta-small-mass` with probability at least `1 − 1/(100N)`; `beta_sampling_explicit` names the construction, the merger at the paper's parameters `R = ⌈log₂(400Nh)⌉`, `k = 2hℓ`. It needs `T ≥ 0` only and no bound on the size of the sampled records. |
| Theorem 39 (`thm:ordered-beta-product`) | `Q_{1/3} ≤ min{n, (Cβ)^β√n·L^{5β/2}}`; core algorithm; `β = 0` is query-free | `MonoidProduct.ordered_qQuery_third_le_five_halves`, `MonoidProduct.ordered_exists_core_alg`, `MonoidProduct.ordered_truthful_core_alg_five_halves`, `MonoidProduct.qQuery_wordProd_zero_breadth` | `MonoidProduct/Quantum/OrderedApplications.lean`, `MonoidProduct/Quantum/OrderedTruthful.lean` | `C = 2^27` with `L = L_n = ⌈log₂(n+1)⌉`, as recorded in Remark 47; the core algorithm is stated with exponent `3β`; `C = 2^28` with truthfulness on every branch. |
| Lemma 40 (`lem:beta-median-frontier`) | Median-frontier coverage | `MonoidProduct.median_frontier_covers` | `MonoidProduct/Ordered/MedianFrontier.lean` | |
| Lemma 41 (`lem:beta-adaptive-sum`) | Dual costs of adaptive calls add | `QuantumQueryComplexity.hasDual_chain`, `QuantumQueryComplexity.HasDual.adaptiveCall`, `QuantumQueryComplexity.HasDual.postcomp_of_determined` | `QuantumQueryComplexity/Chain.lean`, `QuantumQueryComplexity/Adaptive.lean`, `QuantumQueryComplexity/HasDual.lean` | |
| Theorem 42 (`thm:weighted-tree-search`), Eq. (48) (`eq:tree-recursive-cost`) | Tree search with dual cost `C_ρ`, `C_v = t_v + √(Σ C_u²)` | `QuantumQueryComplexity.AncTree.hasWeightedDual_treeSearch_recCost`, `QuantumQueryComplexity.AncTree.optValue_eq`, `QuantumQueryComplexity.AncTree.qQuery_third_treeSearch`, `MonoidProduct.hasDual_tsDec_recCost` | `QuantumQueryComplexity/TreeSearch/Optimal.lean`, `MonoidProduct/Ordered/TreeSampling.lean` | Query form `≤ 16384·C_ρ` in `QuantumQueryComplexity/Quantum/TreeSearch.lean`. |
| Corollary 43 (`cor:beta-tree-search-depth`), Eq. (51) (`eq:beta-tree-budget`) | `C_ρ ≤ √((d+1)Σ t_v²)` | `QuantumQueryComplexity.AncTree.recCost_le_sqrt_depth_sqSum` | `QuantumQueryComplexity/TreeSearch/Optimal.lean` | |
| Lemma 44 (`lem:beta-tree-sampling`), Eq. (52) (`eq:beta-tree-combine`) | Seeded batch sampling on a tree | `MonoidProduct.tree_sampling` | `MonoidProduct/Ordered/TreeSampling.lean` | Dual cost `40·β·R·B·log(q+2)`. |
| Lemma 45 (`lem:beta-rank-doubling`) | Rank doubling | `MonoidProduct.rank_doubling`, `MonoidProduct.dblFamily`, `MonoidProduct.dblW`, `MonoidProduct.dblFamily_spec`, `MonoidProduct.dblFamily_fail_le`, `MonoidProduct.hasDual_dblFamily`, `MonoidProduct.summary2_succ_succ_eq`, `MonoidProduct.hasDual_dblOut`, `MonoidProduct.costB_le`, `MonoidProduct.summary2_correct`, `MonoidProduct.amp_fail_le` | `MonoidProduct/Ordered/RankDoublingLemma.lean`, `MonoidProduct/Ordered/RankDoubling.lean`, `MonoidProduct/Ordered/LogRankCost.lean`, `MonoidProduct/Ordered/LogRankCorrect.lean`, `MonoidProduct/Ordered/LogRank.lean` | The lemma as stated (`rank_doubling`), for an arbitrary rank-`r` family on the dyadic intervals of `[2^L]` with arbitrary input-independent seed weights, `δ = 100^{−(L+2)}`, `c = L + 2` copies and `R = L + 11` rounds, with `C = 5760` in `eq:beta-rank-doubling`. The recursion of Theorem 46 applies exactly this step at every stage (`summary2_succ_succ_eq`). |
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

## Sharp size and height bounds for aperiodic products

The companion notes `aperiodic-cube-root.tex` and
`aperiodic-height-bound.tex` strengthen the upper bounds in Section 11.
The [public Lean statements](../../MonoidProduct/Aperiodic/Sharp.lean)
use error `1/3`. Names below are relative to `MonoidProduct`, and module
names are relative to [`Aperiodic/Sharp/`](../../MonoidProduct/Aperiodic/Sharp/).

| Result | Lean declarations | Scope |
| --- | --- | --- |
| Cube-root theorem, upper bound (`thm:main`) | `aperiodic_root_sharp`, `aperiodic_qQuery_sharp`, `aperiodic_oneHotQQuery_sharp` | The dual bound allows every finite letter map. For the full product the two oracle models give `min{n, 2^(19215 N^(1/3)) √n}`, including length zero. |
| Semigroup case | `aperiodic_semigroup_qQuery_sharp`, `aperiodic_semigroup_oneHotQQuery_sharp` | Nonempty words over a nonempty semigroup. Adjoining a unit replaces the order by `N + 1`. |
| Inverse monoid lower bound (`thm:main`) | `Sharp.cubeRoot_inverse_witness` in `Witness` | For `N ≥ 2^27`, one inverse monoid of order at most `N` has cost at least `√n · 2^(N^(1/3)/40)` for every `n ≥ 2^(N^(1/3))`. Uses the existing Dyck lower bound for all lengths. |
| Worst-case overhead | `aperiodicEnvelope_le_sharp`, `aperiodic_envelope_sharp`, `Sharp.envelope_transition` in `Transition` | For `N ≥ 2^27` and `n ≥ 2^2048`, the base-two logarithm of the ratio to `√n` lies between `D/160` and `19215 D`, where `D = min{N^(1/3), log₂ n}`. For budgets eventually at least `2^27`, the normalized logarithm tends to zero exactly when `N = o(log³ n)`. |
| Height theorem (`thm:height`) | `Sharp.jDepth_qQuery`, `Sharp.jDepth_zero_qQuery` in `RegularHeight` | The coefficient is `10^(31(h+1))` in general and `10^(31h)` with zero, where `h = jDepth M`. |
| Regular height (`cor:regular-height`) | `Sharp.regularHeight_min_qQuery`, `Sharp.regularHeight_qQuery`, `Sharp.regularHeight_oneHotQQuery` in `RegularHeight` | For a nontrivial monoid with zero, take `b = min{regHeight 0, ⌈N^(1/3)⌉}`. The coefficient is at most `(2 + N/b³)^(80015 b)`. The rank formulation also works without a zero. |

### Proof correspondence

- `Sharp.layer` and `Sharp.layer_all` prove the minimal-layer step
  (`prop:layer`). The shared dyadic interval search takes a homomorphism
  to a finite monoid, here the Rees projection. `Sharp.height` iterates
  this step with a rank on nonabsorbing classes.
- `Sharp.degree_profile_strong` implements the decision-tree argument
  (`lem:dt`) directly for records of cost `C`, giving cost `4d³ C`.
  `DegreeMarkov` uses the Chebyshev derivative bound to obtain block
  sensitivity at most `2d²`. `Sharp.separate` proves `lem:separate` by
  strong induction on word length with a transcript for each piece.
- For `lem:projection` and `prop:ideal`, Lean works in the full rational
  monoid algebra. It uses the stable power `K` of the small-coordinate
  kernel and the span `U` of the largest ideal `I` containing no large
  regular class. The matrix-unit calculation `Sharp.matrix_drop` bounds
  the dimensions of the layers of `K U K`. The resulting `Sharp.tail_nil`
  uses exponent `⌊card I/(t+1)²⌋ + 2` for `U K`. This suffices for
  `Sharp.tail_degree` and `Sharp.ideal_estimate` with polynomial exponent
  16. The local bound differs from the contracted-algebra calculation in
  the note.
- `Sharp.scale`, `Sharp.matrix_scales` and `Sharp.solve` sum the costs
  across the halved dimensions (`lem:scale` and `eq:rec`). The initial
  dimension is a power of two within a factor of two of the cube root.
  `Sharp.solve_real` gives the dual coefficient `2^(19200 N^(1/3))`
  after specialization to `Sharp.ideal_estimate`.

## Dyck lower bounds

The [Dyck lower bound module](../../MonoidProduct/Dyck/Sharp.lean) covers
the lower bounds in `dyck-sharp-bound.tex` and `dyck-linear-lower.tex`.
All names here are in `MonoidProduct.DyckSharp`. Recognition uses the
function `dyck h n`, with one sign per query. The product returns the
whole `orderedProd` of a word in `DyckNF h`, with one monoid element per
query. Both use error 1/3. Recognition requires even `n ≥ 2` and `h ≥ 1`.
The two principal product bounds hold for every `n ≥ 1` and `h ≥ 0`.

Let `η = log₁₈₇ 4`, `L(n) = log₂ n`, `a = 7/176128` and `b = 7/704512`.
The [main inequalities](../../MonoidProduct/Dyck/Sharp/Bounds.lean) are

| Result | Declaration | Lower bound |
| --- | --- | --- |
| Language, exponential height dependence | `language_exp` | `a √n min{2^(h/4), n^η}` |
| Product, exponential height dependence | `product_exp` | `a √n min{2^(h/2), n^η}` |
| Language, width-dependent estimate | `language_smooth` | `b n exp(−30000 L(n)³/h²)` |
| Product, width-dependent estimate | `product_smooth` | `b n exp(−30000 L(2n)³/(h+1)²)` |

The corollaries `language_log_height` and `product_log_height` isolate the
height terms for `h ≤ L(n)` and `2h ≤ L(n)`, using `eta_gt_quarter`.
The [finite-length corollaries](../../MonoidProduct/Dyck/Sharp/Corollaries.lean)
give explicit bounds for each `ε > 0` at logarithmic height
(`language_near_linear`, `product_near_linear`) and for each `A > 0` at
height at least `A L(n)^(3/2)` (`language_linear`, `product_linear`).
For `N ≥ 64 L(n)^(9/2)`, `envelope_linear` gives linear worst-case cost
over aperiodic monoids of order at most `N` using the Dyck witness.
The [asymptotic statements](../../MonoidProduct/Dyck/Sharp/Exponent.lean)
`language_log_exponent` and `product_log_exponent` prove that
`log Q / log n → 1` if `h / L(n) → ∞`. The language limit ranges over
even lengths. The exact onset of linear cost remains open.

### How the Lean proofs obtain the constants

- **Exponential bound.** `pattern` gives a normalized positive and negative
  pair with energy at least `4 √187`. The note uses an unweighted initial
  vector and a seven-walk count. Lean starts with weights on the nine
  edges between adjacent heights in `[0,9]`, in order
  `8, 9, 10, 10, 10, 10, 10, 9, 8`. A word has weight equal to the
  product along its path. The negative vector sums the weights of
  neighboring positive paths. The next positive vector sums neighboring
  negative amplitudes. Their squared norms count three and five simultaneous
  paths. `Certificate.Machine.gram_eq` proves the recurrence and
  [`Certificate.ratio`](../../MonoidProduct/Dyck/Sharp/Certify.lean)
  checks the integer comparison in the kernel. `compose`, `iterate_branch`
  and `sharp_witness` handle substitution, amplification and padding.
- **Near-linear bound.** `slice_base` counts single-sign changes between
  uniform slices. `spread` uses the normalized tent with weights
  `1,…,W,W,…,1` in place of the note’s cosine weights. Each of the two
  possible changes of child balance has overlap at least `exp(−2/W²)`.
  `smooth` propagates the prefix and energy bounds. `smooth_witness`
  supplies the padded input at the requested length and height.
- **Query model.** `energy_le_query` allows each query to depend on two
  signs. `dyck_eq_paired` groups consecutive signs of a word of height
  `2h+1` into letters of `DyckNF h`. `transfer_language` and
  `transfer_product` convert the same energy estimate to each query model.

## Not formalized in this release

All numbered results of Section 6 are formalized. Some notions are defined
combinatorially, with their equivalence to the topological notions cited:
planarity (rotation systems of genus `0`), outerplanarity (planarity of the
apex graph) and embeddability in a surface (embedding schemes and the Euler
genus); see Section 6 above.

Every other numbered theorem, lemma, proposition and corollary of the paper
has a Lean counterpart above. The following parts of examples and remarks
are cited from the literature and are not formalized:

- Example 1: the maximum-finding lower bound;
- Example 2: the query lower bound `Ω(min{n,√(nm)})`;
- the remark after Proposition 35 (`prop:failure-profile-complexity`)
  citing the minimum-cut algorithm of Apers and Lee, which decides
  `k`-edge-connectivity with `Õ(v^{3/2})` matrix queries;
- the remarks of Section 6.3 citing Childs and Kothari: their `O(v^{3/2})`
  matrix bound for sparse graph properties, and minor-closed properties
  with `o(v^{3/2})` matrix queries;
- the paragraph "Relation to earlier methods" of Section 6.2, comparing
  with Karger's sampling bound and the decision-tree theorem of Beigi and
  Taghavi, and the comparisons with Dürr et al. and DeLorenzo–Kimmel–Witter
  in Section 6.3; these are comparisons with prior work, and the Lean
  bounds are stated on their own.

Some statements are formalized in a slightly different form:

- Several intermediate lemmas of Section 4 and Section 10 are stated for
  adversary duals (`HasDual`); the query forms follow from the library's
  conversions.


## Adaptive separators in [MS3] Section 3.5

The new square-root clean-infix proof (`thm:infix-sqrt`, `lem:infix-purify`,
`lem:infix-separator`, `cor:AB`) is fully formalized. The main entry point is
`Infix/SquareRootUpperBound.lean`: `hasDual_inf_sqrt`,
`A2_qQuery_sqrt`, `B2_qQuery_sqrt`, the corresponding unconditional
`_sqrt_sandwich` theorems, and both `_isBigO_sqrt` statements.

The proof supplies native verified marked/minimum search, finite
retained-history preparation factors with stopped expected costs, exact
probability-weighted validity purification, explicitly constructed child
factors, and strong induction with the input-sensitive potential. Final
native quantum algorithms follow from the existing uniform dual extraction.

Two equivalent simplifications are proved rather than assumed: one uniform
marked pivot suffices instead of a fixed-size median sample, and a scan with
at most `2M` state changes implements the low-count terminal solver. Physical
positions are zero-based. The full constants, theorem map, and semantic
correspondence are in [Adaptive-separator formalization](ADAPTIVE_SEPARATOR_STATUS.md).


## Colored-inversion and stock square-root manuscript

The source is the manuscript in preparation [MS4]; see
[Manuscripts in preparation](../MANUSCRIPTS.md).
The unconditional colored-inversion decision theorem is fully formalized:
`ColoredRecursion.hasDual_CIP_sqrt`, followed by native
`ColoredQuantumUpperBound.CIP_queryCounts`, `CIP_qQuery_sqrt`, and
`CIP_qQuery_isBigO_sqrt` (all in namespace `MonoidProduct.ColoredInversion`).

- Sections 2 and 5: `ColoredValidity*`, `ColoredAugmentedPreparation`, and
  `ColoredPurification` construct exact label-validity duals, the actual
  finite preparation, and inputwise PSD purification. Conditional auxiliary
  laws are proved unchanged; the primary distribution need not be preserved.
- Section 3: `ColoredGeometry*` proves canonical bands, guarded erasure,
  physical child restrictions, and exact `2d sqrt(L)` potential loss.
  The average-band bound uses the harmless constant 2 instead of 3/2.
- Sections 4–5: `ColoredExtrema*`, `ColoredSummary*`, `ColoredPartialSummary*`,
  `ColoredCachedPrefix*`, `ColoredPrefixGrowth*`, `ColoredLeft*`, and
  `ColoredPrimary*` build authentic quantum summaries and actual two-sided
  band search, with success, all-error support, and expected-load budgets.
- Sections 4 and 6: `Radius*`, `StochasticWeights`, `StochasticContinuation`,
  and `ColoredAuxiliary*` prove the actual radius-sampling moments and
  reciprocal OR-weight estimate, without a concentration assumption.
- Section 7: `ColoredChildren`, `ColoredContinuation*`, and `ColoredRecursion`
  construct the finite physically embedded child vectors, prove exact
  shared-label cancellation and profile saving, and close strong induction
  with all preparation obligations discharged. No recursive family premise
  remains in the exported decision theorem.
- Section 8: `ThresholdReduction` proves constant physical-query transfer
  even for arbitrary-precision ordered numerical prices. `Chan*` and
  `Optimization*` implement the concrete capped optimizer, native threshold
  and crossover primitives, strict-record expectation, ideal first-error
  coupling, padding, nonpositive preprocessing, and exact pair tie-breaking.
  `OptimizationRoot.exactStock_queryCounts` proves the unconditional native
  exact-value-plus-attaining-pair endpoint; `exactStock_qQuery_le` is its
  one-third-error corollary. `exactStockOutput_attained` and
  `gain_le_exactStockOutput` certify its semantics. No CIP or optimizer
  hypothesis remains. Optional-no-trade native algorithms and explicit
  exact/optional Big-O wrappers are also exported in `OptimizationRoot`.
- The witness part of Section 7 is formalized in `ColoredWitness*` through
  a retained canonical recursive transcript and native two-query physical
  verification. `witness_queryCounts` and `witness_qQuery_le` prove its
  square-root bound; `exists_oneSidedWitnessAlgorithm` certifies no false
  pair, exact rejection of negative inputs, and at least 15/16 witness
  success on positive inputs.

The current theorem map and verification status are in
[`FORMALIZATION_STATUS.md`](../stock-root/FORMALIZATION_STATUS.md).


## Stratified M₂ square-root proof

The separate candidate, refinement, and transfer target are preserved in
`docs/m2-root/`. The unconditional result is formalized in
`Dyck/M2/RootUpperBound.lean`, namespace `MonoidProduct.M2`:
`product_hasDual_sqrt`, `product_queryCounts`, `product_qQuery_sqrt`, and
`product_qQuery_isBigO_sqrt`. The theorem concerns the full product of
arbitrary elements of `DyckNF 2`, not merely zero testing or atomic words.

- Candidate Sections 2–3: `InputwiseExactification`, `Eligible*Preparation*`,
  `EligibleRecursion*`, and `EligibleFamilyConcrete` prove the exact
  volume-sensitive dual, including total ZERO validity and public child scales.
- Sections 4–6: `StratifiedMask*`, `StratifiedPhysical*`, `EligibleThreshold*`,
  `FirstNo*`, and `StratifiedScale*` construct actual native promise detectors
  and the finite scale-estimation procedure, with all-input cost accounting.
- Sections 7–8: `EligibleFinder*`, `StratifiedIsolation*`, `PhysicalPadding`,
  and `ResetPadding` prove the shrinking physical finder, explicit crossing
  check, unconditional fresh-mask work average, isolation, signed labels,
  and constant-probability central reset progress.
- Section 9 and the refinement: `RootResetPreparation`, `ResetOutputValidity`,
  `RootResetBudget`, and `RootResetGram` discharge every local preparation and
  probability-weighted exact-validity obligation, including erroneous outputs.
- The transfer target: `ProfileEnvelope`, `BoundaryFamilyChildren`, and
  `BoundaryRecursion` construct physical child factors and close strong
  induction with a bounded potential. The refinement's signed-label correction
  is built into the exact boundary identity.
- Full product recovery: `Algebra` and `LazyReduction` prove the four-letter
  local encoding, nine singleton-context tests, and constant simulation cost.
  Native query extraction in `RootUpperBound` gives an attained 1/16-error
  algorithm with a literal worst-case square-root cap, including length zero.

The proof uses a proved eighth-power envelope, a Chebyshev tail, and a direct
fourth-root average estimate in place of the source's stronger intermediate
bounds. None changes the final O(√n) conclusion. The complete theorem map,
model scope, source hashes, and verification policy are in
[`M₂ formalization status`](../m2-root/FORMALIZATION_STATUS.md).


## M₃ fixed-height square-root theorem

The separate conditional fixed-height proof is preserved in `docs/m3-root/`.
Its height-three full-product consequence is now unconditional in
`Dyck/M3/RootQuery.lean`, namespace `MonoidProduct.M3`:
`exists_nativeProduct_sqrt`, `product_hasDual_sqrt`, and
`product_qQuery_sqrt`. The arbitrary-eligibility E₁ base that was provisional
in the source is proved, and all E₁→E₂ and final-sampler obligations are
discharged.

The native endpoint supplies finite circuits over arbitrary `DyckNF 3`
letters with success probability at least 2/3 and a fixed deterministic
C√n query count on every input, including length zero. It does not assert
gate-efficient construction, a bound on workspace or total computation,
or an all-height formalization. The final headlines have no extra
semantic, probability, oracle, preparation, or dual hypotheses and use
only the standard classical Lean axioms.

### Physical base, event semantics, and recursive factors

`FixedHeight/EligibleBase*` discharges the provisional eligible-first-event
base for arbitrary E⊆P, retaining noneligible blockers. `EligibleBaseDetector*`
constructs actual native promise circuits and stopped schedules. `Events`,
`EventGeometry`, `EventCrossing`, `EventVolume`, `EventSplit`, and `EventEnd`
formalize physical event and volume invariants. `EventSemantics*` identifies
level-two events with endpoint-minimal M₂-zero hulls and proves their signed
M₃ singleton maps, 0→3 or 3→0.

`PointwisePurification` proves the exact shared inputwise probability
denominator. `PowerProfiles` and `MultiplicityProfiles` prove continuation
savings for general positive exponents. `Algebra`, `AtomicEncoding`, and
`ProductRecovery` prove the rank-one boundary identity, fixed-width physical
encoding, and sixteen singleton-context full-product tests.
`M3/BoundaryFamily*` and `M3/BoundaryRecursion` implement the finite physical
child factors and strong induction from local separator data, now supplied
unconditionally by `FixedHeight.exists_m3SeparatorGramData`.

### Unconditional eligible-level-two closure

`EligibleOneSampler*` formalizes actual fresh isolation, source-successor
calls, total final validity factors, and their all-input charge.
`EligibleOneVolumeMixture*`, `EligibleOneDenseFallback*`, and
`EligibleOneAugmented*` build one actual sparse/dense preparation with
unchanged eligibility and the original EMPTY verifier. Both positive-source
and source-zero funding are proved; the true EMPTY mass is normalized once.

`EligibleLiftChildren*` and `EligibleLiftRecursion*` implement the one-family
child construction and well-founded physical-length/eligibility induction.
`EligibleLiftMeasured` constructs the Gram matrices from measured histories.
`EligibleTwoRawConstruction`, `EligibleTwoFamily`, and `EligibleTwoNative`
discharge all local preparation and cost premises. The same physical dual
has density exponent 1/4 and multiplicity exponent 1/8, with public factor
(log₂ b + 1)². Its positive promise imposes no volume restriction, and its
native circuit caps hold on every input.

### Operational final M₃ sampler and bounded-count terminal

`EligibleTwoFinderPhysical*` constructs the actual shrinking capped physical
finder, with measured correctness, exact semantics, and an unconditional
fourth-root work cap. `EligibleTwoFinderSupport` bounds every supported
reported hull's span. `EligibleTwoPhysicalStage*`, `EligibleTwoScale*`, and
`EligibleTwoStopWeights` construct the finite first-NO estimator and bound
its full stopping law, including erroneous early stops. Its dense-host
cost has a reciprocal-1/32-power event-count envelope.

`EventTwoSearch*` implements canonical first level-two event search through
cached first-zero-prefix and last-zero-suffix searches using the completed
M₂ product algorithm. `M3BoundedTerminal*` enumerates at most a fixed number
of events, continues after START to retain overlaps, and lifts event-free
M₂ products to M₃. The actual terminal and its total validity verifier have
root-length cost for each fixed count cutoff. No M₃ oracle is used.

`M3FinalSampler*` constructs the actual retained-history final preparation.
Fresh masks use factor 1024·2^i and volume multiplier 2^30; only the first NO
invokes the bounded-count terminal. `M3FinalValidity` gives exact total
signed-hull and terminal validity factors, including erroneous outputs.
`M3FinalSamplerProgress` proves the central-hull three-quarters child-count
bound. `M3FinalSamplerProbability.m3FinalConcreteSampler_good` proves actual
mass at least 1/5,000,000 for simultaneous exact validity and recursive
progress; zero-event mass is at least 9/10.

### Unconditional root assembly

`M3FinalHullCost`, `M3FinalHullScale`, and `M3RawCost` prove the full actual
preparation charge, retaining the probability weights of all error paths.
`M3MeasuredSeparator` constructs exact physical-query factors and purifies
valid labels. `M3RootPreparation` discharges every premise with cutoff 512,
count exponent 1/32, and useful mass 1/5,000,000.
`M3/RootQuery` closes the boundary recursion and transfers the result through
ten-letter local encoding and sixteen singleton-context tests to arbitrary
M₃ products, followed by finite native circuit extraction.

The proof uses deliberately loose constants, an eighth-power E₂
multiplicity profile, and a 1/32 final count envelope; these retain the
unconditional O(√n) conclusion. The full project build passed all 9817 jobs,
including `MonoidProductChecks`. The final headline standard-axiom audits
and export check also passed. Verification details are recorded in
[`M₃ formalization status`](../m3-root/FORMALIZATION_STATUS.md), together with
the source checksum and complete model scope.

## General-height cubic-exponential full-product bound

The quantitative fixed-height construction is now formalized unconditionally
in `Dyck/FixedHeight/RootQuery.lean`, not only as a scalar recurrence or a
conditional interface. In namespace `MonoidProduct.FixedHeight`:

- `exists_nativeProduct_exp_cubic_positive` gives actual finite native
  Mₖ-product circuits, for every k≥1 and n, with success at least 2/3 and a
  deterministic `2^(C*k³) sqrt(n)` cap for one universal C.
- `exists_nativeProduct_exp_cubic` includes k=0 with `(k+1)³`.
- `product_qQuery_exp_cubic` and `product_qQuery_isBigO_sqrt` give the native
  query-complexity and fixed-height asymptotic corollaries.

The complete actual induction is `GeneralHeightInduction.exists_heightData_all`.
`GeneralAugmented.RawInputs.exists_rawData` discharges the eligible step's
physical sampler, cost, useful mass, and total-validity obligations.
`GeneralProductTransferRoot` discharges the next full-product step. Both
use only retained lower-level data; no higher product or hidden event oracle
is assumed. The arbitrary-eligibility base is constructed separately from
the full M₂ theorem.

`GeneralHeightCoefficientFinal.heightStepCoefficient_actual_dyadic` bounds
the actual implementation multiplier by `2^(18496*(h+(t+1)²))`.
`GeneralHeightIterateBound` pays the horizon-dependent base once and sums
these losses to a cubic exponent. The final universal C includes the
absolute base, so 18496 should not be read as the final prefactor.

Differences from the quantitative prose: Lean uses the existing width
`3*k+1` atomic encoding and proved second-moment stopping tails rather than
assuming the prose's Chernoff estimates. Both suffice for the stated rate.
The actual native algorithms have fixed worst-case query counts, even though
intermediate measured preparations are charged by expected active queries.
No gate-efficiency, practical constant, or optimal dependence on k is asserted.

The whole 9973-job build, 35 new permanent headline axiom guards and
887-module export check pass. See [the general-height verification report](../mk-root/FORMALIZATION_STATUS.md) for the complete construction map and
source checksum. Earlier M₂ and M₃ specializations remain unchanged.


## Jones weighted overlap foundations

The Jones manuscript's weighted continuation geometry (`lem:overlap`,
`sec:overlap`) is partially formalized in `MonoidProduct/Jones/Overlap.lean`.

| Manuscript assertion | Lean theorem | Scope |
| --- | --- | --- |
| `K_L + K_R ≤ K` | `MonoidProduct.Jones.split_mass_le` | Concrete full child bases and depth increments; no event-order assumption. |
| Both children satisfy `d(z)+c(z)≤w` | `MonoidProduct.Jones.split_admissible` | A parent admissible input and an eligible pivot preceding its successor; the pivot pays for overlap. |
| `K≤k≤2^w K` | `MonoidProduct.Jones.mass_card_comparison` | Every admissible finite hull family. |
| `s_L+s_R=s−1` | `MonoidProduct.Jones.split_eligible_count` | Valid strictly ordered hull family, consecutive sources, eligible pivot, and `E⊆P`; successor need not be eligible. |
| END promise, mass and eligibility descent | `MonoidProduct.Jones.end_admissible`, `MonoidProduct.Jones.end_mass_le`, `MonoidProduct.Jones.end_eligible_card_lt` | Concrete truncated base and pivot deletion, with inherited depths. |

The module does not yet identify these finite hull families with actual Jones
rank-loss events. Target-count conservation, outgoing-volume conservation,
diagram rank-layer actions and the quantum query construction remain
separate obligations.

## Jones concrete diagrams and conditional purification

`MonoidProduct/Jones/Diagram.lean` represents the boundary pairings from
`sec:jones-background` as fixed-point-free involutions on `Fin (2*n)` with
the no-interlacing condition in cyclic boundary order. `Diagram.through_order`
derives order preservation of through strings; `Diagram.rank_eq_iff_identity`
proves that full rank forces the vertical identity, also used in the
hook-generation argument in `sec:ladder`. `Diagram.rank_le` and
`Diagram.rank_identity` give the basic rank bounds. The empty boundary and a
nonidentity width-two diagram are checked. Actual Diagram-valued stacking
is now constructed in `Jones/StackPlanarity`, described below. Associativity
and the actual monoid instance are proved in `Jones/StackAssociativity`.

`MonoidProduct/Jones/SamplerPurification.lean` specializes the existing
finite Gram construction to retained-history `Preparation` data:

| Manuscript assertion | Lean theorem in `MonoidProduct.Jones.SamplerPurification` | Scope |
| --- | --- | --- |
| Exact valid-output state and physical query factors, `lem:purify` | `exists_purified_vectors`, `exists_purified_query_gram` | Given preparation, exact total-validity Gram factors, pointwise verifier loads, and positive raw valid mass. |
| Useful mass is normalized by the same valid probability | `useful_mass_conditioning`, `validMass_pos_of_useful` | Explicit useful-event inclusion; no uniform success lower bound is assumed. |
| One query witness satisfies both funding bounds, final normalization in `lem:sampler` | `exists_simultaneously_funded_gram` | Both raw inequalities are hypotheses about the same supplied preparation and validity family. |
| Original EMPTY verification cancels once | `validMass_eq_empty_probability`, `empty_verification_cancels`, `charge_decomposition_of_only_empty` | EMPTY is the only valid label; all invalid non-EMPTY charges remain in the ledger. |

The raw charge is explicitly `2 * preparation cost + sum(probability *
verification cost)`. This retains the active-query factor two in the
manuscript's asymptotic load. The module does not construct the Jones source
sampler, discharge its validity and raw funding bounds, or extract a Jones
product circuit. See [the Jones formalization status](../jones/FORMALIZATION_STATUS.md).


## Jones stacking connectivity and source isolation

`MonoidProduct/Jones/Stacking.lean` constructs the three-row graph in
`sec:jones-background`: the two constituent diagrams share the middle row,
and only outer-boundary connectivity is retained. `Stacked` is the
restriction of the equivalence closure of actual string edges.

- `Diagram.stacked_equivalence` establishes outer connectivity as an
  equivalence relation.
- `Diagram.stacked_upper_cup`, `Diagram.stacked_lower_cup`, and
  `Diagram.stacked_through` give direct physical paths.
- `Diagram.stacked_identity_right` and `Diagram.stacked_identity_left`
  prove exact preservation of connectivity by a vertical identity on either
  side, using path collapse and lifting.
- `StackingChecks.twoCups_stacked` proves the nontrivial width-two
  loop-erasure example. Its internal component creates no through string.

The unique-partner theorem and actual mate involution are now proved in
`Jones/AlternatingMatching` and `Jones/StackMatching`, described below.
Noncrossing closure and the Diagram-valued stacking operation are now proved
in `Jones/StackPlanarity`. Associativity is proved in `Jones/StackAssociativity`.

`MonoidProduct/Jones/SourceIsolation.lean` formalizes the fresh-isolation
probability step in the proof of `lem:sampler`, using actual public padded
block masks and fixed hull records. In its `SourceIsolation` namespace:

| Manuscript assertion | Lean theorem | Scope |
| --- | --- | --- |
| Fresh public sampling has zero query cost and uniform law | `freshMask_cost`, `freshMask_prob`, `freshMask_event` | Constructed retained-history preparation depends only on the public base and block size. |
| Unconditional outgoing-volume average is divided by block size | `selected_sourceWeight_average` | Fixed weights on hulls whose starts lie in the public base; actual event-volume identification remains open. |
| Central isolation minus unconditional volume loss | `goodMask_probability_lower` | Any designated subset of distinct-start sources and nonnegative weights; no independence between isolation and volume is assumed. |
| All-output cost and success average over fresh masks | `afterMask_prob`, `afterMask_cost`, `afterMask_rawCharge`, `afterMask_event` | One supplied finite finder per mask and a common final-label verification-cost function; failure and invalid-label charges remain included. |
| Good probability after the finder | `afterMask_good_probability`, `guarded_afterMask_good_probability` | Explicit finder-correctness hypothesis on good masks; subtracts its error once. |
| Empty selected base is handled without finder queries | `GoodMask.selected_nonempty`, `guardedFinder_empty_cost`, `guardedFinder_empty_charge` | Good isolation masks survive the guard. Failure verification cost is retained and vanishes only when supplied as zero. |

The isolation lower bound is `(|C|/B)*(1-|R|/B) - sourceWeight(R)/B/W`,
and finder composition subtracts an additional error `ε`. A constant useful
mass still requires proving the actual central subset size and adequate
scale/volume choices. This does not construct the Jones finder, scale
estimator, total validity witnesses, or final simultaneous sampler budgets.


## Jones constructed level-zero physical finder

`MonoidProduct/Jones/BaseFinder.lean` proves the first/last eligible-active
search used as the level-zero base of `lem:cappedfinder`. It invokes actual
native verified-minimum trials, repeats them independently, and transports
the retained histories and query factors to the original physical addresses.
No finder-correctness or cost witness is supplied as a hypothesis.

| Manuscript assertion | Lean theorem in `MonoidProduct.Jones.BaseFinder` | Scope |
| --- | --- | --- |
| First/last active endpoint on a sparse public set | `eligibleCanonical_some_iff`, `eligibleFinder_correct` | Public eligibility is enumerated in increasing order, reversed only for last search. Error is at most `6561^(-(t+1))`. |
| Every reported position is eligible and active | `eligibleFinder_verified`, `finder_verified` | Applies to all positive-probability outputs, including nonextremal error outputs. |
| Exact negative answer and isolated-source success | `eligibleFinder_empty`, `eligibleFinder_unique` | NONE has probability one when eligibility contains no active letters; a unique active eligible address has the proved amplified success bound. |
| Physical search work | `finder_cost`, `eligibleFinder_cost` | At most `(t+1)*4718593*sqrt(|P|)` for any public base containing eligibility; empty eligibility costs zero. |
| Exact physical query factors | `finder_gram_data` | Constructed preparation kernel and both loads bounded by twice the explicit preparation cost. |
| Symbolic hook--identity specialization | `hookFinder_verified` | `HookLetter width = Option (Fin (width-1))`; SOME denotes a hook symbol and NONE denotes identity. Concrete diagram semantics remain to be proved. |

The six regressions cover sparse first/last addresses, inclusion of the cut
coordinate in the wholly-left base search, irrelevant noneligible active
letters, empty eligibility, and a unique active source. This is eligible
unary active-letter search, not physical successor search or higher-level
rank-loss event finding. The endpoint is a retained-history `Preparation`
built from native trials, not a new final Jones product circuit. Its
composition with the source-isolation theorem and higher-level quotient
algorithms remains open.


## Jones arbitrary stack matching closure

`MonoidProduct/Jones/AlternatingMatching.lean` proves a general finite
alternating-graph result from a fixed-point-free string involution and a
gluing involution. The latter's fixed points are external endpoints.
`period_even` proves that an external endpoint has even alternating period;
`existsUnique_boundary_partner` gives its unique distinct external partner.
Parallel string/gluing edges and closed internal components are allowed.

`MonoidProduct/Jones/StackMatching.lean` applies that theorem to the actual
two-diagram stack from `sec:jones-background`. Explicit path maps identify a
doubled-middle graph with the original three-row connectivity model.

| Assertion | Lean theorem in `MonoidProduct.Jones.Diagram` | Scope |
| --- | --- | --- |
| Exactly one distinct outer partner | `existsUnique_stacked_partner` | Arbitrary concrete diagrams, no acyclicity or pre-assumed matching-closure hypothesis. |
| Actual fixed-point-free external mate | `stackMate_no_fixed`, `stackMate_involutive` | The mate is chosen from the proved unique-partner theorem. |
| Exactly two outer endpoints in each boundary component | `stacked_iff_eq_or_stackMate` | Connectivity is precisely equality or the extracted mate relation. |
| Actual cyclic-boundary mate map | `stackBoundaryMate_involutive`, `stackBoundaryMate_no_fixed` | Matches the `Fin (2*n)` indexing used by `Diagram`. |
| Identity stack recovers the original partner map | `stackBoundaryMate_identity_right`, `stackBoundaryMate_identity_left` | Equality of actual mate functions, strengthening connectivity-level identity laws. |

These results close the matching part of stacking, including width zero.
The planarity result below now also packages the map as a concrete diagram.
Associativity is now proved in `Jones/StackAssociativity`, and rank
monotonicity in `Jones/Rank`. Cup-derivative identities and a Jones query
theorem remain open.


## Jones consecutive-pair hierarchy and crossing candidates

`MonoidProduct/Jones/EventHierarchy.lean` proves the structural part of
`lem:events` and the crossing-candidate argument inside `lem:cappedfinder`.
Starting from singleton hulls at a finite set of physical addresses, each
level keeps an arbitrary bridge-selected subfamily of consecutive-pair hulls.
The bridge predicate is explicit data at each level, not a postulated Jones
rank-loss oracle.

| Manuscript assertion | Lean theorem in `MonoidProduct.Jones.EventHierarchy` | Scope |
| --- | --- | --- |
| Strict endpoint order and valid physical hulls | `next_strictlyOrdered`, `level_strictlyOrdered`, `level_valid` | Proved inductively for every finite initial set and every bridge predicate. |
| Complete crossing-candidate construction | `crossing_first_mem_candidates`, `crossing_next_eq`, `crossingPairs_card_le` | A crossing pair's first child crosses the cut or is the rightmost eligible wholly-left child; successorhood is in the full source list. |
| Bounded crossing and closed multiplicity | `crossing_points_eq_empty`, `level_crossing_card_le`, `level_coverage_le` | At most `t` eligible level-`t` hulls cross a cut and at most `t+1` cover a coordinate. Singleton endpoints are included in closed coverage. |
| Closed-interval restriction locality | `consecutive_restrict_iff`, `next_restrict`, `level_restrict` | Retains complete contained hulls using identical bridge tests before and after restriction; no new adjacency is introduced. |
| Initial weighted promise | `level_initial_admissible` | Supplies `Admissible (t+1)` at depth zero for every public base and eligibility. |

Candidates use `start≤m<finish` for crossing and `finish≤m` for wholly left,
so a singleton at the cut remains available as a wholly-left candidate.
Positive-length overlap and an ineligible successor are both allowed. The
candidate list for producing level `t+1` has at most `t+1` lower hulls.

The hierarchy has not yet been identified with concrete Jones derivative
records or minimal-rank intervals. These finite-set definitions specify
geometric event data and candidate lists; they do not implement a quantum
finder or authorize queries to an unknown event set. Target-count and
outgoing-volume conservation and the complete higher-level finder remain open.


## Jones planar closure and actual diagram stacking

`MonoidProduct/Jones/Noncrossing.lean` proves that merging the blocks of two
adjacent live boundary vertices preserves a noncrossing equivalence relation
(`BoundaryConnectivity.merge_noncrossing`). Restriction of the live boundary
also preserves noncrossing. These statements allow deleted gaps and do not
assume a planar drawing as additional data.

`MonoidProduct/Jones/StackPlanarity.lean` applies that lemma to the concrete
stack in `sec:jones-background`. The two boundary orders are concatenated;
middle columns are glued in an order that always joins adjacent remaining
vertices. Explicit path maps identify this successive-gluing relation with
the original three-row graph.

| Assertion | Lean declaration in `MonoidProduct.Jones.Diagram` | Scope |
| --- | --- | --- |
| Planarity of the actual stacked mate | `stackBoundaryMate_noncrossing` | Proved from the two input diagrams and the finite gluing construction. |
| Actual planar output diagram | `stack` | Has the extracted mate map, proved involution, no fixed points, and noncrossing. |
| Both identity laws | `stack_identity_right`, `stack_identity_left` | Equalities of actual diagrams, not just connectivity relations. |
| Exact graph interpretation | `stack_connected_iff` | Output connectivity is exactly external connectivity in the three-row stack. |
| Connectivity determines a diagram | `eq_of_connected_iff` | Equality of row-labelled connectivity relations implies diagram equality. |

`StackPlanarityChecks.twoCups_stack_self` verifies internal-loop erasure as
an actual diagram equality; regressions include width zero, both identity
laws, and the resulting rank-zero pairing. The actual `Monoid` instance
and associativity are now proved by the next module, and `Jones/Rank` proves
rank monotonicity. Concrete hooks and their idempotence are now proved in
`Jones/CupBlocks`. The later derivative modules prove both local bridge
branches and outer rank preservation; general inflation composition and
arbitrary-word factorization remain open.


## Jones associativity and the concrete monoid instance

`MonoidProduct/Jones/ConnectivityElimination.lean` proves
`ConnectivityElimination.boundary_connectivity_iff`: replacing an internal
subgraph by its boundary equivalence preserves connectivity after attaching
edges at that boundary. This generic theorem assumes the internal relation
is an equivalence but requires no finiteness, injective embedding, acyclicity,
or exclusion of closed internal components. It uses no proof axioms.

`MonoidProduct/Jones/StackAssociativity.lean` applies the elimination theorem
to the actual graphs in `sec:jones-background`. Both bracketings of three
diagrams have exactly the connectivity of one four-row graph. Consequently:

- `Diagram.stack_assoc` proves equality of the two concrete stacked diagrams.
- `Diagram.instMonoid` installs the proved multiplication and vertical identity
  as a `Monoid (Diagram n)` instance. The existing `Finite (Diagram n)`
  instance makes this a concrete finite Jones monoid at every width.
- `Diagram.mul_eq_stack` and `Diagram.one_eq_identity` identify typeclass
  multiplication and identity with the actual graph-derived operations.

Regressions check the instance's associative and unit laws, the empty word,
product of concatenated input words, the width-two hook's idempotence, and all
its positive powers. The monoid is constructed noncomputably from finite
connectivity. Rank monotonicity and ideals are now proved in the later rank
modules. No efficient evaluation algorithm, hook-generation theorem,
aperiodicity theorem, or quantum query bound follows merely from these
typeclass instances; those remain separate obligations.


## Jones quotient bisection and first minimal intervals

`MonoidProduct/Jones/QuotientSearch.lean`, `MinimalIdealIntervals.lean`, and
`QuotientFinder.lean` prove the first-minimal-interval portion of
`lem:quotientfinder`, conditional on an amplified lower-quotient product
preparation. The ambient quotient is an explicit finite nontrivial monoid
with zero. The concrete rank-collapse quotient monoids are now constructed
in `Jones/RankIdeals`, with the canonical zero interface and permitted-rank
witnesses supplied by `Jones/RankZero` and `Jones/CupBlocks`. The required
quotient-product family remains an explicit hypothesis; the concrete
finder/lift connection is now supplied by `Jones/RankQuotientFinder`.

| Manuscript step | Lean theorem in `MonoidProduct.Jones.QuotientSearch` | Scope |
| --- | --- | --- |
| Obtain physical block queries from a full-word oracle | `WordFamily.toBlocks` | Pulls the supplied preparation back to original physical coordinates, preserving its explicit expected-cost and error bounds. |
| Cached prefix/suffix zero bisection | `cachedCore_prefix_correct`, `cachedCore_suffix_correct`, `cachedCore_bounds`, `cachedCore_cost` | Physical-order multiplication permits zero divisors. All supported boundaries stay in the public bracket; every cache has a uniform expected-cost continuation bound. |
| Minimal-interval semantics and order | `Minimal.proper_nonzero`, `First.minimal`, `First.start_le`, `First.unique`, `exists_first`, `zero_iff_contains_minimal` | Derived from actual products and zero absorption, allowing overlapping intervals. |
| First interval or absence | `findFirst_correct`, `firstSpec_some`, `firstSpec_none` | Success at least `1-5*(1/8)^(d+3)` for the actual constructed finder. Empty and reversed windows return NONE without queries. |
| Root-span preparation and Gram bounds | `findFirst_cost`, `findFirst_gram_data` | Expected preparation cost at most `33*C*(d+16)*sqrt(|J|)` and both physical Gram loads at most `66*C*(d+16)*sqrt(|J|)`. |

`C` is the supplied quotient oracle's coefficient; it is not established for
Jones quotients here. A finite retained-history preparation and its physical
Gram factors are constructed, not a fixed worst-case native query circuit.
The later last-finder and product-recovery modules now construct the
symmetric search and total bounded-error hull/product-label verification.
Exact validity conversion is now proved in `Jones/QuotientExactValidity`.
Constructing a Jones quotient-product family and the full recursive ladder
remain open. No final native query theorem or general native worst-case
compiler is established.


## Jones rank monotonicity, rank ideals, and collapse quotients

`MonoidProduct/Jones/Rank.lean` proves the rank inequalities in
`sec:jones-background` directly for graph-derived multiplication.
`RankIdeals.lean` constructs the rank-ideal collapse underlying the Rees
quotients in `sec:ladder`.

| Assertion | Lean declaration in `MonoidProduct.Jones.Diagram` | Scope |
| --- | --- | --- |
| Equal upper and lower through counts | `lowerThrough_card_eq_rank` | A concrete bijection follows the partner involution. |
| Cups survive and product rank decreases | `paired_upper_mul`, `paired_lower_mul`, `upperThrough_mul_subset`, `lowerThrough_mul_subset`, `rank_mul_le_left`, `rank_mul_le_right` | Derived from the actual stacked connectivity, with no assumed rank-compatibility axiom. |
| Context and word rank bounds | `rank_sandwich_le`, `rank_pow_succ_le`, `rank_prod_le_of_mem` | Arbitrary context cannot increase rank; every input letter bounds word rank. |
| Identity product criterion | `mul_eq_one_iff` | Both factors are identities; this alone does not prove aperiodicity. |
| Actual two-sided rank ideals | `rankIdeal`, `rankIdeal_mul_mem_left`, `rankIdeal_mul_mem_right`, `rankIdeal_mono`, `rankIdeal_proper_iff` | Rank-at-most thresholds are two-sided ideals; properness is exactly `p<n`. |
| Finite quotient and exact identification | `rankCongruence`, `RankQuotient`, `rankProjection_surjective`, `rankProjection_eq_iff` | The quotient identifies exactly the ideal members and preserves every outside diagram distinctly. |
| Absorbing class and nontriviality | `rankProjection_absorbing`, `rankProjection_ne_one_of_mem`, `rankQuotient_nontrivial` | An actual ideal member is required, and properness is required to separate its class from one. |

`RankChecks.disjoint_hooks_rank_zero` realizes the strict rank loss in
`fig:jones`: two width-four rank-two hooks have rank-zero product. Their
product enters the rank-zero ideal although neither factor does. Other
regressions check quotient collapse at threshold two, separation at threshold
zero, width zero, identity exclusion, and a concrete nontrivial quotient.

Rank parity, witnesses for all permitted rank levels, concrete hooks, and
a canonical `MonoidWithZero` interface for nonempty rank ideals are now
supplied by the following cup-structure modules. The remaining hook relations
and generation, general inflation composition, arbitrary-word factorization,
quotient-product oracle, and Jones quantum query theorem remain open. Both
local cup-derivative branches are now proved below. In particular, the concrete
finite quotient is not a proof of the algorithmic `WordFamily` hypothesis.


## Jones cup structure, exact ranks, and canonical quotient zero

`Jones/RankParity`, `Jones/CupBlocks`, `Jones/AdjacentCups`, and `Jones/RankZero`
prove concrete structure from `sec:jones-background` and local prerequisites
for `lem:derivative` and the hook-generation argument in `sec:ladder`.

| Assertion | Lean declaration in `MonoidProduct.Jones.Diagram` | Scope |
| --- | --- | --- |
| Rank parity and nonidentity deficit | `even_rank_deficit`, `rank_mod_two`, `rank_add_two_le_of_ne_one` | Counts the actual upper-cup involution; no presentation theorem is assumed. |
| All permitted ranks have concrete witnesses | `cupBlock`, `rank_cupBlock`, `exists_rank_iff` | Explicit noncrossing nested-cup partner maps realize exactly `r≤n` with matching parity. |
| Standard hooks and their idempotence | `hook`, `hook_upper_cup`, `hook_lower_cup`, `rank_hook`, `hook_mul_self` | Hooks at every valid adjacent pair, using zero-based columns, have rank `n-2` and are idempotent under actual multiplication. |
| Adjacent cup exists | `exists_adjacent_upper_cup_in`, `exists_adjacent_upper_cup_of_ne_one` | Every upper cup contains an adjacent cup, and every nonidentity diagram has one. The later cup-removal module contracts a specified pair. |
| Exact nonempty-ideal condition | `minimalRankDiagram`, `rankIdeal_nonempty_iff` | An explicit minimum-rank witness gives nonemptiness exactly when `n%2≤p`. |
| Canonical quotient zero and nontriviality | `instRankQuotientMonoidWithZero`, `instRankQuotientNontrivial` | Zero requires the nonempty-ideal condition; nontriviality additionally requires `p<n`. |
| Zero means rank below threshold | `rankProjection_eq_zero_iff`, `rankProjection_prod_eq_zero_iff` | Exact semantics for single diagrams and actual stacked word products. |

`mul_self_of_vertical_through` also proves idempotence for every diagram
whose through strings are vertical. Regressions include odd-width empty
rank-zero ideals and the width-zero trivial quotient, so no improper
nonemptiness or nontriviality assumption is hidden in the instances.

The later derivative modules now construct combined outer insertion/removal,
asymmetric one-cup diagrams, both local bridge identities and neighboring-
hook absorption. General inflation multiplication, arbitrary-word
factorization, distant-hook commutation and generation remain open. These
algebraic results do not construct a quotient-product oracle or prove the
final Jones quantum query theorem.


## Jones last interval, original-product recovery, and total verification

`Jones/QuotientLastFinder`, `Jones/QuotientValidity`,
`Jones/QuotientProductRecovery`, and `Jones/ReesQuotientBridge` extend
`lem:quotientfinder`. The current manuscript's stable label is used rather
than a section number. Every algorithmic result remains conditional on an
amplified lower-quotient product `BlockFamily`, or a `WordFamily` converted
to it by the proved physical pullback.

| Manuscript step | Lean declaration in `MonoidProduct.Jones.QuotientSearch` | Scope |
| --- | --- | --- |
| Last minimal interval in both endpoint orders | `Last.minimal`, `Last.unique`, `Last.finish_ge`, `exists_last` | Actual zero-product semantics, including overlapping intervals. |
| Last finder with absence | `findLast_correct`, `findLast_cost`, `findLast_gram_data` | Error at most `5*(1/8)^(d+3)`, expected cost at most `33*C*(d+16)*sqrt(N)`, and physical Gram loads at most twice that bound. |
| Total minimality testing | `checkMinimal_correct`, `checkMinimal_cost` | Three quotient products, error at most `3*(1/8)^(d+1)`, expected cost at most `3*C*(d+1)*sqrt(N)` on every candidate and word. |
| Recover actual original-monoid value | `NonzeroLift`, `readLetter_correct`, `readLetter_cost`, `recoverProduct_correct`, `recoverProduct_cost` | An exact one-query endpoint read follows the right-deleted quotient product. Correctness requires the deletion to be nonzero; expected cost is bounded on all inputs. |
| Total labeled-hull verification | `checkProductLabel_correct`, `checkProductLabel_cost_root` | No validity premise. Error at most `4*(1/8)^(d+1)` and expected cost at most `(4*C*(d+1)+1)*sqrt(N)`. Malformed labels have zero cost. |
| Generic proper Rees lift and ideal semantics | `reesLift`, `rees_product_zero_iff`, `rees_minimal_iff` | The nonzero-lift property is proved for the existing generic Rees quotient, not postulated there. |

`N` is the literal physical span; `C` is the supplied quotient oracle's
coefficient. Correctness and expected-cost bounds are uniform over inputs,
including false labels and erroneous continuation states. They are not a
fixed worst-case native query compiler. The Boolean verifiers have bounded
error; their exact validity conversion is now supplied by
`Jones/QuotientExactValidity`. `Jones/RankQuotientFinder` proves a nonzero
lift directly for the concrete rank quotient, so no identification with
the generic Rees representation is needed. Construction of the Jones
quotient-product family and the recursive query theorem remain open.


## Jones exact validity and conditional concrete rank finders

`Jones/QuotientExactValidity.lean` applies the existing inputwise Boolean
exactification theorem to the constructed verifiers, discharging the local
exact-validity step of `lem:quotientfinder`. `Jones/RankQuotientFinder.lean`
instantiates the physical finder, recovery, and dual results for actual Jones
stacked diagrams and their concrete rank quotient.

| Result | Lean declaration | Precise scope |
| --- | --- | --- |
| Inputwise exact minimality and labeled-hull factors | `QuotientSearch.minimalValid_gram`, `productLabelValid_gram` | Exact PSD physical factors, each load bounded by eight times the actual depth-one verifier cost on that same input. |
| Uniform total validity duals | `QuotientSearch.minimalValid_hasDual`, `productLabelValid_hasDual` | Costs `48*C*sqrt(N)` and `(64*C+8)*sqrt(N)` respectively; no label-validity premise. |
| Exact equality and output duals from a preparation | `QuotientSearch.outputValid_hasDual`, `hasDual_of_accuratePreparation` | Success at least `15/16` and expected cost at most `c` give costs `8*c` and `40*c`; validity is constructed by relabeling, not assumed. |
| First/last canonical duals | `QuotientSearch.firstSpec_valid_hasDual`, `lastSpec_valid_hasDual`, `firstSpec_hasDual`, `lastSpec_hasDual` | Equality validity costs `4224*C*sqrt(N)` and exact-output duals cost `21120*C*sqrt(N)`, including NONE. |
| Concrete rank quotient lift and interval semantics | `RankFinder.rankLift`, `product_zero_iff`, `minimal_iff_rankMinimal`, `RankMinimal.proper_rank_gt`, `rank_le_iff_contains` | Actual stacked ranks; the ideal must be nonempty (`w%2≤p`) and proper (`p<w`). |
| Sound/extremal concrete first and last hulls | `RankFinder.firstSpec_sound`, `lastSpec_sound` | Exact canonical specifications among actual rank-minimal intervals, including overlapping ones. |
| Conditional concrete finder and validity results | `RankFinder.findFirst_correct`, `findLast_correct`, `firstSpec_hasDual`, `lastSpec_hasDual`, `productLabelValid_hasDual`, `recoverProduct_correct` | A supplied `RankProductFamily` for this concrete quotient is the algorithmic input. Recovery and validity concern original diagrams, not only collapsed quotient values. |

All abbreviated theorem names in the table are in `MonoidProduct.Jones`.
The module does not construct an inhabitant of `RankProductFamily`. It proves
conditional dual and preparation conclusions, not an unconditional Jones
root-product algorithm or a native worst-case compiler. Derivative-record
recovery, identification with the event hierarchy, the higher capped eligible
finder, and the quotient ladder remain separate obligations.


## Jones concrete local cup derivative and rank-preserving inflation

`Jones/CupInsertion`, `CupRemoval`, `CupInflation`, `CupDeflation`, `CupBridge`,
`CupBridgeSeparated`, and `CupDerivative` prove the two local bridge branches
and outer rank preservation of `lem:derivative`. Its general multiplication law
and the arbitrary nonempty-word factorization `eq:diagramfactor` are in the next
section.

| Manuscript step | Lean declaration in `MonoidProduct.Jones.Diagram` | Exact scope |
| --- | --- | --- |
| Insert/contract a specified adjacent boundary pair | `insertCup`, `removeCup`, `removeCup_insertCup`, `insertCup_removeCup`, `existsUnique_insertCup` | Actual planar partner-map constructions and inverse laws. A single insertion changes the row cut and need not preserve rank. |
| Combined outer action `A_a d B_b` and inverse | `inflateCups`, `deflateCups`, `inflateCups_deflateCups`, `deflateCups_inflateCups`, `existsUnique_inflateCups` | Independent upper/lower cup positions; no separate rectangular composition category is assumed. |
| Exact outer rank/pairing preservation | `rank_inflateCups`, `rank_deflateCups`, `inflateCups_paired_iff` | Proved for every middle diagram, not only identity. |
| Asymmetric one-cup diagrams and uniqueness | `oneCup`, `eq_oneCup_of_rank_and_cups`, `oneCup_self_eq_hook` | Identity inflation; its symmetric case is the concrete standard hook. |
| Coincident/adjacent bridge is identity | `oneCup_mul_of_close`, `deflate_oneCup_mul_of_close`, `cupDerivativeBridge_of_close` | Actual graph paths include internal-loop erasure and both adjacent orientations. |
| Separated bridge with the displayed shifted indices | `columnSkip_separated_commute`, `deflate_oneCup_mul_of_separated`, `cupDerivativeBridge_of_separated` | Smaller upper index `c` or `c-2`, lower index `b` or `b-2`; all surviving connections proved in the actual stack. |
| Exact two-factor derivative | `contractedOneCupProduct_independent`, `oneCup_mul_factorization`, `rank_oneCup_mul_eq_bridge` | Bridge independent of outer cup positions; the two one-cup factors equal its outer inflation with the same rank. |
| Neighboring-hook relation | `hook_mul_hook_mul_of_close` | `h_a*h_b*h_a=h_a` for coincident or adjacent positions. |


## Jones inflation products, hook generation, and aperiodicity

`Jones/InflationProduct`, `Flip`, `HookGeneration`, and `Aperiodic` complete
`lem:derivative`, prove the hook relations and the hook-generation argument in
the proof of `thm:jones`, and prove that every Jones monoid is aperiodic. No Jones
quantum query bound is claimed.

| Manuscript step | Lean declaration in `MonoidProduct.Jones.Diagram` | Exact scope |
| --- | --- | --- |
| Coincident middle cups | `inflateCups_mul_inflateCups`, `inflateCups_mul_oneCup`, `oneCup_mul_inflateCups`, `inflateCupsMulHom` | `(A_a x B_c)(A_c y B_z) = A_a (x y) B_z` for arbitrary middle diagrams, proved on the actual three-row stack (paths mapped both ways, one internal loop discarded). |
| General multiplication law (`lem:derivative`) | `inflateCups_mul_inflateCups_bridge` | `inflateCups d a b * inflateCups e c z = inflateCups (d * cupDerivativeBridge b c * e) a z`. |
| `eq:diagramfactor` | `bridgeWord`, `prod_oneCup_eq_inflateCups` | Every nonempty list of one-cup diagrams; the bridges of consecutive middle cups multiplied in order. |
| One-cup diagrams as hook words | `oneCup_eq_prod_up`, `oneCup_eq_prod_down`, `oneCup_mem_closure_hooks` | `D_{a,b} = h_a h_{a+1} ⋯ h_b` (`a ≤ b`) and the decreasing word (`b ≤ a`). |
| Hook relations (`sec:jones-background`) | `hook_mul_self`, `hook_mul_hook_mul_of_close`, `hook_mul_hook_comm` | Idempotence, neighbouring absorption, and commutation for `\|a - b\| ≥ 2`. |
| Innermost cups and the decomposition `A_a y B_b` | `flip`, `flip_flip`, `flip_one`, `flip_eq_one_iff`, `flip_paired_iff`, `exists_adjacent_lower_cup_of_ne_one`, `exists_eq_inflateCups_of_ne_one` | Vertical reflection exchanges the rows; every nonidentity diagram has adjacent upper and lower cups. |
| Hooks generate `J_r` (proof of `thm:jones`) | `hooks`, `closure_hooks`, `mem_closure_hooks`, `hookLetter`, `exists_hookList`, `exists_hookWord` | `Submonoid.closure (hooks n) = ⊤`; one common padded length for all hook–identity words. The route differs from the manuscript's extra-strand embedding: inflation at coincident positions is multiplicative and a hook of the smaller strip inflates to two one-cup diagrams. |
| Aperiodicity of `J_r` | `eq_of_cups_subset`, `eq_of_mul_eq_of_rank_le`, `isAperiodicMonoid`, `nontrivial` | A diagram is determined by its cups and rank; every maximal subgroup is trivial. `J_r` is nontrivial for `r ≥ 2`. |

Regressions: `Jones/HookGenerationChecks.lean` (identity and nonidentity middle
factors, a separated bridge, a three-letter one-cup word, both one-cup formulas,
the narrowest distant hooks, `J_0`, `J_1`, `J_2`, an idempotent hook product).
The iterated event correspondence and the final Jones query theorem remain
separate obligations.

## Jones event lemma

`Jones/EventWord`, `Events`, `EventsHook` prove `lem:events` (`jg:events`,
`jg:rank-event` in the block manuscript). Names in `MonoidProduct.Jones`.

| Manuscript step | Lean declarations | Exact scope |
| --- | --- | --- |
| Placed one-cup words and the cup derivative | `Item`, `ItemsOrdered`, `wordProd`, `actives`, `bridgeLetter`, `deriv`, `activeHulls`, `ItemsOrdered.deriv`, `wordProd_eq_one_iff`, `rank_wordProd_deriv`, `exists_consecutive_of_mem_deriv` | Letters of `J_{k+2}` on closed hulls with strictly increasing starts and ends; the derivative's product over an interval containing a non-identity letter has the same rank. |
| `lem:events` | `eventLevel`, `RankAtMost`, `IsMinimalInterval`, `rank_wordProd_add_le_iff`, `eventLevel_strictlyOrdered`, `eventLevel_valid`, `mem_eventLevel_iff_minimal`, `rank_wordProd_of_mem_eventLevel`, `eventLevel_succ_eq_next` | Level-`t` hulls are exactly the inclusion-minimal intervals of rank at most `p_t`, each of rank exactly `p_t`; level `t + 1` is the rank-bridged consecutive-pair family of level `t`. |
| Hook–identity words | `hookItems`, `hookProd`, `activePositions`, `jonesEvents`, `rankBridge`, `itemsOrdered_hookItems`, `wordProd_hookItems`, `jonesEvents_eq_level`, `mem_jonesEvents_iff`, `rank_hookProd_of_mem_jonesEvents`, `jonesEvents_strictlyOrdered`, `jonesEvents_coverage_le`, `jonesEvents_restrict` | The events equal the generic `EventHierarchy.level` with the rank bridge; at most `t + 1` cover a coordinate; restriction locality. |

Regressions: `Jones/EventsChecks.lean` (distant and adjacent hooks, an identity
gap, three distant hooks on six strands with a level-two event of rank zero).

## Derivative-record recovery

`Jones/EventRecords`, `EventRecordsHook`, `InitialQuotient`, `RecordRecovery` prove
`lem:records` of [MS2], conditional on product families for the rank quotients
`R_1, …, R_q`. Names in `MonoidProduct.Jones`; the last two modules use the namespace
`RecordRecovery`.

| Manuscript step | Lean declarations | Exact scope |
| --- | --- | --- |
| Records and the bridge rule | `recordBridge`, `castPair`, `activeRecord`, `eventRecord`, `eventRecord_isSome_iff`, `eventRecord_bound`, `eventRecord_succ`, `inside_pairHull_iff`, `consecutive_iff_no_inside` | The record of a level-`t` event is a one-cup diagram of `J_{k+2-2t}`; a level-`(t+1)` record is the bridge of the records of its two consecutive defining events, the only level-`t` events inside it; consecutivity is the exclusion of an event inside `[st(e)+1, en(f)-1]`. |
| Records of hook–identity words, quotient windows | `levelFact`, `jonesRecord`, `jonesRecord_zero`, `jonesRecord_isSome_iff`, `jonesRecord_succ`, `hookProd_eq_winProd`, `mem_jonesEvents_iff_rankMinimal`, `firstSpec_lastSpec_of_mem_jonesEvents_succ` | Level-`t` events are the rank-minimal windows of threshold `k - 2t` when that is a possible rank; inside a level-`(t+1)` event the first and last minimal windows of `R_t` are its defining events. |
| Level one uses first/last-active search | `initialFact`, `initial_wordProd_eq`, `initialFamily`, `initialFamily_coefficient` | The `R_0` product is zero exactly when some letter is a hook; the constructed first-active finder is a product family for `R_0` with coefficient `4718593`. |
| `lem:records` | `Ladder`, `Ladder.coefficient_nonneg`, `Ladder.ofUpper`, `Ladder.blocks`, `readRecord`, `readRecord_correct`, `readRecord_cost`, `recoverRecord`, `recoverRecord_correct`, `recoverRecord_cost`, `recordLabelValid`, `checkRecordLabel`, `checkRecordLabel_correct`, `checkRecordLabel_cost`, `recordLabelValid_hasDual` | Recovery of a genuine level-`t` record with error `(2^{t+1}-2)(1/8)^{depth+2}`; expected cost `(2^{t+1}-1)(66C(depth+16)+1)√(b+1-a)` on every input and proposed hull; total verification of a hull, its actual product and its record on every input and label, with an exact validity dual of cost `O_q(C√(b+1-a))`. The families for `R_1, …, R_q` are hypotheses. |

Regressions: `Jones/RecordsChecks.lean` (level-zero records, adjacent cups, records
depending on the order of two commuting hooks, a level-two record;
`product_does_not_determine_record`).

## Outgoing volumes and the Jones continuation

`Jones/Volumes`, `SplitCounts`, `Continuation` prove `lem:volumes` and the remaining
parts of `lem:overlap` of [MS2] for the actual events of a hook–identity word.
Namespaces `MonoidProduct.Jones.Volumes`, `.SplitCounts`, `.Continuation`.

| Manuscript step | Lean declarations | Exact scope |
| --- | --- | --- |
| Outgoing spans `d_J(e)`, `V_q`, `U_t` | `window`, `Within`, `outEnd`, `outSpan`, `levelVolume`, `volume`, `addressVolume`, `outEnd_of_consecutive`, `outEnd_of_last`, `start_lt_outEnd` | The span runs to the successor's end, or to `B` for the last member; spans of starts before `B` are positive. |
| `lem:volumes` | `sum_length_eq`, `sum_outSpan_le`, `levelVolume_le`, `volume_le`, `outSpan_window_le`, `volume_eq_sum_address`, `addressVolume_window_le`, `volume_children_le`, `volume_two_children_le`, `volume_mono`, `volume_average` | `2 U_t ≤ t(t+1)(B-A)`; restriction never increases a span; subadditivity over children with pairwise disjoint eligibility, with physical overlap allowed; exact `1/D` thinning average under the fresh public mask. |
| Target and END counts of `lem:overlap` | `leftSources_eq_window`, `rightSources_eq_window`, `split_targets_left`, `split_targets_right`, `split_target_count`, `end_sources_eq`, `end_source_count`, `end_targets_eq` | For any bridge-selected targets: `r_L + r_R = r` at a nontarget split, even when the successor is ineligible; END keeps all targets and all sources but the pivot. |
| Jones events of an interval | `intervalEvents`, `intervalEvents_eq_level`, `intervalEvents_succ`, `intervalEvents_strictlyOrdered`, `intervalEvents_valid`, `within_intervalEvents`, `window_intervalEvents`, `intervalEvents_crossing_le`, `jonesVolume`, `jonesVolume_le`, `outSpan_intervalEvents_le`, `jonesVolume_children_le`, `jonesVolume_average` | The events contained in `[A, B]` are the events of the restricted word; `lem:volumes` for them. |
| `lem:overlap` | `Node`, `Node.Valid`, `Node.sources`, `Node.targets`, `Node.mass`, `Node.outVolume`, `Node.Admissible`, `Node.leftChild`, `Node.rightChild`, `Node.endChild`, `IsPairSplit`, `IsEnd`, `Continues`, `mem_targets_iff`, `pairSplit_sources`, `pairSplit_targets`, `pairSplit_mass`, `pairSplit_volume`, `pairSplit_admissible`, `pairSplit_valid`, `pairSplit_length_lt`, `endChild_sources`, `endChild_targets`, `endChild_mass`, `endChild_volume`, `endChild_admissible`, `endChild_valid`, `endChild_length_le`, `Continues.eligible_card_lt`, `Continues.length_le`, `Continues.interval_le`, `continues_wellFounded`, `Continues.valid`, `Continues.admissible`, `Continues.sources_lt`, `Continues.mass_le`, `Continues.volume_le`, `root_admissible`, `Node.mass_comparison` | Equation `budgets` (`s_L + s_R = s - 1`, `r_L + r_R = r`, `K_L + K_R ≤ K`, `U_L + U_R ≤ U`), admissibility of both children, the END analogues, `K ≤ k ≤ 2^w K`, and well-founded continuation. |

Regressions: `Jones/ContinuationChecks.lean` (a split of `h_0 h_2 h_4 h_0` in `J_8` at
overlapping level-two events with a duplicated base address, the successor-end span,
volumes, a span shortened by restriction, an END that keeps its interval).

## The source-sampler ledger

`Jones/ThresholdCascade`, `MaskChernoff`, `ScaleEstimation`, `SamplerBudget` prove the
probabilistic and arithmetic steps of `lem:sampler` of [MS2], with the threshold
detectors, the capped finder and the validity duals supplied as preparations with per-input
hypotheses. Namespaces `MonoidProduct.Jones.ThresholdCascade`, `.MaskChernoff`,
`.ScaleEstimation`, `.SamplerBudget`.

| Manuscript step | Lean declarations | Exact scope |
| --- | --- | --- |
| Descending dyadic thresholds, accept on the first YES | `cascade`, `swapAnswer`, `stageExponent`, `cascade_prob_none`, `cascade_prob_none_le`, `cascade_prob_some_le`, `cascade_cost_le`, `cascade_cost_split`, `cascade_cost_uniform`, `cascade_cost_geometric`, `dyadic_error_le`, `cascade_false_no`, `cascade_false_yes` | Exact product law for NO; uniform expected-work bound `K/(1-q)^2` for detector costs `K(h+1)q^h`; expected work `K((j+1)q^j + ε)/(1-q)^2` when the detector at `2^j` has false NO `≤ ε`; false NO `2^a η/(u+1)^a`, false YES `2η`. |
| Deterministic caps of native detectors | `cascadeTrials`, `nativeCascade`, `nativeCascade_queries`, `nativeCascade_cap`, `cascade_ofTrial_prob`, `cascade_ofTrial_cost_le`, `nativeBranch`, `nativeBranch_cap`, `stage_ofTrial_prob`, `stage_ofTrial_cost_le` | For native detectors (`OTrial`), the native cascade's budget is the sum of the detector budgets, at most `K/(1-q)^2`, bounding every execution; after every mask likewise. The retained-history cascade and stage have the native outcome laws, and their expected work is at most the native budgets. |
| Block-mask concentration and `eq:premature` | `stratified_exp_moment`, `stratified_chernoff`, `selectedSources_chernoff`, `selectedSources_positive_probability`, `average_le_of_concentrated`, `premature_no_le` | `P[count < μ/2] ≤ exp(-μ/8)`, `μ = s/B`; `P[NO] ≤ exp(-μ/8) + 4^a η/μ^a` on every input. |
| Fresh-mask stages and scale estimation | `stage`, `selectedSources_one`, `stage_cost_uniform`, `stage_prob_none_le`, `stage_prob_some_le`, `stage_cost_le`, `scaleEstimator`, `scaleEstimator_cost_le`, `scaleEstimator_empty_le`, `scaleEstimator_early_le`, `scaleEstimator_late_le`, `scaleEstimator_good_range` | Empty-base guard answering NO; late YES `≤ s/B + V/(BW) + 2η`; stage work through a common threshold `2^j ≤ μ/2`; EMPTY at `B = 1` with probability `≤ 2^a η/(s+1)^a`; early union bound, geometric late survival. |
| Exponents and budgets | `ellog`, `alpha`, `beta`, `gamma`, `decay`, `allowanceCost`, `guessWeight`, `one_le_ellog`, `ellog_mono`, `ellog_mul_le`, `alpha_pos`, `beta_eq`, `alpha_add_beta`, `gamma_pos`, `le_beta`, `alpha_le_quarter`, `threshold_cost_eq`, `isolated_cap_le`, `two_pow_log_floor_le`, `stage_density_bound`, `scale_work_sum_le`, `premature_sum_le`, `guessWeight_nonneg`, `sum_guessWeight`, `guessWeight_ge`, `guessWeight_le`, `first_adequate_guess`, `guess_cost_le`, `dense_branch_le`, `dense_empty_eq`, `empty_charge_le`, `central_isolation_mass`, `volume_loss_le`, `ratio_negative`, `ratio_positive` | `eq:exponentdefinitions`, `eq:threshold`, `eq:isolatedcap`, `eq:oneguesswork`, the premature-stop sum, the volume mixture and first adequate guess, the dense branch, the EMPTY charge, and `eq:ratio-negative`/`eq:ratio-positive` from `eq:rawsimultaneous`; constants depend only on the fixed exponents. |

Not covered: the capped eligible finder `lem:cappedfinder`, the label validity duals, and the
assembled sampler with its final simultaneous load bounds. Regressions:
`Jones/SamplerChecks.lean`.

## Threshold detectors from a lower dual

`Jones/ThresholdDetector`, `SourceDetector` build the promise detectors of `lem:sampler` and
`lem:cappedfinder` from a supplied lower exact dual with `eq:invariant` loads. Namespaces
`MonoidProduct.Jones.ThresholdDetector`, `.SourceDetector`.

| Manuscript step | Lean declarations | Exact scope |
| --- | --- | --- |
| Restricting the lower dual and global scaling | `hasSource`, `SourceDual`, `SourceDual.load`, `SourceDual.load_nonneg`, `Promise`, `promise_hasDualOn` | Promise `R ≤ r ∨ (r = 0 ∧ U ≤ W)`, `R ≥ 1`, no positive volume condition; cost `sqrt(P N)`. |
| Fixed-cap promise detector, errors `η/(R+1)^a` | `exists_promiseTrial`, `exists_thresholdTrial` | Native `OTrial` of budget `16384 t (1 + sqrt(P N))` and errors `(1/4)^t`; with `eq:invariant` loads, errors `(1/2)^e/(R+1)^a`. |
| Descending dyadic detectors | `DyadicDetectors`, `exists_dyadicDetectors`, `detectorScale`, `DyadicDetectors.budget_geometric`, `.native_cap`, `.native_cap_add`, `.false_no`, `.false_yes`, `.cost_geometric` | Budgets `K(h+1)q^h`, `q = 2^{-δ/2}`, when each balanced cost is at least one; deterministic cap `K/(1-q)^2`; the cascade hypotheses of the sampler ledger. |
| `eq:threshold` for the thinned instance | `detector_scale_le` | `b' ≤ c b B`, `k' ≤ c k/B`, `k' + W' ≤ c (k+W)/B` give cost `≤ c A A_W B^{-α} R^{-δ/2}`. |
| Detectors on Jones continuation nodes | `thin`, `thin_sources`, `thin_valid`, `sources_start_mem`, `sources_start_inj`, `thin_outVolume_average`, `sourceCount`, `sourceVolume`, `jonesStage`, `jonesStage_native_law`, `jonesStage_native_cap`, `jonesStage_prob_none_le`, `jonesStage_prob_some_le` | The thinned node's sources are the selected sources; `E U_t = U_t/B`; the actual Jones stage has a deterministic per-mask cap and obeys `eq:premature` and the late-YES bound. |

Not covered: the lower exact dual itself (`lem:base`, `prop:lift`). Regressions:
`Jones/DetectorChecks.lean`.

## The exact-certificate assembly and induction

`Jones/CertificateAssembly`, `CertificatePotential`, `CertificateInduction` formalize the
construction ending `lem:base` and `prop:lift`: purified measured procedures at the nodes of a
well-founded recursion give one exact dual with the potential loads. Namespaces
`MonoidProduct.Jones.CertificateAssembly`, `.CertificatePotential`, `.CertificateInduction`.

| Manuscript step | Lean declarations | Exact scope |
| --- | --- | --- |
| Tensor the purified label states with the children's duals; filtered sum exactly one (`eq:dual`) | `PromiseDual`, `PromiseDual.load`, `PromiseDual.toSourceDual`, `PromiseDual.toSourceDual_load`, `Step`, `Step.pload`, `weight`, `assemble`, `assemble_load` | Duals on node promises (`eq:admissible`); scales `c_j` on negatives and `(r_j/r)/c_j` on positives; exact target addition, negative children, valid labels keep children's promises; exact load. |
| The potential calculation | `weighted_cs`, `positive_inequality`, `negative_continuation`, `positive_continuation`, `node_balance` | `eq:weightedcs`; `eq:positiveinequality`; savings `B(κ-1)(s+1)^{-ε}` on central continuations; the useful mass pays the preparation. |
| Induction over the recursion | `System`, `Node`, `exists_certificate`, `certificate_constants`, `exists_lowerDual`, `exists_rootDual`, `exists_dyadicDetectors_of_nodes` | Loads on each node's promise `Φ sqrt(K+U)(A - B(s+1)^{-ε})` and `Φ' sqrt K (A' r^{-ε} - B'(s+1)^{-ε})`, scales `(K_j/K)^{1/4}`, `0 < ε < 1`; the `eq:invariant` form; a `SourceDual` and detectors at roots. |

Not covered: the measured procedures of `lem:base` and `prop:lift` as node data. Regressions:
`Jones/CertificateChecks.lean`.



## Link patterns and the rank ladder of `jt:jones`

Source: [MS1], Section `jt:actions-section`
(`jt:recover-layer`, `jt:rectangular-lift`, the minimum-rank ideal of `J_r`) and the
proof of `jt:jones`. `Jones/LinkPatterns`, `CrossingReconstruction`, `DualFamilies`,
`RankLayers`, `RankLadder`. Namespaces `MonoidProduct.Jones.Diagram`,
`.QuotientSearch`, `.RankLayers`, `.RankLadder`.

| Manuscript step | Lean declarations | Exact scope |
| --- | --- | --- |
| Upper and lower link patterns; two rank-`p` patterns determine a planar diagram | `upperPattern`, `lowerPattern`, `upperPattern_eq_none_iff`, `lowerPattern_eq_none_iff`, `eq_of_patterns` | Patterns read from the concrete partner map; through strings preserve order. |
| "Right multiplication preserving rank `p` cannot change the upper link pattern"; dually | `upperPattern_mul_of_rank_eq`, `lowerPattern_mul_of_rank_eq` | For every diagram and every rank. |
| Combining the boundary patterns of the two crossing intervals | `patternGlue`, `patternGlue_eq`, `patternGlue_of_factors`, `RankLayers.patternGlue_prefix_suffix` | `x = a y = z b` with `rank a = rank b = rank x` gives `x = patternGlue a b`; overlapping crossings allowed. |
| Cached quotient bisection from both sides, recovery of the crossing products from adjacent nonzero quotient values and one boundary letter | `OutputFamily`, `PredFamily`, `recoverSuffix`, `recoverSuffix_correct`, `recoverSuffix_cost`, `reconstruct`, `reconstruct_correct`, `reconstruct_cost`, `reconstructFamily` | Generic finite monoid and quotient with nonzero lift; error `(1/8)^(depth+1)`, expected cost `(521 C_F + 3 C_G + 2)(depth+1)√N` on every input. |
| "General-adversary tightness supplies the bounded-error algorithm"; the final dual | `PredFamily.ofHasDual`, `rootFamilyOn_of_outputFamily` | Coefficients `4 U (1 + A)` and `80 C`. |
| `jt:recover-layer` | `rankLoss`, `recoverLayer`, `recoverLayer_coefficient` | `J_w / I_p` and `rank < p` give `J_w / I_{p-2}`, `p ≡ w (mod 2)`, any physical alphabet. |
| `jt:rectangular-lift` for `J_r` | `minRankLift`, `minRankLift_coefficient` | From the quotient by the minimum-rank ideal `I_{r mod 2}`. Proved by the pattern reconstruction, not through a general rectangular band. |
| The paired induction of `jt:jones` (the ladder) | `levelLoss`, `RankLossInput`, `JonesRankLoss`, `extendLadder`, `nonempty_ladder`, `nonempty_productFamily`, `exists_jonesHookRootFamily`, `jonesSqrtBound_of_jonesRankLoss`, `productSqrtBound_of_jonesRankLoss` | Conditional on the named rank-loss input (`ja:initial-quotient` at level `0`, `jt:sampler-transfer`, `jt:transfer`, `jt:action` above; the last three are proved, the sampler from the level-`t` dual and the capped eligible finder; see the next sections). The input itself is proved as `LevelOne.rankLossInput`. |
| `jt:jones` for `r = 2, 3` ("the quotient by the minimum-rank ideal ... is an active-letter OR test") | `rankLossInput_of_le_one`, `hasRootFamily_jones_three` | No hypothesis. |

`jt:action`, `jt:bounded-count`, `jt:transfer`, `jt:sampler-transfer`, `jf:eligible-finder` and
`jl:lifting` are in the next sections.
Regressions: `Jones/RankLadderChecks.lean` (patterns of explicit diagrams; one pattern
does not determine a diagram; overlapping crossings must be glued, not multiplied;
`J_2` from the ladder).

## The partial-constant Jones action `jt:action`

Source: [MS1], Section `jt:actions-section`: the
definition of `φ_p` and Lemma `jt:action`. `Jones/PatternTransport`, `RankReach`,
`LowerAction`. Namespaces `MonoidProduct.Jones.Labelled`, `.Diagram`, `.RankLayers`.

| Manuscript step | Lean declarations | Exact scope |
| --- | --- | --- |
| "The middle connectivity depends only on the original lower pattern and `x`" | `Labelled.Path.transport`, `lowerPattern_mul_congr`, `rank_eq_of_lowerPattern`, `rank_mul_congr` | For each fixed right factor `y` and all `d`, `e` with the same lower pattern. |
| `Q_p`, `PT(Q_p)` with chronological composition, `φ_p` | `LowerPattern`, `toLowerPattern`, `LowerPattern.rep`, `PT`, `PT.mul_apply`, `lowerAction`, `lowerAction_apply` | `lowerAction_apply`: any rank-`p` representative computes the action. |
| `φ_p` is a homomorphism | `lowerAction_one`, `lowerAction_mul`, `lowerActionHom` | Into the monoid `PT (LowerPattern n p)`. |
| Rank below `p` acts as the empty map | `lowerAction_eq_none_of_rank_lt` | Every `p`. |
| A rank-`p` diagram acts as a nonempty partial constant | `lowerAction_eq_some_of_rank_eq`, `exists_lowerAction_eq_some`, `lowerAction_image_subsingleton` | Value: its own lower pattern; image size at most one on all of `I_p`. |
| Nonemptiness for `rank x ≥ p`; empty exactly below `p` | `rank_flip`, `rank_flip_mul_self`, `rank_le_hookLetter_mul`, `exists_rank_mul_eq`, `exists_rank_mul_rank_eq`, `exists_lowerAction_isSome`, `lowerAction_eq_none_iff` | For `p ≡ n (mod 2)`. Departure: the representative comes from hook generation and reflection, not from the manuscript's explicit lower pattern. |
| The action decides rank loss | `RankLayers.rankLoss_eq_decide_lowerAction` | The predicate of the rank ladder. |

Regressions: `Jones/LowerActionChecks.lean` (a rank-2 diagram of `J_4` acting as a proper
partial constant; the parity hypothesis is needed: `J_4` has no rank-1 diagram).

## A bounded number of ideal events `jt:bounded-count`

Source: [MS1], Lemma `jt:bounded-count`.
`Jones/MinimalCollect`, `CollectSearch`, `PieceAssembly`, `BoundedCount`. Namespaces
`MonoidProduct.Jones.QuotientSearch` and `.RankFinder`.

| Manuscript step | Lean declarations | Exact scope |
| --- | --- | --- |
| "Search again on the suffix starting at `a+1`"; the suffix retains exactly the later minimal intervals | `minimalSet`, `mem_minimalSet`, `Minimal.eq_of_start`, `minimalSet_of_firstSpec_some`, `minimalSet_of_firstSpec_none`, `collectSpec`, `collectSpec_eq` | Exact; overlapping minimal intervals included. |
| "Stop after `m₀` events or a genuine absence answer" | `collect`, `collect_correct`, `collect_cost` | Error `k · 5 (1/8)^(depth+3)`, cost `k · 33 C (depth + 16) √N`. |
| Pieces with nonzero quotient products, lifted and multiplied with the queried letters in physical order | `product_ne_zero_of_avoids`, `piece`, `assemble`, `assemble_correct`, `assemble_cost` | Split at the starts of the minimal intervals (departure: the manuscript also uses their last positions). |
| `jt:bounded-count` | `splitStarts`, `boundedCountTarget`, `boundedCount`, `boundedCountCoefficient`, `boundedCount_correct`, `boundedCount_cost`, `boundedCountFamily` | Error `(1/8)^(depth+1)`, expected cost `35 (m₀+1)(m₀+18)(C+1)(depth+1)√N` on every input (departures: no Cauchy–Schwarz; inconsistent piece outcomes are not rejected but counted in the error). |
| "A total bounded-error validity test at the same root cost" | `boundedCount_hasDual`, `boundedCountValid_hasDual` | Exact duals of cost `80 c √N` and `16 c √N`, `c` the coefficient. |
| The Jones rank quotients | `RankFinder.boundedCountTarget_rank`, `RankFinder.rankBoundedCountFamily` | Counts rank-minimal intervals. |

Regressions: `Jones/BoundedCountChecks.lean` (two overlapping minimal intervals in
`ZMod 2 × ZMod 2`; restarting after the end of the first would miss the second).

## Transfer through a rank-one ideal action `jt:transfer`

Source: [MS1], Proposition `jt:transfer`, with
`ja:purification` and `ja:bellman`. `Jones/TransferStep`, `TransferEvents`,
`TransferPotential`, `Transfer`, `RankTransfer`. Namespaces `MonoidProduct.Jones.Transfer`
and `.RankLadder`.

| Manuscript step | Lean declarations | Exact scope |
| --- | --- | --- |
| The hypotheses: valid labels, raw load `C √N h(m)`, valid mass `p₀`, central pivots, `jt:summability` | `TransferLabel`, `TransferLabel.Sound`, `TransferPrep`, `TransferPrep.pivotValid`, `TransferPrep.central`, `TransferSampler` | `I = ψ⁻¹(0)` for `ψ : M →* Z`; validity duals `BoolDual (valid o)` with input loads `vload o x`; of property 4 only the correct terminals at `m = 0` given by the valid-mass bound are used (that they come from the quotient value needs a lift of nonzero values). |
| `jt:contextual-and` | `inCtx`, `ctxDom`, `ctxVal`, `inCtx_mul_mul`, `inCtx_mul_mul_none`, `wordProd_split`, `hand_label` | Exact; an empty `φ(p)` is a false terminal. |
| "The left child contains at most `j-1` original events and the right child at most `m-j`" | `minimal_window`, `eventCount`, `eventRank`, `eventCount_window_le`, `eventCount_left_le`, `eventCount_right_le` | Exact. |
| The continuation rule (`c_j = (N_j/N)^{1/4}`; one false child with `c_j⁻¹`) and `ja:bellman` | `BoolDual`, `BoolDual.pullback`, `AndStep`, `AndStep.sel`, `AndStep.weight`, `AndStep.assemble`, `AndStep.assemble_load`, `AndStep.cont_le` | Exact load; empty children are length-zero hosts with the zero dual (departure). |
| `ja:purification` for the sampler | `BoolDual.exists_gram`, `SamplerPurification.exists_purified_vectors` | Input-dependent validity loads. |
| The potential `jt:integrable-potential` and its saving | `potential`, `potential_mono`, `potential_le_top`, `potential_saving`, `nonneg_of_antitone_summable` | Saving `B H(m)(m - m')/(m+1)`; no enlargement of initial values (departure). |
| `jt:transfer` | `transfer_hasDual`, `transfer_action_hasDual`, `readAction_ctxPred`, `nonempty_transfer_predFamily` | One constant for all `s`, `T`, `N`; the partial transformation at cost `2 |Q|² A √N`. |
| Step 2 of `jt:jones` ("applied to `I_{p_t}` and `φ_{p_t}`") | `RankLadder.lowerAction_rank_one`, `RankLadder.rankLossInput_of_transfer`, `RankLadder.jonesSqrtBound_of_transfer` | Conditional on the level-`0` step and the samplers `jt:sampler-transfer`. |

Regressions: `Jones/TransferChecks.lean` (the contextual identity fails for a map of image
size two; an overlapping event disappears from a child; `K(2)`; a sampler on the trivial
monoid satisfies every hypothesis).

## The Jones sampler supplies the transfer `jt:sampler-transfer`

Source: [MS1], Lemma `jt:sampler-transfer`, whose proof
applies `js:one-guess` on the dense base, with `jg:event-geometry`, `jg:outgoing` and
`jf:quotient-bisection`. `Jones/DenseHost`, `DenseSampler`, `DenseSamplerLoad`,
`DenseSamplerMass`, `DenseSamplerLedger`, `SamplerTransfer`. Namespaces
`MonoidProduct.Jones.DenseHost`, `.DenseSampler` and `.SamplerTransfer`.

| Manuscript step | Lean declarations | Exact scope |
| --- | --- | --- |
| "Assume the level-`t` invariant and the quotient algorithms through `R_t`" | `RecordRecovery.Ladder`, `DenseHost.LevelDual`, `DenseHost.EligibleFinder` | The level-`t` dual (`js:profile`, loads `js:invariant`) and the finder (`jf:eligible-finder`) are hypotheses, stated only on the host `[0, N-1]` with its dense base thinned at block size `B` (scale `B`) and eligibility equal to that base. Neither is constructed. |
| "Positive-level events do not start at `B`, so their eligible source count is exactly the number `m` of minimal `I_{p_t}` intervals" | `denseNode`, `denseNode_sources`, `sourceCount_dense`, `eventRank_dense`, `denseSource_rankMinimal` | Exact, at every level `t ≥ 1`. |
| "The overlap bound ... gives an adequate volume allowance `W = C_t L`" | `denseVolume_le`, `hull_length_le_volume` | `2 U_t ≤ t (t+1) L`; an eligible level-`t` hull is at most `U_t`. |
| The one-allowance construction `js:one-guess` at `b = 1` | `scale`, `detectors`, `isoBranch`, `isolation`, `pivotOf`, `Guard`, `sampler`, `densePrep` | Count-scale estimation, fresh isolation at `128 · 2^i`, the finder at error `1/4`, the span guard, `recoverProduct`; the successor is not appended (departure). |
| "On a reported EMPTY, compute the complete quotient product in `R_t`. If it is nonzero, lift it uniquely" | `emptyBranch`, `valid`, `valid_sound`, `valid_hasDual` | Terminal validity tests the claimed nonzero quotient value; pivot validity is `productLabelValid`. |
| `js:one-guess-load` and the EMPTY charge | `densePrep_load` (`load_bound`) | Load `≤ C √N (1 + log(m+2))^d / (m+1)^{ζ_t}` on every input. |
| Constant valid mass; central and bounded-count sources | `densePrep_valid_mass`, `densePrep_central_mass`, `densePrep_pivot_mass` | Centrality ranks `[m/8, 7m/8]` for `m ≥ 4`; any valid pivot for `m ≥ 1`. |
| `jt:sampler-transfer` with `jt:transfer-profile` and `jt:summability` | `exists_transferSampler` | Profile exactly `C (1 + log(m+2))^d / (m+1)^{ζ_t}`, `ζ_t = min(1/4 - θ_t/2, δ_t/2)`; majorant `C' (m+1)^{-ζ_t/2}`. A singleton host is not read directly (departure). |
| Step 2 of `jt:jones` at the levels `t ≥ 1` | `rankLossInput_of_samplerInputs`, `jonesSqrtBound_of_samplerInputs` | Conditional on the level-`0` step and, at every level `t ≥ 1`, the level-`t` dual and the finder. |

Regressions: `Jones/SamplerTransferChecks.lean` (the three hooks `h_0 h_2 h_4`: two overlapping
level-one events are the dense sources; the dense base excludes the last letter; the span
guard; `ζ_t = 4^{-t}` at the manuscript's exponents).

## The capped eligible finder `jf:eligible-finder`

Source: [MS1], Lemma `jf:eligible-finder`, with
`jf:quotient-bisection`, `jf:node-detector` and `jg:event-geometry`. `Jones/FinderGeometry`,
`FinderSteps`, `FinderCorrect`, `FinderCost`, `FinderAssembly`. Namespace
`MonoidProduct.Jones.EligibleFinding`.

| Manuscript step | Lean declarations | Exact scope |
| --- | --- | --- |
| "Assume `𝓘_t`" | `NodeDuals`, `RecordRecovery.Ladder` | Level duals at every level `1 ≤ q ≤ t` on every sub-host of the thinned dense hosts (base `pieceBase`, scale `B`) and every eligible subset; common constants. |
| Restriction of the level dual and the node detector `jf:node-detector` | `detector`, `detector_exists`, `detector_false_no`, `detector_false_yes`, `detector_cost` | Error `(1/4)^r`; cost `16384 r (1 + √(posLoad · negLoad))`. |
| Bisection: right half / crossing list / left half (and the reverse) | `extremePair_split_first`, `extremePair_split_last`, `findRec` | Exact, overlap allowed. |
| The crossing list from the lower crossing list and the rightmost eligible wholly-left lower event | `crossing_zero`, `crossing_succ`, `crossingPairs_card_le`, `procs` | Bridge tests and successors by one `R_q` search at each candidate start (departure; no records). |
| The leaf at length at most `b` and level zero | `leaf`, `sourcePairs_eq_biUnion`, `baseSearch`, `extremePair_zero` | At most three eligible starts per leaf. |
| Guarded spans, `U_t ≤ W` | `eventAt`, `eventAtPair_guard`, `sourceVolume_le_succ`, `sourceVolume_subHost_le` | Guard `[a, min(hi, a + ⌊W⌋)]`. |
| Error allocation and `jf:finder-cap` | `procs_correct`, `procs_cost`, `finderCap` | Error `K 2^{-e}`; expected cost `K (e+1)^p B^{θ/2} (ℓ W)^{1/4} (1 + log(B+2))^c` for `W ≥ k ≥ 1`. |
| `jf:eligible-finder` (first event) and its use in `jt:sampler-transfer` | `eligibleFinder_of_nodeDuals`, `levelDualOf`, `exists_transferSampler_of_nodeDuals`, `rankLossInput_of_nodeDuals`, `jonesSqrtBound_of_nodeDuals` | The appended successor and final validity labels are not formalized (unused). The rank-loss input and `JonesSqrtBound` also take the level-`0` step `ja:initial-quotient` as a separate hypothesis. |

Regressions: `Jones/FinderChecks.lean` (on `h_0 h_2 h_4` the last level-one event of `[0, 2]`
crosses the cut and lies in neither half; level-zero crossing lists are empty; events at given
starts).

## Lifting the eligible-event dual `jl:lifting`

Source: [MS1], Proposition `jl:lifting` and Lemma
`jl:exponents`, with `jg:weighted-domain`, `jg:weighted-continuation`, `ja:purification`,
`ja:bellman` and Lemma `js:sampler`. `Jones/LiftSampler`, `LiftGeometry`, `LiftNodes`,
`Lifting`. Namespace `MonoidProduct.Jones.Lifting`.

| Manuscript step | Lean declarations | Exact scope |
| --- | --- | --- |
| "Assume `𝓘_t`"; Lemma `js:sampler` "supplies two estimates for the same raw preparation and validity factors" | `NodeDuals`, `SourceLabel`, `SourcePrep`, `SourcePrep.useful`, `SourceSampler` | `js:sampler` enters as this structure (its conclusion), on the sub-hosts of the thinned dense hosts with a nonempty base and every eligible subset; constructed by `sourceSampler_of_nodeDuals` (next section). |
| The weighted promise `Ω(P, E, d)` and the induction order of `jg:weighted-continuation` | `LNode`, `system`, `system_wf` | Nodes of a thinned dense host whose base is the thinned base on their interval; child relation "fewer eligible starts". |
| "A valid nontarget pair or END specifies the common physical children"; `jl:child-identities` | `kids`, `kids_targets`, `kids_admissible`, `kids_mass`, `kids_volume`, `kids_sources`, `leftBase_pieceBase`, `rightBase_pieceBase` | Children with an empty base are omitted (they have neither sources nor targets). |
| Useful continuations: central splits for large `s`, `s_j ≤ s - 1` for bounded `s` | `sourceRank`, `Central`, `leftChild_sources_card`, `rightChild_sources_card`, `sourceRank_of_isEnd`, `kids_central` | `ρ = max(1 - ε/2, m₁/(m₁+1), 1/2)`. |
| Purify the sampler; the continuation components and `ja:bellman` | `exists_node`, `CertificateInduction.exists_rootDual` | Through the proved exact-certificate induction. |
| `K ≤ k ≤ 2^w K` and absorbing the logarithm into `(s+1)^{γ/2}` | `Node.mass_comparison`, `sqrt_card_add_le`, `decay_le`, `exists_nodes` | `ε = γ/2`. |
| `jl:lifting` | `exists_liftedDual`, `nonempty_nodeDuals_succ` | `θ_{t+1} = 1/4 + θ_t/2`, `δ_{t+1} = (1/2) min(1/4 - θ_t/2, δ_t/2)`; on the hosts of `NodeDuals`. |
| `jl:exponents` | `exponents_explicit`, `exponents_one` | `θ_t = 1/2 - 2^{-t}`, `δ_t = 2^{1-2t}`. |
| The paired induction of `jt:jones` | `nodeDuals_of_samplers`, `rankLossInput_of_samplers`, `jonesSqrtBound_of_samplers` | From the level-`0` step, `NodeDuals k 1` (`ja:level-one`) and the samplers at every level. |

Regressions: `Jones/LiftingChecks.lean` (in `h_0 h_2 h_0 h_2` an overlapping nontarget split with
children keeping `0` and `2` sources, and its omitted right child on a thinned base; in
`h_0 h_2 h_4` a target pair and an END of rank `s`; the exponents at levels two and three).

## The source sampler with two simultaneous bounds `js:sampler`

Source: [MS1], Lemmas `js:one-guess` and `js:sampler`,
with `jf:eligible-finder`, `js:profile`/`js:invariant` and `jg:outgoing`.
`Jones/CompositeThinning`, `SubFinder`, `SourceLabels`, `OneGuess`, `OneGuessScale`,
`OneGuessLoad`, `OneGuessWindow`, `OneGuessIsolation`, `SourceSamplerBuild`. Namespace
`MonoidProduct.Jones.SourceSampling`.

| Manuscript step | Lean declarations | Exact scope |
| --- | --- | --- |
| Source labels and their local validity; "EMPTY has validity `s = 0`; FAIL is never valid" | `SLabel`, `slabelKind`, `pairValid`, `endValid`, `svalid`, `svalid_sound`, `svalidDual`, `svalidDual_load`, `Transfer.BoolDual.band`, `Transfer.BoolDual.bnot` | Labels are hulls with a claimed bridge (no records or products); the bridge is checked with the family of `R_{t+1}` (departure). Load `8544 C √span`. |
| "Divide the ordered public base into consecutive blocks of `B_0` slots …" (`js:thinning`) | `fullBase`, `compMask`, `selectedCarrier_fullBase`, `pieceBase_compMask`, `thinHost`, `thinHost_sources`, `thinHost_volume_average` | Blocks of the whole thinned base `P_B` (a global grid), so the thinned sub-host is a thinned dense host at block size `B B_0` (departure, same statement). |
| The detectors at descending dyadic thresholds and count-scale estimation (`js:count-detector`, `js:early-stop`) | `detectors_exist`, `detectors`, `stageTrial` (NO without queries on an empty thinned sub-host base), `scale`, `scale_cost_le`, `scale_stop_le`, `scale_empty_le`, `scale_window_ge`, `scale_zero_ge`, `goodScale` | Errors at most `2^{-6}/(B (R+1))`, `C_F = 2^24`, stages `i < ⌊log₂ κ⌋ + 14`. |
| "Fresh isolation and paid physical access" (`js:isolated-finder`, `js:isolation`) | `subFinder`, `subFinder_correct`, `subFinder_cost` (premise: at most `W` thinned-base addresses in the closed interval `[lo, hi]`, checked publicly), `EligibleFinding.procs_cost_piece`, `succSearch`, `bridgeTest`, `labelOf`, `isoBranch`, `isolation`, `isolation_charge`, `isolation_mass_ge` | Isolation at block size `128 · 2^i`; the successor is the first minimal `I_{p_t}` window of the capped start-plus-one window. |
| Lemma `js:one-guess` | `oneGuess`, `oneGuess_load`, `oneGuess_empty_le`, `oneGuess_empty_charge`, `oneGuess_empty_mass`, `oneGuess_source_mass`, `SourceIsolation.card_le_two_mul_central` | Load `K A_W (1+log(B+2))^c h(s)` on every input, false-EMPTY probability `≤ 1/(B(s+1))` (exponent `a = 1`) and its weighted charge; masses when `U_{t+1} ≤ W`, for designated sets holding at least half of the sources (the central ranks `[s/8, 7s/8]` when `s ≥ 4`, all sources otherwise), the specialization used by the lifting. |
| Lemma `js:sampler` (mixture of allowances `W_j = 2^j k`, the dense branch with probability `c b^{-α}`) | `guessCount`, `denseAllow`, `denseWeight`, `branchWeight`, `branchSeed`, `sampler`, `sourcePrep`, `sourceSampler_of_nodeDuals` | `ε = 1/8`, `m₁ = 4`; from `NodeDuals k t` and `Ladder k (t + 1)`. |
| The paired induction of `jt:jones` | `nodeDuals_of_levelOne`, `rankLossInput_of_levelOne`, `jonesSqrtBound_of_levelOne` | From the level-`0` step (`ja:initial-quotient`) and `NodeDuals k 1` (`ja:level-one`, which may use the ladder through `R_1`). |
| An unconditional level-one dual gives the level-`0` step | `levelLoss_zero_eq`, `levelZero_of_levelDual`, `rankLossInput_of_levelDual`, `nodeDuals_of_levelDual`, `jonesSqrtBound_of_levelDual` | On the dense host at scale one, level-`0` rank loss is the existence of a level-one source; the level duals at every needed level from `NodeDuals k 1` alone. |

Regressions: `Jones/SourceSamplerChecks.lean` (in `h_0 h_2 h_0 h_2` a valid nontarget pair, the
same pair invalid when claiming a target, a valid and an invalid END; in `h_0 h_2 h_4` a valid
target pair; constants).

## The first eligible-event dual `ja:level-one`

Source: [MS1], section `ja:base`: Lemmas `ja:search` and
`ja:level-one`, Corollary `ja:initial-quotient`. `Jones/LevelZeroEvents`, `LevelZeroTools`,
`LevelZeroSampler`, `LevelZeroLaws`, `LevelZeroAfter`, `LevelZeroBounds`, `LevelOne`. Namespace
`MonoidProduct.Jones.LevelOne` (the last three endpoints in `MonoidProduct.BlockTriangular`).

| Manuscript step | Lean declarations | Exact scope |
| --- | --- | --- |
| Level-one targets: physically consecutive active pairs with eligible first letter and types in the relation; `U_1 = V_0` | `mem_intervalEvents_zero`, `sources_zero`, `sourceCount_zero`, `bridgeR`, `hookProd_gap`, `rankBridge_zero_iff`, `consecutive_zero`, `last_zero`, `outSpan_zero_of_next`, `outSpan_zero_of_last`, `sourceVolume_one_eq` | The relation is the Jones bridge (rank of the two-hook product at most `p_1 = k - 2`); level-zero sources are the eligible active letters. |
| Lemma `ja:search`: marked search, uniform among marks, false NONE `≤ η/(s+1)^a`; successor windows with cost and reported root span `O(√d_i)` | `pivot`, `pivot_prob_some`, `pivot_prob_none_le`, `pivot_cost_le`, `succ`, `succ_correct`, `succ_cost_of_next`, `succ_reward_of_next`, `succ_tail_of_next`, `succ_none_of_last`, `succ_cost_le`, `successor_none_tail` | From `CappedQueryVerifiedSearch.search` (`a = 2`, `η = 1/6561`) and `SuccessorWindows.successor` on `[i + 1, hi]`; a false NONE of the successor also pays the END window. |
| Labels and their total validity ("pair and split validity demands the displayed types, eligibility of the first endpoint, and physical consecutivity") | `ZLabel`, `zsampler`, `zkind`, `zvalid`, `zvload`, `hasDual_allOn`, `hasDual_zvalid`, `zsound`, `zprep` | Labels carry the two letters; validity loads `16 √width`. END replaces the paper's FAIL on a pivot without successor. |
| Valid raw mass uniformly positive; raw output bound `D ≤ C √((k + V_0)/(s+1))` | `afterCharge_le`, `afterPivot_valid_ge`, `zuseful_ge`, `zcharge_le` | Useful mass `≥ 1/4` (centrality `1/8`, `m₁ = 4`); `D √(s+1) ≤ 2^34 √(κ + U_1)`. |
| Lemma `ja:level-one` (Bellman recursion on central splits) | `levelZeroSampler`, `Lifting.exists_liftedDual` and `Lifting.nonempty_nodeDuals_succ` at `t = 0`, `nodeDuals_levelOne` | `NodeDuals k 1` with `θ_1 = 1/4`, `δ_1 = 1/8` through the lifting at source level zero (departure: the paper's direct recursion gives `0` and `1/2`). |
| Corollary `ja:initial-quotient` | `levelZeroStep`, `initialQuotient` | On its admissible range `k + 2 ≥ 4` (hypothesis `2 + k % 2 ≤ k`): level-`0` rank-loss duals of cost `A √n` from the level-one dual on the dense host (`levelZero_of_levelDual`), and `Ladder k 1` from the rank ladder (not by the cup factorization). |
| The rank-loss input and the main results | `rankLossInput`, `jonesSqrtBound`, `productSqrtBound`, `hasRootFamily` | Unconditional. |

Regressions: `Jones/LevelOneChecks.lean` (bridges `h_0 h_2`, `h_0 h_4` and non-bridges
`h_0 h_1`, `h_0 h_0`; valid and invalid pairs, ENDs and EMPTY labels).

## Long tropical products

The reference is the separate POSET note `tropical-batched-bounds.tex` and its
companion `tropical-weighted-lower-bound.tex`. The tropical declarations below
are in `MonoidProduct.Tropical.LongProduct`. The graph proof uses the sibling
namespace `MonoidProduct.Tropical.WeightedGraph.Lower`.
The word oracle returns an entire matrix.
The output of `product F n` is a numerical `UTrop k`, with real strict entries
or bottom. The quantum statements use worst-case query counts at error 1/3.

### Unconditional statements

| Result | Lean declaration | Scope |
| --- | --- | --- |
| Full numerical product, simultaneous rows and scalars | `batched_upper` | For any finite alphabet and `1 ≤ k ≤ n`. Write `r = ceil(log₂ k)` and `H = ceil(log₂ n)`. The bound is the minimum of `n` and `65536 k √k √n rowOverhead(H)^r 2^(r(r+1)/4)`. Both the degree-six polynomial and the integer ceilings are explicit. |
| Logarithmic form | `logarithmic_upper`, `polynomial_log_upper` | For `2 ≤ k ≤ n`, write `K = log₂ k` and `N = log₂ n`. Above √n the exponent is at most `K²/4 + 6 (K+1) log₂ N + 92 K`. When `N ≤ K^D` it is at most `K²/4 + 12 D K log₂ K + 92 K`. |
| Componentwise boundary computation | `quasipolynomial_upper` | For any finite alphabet and positive length, the bound is the minimum of `n` and `32768 k² √n overhead(H)^r 2^(r(r+1)/2)`. This version also covers widths greater than the length. |
| Weighted lower bound, full and first-row outputs | `weighted_lower_bounds` | For all sufficiently large k, the three-term exponent below holds above the respective cubic and quadratic thresholds. |
| Weighted lower bound, first-to-last entry | `weighted_corner_lower` | For all sufficiently large k and all `n ≥ k`. The output is the exact value at indices `0, ⊤`. |
| Transition volume for the full product | `long_counting_qQuery` | For `k ≥ 12` and `n ≥ k³`, some alphabet of at most `k` matrices requires at least `√(n k³) / 20000` queries. |
| First row | `long_row_counting_qQuery` | For `k ≥ 12` and `n ≥ k²`, at most `k` matrices suffice to force `k √n / 5000` queries. |
| Below and above both thresholds | `all_lengths_lower`, `all_lengths_row_lower` | For `k ≥ 12` and `n ≥ 8`, some alphabet of at most `2 k` matrices forces `min(n, √(n k³)) / 1000000` queries for the product. The first-row bound is `min(n, √(n k²)) / 100000`. |
| Entropy tradeoff in the upper exponent | `tradeoff_upper` | For any finite alphabet, `k, n ≥ 2` and every `t` in `[1/4, 1/2]`, with `K = log₂ k` and `J = log₂ ⌈log₂ n⌉`. Above √n the exponent is at most `(K² + 2(1+t) K J) / (4 h(t)) + 332 K log₂(2 + K)`, where `h` is the binary entropy. The width step with a middle block of states is `step_hyp`. |
| Nonnegative integer entries in the lower bounds | `weighted_lower_bounds_nonneg`, `weighted_corner_lower_nonneg`, `all_lengths_lower_nonneg`, `all_lengths_row_lower_nonneg` | The same bounds, constants and alphabet sizes, for alphabets all of whose entries above the diagonal are nonnegative integers. The map is `phi` (`phi_injOn`, `phi_entries`, `phi_product_entry`). |
| Earlier exponential bound | `product_upper`, `long_product_bounds` | The existing chain theorem and direct reading in the same output model. |

The simultaneous proof uses `column_budget` to reverse the problem,
`prefix_budget` to share the work for requested starting rows, and
`candidate_factor` and `lists_of_rows` to evaluate the remaining scalar
suffixes. `vector_crossing` works for a singleton family or for the
coordinate columns. `Both.split` and `joint_budget` prove the two bounds
together. `batched_product_dual` and `batched_upper` then give the full
numerical product in the native quantum model. The explicit bound in
`logarithmic_upper` recovers the leading quarter when
`log log n = o(log k)`. For the example `N = K³`, apply
`polynomial_log_upper` with `D = 3` to get `K²/4 + 36 K log₂ K + 92 K`.

The simpler two-block scalar construction uses every time slot as an item. The
`candidate_max` identity partitions paths by the time of the crossing.
`detect_tree` and `masks_of_halves` implement comparisons for arbitrary
subsets of these slots. `values_of_halves` retains the boundary history of
a specified slot, so the costs along a branch add. The induction goes
through `ScalarBudget.split`, `scalar_budget` and `tree_product_dual`.

### Entropy tradeoff

`LongProduct/ThreeBlocks.lean` splits the states into a left block, a middle
block and a right block. `BlockItems.lean`, `BlockTests.lean` and
`BlockValues.lean` define the items of one width step, their mask tests and
their values. `BlockStep.lean` assembles the step, and `Tradeoff.lean` proves
`step_hyp` and `base_hyp`, the two hypotheses of the recurrence solved in
`TradeoffSolve.lean`. Together they give `tradeoff_upper`.

### Integer and nonnegative entries

Every alphabet built for the lower bounds has integer finite entries. The
predicate is `Integral` in `LongProduct/Blocks.lean`, and it is a field of
`Valid`, so `weighted_lower_bounds`, `weighted_corner_lower`,
`all_lengths_lower` and `all_lengths_row_lower` also state it. The clock of a
packet and the fallback entry of a series are integers obtained by rounding
(`public_clock_int`, `decoding_floor_int`). `LongProduct/FiniteEntries.lean`
then replaces each letter `X` by `phi X`, which adds `(v − u)(2kϖ + 1)` to a
finite entry at `(u, v)` and puts `0` where the entry is `−∞`. Each entry of
the old product is decoded from the same entry of the new one.

### Unconditional weighted lower bounds

In `LongProduct/WeightedBounds.lean`, the theorems `weighted_lower_bounds`
and `weighted_corner_lower` give the following query lower bound for
sufficiently large k and every `n ≥ k^a`. Write `K = log₂ k`, `N = log₂ n`.

```text
c √(n k^a) 2^(c min(N − a K, √(K N), K² / log₂ K))
```

| Output | a | Maximum alphabet size | Lean theorem |
| --- | --- | --- | --- |
| Entire product | 3 | 3k | `weighted_lower_bounds`, first conjunct after positivity |
| First row | 2 | 3k | `weighted_lower_bounds`, second conjunct after positivity |
| First-to-last entry | 1 | 2k | `weighted_corner_lower` |

The constant c is positive and independent of k and n. The full and row
theorem uses one common constant. The finite alphabet may depend on k and n.
The additional refinements in the companion note concerning a single
alphabet across lengths, two consecutive integer answers, and nonnegative
integer weights of bounded precision are outside these statements.

### Weighted incidence adversary

`WeightedGraph/Main.lean` proves `incidence_adversary` and
`weighted_collision`. For every `q = 2^e` with `e ≥ 40000`, the bipartite
incidence graph has q² vertices on each side. The real symmetric adversary
on the Boolean cube has norm at least `√(2 q²) √e / 2000`. Its point filters
have norm at most one and its line filters at most `q^(-1/24)`. This proves
the hypothesis `WeightedCollision` used by `LongProduct/Incidence.lean`.

The starting point was the equal-cost proof of CGKLPZ26, Section 6, in
`QuantumQueryProblems/GraphCollision/Lower` at revision `5be4aff2` of
`troyjlee/quantum-query-problems`. The graph definitions, orthogonal bases,
planting, projections, counting and commutator proofs are adapted under
`MonoidProduct/Tropical/WeightedGraph`. `WeightedCounting.lean` adapts the
matrix counting lemma from `troyjlee/quantum-query-complexity` at
`aeaa801a` to the local namespace. This keeps the repository's existing
library pins and module boundaries.

The unequal-price proof uses the following changes.

* `Planting` keeps the normalizing denominator `√(p (1-r)^q)` explicit.
  In `Adversary`, set `β = √p (√(1-r))^(q-1) / √r` and use `(B + β C) D`.
  After dividing by β this is the convention of the weighted note.
* `Cancellation` proves that the empty coefficient still vanishes when
  no line through the planted point is covered. `QueryCases` and
  `QueryBound` charge the factor β to two point terms and one line term.
  The latter has squared coefficient `β² r ≤ p`, giving the respective
  bounds `10 β` and `10` for the norm of the weighted query error.
* `Parameters` chooses `u = 2^(e/48)`, `r = e/(256 q)`,
  `p = u⁴ r / (1-r)^(q-1)` and diagonal parameter `ceil(u^36)`.
  These give `β = u² = q^(1/24)`. `Ratio` controls the commutator and
  normalizes the rectangular witness to half of each target price.
* `Lift` extends the rectangle by zero and adds its transpose.
  Compression recovers the rectangle. The two triangle-inequality terms
  use the two halves of the filter budgets. `Main` enumerates both field
  planes and instantiates the construction over `GaloisField 2 e`.

### From collisions to tropical products

The proof of `series` uses a direct sum with local decoding. A finite
fallback ensures that scores are real. If only one input changes, equality
of the sum forces equality of the changed score. This avoids a separate
composition with the two-layer Hamming-weight promise. `HasGain.score`
chooses the OR size, `choose_field` chooses the largest feasible graph
index, and `choose_depth` rounds the unequal recursion depth. The
`GraphFamily.estimate` proof chooses the number of copies and handles
short lengths using a sum of ORs. `ScoreEstimate.full` and
`ScoreEstimate.row` lift this single-entry promise to the actual outputs.
For the corner alone `corner_qQuery` places the unused states inside a
single packet and uses two public letters to fix both endpoints.

### Components of the sharper estimates

| Paper argument | Lean declarations | Scope |
| --- | --- | --- |
| Exact distinction-cost rules | `bool_after_record`, `weighted_or`, `TestTree.dual` | Adaptive Boolean composition, overlapping tests and the square-root-in-height term for middle states. |
| Combinatorial group testing | `GroupTesting.group_testing`, `GroupTesting.recover` | Belovs' Section 3 dual, integrated entrywise and factored as a finite Gram matrix. All inner tests use a common oracle. |
| Improving pairs | `rectangle_hit`, `tree_improvements`, `separating_masks`, `sparse_recovery` | Both finite and bottom thresholds. Polynomial evaluation masks separate all sparse sets deterministically. |
| Random order and exact maxima | `updates_tail`, `order_failure`, `public_promises`, `batched_maxima`, `batched_tropical` | Independent random halvings replace a random permutation. A principal submatrix argument removes the seed at constant cost. The generic theorem assumes bounds on masked comparisons and specified scores. |
| Entropy optimization | `balanced_split`, `WidthRecurrence.bound`, `WidthRecurrence.quarter`, `WidthRecurrence.product_upper` | Solves the one-step inequality on integer widths. The endpoint with leading coefficients 1/4 and 3/4 assumes the normalized recurrence and row duals. |
| Packing and direct sum | `directSum_local`, `directSum_advPMOn`, `series`, `rectangle`, `packed_qQuery`, `packed_row_qQuery` | Arbitrary finite input promises. A public clock separates packets. A square layout gives the product and a single strip gives its first row. |
| Unequal-depth graph recursion | `weighted_composition`, `collision_gate`, `Encoded.gate`, `HasGain.iterate`, `HasGain.packed`, `HasGain.long` | From a single weighted graph witness to actual query bounds with explicit length, width and alphabet constraints. Separate point and line tables use two sets of vertex indices. `HasGain.long` chooses the leaf size and the packing dimensions to give `k √n A^h / 5000` under its width and length conditions. |
| Scaling beyond the transition volume | `gain_transfer`, `ScoreEstimate.full`, `ScoreEstimate.row`, `EntryEstimate.full`, `EntryEstimate.row` | Given the single-entry adversary estimate, the full and row exponents lose a factor of at most four. |

For the sharper mixed coefficient the proof still needs to group time
slots into subtrees, handle an intermediate block of states and prove
the resulting one-step costs. The unconditional proof uses the explicit
polynomial `rowOverhead` in place of those estimates.

## Exponential-width tropical products: complete qualitative upper bound

The qualitative `O(C^k sqrt(n))` full-matrix quantum query upper bound from
[MS3], `sec:unitriangular-candidate`, is now formalized for arbitrary
unitriangular letters on finite alphabets and finite original-input promises.
The sharper batched coefficient is separate. See
`docs/tropical/EXPONENTIAL_WIDTH_STATUS.md` for the precise scope and verification.
No new axioms or unfinished proof placeholders are used. Earlier component rows
retain their individual local hypotheses; the final construction discharges them.

| Manuscript component | Lean declarations | Exact scope |
| --- | --- | --- |
| Pure-letter geometry for `lem:ut-antimonge` | `MonoidProduct.IsPure`, `pure_tpaths_intersect`, `exists_optimal_pure_tpath` | Concrete finite-weight matrix paths have only nearest-neighbor steps and reversed-endpoint paths intersect. |
| Weighted `lem:ut-antimonge` | `MonoidProduct.tpathWeight_swap_add`, `pure_linProd_antiMonge`, `pure_linProd_uncrossed_ne_bot` | Exact tail-swap conservation and the actual product inequality for weakly ordered source and target pairs. Missing entries, empty words and diagonal endpoints are included. This completes weighted uncrossing, not a query algorithm. |
| `lem:ut-delete` | `Tropical.Deletion.boundaryDelete_context_gt_iff`, `boundaryDelete_context_le_iff` | Simultaneous deletion of the top and all strict interior entries, preserving the threshold predicate in arbitrary unitriangular left and right contexts under the exact top-entry and deletion inequalities. Missing entries and arbitrary real thresholds are included. |
| `lem:ut-switching` | `MonoidProduct.pure_linProd_le_switchingBound`, `pure_linProd_switchingBound_isLeast`, `pure_linProd_switchingBound_extend`, `IsPure.switchingBound_eq_bot` | Actual pure-product upper bounds, widest minimum, monotonicity under pure interval extension and singleton unsaturation, with missing entries included. |
| `eq:ut-self-cross` | `MonoidProduct.pure_linProd_switchingBound_le_selfCross`, `Tropical.Deletion.pure_saturation_selfCross` | The actual-product inequality and strict positivity at every interior state under strict widest saturation. The earlier scalar cancellation lemmas remain available. |
| Saturation-to-deletion connection | `Tropical.Deletion.pure_saturation_deletion_inequality`, `pure_saturation_context_gt_iff` | Weak saturation of the widest switch supplies all deletion inequalities. The separate small-top-entry premise is retained for contextual deletion. |
| Adjacent part of `lem:ut-neighbors` | `hasCross_iff_hasAdjacentCross`, `internal_or_cross_iff`, `unsaturated_counterexample` | Exact all-pairs/adjacent equivalence under weak self-saturation, plus failure without it. No matrix deletion theorem is hidden in the statement. |
| Actual all-pairs block identity | `Tropical.Deletion.linProd_gt_iff_block_cross_gt` | Actual unitriangular product under interior domination, with internal flags retained and all ordered crosses. Simultaneous deletion is proved over the whole word. |
| `lem:ut-neighbors`, `eq:ut-neighbor-identity` | `Tropical.Deletion.pure_blocks_gt_iff_neighbor` | Exact actual-product threshold identity for saturated pure blocks of different lengths. Only adjacent original block indices are used; no small-top assumption remains. |
| Hull/gap capped-product algebra | `Tropical.CappedProduct.cap_tmul`, `mul_assoc`, `cappedLinProd_eq_cap`, `cappedLinProd_proper`, `cappedLinProd_top_of_gt` | Only the full extreme top entry is capped. All proper entries and exact positive top values are preserved under repeated capped multiplication. No query-cost claim. |
| Original capped-product witness | `Tropical.CappedProduct.cappedLinProd_exists_original_path` | A retained top value has an attaining path through the original word and an original-position strict-transition subword certificate. |
| Fixed original minimal hulls | `DyadicNode.saturated_hereditary`, `minimalSaturated_iff_children`, `exists_minimalSaturated_below`, `minimalSaturated_disjoint` | Bounded original tree and actual pure node products, not a tree recomputed after restriction. Singleton unsaturation and ancestor heredity are proved. |
| Minimal-hull payload identity | `DyadicNode.minimalSaturated_top_gt_iff_cross` | Exact top-threshold/interior-child-cross equivalence, with both endpoint terms excluded by proved child unsaturation. |
| Gap geometry, `eq:ut-gap-cost` | `DyadicNode.biUnion_maximalCover`, `maximalCover_pairwise_disjoint`, `maximalCover_count_height_le_two`, `maximalCover_sum_sqrt_length_le` | Constructed maximal original-tree cover and explicit geometric sum at most `8 sqrt(b-a)`. Not a clean-query cost. |
| Window detection and hull-free tiles | `DyadicNode.window_contains_minimalSaturated_iff_cover`, `maximalCover_top_le_of_no_minimalSaturated` | Actual saturation equivalence and individual unsaturated tile tops. The whole gap need not be negative. |
| Crossing-cut correctness | `DyadicNode.crossing_chain`, `crossing_support_local`, `minimalSaturated_crossing_iff_children`, `crossing_scan_sqrt_bound` | Conditional structural lemma; the subsequent exact crossing program removes the first-true premise. Quantum implementation remains separate. |
| Physical source partition | `Tropical.PhysicalBlocks.HullFamily.original_position_unique`, `sum_mass`, `support_length_le_two_mass`, `known_context_subset_last` | Supplied ordered disjoint hull family; exact physical ownership, mass normalization, paid-support geometry and literal last context. The subsequent intrinsic-to-physical construction discharges the supplied-family geometry. |
| Containing-block locator geometry | `Tropical.PhysicalBlocks.HullFamily.capped_nearest_identifies_block`, `doubling_radius_suffices_unit_hull` | Capped nearestness implies true consecutive boundaries; unit physical hulls yield an eligible radius at most four times the containing mass. Initial geometric layer; later `ParametricPaidHistory` and full-block validators supply the complete paid containing-block interface. |
| Intrinsic-to-physical connection | `DyadicNode.orderedHulls_exact`, `orderedHulls_separated`, `physicalFamily`, `saturatedPhysicalFamily` | All intrinsic hulls enumerated exactly once; separation, original N, actual last context, hull-free gaps and unit lengths derived. Enumeration is mathematical, not free hidden-hull discovery. |
| Exact crossing search | `DyadicNode.scanCrossing_eq_some_iff`, `scanCrossing_eq_none_iff`, `crossingProgram_sqrt_bound` | Executable increasing-height Boolean scan and child test; no first-true premise. Explicit interpreted oracle program has charge at most `10 sqrt(R)`. Node-test quantum factors remain open. |
| Canonical original-tree descent | `DyadicNode.descendLeft_leftmost`, `descendRight_rightmost`, `run_descendLeftProgram`, `run_descendRightProgram` | Marked start and enough fuel give exact first/last minimal hull; interpreted eager child tests cost at most `8 sqrt(node size)` geometrically. |
| First/last full hull in a window | `DyadicNode.WindowHullSearch.firstViaCover_eq_some_iff`, `lastViaCover_eq_some_iff`, `first_valid_iff_detector`, `last_valid_iff_detector`, `firstCoverProgram_sqrt_bound`, `lastCoverProgram_sqrt_bound` | Public maximal-cover computation, one exact test per tile, canonical descent, exact failure and validity conditions, interpreted call-size sum at most `16 sqrt(window size)`. No gate-efficiency or quantum-test claim. |
| Exact containing-block driver | `Tropical.PhysicalBlocks.HullFamily.scan_nearest_iff`, `bounded_doubling_unit_hull`, `DyadicNode.saturatedPhysicalFamily_bounded_doubling` | Finite supplied-index scans and first-success doubling for the genuinely constructed family; exact hidden-boundary tests remain explicit. This does not yet implement paid midpoint discovery. |
| Concrete small-width factors | `Tropical.LocalQuery.supported_canonicalWidthTwo`, `supported_canonicalProperWidthThree` | Concrete weighted MAX factors at `16 sqrt(m)` and `32 sqrt(m)`, respectively; original selected-address support. Width three excludes the top entry. |
| Canonical one-edge witness | `Tropical.LocalQuery.canonicalMaxRecord_eq_iff`, `canonicalMaxRecord_eq_bot_iff` | Exact attainment, maximality, earliest local tie, and one all-missing/empty output. Physical earliest order requires an increasing address map. |
| Small-width operational conversion | `Tropical.LocalQuery.canonicalWidthTwo_qQueryOn_upper`, `canonicalProperWidthThree_qQueryOn_upper` | Separate native error-1/3 query bounds `8192(1+16 sqrt(m))` and `8192(1+32 sqrt(m))`. Not the width-three top optimizer or higher-width recurrence. |
| `lem:transcript` | `Tropical.ExactHistory.profile_transcript`, `profile_output` | Finite padded adaptive histories and local factors on reaching-history fibers; original query coordinates, pointwise sum of selected loads, exactly one factor-two final mask. |
| Randomized exact histories | `Tropical.ExactHistory.profile_publicSeed_output` | Explicit orthogonal square-root-probability averaging, finite normalized input-independent seeds, exact output determination for every seed. No bounded-error averaging assumption; explicit NodeProgram linkage is now proved separately. |
| Pure three-state top product | `MonoidProduct.linProd_pure_widthThree_top_eq`, `exists_pure_widthThree_optimal_pair_path` | Actual top equals a strict original-position pair maximum, including missing/empty cases, attaining raw weights and genuine optimal two-transition paths. |
| Independent-stream stock encoding | `Tropical.WidthThree.gain_tag_two_iff`, `canonicalPairRecord_eq_maskGain`, `hasDual_canonicalPairRecord` | Proved lexicographic tagged-price reduction; no same-date or missing-slot spurious trades. Duplicate virtual slots are charged through their original full-record coordinates. |
| Full pure width-three clean base | `Tropical.WidthThree.hasDual_canonicalWidthThree`, `supported_canonicalWidthThree`, `canonicalWidthThree_top_record_value`, `canonicalWidthThree_top_record_path` | Unconditional actual matrix + canonical adjacent/top records, both raw weights and optimal-path semantics. Universal clean coefficient `C3=32+8*stockDualConstant coloredSqrtConstant`; no optimizer premise. |
| Principal-product saturation | `Tropical.LocalQuery.widestSwitch_linProd`, `supported_saturation_sqrt`, `supported_nodeSaturation_sqrt` | Proved actual restriction/product identities, two previous-width FULL products, one final Boolean mask and preserved support; cost `4C sqrt(m)` with the genuine previous-width premises explicit. |
| Exact node source transport | `DyadicNode.localAddress_strictMono`, `range_localAddress`, `product_eq_linProd_localAddress`, `Tropical.LocalQuery.supported_nodeProduct` | Increasing original addresses, exact length and range, actual product identity, unchanged supported cost. |
| Unconditional four-state saturation | `Tropical.LocalQuery.supported_widthFourSaturation`, `supported_widthFour_nodeSaturation` | Canonical three-state factors instantiate both principal products; cost `4C3 sqrt(m)`, no optimizer or previous-width assumptions. |
| Capped midpoint discovery and clipping | `DyadicNode.MidpointHullSearch.search_eq_some_iff`, `program_four_width_sqrt_bound`, `search_clip_eq_some_iff` | Canonical selection from whole-window and endpoint-crossing programs, explicit cap condition and `(a,b]` midpoint convention; exact interpreted charge `56 sqrt(W)` and known-last exclusion. |
| Exact programs to clean profiles | `DyadicNode.NodeProgram.state_eq_of_preTrans_eq`, `sum_stageCost`, `profile_run_of_local`, `profile_publicSeed_run` | Actual finite padded history, history-selected node factors, trace-load identity and one final factor two, including public seed averaging. Selected-trace zero support is now proved by `supported_run_trace`. |
| Paid midpoint profiles | `DyadicNode.MidpointHullSearch.program_four_width_profile`, `saturation_program_four_width_profile`, `clipped_saturation_program_four_width_profile` | `112C sqrt(W)` from node factors; `448C sqrt(W)` from two smaller full products. Retained clipping cuts are explicit. |
| Unconditional four-state midpoint access | `DyadicNode.MidpointHullSearch.widthFour_saturation_program_profile`, `widthFour_clipped_saturation_program_profile` | Constructed three-state base gives `448C3 sqrt(W)` with no previous-width or program-factor premise. Not a full four-state product theorem. |
| Supported adaptive histories | `Tropical.ExactHistory.supported_transcript`, `DyadicNode.NodeProgram.supported_run_trace` | Both families retain the actual per-input selected-support union, including halting/repeated reads; no post-hoc truncation. |
| Paid two-sided boundaries | `DyadicNode.PaidBlockLocator.round_hulls_containing_block`, `round_supported`, `widthFour_round_supported` | Clipped original-tree programs, exact interior physical neighbors and integer pivot ownership; pure-four cost `896 C3 sqrt(W)`. Last context retained; sentinel/doubling completion remains. |
| Total gap matrix payloads | `Tropical.LocalQuery.supported_validatedTile`, `DyadicNode.validatedGap_eq_none`, `validatedGap_eq_cap` | Explicit rejection iff a full minimal hull is contained; accepted output is actual capped interval matrix, including cross-tile positive paths. No canonical witness records yet. |
| Original-order public cover | `DyadicNode.orderedCover_tiles`, `orderedCover_product`, `supported_validatedGap_of_previous`, `supported_widthFour_validatedGap` | Exact original noncommutative product and original-window support. General `64 C sqrt(W)` from previous-width products, unconditional pure-four `64 C3 sqrt(W)`. |
| Actual lattice sampling | `Tropical.NeighborSampling.sum_by_block`, `auxiliary_mean`, `auxiliary_second_moment`, `central_neighbor_load_le` | Cell-fiber cardinalities, normalized moments and central average `24 C P/N`; actual paid containing-map realization remains separate. |
| Reciprocal continuation saving | `Tropical.ReciprocalWeightBudget.exact_reciprocal_bounds`, `small_continuations`, `large_single_child`, `pay_preparation` | Normalized correlated samples, fixed selected child, `B P/(10L)` saving from explicit actual-erasure geometry and load premises. |
| Concrete neighbor child vectors | `Tropical.NeighborORContinuation.labeledContinuation_constraint`, `tagged_constraint`, `prepared_constraint` | Actual reciprocal vectors/shared fibers; overlapping physical supports allowed. Labeled construction enforces primary-only selection. |
| Exact-history preparation Gram | `Tropical.NeighborORPreparation.historyPrepared_constraint`, `exists_historyPrepared`, `seedHistoryPrepared_constraint`, `seedHistoryPrepared_load_le` | Gram identity derived from genuine label duals, terminal fibers and normalized public seeds. Paid actual label profiles and recursive child factors remain to instantiate. |
| Sentinel-complete paid block lookup | `DyadicNode.PaidBlockLocator.round_success_containing_block`, `round_success_unique_block`, `round_mass_complete` | Exact true physical boundaries, including all sentinels; actual mass proves sufficient radius. |
| Adaptive doubling and inputwise mass | `PaidBlockLocator.doubling_sqrt_mass_bound`, `doubling_eq_physical_boundaries`, `doubling_supported_mass`, `widthFour_doubling_supported_mass` | Actual complete trace at most `1792 sqrt(D)`; supported pure-four profile `14336 C3 sqrt(D)`. Known last hull remains retained context, not free discovery. |
| Paid exact right context | `DyadicNode.PaidRightContext.supported_context`, `payload_interval`, `payload_saturated`, `payload_positive_iff` | Last-hull discovery plus actual capped original hull-and-tail interval, pure-four cost `288 C3 sqrt(N)`. No canonical path records yet. |
| Original-host erasure geometry | `Tropical.NeighborBlockGeometry.length_split`, `potential_split`, `erasure` | Fixed original cuts and whole erased block; exact length/potential and central-child bounds. |
| Actual original-cell laws | `NeighborBlockGeometry.IntegralCuts.cellMass_eq`, `auxiliary_mean`, `auxiliary_second_moment`, `sampledErasure`; `DyadicNode.physicalIntegralCuts`, `physical_cellMass_eq` | Cell-bijection proof of actual masses and moments; dyadic unmarked leaves supply the integral cuts. Two-child erasure requires both children nonempty. |
| Supported public-seed histories | `Tropical.ExactHistory.HasSupportedProfile.average`, `supported_publicSeed_output`; `DyadicNode.NodeProgram.supported_publicSeed_run` | Input-independent normalized seeds, active-seed actual support, expected trace cost and one final output mask. |
| Conditional hidden-neighbor rank induction | `Tropical.NeighborORRecursion.family_exists`, `profile_exists`, `small_continuation_expected_load` | Constructs recursive factors from smaller ranks, not assumed parent feasibility. Actual paid LocalData and inputwise ledgers remain to instantiate; child selection must be fixed during auxiliary averaging. |
| Paid discovery-to-block/context composition | `DyadicNode.PaidBlockAccess.supported_access`, `supported_context`, `access_exact`, `context_matrix_exact` | Literal discovery fibers remove globally fixed last-hull advice. Pure-four profile `72 K4 sqrt(N)+14336 C3 sqrt(D)`; endpoint support is universal. |
| Paid canonical shorter payload records | `Tropical.LocalQuery.PaidCanonical.supported_tile`, `supported_hull`, `supported_gap`, `leading_pair_authentic`, `trailing_pair_authentic` | Pure-four costs `2`, `4`, `16` times `C3 sqrt(length)`; retained original records and capped matrices. Four-state positive-path extraction remains. |
| Original capped path records | `Tropical.CappedProduct.PathRecord.snoc`, `exists_snoc_pathRecord`, `PathRecord.support_card`, `PathRecord.mask_eq` | Concrete original supplied-prefix extension and certificates. Least-code semantic selection is not a paid canonical query selector. |
| Common public actual-cell laws | `Tropical.PublicCellSeeds.cell_mean`, `inputwise_cell_mean`, `draw_mean`, `central_mean` | Fixed input-independent finite seed law, exact uniform/central marginals for bounded retained host sizes. Fresh components required after conditioning. |
| Actual auxiliary continuation ledger | `Tropical.NeighborAuxiliaryPublicSeeds.observe_mean`, `observe_second`, `locator_load`, `sampled_continuation_saved` | Derived cell moments and small-erasure saving with fixed primary child selector. Paid locator bounds and inductive child loads remain explicit. |
| Paid primary descriptor histories | `Tropical.NeighborPrimaryHistory.paid_descriptorHistory`, `weighted_rootLoad`, `central_rootLoad` | Three exact-fiber calls, no free ordinal label; derived `3P` weighted and `24P/N` central charges. Individual calls still explicit premises. |
| Actual physical recursive children | `Tropical.NeighborLocalAlgorithm.physicalPath_cuts`, `descriptor_split`, `children_smaller`, `shared_children` | Literal endpoint states, exact induced paths, empty hosts and decreasing physical rank; differing hidden ordinal indices allowed. |
| Nested history/ledger assembly | `Tropical.NeighborNestedSeeds.localData`, `primaryBranch_independent`, `preparation_expectation` | Actual primary/auxiliary factors, separate public seed components, primary-averaged preparation and conditional continuation. Full concrete application remains. |
| Paid original positive hull path | `Tropical.LocalQuery.PaidCanonical.positiveReadout_path`, `positiveReadout_complete`, `supported_hullWithPath` | Genuine original pure-four positive path from retained child records, unchanged `4 C3 sqrt(length)` cost. No full gap witness or global earliest/maximum tie claim. |
| Supplied capped chunk witnesses | `Tropical.CappedProduct.chunkPath_mem`, `chunkPath_weight`, `PathRecord.append`, `exists_append_pathRecord` | Original supplied paths are concatenated verbatim; only the attaining intermediate state is selected. Paid input record tables remain necessary. |
| Represented physical block payload | `DyadicNode.PaidPhysicalPayload.supported_intrinsic_payload`, `intrinsic_payload_exact`, `source_gap_hullFree` | Exact gap-plus-hull matrix and canonical shorter records; `40 C3 sqrt(D)` for unknown blocks. Represented-interval support, not predecessor validation or final tail. |
| Actual within-host neighbor calls | `DyadicNode.PaidNeighborCalls.widthFour_left_on_pivot_fiber`, `widthFour_right_on_pivot_fiber`, `left_enabled_iff`, `right_enabled_iff` | Literal paid pivot-output fibers, original adjacent-cell probes, own-neighbor mass cost and zero absent branches. Payload/validation integration separate. |
| Actual paid auxiliary calls | `DyadicNode.PaidAuxiliaryCalls.call_observation`, `widthFour_supported`, `RetainedHost.expected_profile` | Paid-label true mass readout, supported factors and `14336 A P/M` expected envelope; retained true host/q promises explicit. |
| Remaining continuation-load cases | `Tropical.NeighborContinuationCases.large_continuation_load`, `edge_erasure_large`, `right_single_load`, `left_single_load`, `sampled_two_child_saved` | Actual vector savings for every erasure size and empty-edge/single cases. Inductive child profiles and correctness/history gluing remain. |
| Five proper paid path records | `Tropical.LocalQuery.PaidCanonical.adjacentTilePath_complete`, `leadingTilePath_complete`, `trailingTilePath_complete`, local variants in `PaidTileLocalPaths` | All five strict proper four-state entries, raw original weights and local boundary vectors; same paid tile/gap transcript costs. Full gap witness not yet assembled. |
| Retained path-table multiplication | `Tropical.CappedProduct.RetainedTable.Valid.append`, `.positive_path` | Selects only an intermediate state from retained matrices and concatenates supplied paths. Actual tile-table construction/ordered-cover folding remain. |
| Total claimed-block matrix validation | `DyadicNode.PaidBlockValidation.validate_ne_none_iff`, `validate_exact`, `supported_budgeted` | Total predecessor/current minimality, gap rejection, original matrix, and query-free public support cap. Does not validate externally supplied rich record fields. |
| Complete validation own-mass cost | `DyadicNode.PaidValidationMass.cost_le`, `intrinsic_valid`, `intrinsic_budget_accepts`, `supported_intrinsic_budgeted` | Both incident hulls and gap paid at `272 C3 sqrt(D)` on true fixed unknown-block labels; final context/single-block assembly separate. |
| Actual three-boundary history | `DyadicNode.PaidPrimaryHistory.descriptor_eq_run`, `widthFour_history_supported` | Actual pivot/left/right labels, preceding exact fibers, union of executed supports and each neighbor's own mass. Payload/central-ledger/recursion integration separate. |
| Paid original child hosts | `DyadicNode.PaidRetainedHosts.rootHost`, `leftOnFiber`, `rightOnFiber`, `RetainedHost.label_children_smaller` | Root and child hosts reuse original cuts; child endpoints derived from literal paid pivot labels, with strict rank decrease. Prior root/source promises still need full composition. |
| Complete paid tile tables | `Tropical.LocalQuery.PaidCanonical.tileTable_valid`, `retainedTile_valid`, `supported_tileWithTable` | All 16 four-state entries, actual local word, paid shorter-record decoding; no path oracle. |
| Actual original-gap witness tables | `DyadicNode.Tiles.tableWord_eq_interval`, `Tropical.LocalQuery.PaidCanonical.gapTable_valid_of_accepted`, `gapTable_positive_path_of_accepted`, `supported_gapWithTable` | Actual ordered cover, complete original gap paths, explicit rejection and unchanged `16 C3 sqrt(length)` cost. |
| Rich canonical-record validation | `DyadicNode.PaidRichValidation.records_exact`, `checkClaim_eq_true_iff`, `supported_intrinsic_output` | Actual flags/shorter records/matrix at `272 C3 sqrt(D)`; external rich-claim comparison costs twice the validation charge. |
| Represented block paths | `DyadicNode.PaidBlockTables.table_valid_of_rich_accepted`, `positive_path`, `supported_intrinsic_withTable`, `supported_intrinsic_richWithTable` | Complete original gap-plus-hull table; payload `40 C3 sqrt(D)` or full rich validation `272 C3 sqrt(D)` on true fixed unknown labels. |
| Paid complete right context | `Tropical.LocalQuery.PaidCanonical.Context.supported_contextWithTable`, `table_positive_path` | Actual discovered last hull plus tail, complete stored paths, `(32 K4 + 20 C3) sqrt(N)`, discovery included. |
| Final prefix and single-block table | `Tropical.LocalQuery.PaidCanonical.Context.finalTable_valid`, `supported_finalWithTable`, `supported_singleContext`, `singleContext_valid` | Fixed-label final table `36 C3 sqrt(N)`; actual single candidate `(32 K4 + 36 C3) sqrt(N)`, valid under unique minimal hull. Final logical-mass/unified validation separate. |
| Actual optional auxiliary pair | `DyadicNode.PaidAuxiliaryHistory.widthFour_pair_supported`, `expected_pair_profile`, `saturation_pair_supported` | Actual calls/supports, zero absent branches, own-host expected charges. General-width supported shorter factors explicit. |
| Derived paid auxiliary children | `DyadicNode.PaidDerivedAuxiliary.fiber_iff_paid`, `widthFour_supported`, `expected_profile` | Children constructed from retained parent cuts and paid physical labels; public gates handle empty/impossible fibers. Full primary composition is supplied by `ParametricPaidHistoryFullPreparation`. |
| Final own-mass table | `Tropical.LocalQuery.PaidCanonical.Context.FinalMass.supported_intrinsic_finalWithTable`, `intrinsic_finalTable_valid` | Suffix-local complete table at `72 C3 sqrt(D)`; table correctness requires genuine discovered final hull. |
| Total final-block validation | `DyadicNode.PaidFinalValidation.validate_ne_none_iff`, `table_valid`, `supported_intrinsic_validate`, `support_span_le` | Predecessor/current minimality and both gaps; actual rich table `336 C3 sqrt(D)`, predecessor-inclusive support span at most `2D`. Discovery separate. |
| All paid block descriptors | `DyadicNode.PaidAllDescriptorPayload.supported_locator_payload`, `final_descriptor_correct`, `descriptor_single` | Actual locator plus decoded unknown/final validator `14672 C3 sqrt(D)`, including single sentinels; retained true root context explicit. |
| Gated full primary/auxiliary history | `DyadicNode.PaidGatedPrimaryAuxiliary.widthFour_supported`, `expected_profile_on_primary` | Actual full primary fiber and derived gated child calls, no supplied primary/auxiliary factor; root/parent promises explicit. |
| Actual small-erasure gate | `DyadicNode.PaidSmallAuxiliary.gate_iff_small`, `expected_profile_le`, `skipped` | Public gate equals physical smallness on true central histories; actual auxiliary expectation at most `4 * 14336 * C3 * P/M`, rejected calls have zero cost. |
| Central five-call discovery | `DyadicNode.PaidCentralDiscovery.widthFour_supported`, `expected_discovery` | Constructed central pivot/index, actual supported output/traces, two-fresh-seed average `28 * 14336 * C3 * P/M`; no payload/root/termination claim. |
| Large-erasure zero-sample continuation | `Tropical.NeighborGatedContinuation.two_child_saved` | Genuine small observations or public zero large vector; child profile bounds remain explicit and fixed before auxiliary sampling. |
| Actual paid continuation observations | `DyadicNode.PaidGatedContinuation.observations_eq`, `gate_small`, `two_child_saved` | Actual decoded samples and central paid gate give two-child saving `B P/(10 M)`; fixed inductive child load bounds remain. |
| Complete rich primary and auxiliary preparation | `DyadicNode.PaidPrimaryPayload.widthFour_supported`, `payloads_eq`, `PaidFullPreparation.widthFour_supported`, `expected_preparation` | Actual three validated payloads and gated auxiliary calls; exact full rich fibers and `409472 C3 P/M` two-seed mean. |
| Actual paid terminal semantics | `DyadicNode.PaidTermination.nonfinal_correct`, `final_correct`, `PaidPrimaryTermination.actual_positive`, `actual_erase`, `supported_branch` | Original capped interval readouts, genuine vertex/neighbor tests, physical child OR and unchanged retained-history cost. |
| Paid root case classification | `Tropical.LocalQuery.PaidRootCases.supported_prepareWithSolution`, `solved_valid`, `unsolved_iff_multiple`, `retained_last` | Whole-word zero/single solutions or true multi-hull root context, actual discovery included at `164 C3 sqrt(N)`. |
| Actual short-host terminal history | `DyadicNode.PaidShortHost.history_covers`, `descriptor_adjacent`, `terminalBit_correct`, `supported_terminal` | Every public cell is queried and charged; exact original OR, no duplicate self-edges; bit plus history `234752 C3 sqrt(M)` for M at most 16. |
| Concrete reached-state promises | `DyadicNode.PaidStatePromises.host`, `root_valid`, `paid_children_valid` | Retained geometry only on original-cut-valid inputs; empty children and strict rank descent. Root Last remains separate. |
| Finite rich-history labels | `Tropical.ExactHistory.FiniteRange.supportedProfile_iff`, `primaryFiberEquiv`, `childBranch_auxiliary_independent` | Separate finite primary/auxiliary ranges preserve kernels, physical inputs and costs; no auxiliary-dependent children. |
| Promised rank recursion and nested seeds | `Tropical.NeighborORPromised.family_exists`, `root_profile`, `NeighborPromisedSeeds.localData` | Constructs child factors only on their promises; actual vector-load ledger, state-specific finite alphabets and primary-only branches; concrete local dispatch still required. |
| Total shared public weights | `DyadicNode.PaidSharedWeights.weights_pos`, `observations_reached`, `weights_reached` | Positive for arbitrary labels; reached two-child values equal physical reciprocal weights. |
| Full preparation budget coefficient | `DyadicNode.PaidRecursionBudget.preparation_paid`, `short_cost_le_budget`, `budget_le_root` | Chooses B = 4094720 C3; pays actual rich preparation and short histories. No unconditional parent factor follows alone. |
| Actual promised short-state factors | `DyadicNode.PaidShortBase.base_family`, `potential_of_cuts` | Feasible original-query vectors on valid states of rank at most 16; explicit Boolean mask and reciprocal-budget bound; interval-independent potential. |
| Original-word paid root threshold semantics | `DyadicNode.PaidRootThreshold.blocks_whole`, `block_saturated`, `whole_gt_iff_neighbor`, `whole_gt_iff_paid_physicalPath` | Actual source blocks stitch and inherit strict saturation at general pure width; width-four whole threshold equals actual paid physical-path flags. No query-factor claim. |
| Neighbor-OR path decomposition | `Tropical.NeighborPotential.pathFlag_split`, `pathFlag_erase` | Exact induced-host vertex/edge logic. No edge is introduced across the erased pivot. |
| Neighbor-OR potential accounting | `neighbor_young`, `forward_neighbor_sum_le`, `backward_neighbor_sum_le`, `total_neighbor_load_le`, `average_load_le`, `erased_potential_le` | Pointwise Young inequality, mass-weighted directional/total sums, conditional averaging, and erasure cost. No hidden-block algorithm is constructed. |
| Auxiliary moments | `auxiliary_first_moment`, `auxiliary_second_moment_le` | Algebraic finite sums. Physical hull-family masses now telescope to the host; the actual hidden-OR sampling instantiation is supplied by `ParametricNonBaseRecursion`. |
| Actual non-base promised recursion (`lem:ut-hidden-or`) | `DyadicNode.PaidNonBaseData.history`, `preparation`, `PaidNonBaseContinuation.continuation`, `PaidNonBaseRecursion.localData` | All actual paid finite histories, child validity/semantics and terminal/empty/single/two-child continuation cases. Uniform over bounded smaller-child vectors, with no feasibility premise. |
| Constructed all-rank pure-four physical-path factors | `DyadicNode.PaidRecursiveProfile.state_family`, `root_profile` | Actual short-base/non-base induction; root profile `40947200000 C3 sqrt(N)`. Prior positive-hull and retained-last promises are discharged by paid root fibers downstream. |
| Paid root-fiber threshold composition | `Tropical.LocalQuery.PaidRootComposition.threshold_profile`, `target_eq` | Zero-cost solved fibers, positive/last promises derived from unsolved labels, one explicit final output mask. This general composition theorem retains its recursive-fiber premise. |
| Pure-four dyadic threshold (`eq:ut-threshold`) | `Tropical.LocalQuery.PaidWidthFourThreshold.profile`, `hasDualOn`, `qQueryOn_upper` | Unconditional actual strict top threshold, coefficient `81894400328 C3 sqrt(N)`, finite original alphabet/input promise and pure four-state letters. No local or recursive-factor premise remains. |
| Original-query identity padding | `Tropical.LocalQuery.PaidThresholdPadding.linProd_padWord`, `hasDual_of_padded`, `hasDual_zero` | Exact product preservation and zero-cost removal of dummy oracle positions; empty words handled directly; universal square-root overhead at most two. |
| Pure-four threshold at all lengths | `Tropical.LocalQuery.PaidThresholdAllLengths.hasDual`, `profile`, `qQueryOn_upper`, `qQueryOn_zero` | Unconditional `Q_(1/3) <= 16384 * (2 * 81894400328 * C3) * sqrt(n)` for every n; empty-word complexity zero. Boolean threshold only, not scalar optimization, full matrix output or arbitrary-width recurrence. |
| General retained proper-product interface | `Tropical.LocalQuery.properEntries_eq_of_principals`, `ProductFactor.pair_proper`, `ProductFactor.saturation` | Two actual smaller-width outputs determine all proper entries; additive retained cost and saturation at twice the sum. Concrete pure-four instantiation uses the proved canonical width-three solver. |
| Fixed-arity scalar decomposition | `Tropical.PureOptimizationSplit.linProd_top_eq`, `equalBlock_top_eq`; `WidthFourScalar.treeTop_succ`, `treeTop_root` | Exact erased-top crossing/max-child identity, consecutive public blocks and actual original-coordinate recursive products; no scalar optimizer assumed. |
| Missing incumbent and exact scalar validation | `Tropical.FiniteThresholdBottom.widthFour_hasDual`; `FiniteScalarValidation.widthFour_validity`, `widthFour_of_preparation` | Public finite-input floor and separating cuts, independent of the unknown input; exact validators without path-witness circularity, plus explicit preparation purification. No efficient public-preprocessing claim. |
| Actual fixed-arity scalar optimizer | `Tropical.WidthFourScalar.scalarProgram_capped_success`, `power_preparation` | Constructed native crossing/tests, uniform random orders, exact ideal scalar semantics, amplification and honest cap; success at least 5/6 and universal square-root cost at power lengths. |
| Exact pure-four scalar at all lengths | `Tropical.WidthFourScalar.power_hasDual`, `scalar_hasDual`, `scalar_qQueryOn_upper` | Actual preparation cleanup and identity-padding removal; unconditional original-query exact scalar dual and bounded-error query bound, no numerical-value search. |
| Full pure-four matrix value | `Tropical.WidthFourFullProduct.hasDual`, `supported`, `qQueryOn_upper` | Unconditional all-entry matrix value at every length, with exact proper/top equality kernel and original-position support; canonical top witnesses remain a separate output. |
| `eq:ut-first-transition` and cache algebra | `CanonicalFirstTransition.first_transition_formula`, `value_scalar_proper`, `updateCache_word` | Actual path-semantic first-transition maximum, scalar/proper split, earliest attainment and suffix updates. No free cached suffix or search query bound is asserted. |
| Canonical pure-four tie resolution | `Tropical.FiniteTiePerturbation.exists_gap_scale`, `radixTripleCode_lt_iff`; `linProd_pure_widthFour_top_eq`; `Tropical.WidthFourCanonical.canonicalTripleDescriptor_eq_iff` | Public scale over all possible inputs/candidates; actual perturbed path sums; original-oracle positional tags; exact optimum/earliest-code equality kernel. No preprocessing-time bound. |
| Complete canonical pure-four output | `Tropical.WidthFourCanonical.hasDual_canonicalWidthFour`, `canonicalWidthFour_top_spec`, `canonicalWidthFour_qQueryOn_upper` | Actual full matrix, proper canonical records, earliest optimal original triple and authentic raw weights. Three original reads and one final norm-two mask are charged; missing/short/empty cases covered. No algorithmic premise remains. |
| Concrete next-width local primitives | `Tropical.LocalQuery.productFactor_pureFive_proper`, `supported_widthFiveSaturation`; `DyadicNode.MidpointHullSearch.widthFive_saturation_program_supported` | Actual full-four factors give pure-five proper/saturation/node/midpoint access with universal multipliers. `productFactor_pureFive_canonicalProper` retains full canonical principal outputs at twice the separate canonical coefficient. Not a full-five product or general-width query recurrence. |
| Arbitrary-width pure path objective | `linProd_pure_prefix_eq`, `linProd_pure_top_eq`; `PureTransitionCodes.radixCode_lt_iff`, `perturbedLetter_weight` | Exact strict-transition supremum, zero/empty/missing cases, attainment, radix lex order and actual path penalties at all widths. |
| Width-parametric scalar construction | `Tropical.GenericScalar.Factors.of_smaller`, `scalarProgram_capped_success`, `scalar_hasDual`, `full_hasDual`, `scalarDualConstant_eq` | Genuine smaller-product factors construct proper factors; same-width thresholds remain explicit. Native capped optimization, cleanup and padding are constructed; affine coefficients are not yet a width recurrence. |
| Generic canonical original records | `Tropical.GenericCanonicalPath.canonical_eq_iff`, `canonical_attaining`, `canonical_lex_earliest`, `hasDual_transcript_sqrt` | Actual perturbed top scalar factor yields earliest original tuple and paid raw records at additive transition-count cost; public preprocessing covers all inputs. |
| Actual affine width-step cost | `Tropical.GenericScalar.full_hasDual_affine`, `smaller_step_hasDual`, `matrixTopRecords_hasDual_affine` | Universal affine envelope of the constructed optimizer and canonical widest recovery. Same-width threshold input remains explicit; no width recurrence is assumed or proved by this bridge. |
| General retained local payloads | `Tropical.LocalQuery.WidthParametricPayload.supported_tile`, `supported_gap`, `supported_hull` | Actual original tile/gap/hull outputs from one-state-smaller matrix-determining outputs; coefficients 2C/16C/4C. Concrete canonicalThree/Four instances, no arbitrary-width solver assumed. |
| General total block validation | `Tropical.LocalQuery.WidthParametricPayload.Validation.validate_ne_none_iff`, `validate_exact`, `supported_validate_ownMass` | Genuine predecessor/current block and intervening-gap checks, original capped matrix, explicit support/budget gates and 272C sqrt(own mass) including predecessor. |
| General stored original paths | `Tropical.CappedProduct.principalTable_valid`; `Tropical.LocalQuery.WidthParametricPayload.retainedTile_valid`, `supported_tileWithTable` | Word-independent lifting from two smaller full path tables. Record-only PathReadout validity is separate from mere matrix determination; `canonicalThreePathReadout` is a concrete all-length instance. |
| Actual arbitrary-width threshold recursion | `Tropical.LocalQuery.ParametricThresholdAllLengths.hasDual` | Paid final/neighbor histories, all rank cases and root promises constructed. Same-width threshold coefficient `163788800656*C` from genuine smaller output/readout on `Option S`; no local-factor premise. |
| Complete pure-width induction | `Tropical.LocalQuery.PureWidth.uniform`, `record_hasDual`, `full_hasDual`, `full_qQueryOn_upper` | Alphabet-uniform previous outputs supply the actual threshold and scalar factors. Explicit affine recurrence is proved to have base `10^26+2`; no same-width oracle assumption remains. |
| State-path enumeration | `UtriChain.product_eq_sup`, `determines`, `chain_count` | Exact reduction of arbitrary unitriangular products to `2^k` pure state subsets, preserving every original letter and query position. Empty chains/words included. |
| Qualitative full-matrix exponential bound | `Tropical.LocalQuery.hasDual_family`; `Tropical.LocalQuery.UtriChainQuery.full_qQueryOn_upper`, `full_qQueryOn_zero` | Unconditional `32768*prefactor*[2*(10^26+2)]^k*sqrt(n)` native bounded-error query bound. Only unitriangularity and finite alphabet/promise assumptions; all dimensions/lengths. Exactly zero queries on empty words. |
| `eq:ut-recurrence` numerical solution | `Tropical.recurrence_log_from_three_le_exponential`, `recurrence_log_width_le_exponential` | Recurrence is an explicit hypothesis, with explicit universal envelope constants. |
| Polynomial absorption | `polynomial_mul_pow_le`, `sqrt_mul_pow_le` | Numerical absorption only. |
| Batched distance coefficient | `Tropical.batched_coefficient_distance_le` | Exact Cauchy–Schwarz/binomial inequality. Algorithmic MAX composition and all-entry summation remain open. |

Names without a full namespace in each row use that row's indicated namespace;
all are under `MonoidProduct`. The qualitative full-matrix query theorem is
now an unconditional Lean API, not a theorem conditional on a packaged oracle.
The optimized batched coefficient and the block-triangular extension below
remain separate.

## Block upper triangular max-plus products: algebraic layer and stream reduction

Source: [MS1] (cited by LaTeX label).
This section covers the block algebra of the query theorem
`main:statement` / `main:block-product`, which is proved for every configuration
(`productSqrtBound`; see "The first eligible-event dual `ja:level-one`"). Here: the
Green-class algebra of `alg:green` and `alg:gap-product`, and the finite local
stream reduction `alg:stream-reduction` as an exact identity on visible
macroletters. See
`docs/tropical/BLOCK_TRIANGULAR_STATUS.md` for the exact scope. All names are
in namespace `MonoidProduct.BlockTriangular`.

| Manuscript component | Lean declarations | Exact scope |
| --- | --- | --- |
| Boolean matrices in max-plus form (`main:statement-section`) | `BMat`, `BMat.toTrop`, `BMat.toTrop_mul`, `BMat.toTrop_one`, `BMat.toTrop_injective` | Boolean product `(∨, ∧)`; one ↦ `0`, zero ↦ `-∞`; faithful and multiplicative. |
| The class `𝓑(D₁, …, D_k)` | `BlockConfig`, `IsBlockLetter`, `isBlockLetter_iff`, `BlockLetter`, its `Monoid` instance | `k ≥ 1` blocks of positive sizes, finite aperiodic Boolean diagonal monoids (`Submonoid`s, so containing the identity); states `Fin d` identified with `Σ r, Fin d_r` by `BlockConfig.idx`; strictly upper blocks arbitrary in `WithBot ℝ`, lower blocks `-∞`. Diagonal blocks need not be triangular. |
| Diagonal projection `δ` (`alg:section`) | `BlockLetter.diagHom`, `diagBlock_tmul`, `diagBlock_wordMat`, `diagHom_blockProd` | A monoid homomorphism onto `D = ∏ D_r`, read off the matrix; diagonal blocks of a product are Boolean products. |
| Full product | `wordMat`, `blockProd`, `blockProd_mat`, `fullProd`, `fullProd_eq_linProd`, `wordMat_eq_bot_of_blk_lt` | The exact max-plus product of a word, equal to the library's `linProd`. |
| Target statement of `main:statement` | `ProductSqrtBound`, `productSqrtBound_iff`, `zero_mem_queryCounts_fullProd_zero` | A definition only: one `C ≥ 0` per configuration, then every finite record alphabet, letter map and length, with an attained `q ≤ C·√n` in `QueryCounts` at error `1/3` for the whole matrix. Proved for every configuration by `productSqrtBound` (`Jones/LevelOne.lean`). The empty word needs no query. |
| Block paths | `wordMat_eq_sup_bpathMono`, `card_bchanges_le`, `card_bchanges_lt`, `tpathWeight_eq_ite`, `tpathWeight_eq_sum_bchanges`, `wordMat_eq_bot_iff`, `exists_optimal_bpath` | Only block-monotone paths count (ordinary states unrestricted inside a block); at most `blk t − blk s ≤ k − 1` block changes; weight is `-∞` or the sum at the block changes; exact `-∞` entries; optimal paths. |
| `main:special-cases` (algebra only) | `scalarConfig`, `scalarMulEquiv`, `scalarMulEquiv_blockProd`; `oneBlock`, `oneBlockMulEquiv`, `oneBlockMulEquiv_blockProd` | Scalar diagonal blocks give `UTrop k` and one block gives `D`, as monoid isomorphisms. The regular-representation embedding and the colored-inversion encoding are not formalized. |
| `alg:green` | `rEq_mul_of_twoIdeal_eq`, `lEq_mul_of_twoIdeal_eq`, `eq_of_rEq_of_lEq`, `isRegularClass_iff_exists_mul`, `list_prod_eq_of_forall_mem` | Stability, trivial `H`-classes, regularity iff some product of two members stays in the class, and the endpoint determination of products staying in a class. |
| `alg:endpoint-table`, `alg:gap-product` | `endpoint`, `endpoint_eq_some_iff`, `endpoint_list_prod`, `endpoint_rangeProd`, `gapProd`, `gapProd_eq_some`, `endpoint_diagHom_blockProd`, `diagBlock_wordMat_eq_of_endpoint` | The table `h_J(R, L)` on actual principal ideals; nonempty products that stay in the class (a hypothesis) are table entries; empty gaps are the identity. |
| Induction over `J`-classes (proof of `main:block-product`) | `numAbove`, `numAbove_lt_of_ssubset`, `numAbove_lt_card`, `jClass_induction` | The number of classes strictly above decreases going up; induction from larger classes to smaller ones. |
| `alg:ordered-objective` | `orderedObjective`, `le_orderedObjective`, `orderedObjective_le` | `max_{j₁ < ⋯ < j_t} ∑ g_r(j_r)` over strictly increasing index tuples; `-∞` when there is none. |
| `alg:cluster-shift`, `alg:strict-shift` | `Pattern.cstart`, `Pattern.strict_shift`; `Clusters.shift`, `Clusters.mem_fiber_iff`, `Clusters.eq_cval_add`, `Clusters.add_two_le_cstart_succ` | `σ_r` is the prefix sum of the cluster lengths; in `ℤ`, a nonempty gap is the same as `j_r < j_{r+1}`. On the path side, clusters are the level sets of `c_q − q`. |
| `alg:stream-reduction` | `Pattern`, `Pattern.Valid`, `validPatterns`, `card_pattern`, `stream`, `window`, `stream_window`, `patternObjective`, `wordMat_eq_sup_patternObjective`, `wordMat_entry_cases`, `exists_stream_reduction` | Exact identity for `blk s < blk t` on a visible word whose diagonal tuples and diagonal product lie in one `J`-class (no regularity assumed). The valid patterns form a fixed finite set (an explicit count depending only on the configuration); widths are between `1` and `k − 1`; each stream reads a window of radius `k` with sentinels and the prepared first and last diagonal labels. Adjacent selections impose identity evolution; a one-letter gap is tested from both sides on the same letter. Both directions: `patternObjective_le`, `pathPattern_valid`, `tpathWeight_le_patternObjective`. The hidden-macroletter implementation (mass inflation, `hid:unitriangular`) is not formalized. |

Regressions: `Tropical/Block/StreamChecks.lean` (the empty ordered objective,
sentinels, strict shifts with an empty and a one-letter gap, the one-letter gap
table entry, and a concrete two-cluster decomposition),
`Tropical/Block/AlgebraChecks.lean` (a Boolean diagonal move to a
smaller state index followed by a jump, an all-missing entry, zero, one and
identity letters) and `Tropical/Block/GreenChecks.lean` (the Brandt monoid
`B₂¹`: a regular class that is not closed under multiplication, the endpoint
table without survival, empty, one-letter and longer gaps, and a faithful
Boolean representation).

## Block upper triangular max-plus products: exact composition and source contracts

Source: [MS1] (cited by LaTeX label).
These are the factor and source contracts that the block theorem is
assembled from (see the conditional block theorem below). Composition
results are in namespace `MonoidProduct.Tropical.ExactHistory`, the diagonal
family in `MonoidProduct.BlockTriangular`, and the hidden-atom interface in
`MonoidProduct.HiddenAtoms` (declarations of `Partition` listed by their short
names).

| Manuscript component | Lean declarations | Exact scope |
| --- | --- | --- |
| `adv:clean`, `adv:history` with pointwise profiles | `HasProfile`, `HasProfile.comap`, `HasProfile.descriptorCompose`, `profile_transcript`, `profile_output`, `HasProfile.output`, `HasProfile.average`, `profile_publicSeed_output` | Already in `Tropical/ExactHistory.lean` and `ExactHistoryRandom.lean` (exponential-width section above); listed because the block development builds on them. One factorization bounds both loads at every input; histories are retained until one final output mask. |
| Joint outputs (after `adv:history`) | `HasProfile.pair`, `HasProfile.nonneg` | The loads of the two calls add, at every input; the output types need not be finite. |
| Shared-query substitution (after `adv:history`) | `substDual`, `substDual_sum_u_sq`, `substDual_sum_v_sq`, `HasProfile.substitute_weighted`, `HasProfile.substitute` | An outer factorization on a promise of derived words and, for each derived record, a factorization on the original positions (supports may overlap). The load at `x` is `∑_p ‖U_{w(x),p}‖² c_p(x)`, hence at most `T(w(x)) · c(x)` for an outer profile `T` and a common inner profile `c`. |
| Diagonal products with coefficient `A_D` (`alg:section`; supplied in the manuscript by `jt:aperiodic`) | `DiagonalRootFamily`, `DiagonalRootFamily.nonneg`, `DiagonalRootFamily.window`, `DiagonalRootFamily.promise`, `DiagonalRootFamily.diagonal_window`, `DiagonalRootFamily.diagonal_full` | A definition, used as a hypothesis: one `A` such that for every finite record alphabet, letter map into `M` and length `n` the ordered product has a total clean factorization of cost `A √n`. The window (inside the word), promise and block-diagonal forms use only restriction and coordinate pullback of the family, so no new product oracle appears. Instances for particular monoids, and their transfer to divisors and finite direct products, are in the division-closure section below; the general finite aperiodic case is `hasRootFamily` (`Jones/LevelOne.lean`, through `jonesSqrtBound` and `auingerGeneration`). |
| Containing-atom interface (stated before `hid:neighbor-or`) | `Partition`, `start`, `stop`, `mass`, `locate`, `atomAt`, `starts`, `HasLocator`, `HasLocator.atomAt` | Integer ticks; half-open atoms `[s, t)` of a public host `[lo, hi)`, determined by the input's boundary set; payload of the atom starting at `s`. Profile `c √d` at an input whose atom at the queried tick has mass `d`. Positive masses (`mass_pos`), exact total mass (`sum_mass`), endpoint ownership (`start_of_mem`), and the known sentinel `none` outside the host. No atom count or ordinal is an output. |
| `hid:strong-interface` | `center`, `Eligible`, `candidates`, `firstIn`, `lastIn`, `firstIn_eq_of`, `lastIn_eq_of`, `firstIn_eq_none_iff`, `HasScanner`, `HasStrongInterface` | First and last atom with center in a real window `[a, b)` of length at most `R` and mass at most `2R`, with endpoints and payload, at cost `κ √R` for every real scale `R > 0`. The scanner is a separate hypothesis from the locator. |
| Stability of the interface | `comap`, `restrict`, `restrict_locate`, `restrict_firstIn`, `restrict_lastIn`, `firstIn_clip`, `lastIn_clip`, `padRight`, `padRight_firstIn`, `padRight_lastIn`, `refine`, `refine_firstIn`, `refine_lastIn`, and `HasLocator`/`HasScanner`/`HasStrongInterface` `.comap`, `.restrict`, `.padRight`, `.refine` | Promise restriction keeps the original source map `read ∘ e`. A whole-atom subhost `[a, b)` requires `a`, `b` to be boundaries of every promise input; its scans are the parent's scans on the clipped window. Clipping keeps the scale and the cap. Padding appends one known atom on the right. Refinement by a positive integer `k` divides the scale and the window by `k`; profiles do not increase. |
| Coordinate conventions | `floor_mem_atom`, `floor_spec`, `rightClosed_mem_atom`, `rightClosed_spec` | A real point `q` of the host lies in the atom of the tick `⌊q⌋₊`; the manuscript's right-closed atom `(x_{i-1}, x_i]` containing `q` is the half-open atom of the tick `⌈q⌉₊ - 1`. |
| Ordinary unit atoms | `unitPartition`, `unit_locate`, `unit_mass`, `unit_hasLocator`, `unit_hasScanner`, `unit_hasStrongInterface`, `readFactor`, `hasProfile_read`, `hasProfile_of_read` | Every position is an atom of mass one with payload `φ(x_i)`. Locator coefficient `2`, scanner coefficient `3`: the strong interface with `c = 2`, `K = 3/2`, on the original oracle. |

Regressions: `Tropical/HiddenAtoms/InterfaceChecks.lean` (a host with a large
middle atom: an exact cut coordinate, the masses summing to the host, a scan
whose window contains the large atom's center but whose cap excludes it, a
clipped window, scale zero, the right-closed conversion, padding and a doubled
lattice; payloads reading two neighbouring records, so that supports overlap;
joint outputs and substitution on two physical reads; the trivial monoid's
diagonal family with coefficient `0`, and an empty window).

## Block upper triangular max-plus products: fixed-neighbourhood closure

Source: [MS1], `mass:inflation`. All names
are in namespace `MonoidProduct.HiddenAtoms.Partition` unless stated otherwise.

| Manuscript component | Lean declarations | Exact scope |
| --- | --- | --- |
| `mass:inflation` | `massInflation`, `inflate_hasStrongInterface` | From base locator coefficient `c` and scanner coefficient `κ`: root context with profile `4hc√L`, inflated host mass in `[L, (2h+1)L]`, and on every root fiber the strong interface with scanner coefficient `(24h+20)κ` and locator coefficient `16(24h+20)κ`, on the original source map. Derived records are a function `G` of the `2h+1` neighbouring base atoms (endpoints and payloads), with sentinel `none` beyond the host. |
| Inflated coordinates (`mass:coordinates`) | `nextB`, `prevB`, `inflY`, `inflY_lt`, `inflY_bounds`, `inflMass_eq`, `inflY_host_bounds`, `nbrAtom`, `rootCtx`, `RootFiber`, `inflate`, `inflate_locate`, `inflate_mass` | Neighbours by boundary maps and their iterates, padded at the host ends; no atom ordinal. The inflated mass of an atom is the span `nextB^[h+1] s - prevB^[h] s` of its neighbourhood. The inflated host ends depend on the input, so the inflated partition lives on the fibers of the root context. |
| Paid root endpoint preparation | `HasLocator.hasProfile_rootCtx`, `locWalkR`, `locWalkL` | `h` locator calls from each host end, each of profile at most `c√L`, then one output mask. |
| Capped neighbour primitive | `stepR`, `stepL`, `stepR_eq`, `stepL_eq`, `walkR`, `walkL`, `walkR_get`, `walkR_stop`, `walkL_get`, `walkL_stop`, `walkR_covers`, `walkL_covers`, `hasProfile_walkR`, `hasProfile_walkL`, `segment`, `segment_cert` | A scan of `[v, v+θ)` (resp. `[v-θ, v)`) at scale `θ` returns the neighbour exactly when its mass is `< 2θ` (resp. `≤ 2θ`); a larger neighbour is never returned. Walks of `n` steps have profile `n κ √θ`. |
| Scanner anchors and completeness | `anchorF`, `anchorL`, `anchor_of_between`, `anchorF_of_before`, `anchorL_of_after`, `firstTarget_loc`, `lastTarget_loc`, `covered_first`, `covered_last`, `known_of_anchor_left`, `known_of_anchor_right`, `offset_of_within` | Anchors at `p = a/(2h+1)` (first scan) and `p = b/(2h+1)` (last scan), after clipping the window to the inflated host. The first (last) eligible inflated atom is located relative to `p`; an anchor lies within `h+1` atoms of it and walks of `2h+1` steps at scale `2R` cover its neighbourhood, including at the host ends. |
| Inflated scanner | `explore`, `hasProfile_explore`, `Known`, `decYs_eq`, `decYt_eq`, `decW_eq`, `candData`, `pool`, `outFirst`, `outLast`, `mem_pool`, `mem_pool_of_covered`, `inflate_firstIn_eq_out`, `inflate_lastIn_eq_out`, `inflate_hasScanner` | The inflated scans equal a public decoding of the exploration on every input of the root fiber. Constant profile `2κ√(4R) + 4(2h+1)κ√(2R)` for the exploration, doubled by the output mask. |
| Inflated containing locator | `HasScanner.hasLocator`, `inflate_hasLocator` | Proved from the inflated scanner by a general lemma (two scans at doubling scales around the tick, stopping at the first answer containing it; locator coefficient `16κ` from scanner coefficient `κ`). The manuscript uses a base lookup at `q/(2h+1)` and doubling exploration instead; the bound has the same form. |
| One exact-history step | `MonoidProduct.Tropical.ExactHistory.HasProfile.seq` | A second call chosen on each fiber of the first answer; loads add; no finiteness of the answer type. |

Not formalized: the remark extending the scanner to arbitrary fixed mass caps
`aR`. Regressions: `Tropical/HiddenAtoms/InflationChecks.lean` (boundary maps at
the host ends, inflated coordinates and masses beside a huge atom, radius zero,
capped steps refusing the huge neighbour, a walk stopping at it, a sentinel
window entry, and mass inflation applied to unit atoms).

## Block upper triangular max-plus products: hidden neighbour OR

Source: [MS1], `hid:neighbor-or` with
`adv:reciprocal` and `adv:erasure`. Names in `MonoidProduct.HiddenAtoms.NeighborOr`.

| Manuscript component | Lean declarations | Exact scope |
| --- | --- | --- |
| `hid:neighbor-or` | `hasProfile_neighborOr`, `target` | Locator coefficient `c`, public `v` (one atom) and `e` (two adjacent atoms), each given endpoints and payloads; the OR over the host has profile `10^7 c √L`. An edge counts only when both atoms lie in the (sub)host. |
| `adv:erasure` (instantiated) | `State`, `valid`, `rank`, `potential`, `profile`, `pivot`, `primary`, `tested`, `branch`, `auxiliary`, `localData`, `exists_localData`, `base_family` | Whole-atom subhosts; middle-quarter public pivots; the pivot atom and its two in-subhost neighbours are located; erasure gives the children `[a, s)`, `[t, b)` with no inserted edge; subhosts of mass `≤ 16` solved directly. Through `NeighborORPromised.root_profile`. |
| Erasure geometry | `potential_split`, `target_split`, `target_of_tested`, `child_contract`, `child_large`, `pivot_count`, `qLen_ge`, `potential_le`, `erasure` | `Φ = Φ_left + d^{3/2} + Φ_right`; children at most `3L/4`, at least `L/4` after a small erasure; pivot probability at most `5d/L`. |
| Auxiliary samples | `sample_mean`, `sample_sq_le`, `sample_le_one`, `sample_cost_mean`, `samples_mean`, `samples_second` | `U = √(D/M)` for a public uniform tick: `E U = Φ_child/M^{3/2}`, `E U^2 ≤ E U`. |
| Histories | `primaryCost`, `auxCost`, `hasProfile_primary`, `hasProfile_auxiliary`, `history` | Three locator calls for the primary label, one per nonempty child for the auxiliary label, composed on exact fibers. |
| `adv:reciprocal` and the ledger | `weights`, `continuation_saved`, `preparation`, `kappa` | Budget `B (10000 √L - Φ/L)`, `B = 1000 c`; expected preparation `≤ 49 c Φ/L`, saving `100 c Φ/L`; continuation cases: terminal, small and large erasures, one or both children empty. |

Regressions: `Tropical/HiddenAtoms/NeighborOr/Checks.lean` (neighbour OR on
unit atoms, an edge not counted across a subhost end, the empty subhost).

## Block upper triangular max-plus products: optimization on hidden atoms

Source: [MS1], `opt:chan`. Names in
`MonoidProduct.HiddenAtoms.Chan` unless stated otherwise.

| Manuscript component | Lean declarations | Exact scope |
| --- | --- | --- |
| `opt:chan` | `hasProfile_hiddenOpt`, `qQueryOn_hiddenOpt_le` | Threshold tests `τ < F` (all `τ`, including `-∞`) of cost `K c √|u|` and a crossing value of cost `K_b c √|u|` with `F u = max (V_cross, F over cutChildren)` give clean cost `200 (K + 2(K_b+256)) c √L` and the literal query cap `8192 (1 + …)` at error `1/3`; constants independent of the numerical alphabet. |
| Cuts and whole-atom children | `cutTick`, `cutTicks`, `cutAtoms`, `cutChildren`, `cutChildren_rank`, `cutChildren_valid`, `cutChildren_length`, `cutChildren_eq_nil`, `subStarts_eq_cut_union`, `disjoint_cutStarts`, `hasProfile_cutChildren` | `256` public cut ticks; removing the atoms that meet them leaves at most `256` whole-atom children of mass `< L/256` (none when `L ≤ 256`); the subhost's atoms are the cut atoms and the children's atoms, disjointly; cost `256 c √L`. |
| The optimizer (exact-factor route) | `Seed`, `Rec`, `Problem.run`, `Problem.cost`, `run_spec`, `expected_cost_le`, `hasProfile_optimize`, `qQueryOn_optimize_le` | For each public seed (an order of the children at every node, product law), the incumbent procedure is one exact history with profile its selected cost; one output mask per seed; `HasProfile.average`; strict-record expectation `H₂₅₆ < 6.13` with `√(rank w) ≤ √L/11`. Replaces the manuscript's native coupling, first-error and Markov-cap argument; the native cap comes from uniform extraction. |
| Hidden maximum (instance) | `maxG`, `maxCross`, `test_eq`, `maxG_dec`, `hasProfile_hiddenMax`; `NeighborOr.hasProfile_target_valid` | The maximum of any public score over the host's atoms, assuming only the locator: `200 (10^7 + 1536) c √L`. |

Regressions: `Tropical/HiddenAtoms/Chan/Checks.lean` (the maximum over the
letters of a word through unit atoms, no cut children for small subhosts, the
native cap of the hidden maximum).

## Block upper triangular max-plus products: hidden colored inversion

Source: [MS1], `hid:cip` (with `hid:phi`,
`hid:phibounds`, `hid:radiuscost`, `hid:radiusaverage`, `hid:bandaverage`,
`hid:erasureidentity`, `hid:weightedloss`, `hid:cipmoments`). Names in
`MonoidProduct.HiddenAtoms.Cip` unless stated otherwise.

| Manuscript component | Lean declarations | Exact scope |
| --- | --- | --- |
| `hid:cip` | `cip`, `Inv`, `hasProfile_cip`, `qQueryOn_cip_le`, `cipConst` | Records `CRecord ℝ` of the located atoms; locator only; clean cost `cipConst c √L` and the native cap `8192 (1 + cipConst c √L)` at error `1/3`; constants independent of the partition, the records and the alphabet. |
| Extremum summaries | `summ`, `Good`, `comb`, `single`, `good_summ_iff`, `summ_split`, `summ_single`, `hasProfile_summ`, `ks` | Two hidden maxima (`Chan.hasProfile_hiddenMax`) on the restricted partition; cost `ks c √M`. |
| Compatible prefixes, `hid:phi`, `hid:phibounds` | `Compat`, `rad`, `bandL`, `phi`, `rad_spec`, `le_rad`, `not_compat_rad`, `rad_cap`, `rad_mono`, `bandL_spec`, `bandL_le`, `not_compat_bandL`, `phi_le`, `pow_le_phi`, `phi_restrict` | Exact radii with right end `b`; restriction can only decrease radii. |
| Finding the exact prefix, `hid:radiuscost` | `bprobe`, `bisect`, `dprobe`, `dbl`, `rsearch`, `RProm`, `rout`, `ovR`, `hasProfile_rsearch`, `rsearch_det`, `cr` | Doubling, then cached bisection; cost `cr c (√R + ovR)`; the transcript determines the radius end and the right guard. Doubling rounds re-summarize the whole tested prefix. |
| Canonical bands | `Partition.reflect`, `Partition.HasLocator.reflect`, `rrec`, `lsearch`, `LProm`, `lout`, `ovL`, `compat_reflect`, `rad_reflect`, `ovR_reflect`, `hasProfile_lsearch`, `lsearch_det` | The left extension is the radius search of the reflected partition. |
| `hid:radiusaverage`, `hid:bandaverage` | `sum_Ico_start`, `sample_expect'`, `band_average`, `ovR_average`, `ovL_average` | `∑ d √band ≤ (3/2) Φ`; overshoot charges at most `3 Φ` and `4 Φ`. |
| Guards, `hid:erasureidentity` | `classify`, `classifyOf`, `Lab`, `branch`, `primary`, `right_guard_cases`, `left_guard_cases`, `classify_term`, `classify_erase`, `left_guard_blue`, `right_guard_red`, `cip_split` | Positive certificate, compatible whole host, or erasure of the guarded band with the exact identity. |
| `hid:weightedloss` | `phi_loss`, `band_contract`, `band_large` | `Φ - 2 d √L ≤ Φ_- + Φ_+`; children of mass at most `3L/4`, at least `L/4` after a small erasure. |
| Auxiliary samples, `hid:cipmoments` | `childSample`, `auxiliary`, `usample`, `samples`, `samples_mean`, `samples_second`, `weights`, `weights_pos`, `weights_reached` | `U = √(R_child/M)` at a uniform tick, exact moments. |
| The recursion (`adv:erasure`) | `pcost`, `acost`, `hasProfile_primary`, `hasProfile_auxiliary`, `history`, `preparation`, `continuation_saved`, `base_family`, `localData`, `kap`, `budget` | Budget `κ c (10000 √L - Φ/L)`, `κ = 10^4 (1 + cr)`; reuses `NeighborORPromised.root_profile`. |
| `cs:cip` (decision part) from unit atoms | `vrank`, `recU`, `unit_cip_eq`, `CIP_qQuery_le` | Ordinary colored inversion is the unit-atom instance; `qQuery (CIP n) (1/3) ≤ 8192 (1 + 2 cipConst √n)`. |

Regressions: `Tropical/HiddenAtoms/Cip/Checks.lean` (the unit-atom profile of
ordinary colored inversion, negative outcomes on a compatible subhost, the empty
subhost, the atom order).

## Block upper triangular max-plus products: two ordered streams

Source: [MS1], `hid:twostream`. Names in
`MonoidProduct.HiddenAtoms` unless stated otherwise.

| Manuscript component | Lean declarations | Exact scope |
| --- | --- | --- |
| `hid:twostream` | `TwoStream.Pred`, `TwoStream.twoStream`, `TwoStream.hasProfile_twoStream`, `TwoStream.qQueryOn_twoStream_le` | Fields `u, v : ℕ × ℕ × P → Trop` of the located atoms (missing = `-∞`), threshold `τ : Trop`; locator only; clean cost `cipConst c √(2L)` and the native cap `8192 (1 + cipConst c √(2L))` at error `1/3`. |
| Stretching to mass `2 d_i`, halves of mass `d_i` | `Partition.stretch`, `Partition.halfOut`, `Partition.mem_stretch_bd`, `Partition.stretch_start`, `Partition.stretch_stop`, `Partition.stretch_locate`, `Partition.stretch_mass`, `Partition.mem_stretch_starts`, `Partition.stretch_locate_left`, `Partition.stretch_locate_right`, `Partition.stretch_right_lt_left` | Atom `[s, t)` becomes `[2s, s + t)` and `[s + t, 2t)`; the payload of a half is the original answer and the side. |
| Containing query after division by two | `Partition.HasLocator.stretch` | Same coefficient and source map; each half is charged the original mass. |
| Order `B(v_i), R(τ - u_i)`; missing field gives `I` | `TwoStream.redRec`, `TwoStream.blueRec`, `TwoStream.trec`, `TwoStream.red_lt_blue_iff`, `TwoStream.pred_iff_inv`, `TwoStream.twoStream_eq_cip` | A colored inversion of the stretched records is exactly an ordered pair of distinct atoms above the threshold. |
| Threshold `-∞` (finite ordered pair) and negative thresholds | `TwoStream.pred_bot_iff`, `TwoStream.pred_coe_iff` | Records `B(1)`, `R(0)` for `τ = -∞`. |
| Ordinary arrays (unit atoms) | `TwoStream.UnitPred`, `TwoStream.unitTwoStream`, `TwoStream.unit_pred_iff`, `TwoStream.unit_twoStream_qQuery_le` | `qQuery ≤ 8192 (1 + 2 cipConst √(2n))` for every `τ : Trop`, uniformly in the finite alphabet. |

Regressions: `Tropical/HiddenAtoms/TwoStreamChecks.lean` (stretched halves of a
non-unit atom, a pair across atoms, no pair inside one atom, negative thresholds,
`τ = -∞`, and stock thresholds of every sign on ordinary arrays).

## Block upper triangular max-plus products: hidden unitriangular products through width three and numerical completion

Source: [MS1], `hid:unitriangular`,
`hid:pure-base`, `hid:completion`. Names in `MonoidProduct.HiddenAtoms.Unitriangular`.

| Manuscript component | Lean declarations | Exact scope |
| --- | --- | --- |
| The product `X_1 ⋯ X_m` of the atom payloads | `lprod`, `hprod`, `product`, `hprod_split`, `hprod_atom`, `hprod_eq_linProd`, `product_restrict`, `topEntry`, `topEntry_hprod_le` | Letters `L : ℕ × ℕ × P → TMat k` of the located atoms; atoms ordered by left end; splitting at every tick. |
| Statement of `hid:unitriangular`; pure and threshold variants | `UtriBound`, `PureBound`, `ThresholdBound` | Strong interface of coefficients `c`, `K c`; profile `C (1 + K) c √L`, `C` fixed before the partition, source, letters and threshold. |
| `hid:completion`, first paragraph: cuts, crossing value, `M_{1k}(I) = max {V_cross, M_{1k}(I_j)}`, two previous-width products | `pieces`, `crossVal`, `hprod_eq_pieces`, `topEntry_lprod_pieces`, `gaps_pieces_subset`, `topEntry_hprod_eq_foldr`, `crossVal_congr`, `hasProfile_crossVal`, `pureBound_of_thresholdBound`, `completionConst` | `opt:chan` through `Chan.hasProfile_hiddenOpt`; threshold `-∞` from real thresholds (`FiniteThresholdBottom.profile`). |
| `hid:pure-base`, `k = 2` (extremum, vertex OR) | `topEntry_product_two`, `thresholdBound_two`, `pureBound_two` | `NeighborOr.hasProfile_neighborOr` with vertex tests only. |
| `hid:pure-base`, `k = 3` (two ordered streams) | `topEntry_product_three`, `thresholdBound_three`, `pureBound_three` | `TwoStream.hasProfile_twoStream`. |
| `hid:completion`, last paragraph: increasing state paths | `chainLetter`, `isPure_chainLetter`, `product_eq_sup_chain`, `utriBound_of_pureBound` | `2^k` chains, coefficient `2^(k+1) C`. |
| `hid:unitriangular` for `k ≤ 3`; native cap | `utriBound_le_three`, `qQueryOn_product_le`, `Checks.unit_utri_qQuery_le` | Coefficient `16 · widthThreeConst`; cap `8192 (1 + C (1 + K) c √L)`; ordinary arrays `8192 (1 + 80 · widthThreeConst · √n)`. |

The width step for pure width `k ≥ 4` (`hid:switching` to `hid:macro-locator`
and the final hidden OR), i.e. `ThresholdBound (k + 2)` from `PureBound (k + 1)`,
is formalized in the next two sections.

Regressions: `Tropical/HiddenAtoms/Utri/Checks.lean` (the product of a
three-atom host, splitting inside an atom, ordinary arrays).

## Block upper triangular max-plus products: saturation geometry of hidden words

Source: [MS1], `hid:switching`,
`hid:dyadic`, `hid:node-geometry`, `hid:gap`, `hid:hull-scan`. Pure letters of
width `k + 4`; every cost assumes `PureBound (k + 3) C`. Names in
`MonoidProduct.HiddenAtoms.Unitriangular`.

| Manuscript component | Lean declarations | Exact scope |
| --- | --- | --- |
| `hid:U`, saturation `U > τ` | `widest`, `Sat`, `widest_eraseTop`, `sat_eraseTop` | Zero-based states: `U = M_{0,k+2} + M_{1,k+3} - M_{1,k+2}`, `-∞` if a defining entry is missing; only proper entries are read. |
| Words assigned by atom centers | `cStarts`, `cprod`, `cprod_split`, `cprod_eq_hprod`, `cprod_eq_hprod_span`, `cprod_eq_linProd`, `center_lt_center`, `mass_lt_of_two` | Real centers `(s + t)/2`, half-open windows; a window's word is a contiguous run of atoms. |
| `hid:pure-algebra` (2), monotonicity under extension; singletons unsaturated; `M_{1k} ≤ U` | `sat_cprod_mono`, `not_sat_cprod_of_card_le_one`, `top_le_widest`, `top_le_of_not_sat` | From `pure_linProd_switchingBound_tmul_left/right` on the actual words. |
| `hid:hull-cross` | `capValue_top_tmul_eq_cross`, `hull_cap_eq` | Capped top of a hull = capped interior cross of its children. |
| `hid:dyadic`: fixed tree, center assignment | `nlo`, `nhi`, `len`, `nmid`, `nStarts`, `nprod`, `nprod_split`, `nStarts_split` | `DyadicNode D` placed at `A.lo`; nodes past the host end have empty words (no padding atoms). |
| `hid:node-geometry`: hulls, antichain, `hid:hull-span`, disjoint words | `NodeSat`, `IsHull`, `nodeSat_hereditary`, `isHull_iff_children`, `nodeSat_iff_exists_hull`, `mass_lt_of_two_le_card`, `hull_children_nonempty`, `hull_span`, `hull_separated`, `hull_disjoint`, `hull_eq_of_nlo_eq` | Hulls are minimal saturated nodes of the fixed tree; span bounds in integers `2m ≤ 2f + 3h`, `f < m < e`, `2e ≤ 2m + 3h`. |
| `hid:node-geometry`: paid tests and capped hull words | `winSpan`, `winProper`, `winSpan_valid`, `winProper_eq_some`, `hasProfile_winSpan`, `hasProfile_winProper`, `accConst`, `nodeSat_iff_winProper`, `hasProfile_nodeSat`, `winSpan_hull`, `hullCap`, `hullCap_eq`, `hasProfile_hullCap` | Size-capped scans then two width-`(k+3)` products on the scanned span; profiles `accConst C (1 + K) c √R`, `2 accConst C (1 + K) c √|Q|`, `6 accConst C (1 + K) c √|H|`, `accConst C = 4 + 8C`. |
| `hid:gap`, `hid:gap-sum` | `tile_mass_le`, `tile_not_nodeSat`, `hprod_eq_tiles`, `gapTiles`, `tileWord`, `gapCap`, `gapCap_eq`, `hasProfile_gapCap` | Ordered maximal tiles, scans at scale `2|Q|`; profile `32 accConst C (1 + K) c √(g₂ - g₁)`. |
| `hid:hull-scan`: first or last hull in a window | `descend`, `descendR`, `descend_spec`, `descendR_spec`, `hasProfile_descend`, `hullsIn`, `firstHull`, `lastHull`, `firstHull_eq_some_iff`, `lastHull_eq_some_iff`, `hasProfile_firstHull`, `hasProfile_lastHull` | All cover nodes are tested, then one descent; profile `80 accConst C (1 + K) c √(b - a)`. |
| `hid:hull-scan`: crossing hulls and midpoints with a length cap | `crossHulls`, `crossHull`, `card_crossHulls_le_one`, `crossHull_eq_some_iff`, `hasProfile_crossHull`, `midHulls`, `firstMid`, `lastMid`, `firstMid_eq_some_iff`, `lastMid_eq_some_iff`, `hasProfile_firstMid`, `hasProfile_lastMid` | Height cap `h` with window length at most `2^h`; profiles `40` and `400 accConst C (1 + K) c √(2^h)`. |

The source map, the macro-atom locator and the hidden OR on the macro-atoms
are in the next section.

Regressions: `Tropical/HiddenAtoms/Utri/DyadicChecks.lean` (center assignment of
a large atom to a small node, a missed lone atom in an unsaturated node, exact
scans with two atoms, nodes past the host end; on ordinary arrays node words,
saturation and hulls agree with `DyadicNode.product`, `DyadicNode.Saturated` and
`DyadicNode.MinimalSaturated`).

## Block upper triangular max-plus products: macro-atoms and every width

Source: [MS1], `hid:sources`,
`hid:source-map`, `hid:adjacent`, `hid:macro-locator`, `hid:macro-profile`,
`hid:midpoint-separation`, `hid:threshold-cost`, `hid:completion`,
`hid:unitriangular`. Pure letters of width `k + 4`; every cost assumes
`PureBound (k + 3) C`; `a = accConst C (1 + K) c`. Names in
`MonoidProduct.HiddenAtoms.Unitriangular`.

| Manuscript component | Lean declarations | Exact scope |
| --- | --- | --- |
| The last hull `H_s` | `IsLastHull`, `lastHull_root_eq_some_iff`, `lastHull_root_eq_none_iff` | Found by the paid `lastHull` on `[lo, lo + 2^D)`, which contains every node. |
| `hid:source-map`: macro-atoms and source words | `preHulls`, `mbd`, `macroBase`, `macroPart`, `srcEnd`, `source`, `nhi_le_center_iff`, `center_lt_nlo_iff`, `product_eq_sources`, `sat_source` | Boundaries: host ends and midpoints of the hulls other than `q`; the source of `[m_{i-1}, m_i)` is the word of the atoms centered in `[nhi H_{i-1}, nhi H_i)`, i.e. `(e_{i-1}, e_i]`; the last source runs to the host end. Payload: the capped source word. |
| `hid:adjacent` and the final hidden OR | `lprod_gt_iff_adjacent`, `dom_of_sat`, `selfCross_of_sat`, `vFlag`, `eFlag`, `threshold_iff_target`, `not_threshold_of_no_hull` | On every input whose last hull is `q`; vertex flags are not assumed false. |
| `hid:macro-locator`: doubling search | `leftLo`, `leftHi`, `rightHi`, `round`, `Done`, `leftEnd`, `rightEnd`, `search`, `firstDone`, `round_correct`, `done_of_mass_le`, `done_firstDone`, `two_pow_firstDone_le`, `hasProfile_round`, `hasProfile_search` | Midpoint scans at scale `2^r` with hull-length cap `2^(r+1)` (the manuscript uses `4R`), windows clipped below `q`'s midpoint; profile `5000 a √(2^firstDone)`, `2^firstDone ≤ 2 D_i`. |
| `hid:macro-locator`: paid capped source words, `hid:macro-profile` | `nodeSpan`, `srcLeft`, `gapRight`, `tailLeft`, `payload`, `payCost`, `payload_eq`, `payCost_le`, `hasProfile_payload`, `macroLocate`, `macroLocate_eq`, `locConst`, `hasLocator_macroPart` | Spans of the incident hulls, then `gapCap` and `hullCap`; the last macro-atom recomputes the right context (`hullCap q` and the tail) instead of keeping it as known data. Locator coefficient `20000 accConst C (1 + K) c` on every promise whose inputs have last hull `q`. |
| `hid:threshold-cost` | `thresholdConst`, `thresholdBound_step` | `ThresholdBound (k + 4) (10^12 accConst C)`; tree depth `⌈log₂ L⌉`, no padding. |
| `hid:completion` and the pure induction | `pureBound_step`, `pureConst`, `pureBound_all` | Full pure products of every width. |
| `hid:unitriangular`, every width | `utriConst`, `utriBound_all`, `qQueryOn_product_le_utriConst` | Coefficient `2^(k+1) ∑_{r ≤ k} pureConst r`, uniform over all finite numerical alphabets; native cap `8192 (1 + utriConst k (1 + K) c √L)`. |

Regressions: `Tropical/HiddenAtoms/Utri/SourceChecks.lean` (the flags read only
what capping keeps; a single hull gives one macro-atom whose payload is the capped
whole word; the width step at width four; on ordinary arrays, `O(√n)` queries for
unitriangular products of every width from any finite alphabet).

## Block upper triangular max-plus products: diagonal hulls, hull access and macroletters

Source: [MS1], `alg:section` (the subsection
on dyadic hulls and their source geometry), `alg:hull-gap`,
`alg:source-delimiters`, `alg:nonregular`. Names in
`MonoidProduct.BlockTriangular.Hulls`. Every cost assumes
`DiagonalRootFamily cfg.Diag A`; the products also assume `AboveFamily cfg a C`
and `0 ≤ C`.

| Manuscript component | Lean declarations | Exact scope |
| --- | --- | --- |
| Weighted and diagonal interval products | `wprod`, `dprod`, `diagHom_wprod`, `wprod_split`, `dprod_split`, `wprod_clip`, `twoIdeal_dprod_subset` | Identity padding past the word; `J`-monotonicity of interval products. |
| Canonical diagonal products and the induction hypothesis `C_{>J}` | `DiagonalRootFamily`, `ClassFamily`, `AboveFamily`, `ClassFamily.window`, `hasProfile_dprod` | Hypotheses; profiles `A √R` and `C √R` on windows. |
| A higher-class call preceded by its diagonal check | `checkedProd`, `checkedProd_eq`, `hasProfile_checkedProd` | `2 (A + C) √R` at every input. |
| Saturated nodes and intrinsic hulls | `NodeSat`, `IsHull`, `InClass`, `nodeSat_hereditary`, `isHull_iff_children`, `isHull_leaf_iff`, `nodeSat_iff_exists_hull`, `hull_separated`, `above_of_not_nodeSat`, `class_of_contains_hull`, `nodeSat_root`, `exists_hull` | Saturated leaves are hulls. |
| `alg:hull-gap` (1): whole-hull test, first/last hull | `descend`, `descendR`, `hullsIn`, `firstHull`, `lastHull`, `descend_spec`, `hasProfile_nodeSat`, `hasProfile_descend`, `hasProfile_firstHull`, `hasProfile_lastHull` | All maximal cover nodes tested, then a descent; `80 A √R`. |
| `alg:hull-gap` (2), (3): hull and hull-free products | `hullProd`, `hullProd_eq`, `hasProfile_hullProd`, `freeProd`, `freeProd_eq`, `hasProfile_freeProd` | `8 (1 + A + C) √len`, `32 (1 + A + C) √R`. |
| `alg:hull-gap`: capped midpoint searches | `dmid`, `coverHull`, `hasProfile_coverHull`, `midHulls`, `firstMid`, `lastMid`, `hasProfile_firstMid`, `hasProfile_lastMid` | Doubled lattice; height cap `h`, window length `≤ 2^(h+1)` ticks; `400 A √(2^h)`. |
| `alg:nonregular` | `hull_unique`, `nonregConst`, `classFamily_of_nonregular` | Coefficient `1000 (1 + A + C)`. |
| `alg:source-delimiters` and the represented words `Z_i` | `IsLastHull`, `lastHull_root_eq_some_iff`, `exists_lastHull`, `preHulls`, `mbd`, `macroBase`, `macroPart`, `srcEnd`, `source`, `macroWord`, `macroWord_prod`, `class_source`, `srcSpan_le_mass` | Delimiters doubled (`x_i ↦ 2 x_i`); the last hull is excluded and the last macroletter runs to the end. |

Regressions: `Tropical/Block/Hulls/Checks.lean` (a saturated leaf is a hull; one
hull gives one atom carrying the whole word; the last atom carries `q` and the
final tail; the macroletters multiply to the word; one coefficient for a
nonregular class, and its window form). The paid locator and scanner of the
macroletters (`alg:atom-access`) are in the next section.

## Block upper triangular max-plus products: canonical atom access

Source: [MS1], `alg:atom-access` and its
proof. Generic names in `MonoidProduct.HiddenAtoms.Partition`, the others in
`MonoidProduct.BlockTriangular.Hulls`. Costs assume `DiagonalRootFamily cfg.Diag A`,
`AboveFamily cfg a C`, `0 ≤ C`, and a promise in the class whose last hull is `q`.

| Manuscript component | Lean declarations | Exact scope |
| --- | --- | --- |
| The `p`, `q`, `r` delimiters of the capped center scanner, and its reflection | `VisibleSet`, `PairOK`, `pick`, `IsMaxIn`, `IsMinIn`, `firstIn_eq_pick`, `lastIn_eq_pick`, `VisibleSet.consecutive`, `winCC`, `winOC`, `winCO` | Any hidden partition; integer mass cap `m` of `R`; windows of length `≤ R`. |
| Eligible delimiters; the omitted-hull separation; the excluded last-hull midpoint | `visDelims`, `len_le_of_mem_mbd`, `visibleSet_visDelims`, `firstOf`, `lastOf`, `isMinIn_firstOf`, `isMaxIn_lastOf` | Hulls of height `≤ h` with `m ≤ 2^h`; searches clipped before `q`'s midpoint, literal host-end sentinels. |
| The payload from the incident hull and the gap | `dmid_injective`, `nodeAt`, `pubEnd`, `srcEnd_eq_pubEnd`, `atomPay`, `atomPay_eq`, `payCost`, `hasProfile_atomPay`, `payCost_le` | `72 (1 + A + C) √mass` at an actual atom. |
| The size-capped atom-center scanner | `capOf`, `hgtOf`, `firstScan`, `lastScan`, `firstScan_eq`, `lastScan_eq`, `scanCost`, `scanCost_le`, `hasProfile_firstIn_macro`, `hasProfile_lastIn_macro`, `hasScanner_macroPart` | `scanConst A C √R`, `scanConst A C = 10000 (1 + A + C)`. |
| The containing lookup and the hidden-source interface | `hasLocator_macroPart`, `hasStrongInterface_macroPart`, `hasStrongInterface_lastHull` | Locator `16 scanConst A C √d` from the scanner (`HasScanner.hasLocator`); interface `(16 scanConst A C, 1/16)`. |

Regressions: `Tropical/Block/Hulls/AccessChecks.lean` (the last hull's midpoint is
not a delimiter; chosen pairs never exceed the cap; small scales report nothing;
one hull gives one atom found by a scan with the whole word; the last-hull
preparation cost; whole-atom restrictions keep the interface).

## Block upper triangular max-plus products: the conditional block theorem

Source: [MS1], `main:block-product` (with
`alg:finite-recurrence`) and `main:statement`. Generic names in
`MonoidProduct.HiddenAtoms.Unitriangular`, the class step and induction in
`MonoidProduct.BlockTriangular.Hulls`, the endpoints in
`MonoidProduct.BlockTriangular`. The only hypothesis of the endpoints is
`DiagonalRootFamily cfg.Diag A` (the manuscript's `jt:aperiodic`).

| Manuscript component | Lean declarations | Exact scope |
| --- | --- | --- |
| Neighbourhood streams as functions of one derived payload (applying `mass:inflation`) | `hostList`, `payWord`, `idxWindow`, `payWin`, `hostList_succ`, `nextB_iter_hostList`, `prevB_iter_hostList`, `nbrAtom_hostList`, `payWin_nbrAtom`, `hostList_inflate`, `product_inflate`, `product_inflate_payWin` | Any hidden partition; the sorted index is semantic only. One inflation of radius `k` whose derived record is the whole window. |
| Ordered objectives by `hid:unitriangular` (`alg:ordered-objective`) | `selMat`, `isUtri_selMat`, `topEntry_lprod_selMat` | `max_{j₁<⋯<j_t} ∑ g_r(j_r)` is the top entry of a product of `(t+1)×(t+1)` unitriangular letters; empty maximum `-∞`. |
| The stream reduction on the hidden macroletters; prepared first and last labels | `macroZ`, `blockProd_macroZ`, `class_macroZ`, `class_blockProd_macroZ`, `firstLabel_macroZ`, `lastLabel_macroZ`, `window_eq_idxWindow`, `patLetter`, `topEntry_product_inflate`, `wprod_eq_of_patterns` | Promise in the class with last hull `q`; labels read by the locator at the two extreme ticks. |
| One class step, `C_J ≤ K_{D,k}(1 + P T_k)(A_D + C_{>J})` | `ObjIdx`, `blockCoef`, `hasProfile_rootFiber`, `hasProfile_labelFiber`, `hasProfile_lastFiber`, `stepConst`, `stepFactor`, `stepConst_eq`, `classFamily_step` | `stepConst cfg A C = 3·10^9 (k+1)^2 (1 + d² |patterns| utriConst k)(1 + A + C)`; every class, no regularity case split. |
| The finite class induction | `classConst`, `classFamily_all`, `classFamily_uniform`, `productConst`, `hasProfile_product_of_diagonalRoot` | Recursion over `numAbove` (finitely many classes); profile `productConst cfg A √n` on every finite promise. |
| `main:block-product` and `main:statement` | `hasDual_product_sqrt_of_diagonalRoot`, `product_queryCounts_of_diagonalRoot`, `product_qQuery_sqrt_of_diagonalRoot`, `rootQueryConst`, `productSqrtBound_of_diagonalRoot` | Conditional on `DiagonalRootFamily cfg.Diag A`; `rootQueryConst = 8192 (1 + productConst cfg A)`, fixed before the alphabet and the length; zero queries for `n = 0`. |
| `main:special-cases`, scalar diagonal monoids | `diagonalRootFamily_of_subsingleton`, `productSqrtBound_scalar` | Unconditional for scalar diagonal blocks (max-plus upper unitriangular products). |

Regressions: `Tropical/Block/TheoremChecks.lean` (sentinels of the first atom's
window and the window centre; one letter and one stream; more streams than letters;
the displayed step coefficient; the top class needs no higher family; the empty
word; two alphabets with one coefficient; width three unconditionally).

## Block upper triangular max-plus products: division closure and diagonal root families

Source: [MS1], `jg:division-closure`, and the
diagonal prerequisite of `main:block-product` for particular diagonal monoids.
Names in `MonoidProduct.BlockTriangular`. The general case (`jt:aperiodic`, through
`jt:jones` and `jg:auinger`) is reduced in the next section to two inputs; `jg:auinger` is
proved in the Auinger section below and `JonesSqrtBound` in `Jones/LevelOne.lean`
(`jonesSqrtBound`), so the general case is proved (`hasRootFamily`, `productSqrtBound`).

| Manuscript component | Lean declarations | Exact scope |
| --- | --- | --- |
| Division of monoids | `Divides`, `Divides.refl`, `Divides.of_injective`, `Divides.of_surjective`, `Divides.trans` | Homomorphic image of a submonoid. |
| `jg:division-closure` | `DiagonalRootFamily.comap`, `submonoid`, `ofMulEquiv`, `map`, `of_divides`, `prod`, `pi`, `mono`, `self`, `of_self` | Clean duals with explicit coefficients: `A` (injective), `2A` (surjective, divisors, relabelling by `of_self`), `2 (A + B)`, `2 ∑ᵢ Aᵢ` (finite products). |
| The class of monoids with a square-root bound | `HasRootFamily`, `hasRootFamily_iff`, `HasRootFamily.of_subsingleton`, `comap`, `submonoid`, `ofMulEquiv`, `map`, `of_divides`, `prod`, `pi`, `of_divides_pi` | Closed under division and finite direct products. |
| Base monoids with proved square-root duals | `diagonalRootFamily_comm`, `diagonalRootFamily_rees`, `diagonalRootFamily_but`, `exists_diagonalRootFamily_dyck`, `hasRootFamily_comm`, `hasRootFamily_rees`, `hasRootFamily_but`, `hasRootFamily_dyck` | Commutative aperiodic (`16 √|M|`), `Rees1 P` (`2 (8 z(P) c + 48)`), `UT_k(𝔹)` (`8 √(k choose 2)`), `Mₖ` (`2^(c (k+1)^3)`, one `c` for all `k`). |
| The diagonal family from the blocks; the block theorem for these diagonal monoids | `diagonalRootFamily_diag`, `hasRootFamily_diag`, `productSqrtBound_of_hasRootFamily`, `productSqrtBound_of_blocks`, `productSqrtBound_of_divides`, `productSqrtBound_of_comm`, `boolDiagConfig`, `productSqrtBound_boolDiag`, `utriSubmonoid`, `utriHom`, `isAperiodic_utriSubmonoid`, `productSqrtBound_of_le_utri`, `utriConfig`, `productSqrtBound_utriConfig`, `dyckBoolHom`, `dyckBoolHom_injective`, `partialTranslations`, `productSqrtBound_of_embeds_dyck`, `dyckConfig`, `productSqrtBound_dyckConfig` | Unconditional for commutative blocks, diagonal entries `0`/`-∞`, unitriangular Boolean blocks, and blocks embedding in some `Mₖ` (faithful Boolean representation on heights `0, …, k`). |

Regressions: `Tropical/Block/RootClosureChecks.lean` (`A₂¹` and `B₂¹`; a direct
product of one monoid of each kind; the empty product with coefficient `0`; the
Boolean partial translations divide `Mₖ`; three Boolean diagonal entries; `M₁`;
two unitriangular blocks; a configuration with a partial-translation block and a
unitriangular block).

## Block upper triangular max-plus products: the reduction to Jones and Auinger

Source: [MS1], the last paragraph of the proof
of `jt:jones`, `jg:auinger`, and `jt:aperiodic`. Names in
`MonoidProduct.BlockTriangular`. Two inputs appear as named propositions:
`JonesSqrtBound` (a square-root family on the hook–identity alphabet of every Jones
monoid, the quantum part of `jt:jones`), which is reduced to the rank-loss input
`JonesRankLoss` (see "Link patterns and the rank ladder of `jt:jones`"), and
`AuingerGeneration` (`jg:auinger`), proved as `Jones.Auinger.auingerGeneration` in the
Auinger section below. The algebra used is in the previous Jones section.

| Manuscript component | Lean declarations | Exact scope |
| --- | --- | --- |
| Arbitrary letters by fixed-length words (proof of `jt:jones`) | `RootFamilyOn`, `DiagonalRootFamily.rootFamilyOn`, `DiagonalRootFamily.of_words`, `HasRootFamily.of_words` | A family on one fixed alphabet gives the diagonal family, coefficient `2 A √c` for words of length `c`; each virtual position reads one original record. |
| `jt:jones`, arbitrary letters from hook–identity letters | `JonesHookRootFamily`, `exists_diagonalRootFamily_jones_of_hook`, `hasRootFamily_jones_iff`, `hasRootFamily_jones_of_le_two` | Coefficient `2 A √c`, `c` the common hook-word length; unconditional for `n ≤ 2` (and for `n = 3` by `RankLadder.hasRootFamily_jones_three`, see "Link patterns and the rank ladder"). |
| `jg:auinger` | `AuingerGeneration`, `isAperiodicMonoid_of_divides_jones`, `auingerGeneration_iff` | Division form for the concrete Jones monoids. The easy inclusion (divisors of finite products of Jones monoids are aperiodic) is proved here; the statement itself is `auingerGeneration` (Auinger section below). |
| `jt:aperiodic` (upper bound) and the block theorem | `JonesSqrtBound`, `hasRootFamily_of_auinger`, `hasRootFamily_of_auinger_jones`, `productSqrtBound_of_auinger_jones` | Conditional on `AuingerGeneration` and `JonesSqrtBound`: every finite aperiodic monoid has a diagonal family, and `ProductSqrtBound cfg` holds for every configuration. |
| The unconditional endpoints | `jonesSqrtBound`, `hasRootFamily`, `productSqrtBound` (`Jones/LevelOne.lean`) | No hypothesis: `JonesSqrtBound` from the rank-loss input (`LevelOne.rankLossInput`), then `cor:aperiodic` and the block theorem with `auingerGeneration`. |

Regressions: `Tropical/Block/RootJonesChecks.lean` (`J_0`, `J_1`, `J_2`; the
hook–identity family of `J_2`; a product of Jones monoids of widths `3` and `5` is
aperiodic; words of length zero).

## Block upper triangular max-plus products: Krohn–Rhodes and Auinger's theorem

Source: [MS1], `jg:auinger` (cited there from
Auinger, whose proof combines the Krohn–Rhodes theorem with a Jones-specific
construction). Names in `MonoidProduct.KrohnRhodes` and `MonoidProduct.BlockTriangular`.
The Jones-specific step appears as the named proposition `ResetCascadeJones`; it is
proved as `Jones.Auinger.resetCascadeJones` in the Auinger section below.

| Component | Lean declarations | Exact scope |
| --- | --- | --- |
| Division of transformation monoids | `Covers`, `Covers.refl`, `Covers.mono`, `Covers.trans`, `Covers.closure`, `Covers.divides` | Explicit invariant code set and decoding; covering generators suffices; a cover gives `Divides` of the monoids. |
| Iterated wreath products of the reset monoid `U₂` | `IsCascadeMap`, `cascade`, `resetCascade`, `finite_cascade`, `isAperiodicMonoid_cascade`, `CascadeCovered`, `cascadeCovered_iff`, `CascadeCovered.of_covers`, `wreath`, `CascadeCovered.wreath` | Each bit kept or reset according to the old bits below it. |
| Decomposition of a finite aperiodic semigroup | `exists_decomposition` | Right simple, monogenic, or a proper right ideal union a proper subsemigroup. |
| Krohn–Rhodes theorem, aperiodic case | `actionMonoid`, `rightZero_of_rightSimple`, `cascadeCovered_rightZero`, `cascadeCovered_monogenic`, `covers_wreath`, `cascadeCovered_actionMonoid`, `krohnRhodes_aperiodic` | Every finite aperiodic monoid divides some `resetCascade n`. |
| `jg:auinger` | `ResetCascadeJones`, `auingerGeneration_iff_resetCascadeJones`, `resetCascade_one_cases`, `divides_resetCascade_one_jones`, `productSqrtBound_of_resetCascadeJones` | `AuingerGeneration ↔ ResetCascadeJones`; the one-bit cascade divides `J_3`. `ResetCascadeJones` is proved as `resetCascadeJones` (Auinger section below). |

Regressions: `KrohnRhodes/Checks.lean` (the empty cascade, a cascade's explicit
stabilisation exponent, a two-element right-zero semigroup, `UT_3(𝔹)`) and
`Tropical/Block/RootAuingerChecks.lean` (the one-bit cascade has three elements; `J_4`
divides a cascade).

## Auinger's theorem: rotation, reset wreath products, the marker embedding and the cascade induction

Source: K. Auinger, *Pseudovarieties generated by Brauer type monoids*, Forum
Mathematicum 26 (2014), 1–24, [DOI 10.1515/form.2011.146](https://doi.org/10.1515/form.2011.146).
Names in `MonoidProduct.Jones.Diagram`, `MonoidProduct.Jones.Labelled`,
`MonoidProduct.KrohnRhodes`, `MonoidProduct.BlockTriangular.Divides` and
`MonoidProduct.Jones.Auinger`. The wreath
step of Corollary 4.2(1) appears as the named propositions `RightWreathStep`
(Auinger's right-action form) and `WreathStep` (the left-action form). It is
proved from Lemma 4.1(1) and the marker embedding of Theorem 3.3(2) at frame
width 5 (the named proposition `CablingStep`). The marker embedding is proved,
so `CablingStep`, `AuingerGeneration` and `ResetCascadeJones` are theorems.

| Paper component | Lean declarations | Exact scope |
| --- | --- | --- |
| Section 2.1, the rotation involution of `J_n` | `halfTurn`, `Interlaced`, `noncrossing_iff_not_interlaced`, `interlaced_halfTurn_iff`, `rotate`, `rotate_mate`, `rotate_rotate`, `rotate_one`, `rotateRow`, `rotate_paired_iff`, `rotate_mul`, `StarMul (Diagram n)`, `rotateMulEquiv` | Rotation by a half turn: `upper i ↦ lower (rev i)`. It reverses products, so `J_n ≃* J_nᵐᵒᵖ`. It is distinct from the top-to-bottom reflection `Diagram.flip`. |
| Section 2.2, reset wreath products `S ≀ ([2], U₂)` | `Reset`, `Reset.act`, `Reset.actHom`, `resetMonoid`, `ResetWreath`, `RightResetWreath`, `rightResetWreathEquiv`, `ResetWreath.map`, `RightResetWreath.map`, `map_injective`, `map_surjective`, `ResetWreath.realize`, `ResetWreath.mrange_realize` | Auinger's right-action product, `(a,t)(b,u) = (y ↦ a y · b (t y), u ∘ t)`, is the opposite of the left-action product over `Sᵐᵒᵖ`. The left-action product is realized as `KrohnRhodes.wreath S resetMonoid`. Both are functorial in the coefficient monoid. |
| Section 3, labelled products `T Ⓛ J_m` and their multiplication along unique paths | `Path`, `Walk`, `walk_iff`, `Walk.unique`, `exists_walk`, `Walk.ne`, `Walk.reverse`, `Path.rel`, `Walk.map`, `Walk.contract`, `Walk.word`, `LabelledJones`, `rowLabel`, `ofDiagram`, `strings`, `glue`, `outer`, `edgeLabel`, `walk_outer_target`, `exists_walk_outer`, `productLabel`, `mul_label_eq_of_walk`, `rowMate_mul`, `mul_assoc'`, `one_mul'`, `mul_one'`, `frame`, `frame_surjective`, `labelledProduct` | Labels in a monoid with involution, stored at both endpoints of each string (`label (mate v) = star (label v)`) instead of choosing a standard orientation. A product label is the ordered word of the non-backtracking walk that forms the string in the stack, with backward strings read as involuted labels; closed internal components are discarded. Associativity holds because both bracketings contract the same walk of the three-factor stack. `frame` is a surjective homomorphism onto `J_m`, and `labelledProduct U = U.comap frame`. |
| Cascades as iterated reset wreath products (proof of Theorem 4.3) | `resetCascadeSuccEquiv`, `resetCascadeSuccEquiv_spec`, `card_resetCascade_succ`, `card_resetCascade_zero` | `resetCascade (k+1) ≃* ResetWreath (resetCascade k)`, splitting off the lowest bit. |
| Division adapters | `Divides.of_mulEquiv`, `Divides.op`, `Divides.unop`, `Divides.resetWreath`, `Divides.rightResetWreath`, `Divides.jones_op` | Division passes to opposites and to reset wreath products. A divisor of `J_n` has its opposite dividing `J_n`. |
| Lemma 4.1(1) and its proof, Figures 12–14 | `resetFrameA`, `resetFrameB`, `formI`, `formA`, `formB`, `formI_one`, `formI_mul_formI`, `formI_mul_formA`, `formI_mul_formB`, `formA_mul_formI`, `formA_mul_formA`, `formA_mul_formB`, `formB_mul_formI`, `formB_mul_formA`, `formB_mul_formB`, `Walk.stackDown`, `Walk.stackUp`, `Walk.stackTop`, `Walk.stackBottom`, `StackedString`, `mul_eq_of_stackedString`, `GadgetData`, `gadget`, `ungadget`, `gadget_injective`, `gadget_mul`, `gadgetHom`, `resetGadget`, `decode`, `gadgetDecode`, `gadgetDecode_surjective`, `resetGadgetDecode`, `resetGadgetDecode_surjective`, `resetFrames`, `resetGadget_le_labelledProduct`, `divides_rightResetWreath_resetFrames`, `divides_rightResetWreath_labelled` | The paper's left column is the upper row `U0, …, U4` and its right column the lower row `D0, …, D4`. The nine products of the three labelled forms hold in every monoid with involution, without commutativity or `a * star a = 1`; Figure 13 is `formA_mul_formB`. The parameters of the forms are recovered from the labelled diagram, so they form a monoid embedded in `T Ⓛ J₅` whose frames are `U₂(J₅) = {1, A, B}`. The decoder of Figure 14 is a surjective homomorphism onto `RightResetWreath T` that ignores the fourth parameter of the reset forms. Hence `RightResetWreath T` divides `T Ⓛ U₂(J₅)` and `T Ⓛ J₅`. |
| Theorem 3.3(2) at frame width 5 (statement) and Corollary 4.2(1) | `CablingStep`, `rightWreathStep_of_cablingStep`, `exists_divides_jones_of_cablingStep`, `resetCascadeJones_of_cablingStep`, `auingerGeneration_of_cablingStep` | `CablingStep` says that `J_n Ⓛ J₅`, with rotation as the involution of `J_n`, embeds in `J_((n+2)·5)` for `n > 0`. With coefficient functoriality and Lemma 4.1(1) it gives `RightWreathStep`, hence `AuingerGeneration`. It is proved below (`cablingStep`). |
| Section 3, p. 11: the marker strings of `J'ₙ ≤ J_(n+2)` | `padCol`, `padRow`, `padFin`, `padMate`, `pad`, `pad_mate_padFin`, `pad_mate_upper_zero`, `pad_mate_upper_last`, `pad_rowMate_padRow`, `pad_rowMate_inl_zero`, `pad_rowMate_inl_last`, `pad_rotate`, `pad_one`, `pad_mul`, `pad_injective`, `padHom` | `pad d` shifts the columns of `d` by one and adds vertical strings in the first and last columns. It is an injective homomorphism `J_n →* J_(n+2)` commuting with rotation. |
| Section 3, p. 11, Figures 7–8: the expansion `Φ`, for labels in any `J_w` | `blockEquiv`, `blockEquiv_lt_iff`, `cport`, `cport_injective`, `cableMate`, `cableMate_involutive`, `cableMate_ne`, `cableMate_noncrossing`, `cable`, `cable_mate_blockEquiv`, `fineCol`, `fineEndpoint`, `boundary_fineEndpoint`, `fineEndpoint_bijective`, `cable_rowMate` | Boundary vertex `v` of the frame becomes the block of vertices `v·w + j`, `j < w`. The partner of vertex `j` of block `v` is the mate of the upper endpoint `j` in the label of the string at `v`: an upper position `q` stays in block `v`, a lower position goes to vertex `q - w` of block `mate v`. Planarity is proved from the planarity of the frame and of the labels. No markers are added at this level. |
| Proposition 3.2 and its proof, (3.2)–(3.4), Figures 9–10 | `Path.append`, `Path.expand`, `Path.mapLabel`, `Walk.mapLabel`, `Diagram.rotate_rowMate`, `port`, `port_rotateRow`, `Path.cable`, `cable_one`, `cable_mul`, `cableHom` | The cable lemma `Path.cable`: a walk of a coarse graph whose strings carry labels in `J_w`, with `P (s a) = (P a).rotate`, reading the word `W`, expands vertex by vertex into fine paths from `port a c u` to `port a c (W.rowMate u)`. Middle blocks are read in reverse by the second factor, and the partner block reads the rotated label, which covers backward traversal and the reversed final factor of the cup case (p. 15). The expansion of a walk needs no injectivity, replacing the paper's isomorphism `Δ ≅ Γ'`. Applied to the stack of the frames, it gives `cable (D * E) = cable D * cable E` by uniqueness of walks. |
| Lemma 3.1 and Theorem 3.3(2) | `LabelledJones.mapLabels`, `mapLabels_mul`, `labelMap`, `labelMap_injective`, `jonesCabling`, `jonesCabling_mate`, `jonesCabling_mate_marker`, `jonesCabling_injective` | `jonesCabling n m = cableHom ∘ labelMap padHom : J_n Ⓛ J_m →* J_((n+2)·m)` is Auinger's `Φ`. Vertex `0` of block `v` is joined to the last vertex of block `mate v` for every labelled diagram, so the frame is recovered even when every label has rank zero; the restrictions to the blocks of a string then recover its padded label. The embedding is injective for all `n` and `m`; the paper's hypotheses `n, m > 0` are not needed. |
| Theorem 4.3(2) and its consequences | `cablingStep`, `rightWreathStep`, `wreathStep`, `divides_resetCascade_jones`, `exists_divides_jones`, `resetCascadeJones`, `auingerGeneration`, `hasRootFamily_of_jonesSqrtBound`, `productSqrtBound_of_jonesSqrtBound` | Every finite aperiodic monoid divides a single Jones monoid, and the `k`-bit reset cascade divides `J_(width k)`. `AuingerGeneration` holds, so the block theorem for every configuration needs only `JonesSqrtBound`. |
| Corollary 4.2(1) for Jones monoids (statement) and the cascade induction of Theorem 4.3(2) | `RightWreathStep`, `WreathStep`, `wreathStep_of_rightWreathStep`, `width`, `width_pos`, `divides_resetCascade_width`, `exists_divides_jones_of_wreathStep`, `resetCascadeJones_of_wreathStep`, `auingerGeneration_of_wreathStep`, `auingerGeneration_of_rightWreathStep`, `auingerGeneration_of_cascadeStep` | Conditional on the wreath step: every `resetCascade k` divides `J_(width k)`, with widths `1, 3, 25, 135, 685, …`. Every finite aperiodic monoid divides a single Jones monoid, which gives `AuingerGeneration`. The right-action step implies the left-action one without assuming `S ≃* Sᵐᵒᵖ`. |

Regressions: `Jones/Auinger/ResetGadgetChecks.lean` (Figure 13 and its image under the
decoder of Figure 14; the arrowed strings of Figure 12; the fourth parameter is changed by
multiplication but ignored by the decoder; the reset frames are distinct; the one-bit cascade's
right reset wreath product divides `J₃ Ⓛ J₅`, and under `CablingStep` the two-bit cascade
divides `J₂₅`), `Jones/Auinger/GenerationChecks.lean` (the cabling without markers identifies
two rank-zero labellings of different frames of `J₂`, which the marker embedding separates; the
second marker; the block restriction read from the partner block is the rotated padded label;
the two- and three-bit cascades divide `J₂₅` and `J₁₃₅` unconditionally),
`Jones/Labelled/Checks.lean` (the two label expressions of Figure 6, `a x b*` and
`c y* e z`, in an arbitrary monoid with involution, and a discarded internal loop),
`Jones/RotationChecks.lean` (rotation exchanges the two adjacent hooks of
`J_3`, while reflection fixes them), `KrohnRhodes/ResetWreathChecks.lean` (the one-bit
and two-bit cascades have 3 and 27 elements; a non-idempotent two-bit map and its
lowest-bit split), and `Jones/Auinger/CascadeChecks.lean` (the first widths).
