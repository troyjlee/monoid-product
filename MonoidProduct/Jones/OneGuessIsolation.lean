/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.OneGuessWindow

/-!
# Fresh isolation of the source sampler: the mass of valid source labels

`square-root-products-and-optimization.tex`, proof of `js:one-guess` ("Fresh isolation and paid
physical access"): if `U_{t+1} ≤ W`, then for every designated set `C` of eligible level-`t`
sources holding at least half of them, a valid label displaying a source of `C` has raw
probability bounded below by a positive constant.

* `isolation_mass_ge`: after a stop at `2^i` with `2 s ≤ 128 · 2^i ≤ 2^19 s`, the fresh mask at
  block size `B'' = 128 · 2^i` uniquely selects a source `e ∈ C` while the thinned outgoing
  volume `U_{t+1}` is at most `W' = C_F (κ + W) / B''`, with probability at least
  `|C| / B'' (1 - s / B'') - 1 / C_F` (`SourceIsolation.goodMask_probability_lower`-type
  estimate, unconditional Markov loss).  On such a mask the public checks pass (the thinned
  base of `[lo, hi]` has at most `4 κ / B'' + 2 ≤ W'` addresses), the finder returns `e` with
  probability at least `3/4` (it is the only eligible event of the thinned sub-host, and
  `U_t ≤ U_{t+1} ≤ W'`), the span guard holds, and the successor search returns the next
  level-`t` event of the host (its outgoing span is part of `U_{t+1}` of the thinned sub-host,
  so it lies in the capped window), or nothing and `hi ≤ a + ⌊W'⌋` when `e` is the last one;
  the bridge search decides the bridge.  The resulting pair or END label is valid and displays
  `e`.
* `oneGuess_source_mass`: combining with the good stopping window
  (`OneGuessWindow.scale_window_ge`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.SourceSampling

open Finset QuantumQueryComplexity MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector ThresholdDetector SamplerBudget ScaleEstimation SourceIsolation
open DenseHost EligibleFinding RecordRecovery Lifting Transfer SamplerPurification
open scoped BigOperators

variable {k t : ℕ}

/-- The event "a valid label displaying a source of `C`". -/
noncomputable def showsIn (t : ℕ) {N : ℕ} (x : Node) (C : Finset Hull) (o : SLabel N)
    (w : Fin N → Option (Fin (k + 1))) : Bool :=
  svalid t x o w && (slabelPivot o).any fun e => decide (e ∈ C)

/-- The mass of an event under a bind is at least the probability of one first label times the
mass of its continuation. -/
private theorem mass_bind_ge {O R : Type} [Fintype O] [DecidableEq O] [Fintype R]
    [DecidableEq R] {N : ℕ} (P : Preparation (Fin N) (Option (Fin (k + 1))) O)
    (Q : O → Preparation (Fin N) (Option (Fin (k + 1))) R)
    (ev : R → (Fin N → Option (Fin (k + 1))) → Bool) (w : Fin N → Option (Fin (k + 1))) (o : O)
    {p q : ℝ} (hp : p ≤ P.prob w o) (hq : q ≤ eventMass (Q o) ev w) (hq0 : 0 ≤ q) :
    p * q ≤ eventMass (P.bind Q) ev w := by
  rw [DenseSampler.eventMass_bind]
  refine le_trans ?_ (Finset.single_le_sum (fun o' _ => mul_nonneg (P.prob_nonneg w o')
    (eventMass_nonneg _ ev w)) (Finset.mem_univ o))
  exact mul_le_mul hp hq hq0 (P.prob_nonneg w o)

/-- A relabelled preparation outputs `f o` with at least the probability of `o`. -/
private theorem relabel_prob_ge {O R : Type} [Fintype O] [DecidableEq O] [Fintype R]
    [DecidableEq R] {N : ℕ} (P : Preparation (Fin N) (Option (Fin (k + 1))) O) (f : O → R)
    (w : Fin N → Option (Fin (k + 1))) {o : O} {r : R} (h : f o = r) :
    P.prob w o ≤ (P.relabel f).prob w r := by
  rw [Preparation.relabel_prob]
  refine le_trans ?_ (Finset.single_le_sum (f := fun o' => if f o' = r then P.prob w o' else 0)
    (fun o' _ => ?_) (Finset.mem_univ o))
  · rw [ite_eq_left h]
  · split_ifs
    · exact P.prob_nonneg w o'
    · exact le_rfl

/-- A member of an interval family ends no later than its outgoing endpoint. -/
private theorem finish_le_outEnd {N : ℕ} (w : Fin N → Option (Fin (k + 1))) (q lo hi : ℕ)
    {e : Hull} (he : e ∈ intervalEvents w q lo hi) :
    e.finish ≤ Volumes.outEnd (intervalEvents w q lo hi) hi e := by
  refine (Finset.le_fold_min _).mpr ⟨(within_intervalEvents w q lo hi e he).2, ?_⟩
  intro g hg
  obtain ⟨hgS, hlt⟩ := Finset.mem_filter.mp hg
  exact ((intervalEvents_strictlyOrdered w q lo hi).2 e he g hgS hlt).le

/-- The outgoing span of an eligible level-`t` source is part of `U_{t+1}`. -/
private theorem outSpan_le_outVolume {N : ℕ} (w : Fin N → Option (Fin (k + 1))) (x : Node)
    {e : Hull} (he : e ∈ x.sources w t) :
    Volumes.outSpan (intervalEvents w t x.lo x.hi) x.hi e ≤ x.outVolume w (t + 1) := by
  calc Volumes.outSpan (intervalEvents w t x.lo x.hi) x.hi e
      ≤ Volumes.levelVolume (intervalEvents w t x.lo x.hi) x.hi x.eligible :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) he
    _ ≤ x.outVolume w (t + 1) :=
        Finset.single_le_sum (f := fun q => Volumes.levelVolume (intervalEvents w q x.lo x.hi)
          x.hi x.eligible) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ t)

/-- The bridge test decides the rank of `[a, c' + 1)` with probability at least
`1 - 5 (1/8)^4`. -/
private theorem bridgeTest_prob (L : Ladder k (t + 1)) {N : ℕ}
    (w : Fin N → Option (Fin (k + 1))) (a : ℕ) (f : Fin N × Fin N) :
    1 - 5 * (1 / 8 : ℝ) ^ (searchDepth + 3) ≤
      (bridgeTest L a f).prob w (decide ((win w a (f.2.val + 1)).rank ≤ pth k (t + 1))) := by
  have := levelFact (k := k) (t := t + 1) L.levelOK
  have hJ : f.2.val + 1 ≤ N := f.2.isLt
  unfold bridgeTest
  refine le_trans (QuotientSearch.findFirst_correct (L.blocks (t + 1) le_rfl) ⟨a, f.2.val + 1⟩
    hJ searchDepth w) (relabel_prob_ge _ _ w ?_)
  rcases hsp : QuotientSearch.firstSpec
      (letter := Diagram.rankProjection (n := k + 2) (k - 2 * (t + 1)) ∘
        Diagram.hookLetter (k + 2)) (⟨a, f.2.val + 1⟩ : QuotientSearch.Window) hJ w with _ | e'
  · have hz := (QuotientSearch.firstSpec_none _ hJ w).mp hsp
    rw [Ne, RankFinder.product_zero_iff] at hz
    simp [hz]
  · have hz : QuotientSearch.product (Diagram.rankProjection (n := k + 2) (k - 2 * (t + 1)) ∘
        Diagram.hookLetter (k + 2)) w ⟨a, f.2.val + 1⟩ = 0 := by
      by_contra hne
      rw [(QuotientSearch.firstSpec_none _ hJ w).mpr hne] at hsp
      simp at hsp
    rw [RankFinder.product_zero_iff] at hz
    simp [hz]

/-- **The successor search after a found source** `[a, a']`: with probability at least
`1 - 5 (1/8)^4` it returns a level-`t` event `[c, c']` with `a < c`, `a' < c'`, `c' ≤ hi` and no
level-`t` event in `[a + 1, c')`, or nothing when `hi ≤ a + m` and `[a + 1, hi + 1)` holds no
level-`t` event; the volume hypothesis `hvol` rules out a missed event in the capped window. -/
private theorem succ_bind_ge (L : Ladder k (t + 1)) {N : ℕ} (w : Fin N → Option (Fin (k + 1)))
    {hi a a' m : ℕ}
    (cont : Option (Fin N × Fin N) → Preparation (Fin N) (Option (Fin (k + 1))) (SLabel N))
    (ev : SLabel N → (Fin N → Option (Fin (k + 1))) → Bool) {q : ℝ} (hq : 0 ≤ q)
    (hhiN : hi < N) (ha : RMin t w a (a' + 1))
    (hvol : hi ≤ a + m ∨ ∃ c d, RMin t w c (d + 1) ∧ a < c ∧ d ≤ hi ∧ d ≤ a + m)
    (hsome : ∀ f : Fin N × Fin N, a < f.1.val → f.1.val ≤ f.2.val → f.2.val ≤ hi →
      a' < f.2.val → RMin t w f.1.val (f.2.val + 1) → pth k t < (win w (a + 1) f.2.val).rank →
      q ≤ eventMass (cont (some f)) ev w)
    (hnone : hi ≤ a + m → pth k t < (win w (a + 1) (hi + 1)).rank →
      q ≤ eventMass (cont none) ev w) :
    (1 - 5 * (1 / 8 : ℝ) ^ (searchDepth + 3)) * q ≤
      eventMass ((succSearch L hi a m).bind cont) ev w := by
  have ht : 2 * t + k % 2 ≤ k := by have := L.levelOK; omega
  have := levelFact ht
  have hJ : min (hi + 1) (a + m + 1) ≤ N := by omega
  unfold succSearch
  rw [dite_eq_left hhiN]
  have hF := QuotientSearch.findFirst_correct (L.blocks t (Nat.le_succ t))
    ⟨a + 1, min (hi + 1) (a + m + 1)⟩ hJ searchDepth w
  rcases hsp : QuotientSearch.firstSpec
      (letter := Diagram.rankProjection (n := k + 2) (k - 2 * t) ∘ Diagram.hookLetter (k + 2))
      (⟨a + 1, min (hi + 1) (a + m + 1)⟩ : QuotientSearch.Window) hJ w with _ | e'
  · rw [hsp] at hF
    have hz := (QuotientSearch.firstSpec_none _ hJ w).mp hsp
    rw [Ne, RankFinder.product_zero_iff] at hz
    have hham : hi ≤ a + m := by
      rcases hvol with h | ⟨c, d, hcd, hac, hdhi, hdam⟩
      · exact h
      · exact absurd ((RankFinder.rank_le_iff_contains _ w
          ⟨a + 1, min (hi + 1) (a + m + 1)⟩).mpr ⟨c, d + 1, hcd, by change a + 1 ≤ c; omega,
            by change d + 1 ≤ min (hi + 1) (a + m + 1); omega⟩) hz
    have hmin : min (hi + 1) (a + m + 1) = hi + 1 := by omega
    rw [hmin] at hz
    exact mass_bind_ge _ cont ev w none (hF.trans (relabel_prob_ge _ _ w rfl))
      (hnone hham (lt_of_not_ge hz)) hq
  · rw [hsp] at hF
    obtain ⟨hmin, hlo', hhi', hfirst⟩ := RankFinder.firstSpec_sound (Diagram.hookLetter (k + 2))
      _ hJ w e' hsp
    have h12 := hmin.1
    change a + 1 ≤ e'.1.val at hlo'
    change e'.2.val ≤ min (hi + 1) (a + m + 1) at hhi'
    have hf1 : e'.1.val < N := by omega
    have hf2 : e'.2.val - 1 < N := by omega
    have hg : (some e').bind (fun p : QuotientSearch.BoundaryPair N =>
        hullPair N ⟨p.1.val, p.2.val - 1⟩) = some (⟨e'.1.val, hf1⟩, ⟨e'.2.val - 1, hf2⟩) := by
      simp only [Option.bind_some, hullPair]
      rw [dite_eq_left ⟨hf1, hf2⟩]
    refine mass_bind_ge _ cont ev w _ (hF.trans (relabel_prob_ge _ _ w hg)) ?_ hq
    refine hsome _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) ?_ ?_ ?_
    · dsimp only
      by_contra hle
      have := RankFinder.RankMinimal.proper_rank_gt _ ha (c := e'.1.val) (d := e'.2.val)
        (by omega) h12.le (by omega) (Or.inl (by omega))
      exact absurd hmin.2.1 (not_le.mpr this)
    · dsimp only
      rw [Nat.sub_add_cancel (by omega)]
      exact hmin
    · dsimp only
      by_contra hr
      obtain ⟨c, d, hcd, hc, hd⟩ := (RankFinder.rank_le_iff_contains _ w
        ⟨a + 1, e'.2.val - 1⟩).mp (le_of_not_gt hr)
      change a + 1 ≤ c at hc
      change d ≤ e'.2.val - 1 at hd
      have hec := hfirst c d hcd (by change a + 1 ≤ c; omega)
        (by change d ≤ min (hi + 1) (a + m + 1); omega)
      have := RankFinder.RankMinimal.proper_rank_gt _ hmin (c := c) (d := d) hec hcd.1.le
        (by omega) (Or.inr (by omega))
      exact absurd hcd.2.1 (not_le.mpr this)

/-- **The label of the isolated source**: for a source `e ∈ C` of the host whose outgoing endpoint
is within the span cap `m` of its start, the label procedure returns a valid pair or END label
displaying `e` with probability at least `(1 - 5 (1/8)^4)^2`. -/
private theorem label_mass (L : Ladder k (t + 1)) {N : ℕ} (x : Node) (C : Finset Hull)
    (w : Fin N → Option (Fin (k + 1))) (m : ℕ) {e : Hull} (heR : e ∈ x.sources w t)
    (heC : e ∈ C) (hhiN : x.hi < N)
    (hend : Volumes.outEnd (intervalEvents w t x.lo x.hi) x.hi e ≤ e.start + m)
    (hs : e.start < N) (hf : e.finish < N) :
    (1 - 5 * (1 / 8 : ℝ) ^ (searchDepth + 3)) ^ 2 ≤
      eventMass (labelOf L x.lo x.hi m (some (⟨e.start, hs⟩, ⟨e.finish, hf⟩)))
        (showsIn t x C) w := by
  have ht : 2 * t + k % 2 ≤ k := by have := L.levelOK; omega
  have heI : e ∈ intervalEvents w t x.lo x.hi := (Finset.mem_filter.mp heR).1
  have heE : e.start ∈ x.eligible := (Finset.mem_filter.mp heR).2
  have hwin := within_intervalEvents w t x.lo x.hi e heI
  have hval := intervalEvents_valid w t x.lo x.hi e heI
  have hfin := finish_le_outEnd w t x.lo x.hi heI
  have hRe : RMin t w e.start (e.finish + 1) :=
    (mem_jonesEvents_iff_rankMinimal w ht e.start e.finish).mp (Volumes.window_subset _ _ _ heI)
  have hρ0 : (0 : ℝ) ≤ 1 - 5 * (1 / 8 : ℝ) ^ (searchDepth + 3) := by
    unfold searchDepth
    norm_num
  have hρ1 : 1 - 5 * (1 / 8 : ℝ) ^ (searchDepth + 3) ≤ 1 := by
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (searchDepth + 3)
    linarith
  have hvol : x.hi ≤ e.start + m ∨
      ∃ c d, RMin t w c (d + 1) ∧ e.start < c ∧ d ≤ x.hi ∧ d ≤ e.start + m := by
    have h := (Finset.fold_min_lt (e.start + m + 1)).mp
      (show Volumes.outEnd (intervalEvents w t x.lo x.hi) x.hi e < e.start + m + 1 by omega)
    rcases h with h | ⟨g, hg, hgf⟩
    · left
      omega
    · right
      obtain ⟨hgI, hlt⟩ := Finset.mem_filter.mp hg
      exact ⟨g.start, g.finish, (mem_jonesEvents_iff_rankMinimal w ht g.start g.finish).mp
        (Volumes.window_subset _ _ _ hgI), hlt, (within_intervalEvents w t x.lo x.hi g hgI).2,
        by omega⟩
  rw [labelOf, ite_eq_left ⟨hwin.1, hval, hwin.2, by dsimp only; omega⟩, sq]
  refine succ_bind_ge L w _ (showsIn t x C) hρ0 hhiN hRe hvol ?_ ?_
  · intro f hf1 hf12 hf2 hef hfR hcons
    dsimp only
    refine le_trans (bridgeTest_prob L w e.start f) (le_trans (relabel_prob_ge _ _ w rfl)
      (DenseSampler.prob_le_eventMass _ _ w _ ?_))
    simp only [showsIn, svalid, slabelPivot, Option.any_some, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨?_, heC⟩
    unfold pairValid
    simp only [decide_eq_true_eq]
    exact ⟨⟨hwin.1, hval, hef, hf1, hf12, hf2, heE⟩, hRe, hfR, hcons, trivial⟩
  · intro hham hrank
    dsimp only
    rw [ite_eq_left hham, DenseSampler.eventMass_pure, ite_eq_left ?_]
    · exact hρ1
    simp only [showsIn, svalid, slabelPivot, Option.any_some, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨?_, heC⟩
    unfold endValid
    simp only [decide_eq_true_eq]
    exact ⟨⟨hwin.1, hval, hwin.2, hhiN, heE⟩, hRe, hrank⟩

/-- An average over masks is at least `c` times the probability of a uniquely isolated source of
`C` with volume at most `W`, whenever the averaged quantity is nonnegative and at least `c` on
such masks (`SourceIsolation.goodMask_probability_lower`, with the volume of the mask in place
of a source weight). -/
private theorem iso_average_ge {P : Finset ℕ} {B : ℕ} (R C : Finset Hull) (hB : 0 < B)
    (vol f : Mask P B → ℝ) {V W c : ℝ}
    (hRP : ∀ e ∈ R, e.start ∈ P) (hCR : C ⊆ R)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f)
    (hvol0 : ∀ σ, 0 ≤ vol σ) (hvol : stratifiedAverage vol ≤ V / B) (hW : 0 < W) (hc : 0 ≤ c)
    (hf0 : ∀ σ, 0 ≤ f σ)
    (hf : ∀ σ, ∀ e ∈ C, selectedSources R hB σ = {e} → vol σ ≤ W → c ≤ f σ) :
    c * (((C.card : ℝ) / B) * (1 - (R.card : ℝ) / B) - V / B / W) ≤ stratifiedAverage f := by
  classical
  have hstarts : starts R ⊆ P := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    exact hRP e he
  have hi := isolation_probability_lower (R := starts R) (C := starts C) hB hstarts
    (Finset.image_subset_image hCR)
  rw [starts_card hinj, starts_card (fun e he f hf => hinj e (hCR he) f (hCR hf))] at hi
  have hp := stratifiedAverage_mono (fun σ : Mask P B => show
      c * ((if IsolatesIn hB σ (starts R) (starts C) then (1 : ℝ) else 0) -
        (1 / W) * vol σ) ≤ f σ from by
    have hv0 : 0 ≤ (1 / W) * vol σ := mul_nonneg (by positivity) (hvol0 σ)
    have hf0σ := hf0 σ
    by_cases hiso : IsolatesIn hB σ (starts R) (starts C)
    · rw [ite_eq_left hiso]
      obtain ⟨e, he, hsel⟩ := (selectedSources_singleton_iff R C hB σ hCR hinj).mpr hiso
      by_cases hv : vol σ ≤ W
      · have hcf := hf σ e he hsel hv
        nlinarith
      · have hd : 1 ≤ (1 / W) * vol σ := by
          rw [one_div_mul_eq_div]
          exact (one_le_div hW).mpr (le_of_not_ge hv)
        nlinarith
    · rw [ite_eq_right hiso]
      nlinarith)
  rw [stratifiedAverage_mul, stratifiedAverage_sub, stratifiedAverage_mul] at hp
  have h1 : (1 / W) * stratifiedAverage vol ≤ V / B / W := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hvol hW.le
  have h2 : ((C.card : ℝ) / B) * (1 - (R.card : ℝ) / B) - V / B / W ≤
      stratifiedAverage (fun σ : Mask P B =>
        if IsolatesIn hB σ (starts R) (starts C) then (1 : ℝ) else 0) -
        (1 / W) * stratifiedAverage vol := by linarith
  exact (mul_le_mul_of_nonneg_left h2 hc).trans hp

/-- The isolation allowance with the block size as one cast. -/
private theorem isoAllow_eq (κ W i : ℕ) :
    isoAllow κ W i = allowance κ W / ((isoFactor * 2 ^ i : ℕ) : ℝ) := by
  unfold isoAllow
  push_cast
  rfl

/-- The sources of a sub-host are at most its base addresses. -/
private theorem sourceCount_le_baseCard {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    {lo hi : ℕ} {E : Finset ℕ} (hE : E ⊆ pieceBase hB σ lo hi)
    (w : Fin N → Option (Fin (k + 1))) :
    sourceCount t (subHost hB σ lo hi E) w ≤ baseCard hB σ lo hi := by
  unfold sourceCount
  refine Finset.card_le_card_of_injOn Hull.start
    (fun e he => hE (Finset.mem_filter.mp he).2) ?_
  intro e he f hf hef
  exact sources_start_inj w t (subHost hB σ lo hi E) e he f hf hef

/-- **Paid physical access on a good mask**: when the fresh isolation mask selects exactly one
source `e ∈ C` and the thinned outgoing volume `U_{t+1}` is at most `W'`, the public checks
pass, the finder returns `e` with probability at least `3/4`, and the label procedure then
returns a valid label displaying `e` with probability at least `(1 - 5 (1/8)^4)^2`. -/
private theorem good_mask_mass (D : NodeDuals k t) (L : Ladder k (t + 1)) {N B : ℕ}
    (hB : 0 < B) (σ : Mask (denseBase N) B) {lo hi : ℕ} {E : Finset ℕ} (hlh : lo ≤ hi)
    (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi) (W i : ℕ)
    (w : Fin N → Option (Fin (k + 1))) (C : Finset Hull)
    (hcap : isoFactor * 2 ^ i ≤ 2 ^ 19 * baseCard hB σ lo hi)
    (τ : Mask (fullBase N hB σ) (isoFactor * 2 ^ i)) (e : Hull) (heC : e ∈ C)
    (hsel : selectedSources ((subHost hB σ lo hi E).sources w t) (isoBlock_pos i) τ = {e})
    (hv : sourceVolume (t + 1) (thinHost hB σ lo hi E (isoBlock_pos i) τ) w ≤
      isoAllow (baseCard hB σ lo hi) W i) :
    3 / 4 * (1 - 5 * (1 / 8 : ℝ) ^ (searchDepth + 3)) ^ 2 ≤
      eventMass (isoBranch D L hB σ lo hi E W i τ) (showsIn t (subHost hB σ lo hi E) C) w := by
  have heSel : e ∈ selectedSources ((subHost hB σ lo hi E).sources w t) (isoBlock_pos i) τ := by
    rw [hsel]
    exact Finset.mem_singleton_self e
  have heR : e ∈ (subHost hB σ lo hi E).sources w t := (Finset.mem_filter.mp heSel).1
  have hecar : e.start ∈ selectedCarrier (fullBase N hB σ) (isoBlock_pos i) τ :=
    (Finset.mem_filter.mp heSel).2
  have heI : e ∈ intervalEvents w t lo hi := (Finset.mem_filter.mp heR).1
  have heE : e.start ∈ E := (Finset.mem_filter.mp heR).2
  have hwin := within_intervalEvents w t lo hi e heI
  have hval := intervalEvents_valid w t lo hi e heI
  have hsrc : (thinHost hB σ lo hi E (isoBlock_pos i) τ).sources w t = {e} :=
    (thinHost_sources hB σ (isoBlock_pos i) τ lo hi E w t).trans hsel
  have hethin : e ∈ (thinHost hB σ lo hi E (isoBlock_pos i) τ).sources w t := by
    rw [hsrc]
    exact Finset.mem_singleton_self e
  have hbase : e.start ∈ pieceBase hB σ lo hi := hE heE
  have hdense : e.start < N - 1 := Finset.mem_range.mp
    (selectedCarrier_subset (denseBase N) hB σ (pieceBase_subset hB σ lo hi hbase))
  have hN : hi < N := by omega
  have hs : e.start < N := by omega
  have hf : e.finish < N := by omega
  -- the public checks
  have hκ1 : 1 ≤ baseCard hB σ lo hi := Finset.card_pos.mpr ⟨_, hbase⟩
  have h1 : 1 ≤ (pieceBase (Nat.mul_pos hB (isoBlock_pos i)) (compMask hB σ (isoBlock_pos i) τ)
      lo hi).card := by
    rw [pieceBase_compMask]
    exact Finset.card_pos.mpr ⟨e.start, Finset.mem_inter.mpr ⟨hbase, hecar⟩⟩
  have h2 : ((pieceBase (Nat.mul_pos hB (isoBlock_pos i)) (compMask hB σ (isoBlock_pos i) τ)
      lo (hi + 1)).card : ℝ) ≤ isoAllow (baseCard hB σ lo hi) W i := by
    have hcard := pieceBase_card_le (Nat.mul_pos hB (isoBlock_pos i))
      (compMask hB σ (isoBlock_pos i) τ) lo (hi + 1)
    have hlen : hi - lo < B * (baseCard hB σ lo hi + 2) := length_lt_pieceBase hB σ hhi
    have hdiv : (hi + 1 - lo) / (B * (isoFactor * 2 ^ i)) ≤
        (baseCard hB σ lo hi + 2) / (isoFactor * 2 ^ i) :=
      calc (hi + 1 - lo) / (B * (isoFactor * 2 ^ i))
          ≤ (B * (baseCard hB σ lo hi + 2)) / (B * (isoFactor * 2 ^ i)) :=
            Nat.div_le_div_right (by omega)
        _ = _ := Nat.mul_div_mul_left _ _ hB
    have hnat : (pieceBase (Nat.mul_pos hB (isoBlock_pos i)) (compMask hB σ (isoBlock_pos i) τ)
        lo (hi + 1)).card * (isoFactor * 2 ^ i) ≤
        baseCard hB σ lo hi + 2 + 2 * (isoFactor * 2 ^ i) := by
      have hm1 := Nat.mul_le_mul_right (isoFactor * 2 ^ i)
        (hcard.trans (Nat.add_le_add_right hdiv 2))
      have hm2 := Nat.div_mul_le_self (baseCard hB σ lo hi + 2) (isoFactor * 2 ^ i)
      rw [add_mul] at hm1
      omega
    have hb : (0 : ℝ) < ((isoFactor * 2 ^ i : ℕ) : ℝ) := by exact_mod_cast isoBlock_pos i
    have hnatR : ((pieceBase (Nat.mul_pos hB (isoBlock_pos i))
        (compMask hB σ (isoBlock_pos i) τ) lo (hi + 1)).card : ℝ) *
        ((isoFactor * 2 ^ i : ℕ) : ℝ) ≤
        (baseCard hB σ lo hi : ℝ) + 2 + 2 * ((isoFactor * 2 ^ i : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hcapR : ((isoFactor * 2 ^ i : ℕ) : ℝ) ≤ 2 ^ 19 * (baseCard hB σ lo hi : ℝ) := by
      exact_mod_cast hcap
    have hκR : (1 : ℝ) ≤ baseCard hB σ lo hi := by exact_mod_cast hκ1
    have hWR : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    rw [isoAllow_eq, le_div_iff₀ hb]
    unfold allowance volFactor
    nlinarith
  -- the finder
  have hUt : sourceVolume t (thinHost hB σ lo hi E (isoBlock_pos i) τ) w ≤
      isoAllow (baseCard hB σ lo hi) W i :=
    (sourceVolume_le_succ w t _).trans hv
  have hsub := subFinder_correct D (ladderRestrict L (Nat.le_succ t)) (ε := finderErr)
    (by unfold finderErr; norm_num) (Nat.mul_pos hB (isoBlock_pos i))
    (compMask hB σ (isoBlock_pos i) τ) (isoAllow (baseCard hB σ lo hi) W i) w hlh hN
    (thinHost_eligible_subset hB σ (isoBlock_pos i) τ hE) hUt
  rw [extremePair_of_sources_eq false w t _ hsrc hs hf] at hsub
  -- the span cap
  have hspan := outSpan_le_outVolume w (thinHost hB σ lo hi E (isoBlock_pos i) τ) hethin
  change Volumes.outSpan (intervalEvents w t lo hi) hi e ≤ _ at hspan
  have hspanR : (Volumes.outSpan (intervalEvents w t lo hi) hi e : ℝ) ≤
      isoAllow (baseCard hB σ lo hi) W i :=
    le_trans (by unfold sourceVolume; exact_mod_cast hspan) hv
  have hm := Nat.le_floor hspanR
  have hend : Volumes.outEnd (intervalEvents w t lo hi) hi e ≤
      e.start + ⌊isoAllow (baseCard hB σ lo hi) W i⌋₊ := by
    unfold Volumes.outSpan at hm
    omega
  rw [isoBranch, ite_eq_left ⟨h1, h2⟩]
  have hlab := label_mass L (subHost hB σ lo hi E) C w ⌊isoAllow (baseCard hB σ lo hi) W i⌋₊
    heR heC hN hend hs hf
  have := mass_bind_ge _ (labelOf L lo hi ⌊isoAllow (baseCard hB σ lo hi) W i⌋₊)
    (showsIn t (subHost hB σ lo hi E) C) w _ hsub hlab (by positivity)
  have hfe : (1 : ℝ) - finderErr = 3 / 4 := by
    unfold finderErr
    norm_num
  rwa [hfe] at this

/-- **Fresh isolation after a good stop** returns a valid label displaying a source of `C`
with probability at least a positive constant. -/
theorem isolation_mass_ge (D : NodeDuals k t) (L : Ladder k (t + 1)) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
      (E : Finset ℕ), lo ≤ hi → hi ≤ N - 1 → E ⊆ pieceBase hB σ lo hi →
      ∀ (W i : ℕ) (w : Fin N → Option (Fin (k + 1))) (C : Finset Hull),
      sourceVolume (t + 1) (subHost hB σ lo hi E) w ≤ W →
      C ⊆ (subHost hB σ lo hi E).sources w t →
      sourceCount t (subHost hB σ lo hi E) w ≤ 2 * C.card →
      2 * sourceCount t (subHost hB σ lo hi E) w ≤ isoFactor * 2 ^ i →
      isoFactor * 2 ^ i ≤ 2 ^ 19 * sourceCount t (subHost hB σ lo hi E) w →
        c₂ ≤ eventMass (isolation D L hB σ lo hi E W i)
          (showsIn t (subHost hB σ lo hi E) C) w := by
  refine ⟨1 / 2 ^ 22 * (3 / 4 * (1 - 5 * (1 / 8 : ℝ) ^ (searchDepth + 3)) ^ 2),
    by unfold searchDepth; norm_num, ?_⟩
  intro N B hB σ lo hi E hlh hhi hE W i w C hU hCR hC hlo hhi19
  have hsκ := sourceCount_le_baseCard (t := t) hB σ hE w
  unfold sourceCount at hC hlo hhi19 hsκ
  set R := (subHost hB σ lo hi E).sources w t with hRdef
  have hinj := sources_start_inj w t (subHost hB σ lo hi E)
  have hRP : ∀ e ∈ R, e.start ∈ fullBase N hB σ :=
    fun e he => pieceBase_subset hB σ lo hi (hE (Finset.mem_filter.mp he).2)
  have hB'' := isoBlock_pos i
  have hs1 : 1 ≤ R.card := by
    rcases Nat.eq_zero_or_pos R.card with h | h
    · rw [h] at hhi19
      omega
    · exact h
  have hκ1 : 1 ≤ baseCard hB σ lo hi := hs1.trans hsκ
  have hb : (0 : ℝ) < ((isoFactor * 2 ^ i : ℕ) : ℝ) := by exact_mod_cast hB''
  have hiso := isoAllow_eq (baseCard hB σ lo hi) W i
  have hA : 0 < allowance (baseCard hB σ lo hi) W := by
    unfold allowance volFactor
    have : (1 : ℝ) ≤ baseCard hB σ lo hi := by exact_mod_cast hκ1
    positivity
  have hW' : 0 < isoAllow (baseCard hB σ lo hi) W i := by
    rw [hiso]
    positivity
  unfold isolation
  rw [afterMask_event]
  have key := iso_average_ge R C (isoBlock_pos i)
    (fun τ => sourceVolume (t + 1) (thinHost hB σ lo hi E (isoBlock_pos i) τ) w)
    (fun τ => eventMass (isoBranch D L hB σ lo hi E W i τ)
      (showsIn t (subHost hB σ lo hi E) C) w)
    (V := sourceVolume (t + 1) (subHost hB σ lo hi E) w)
    (W := isoAllow (baseCard hB σ lo hi) W i)
    (c := 3 / 4 * (1 - 5 * (1 / 8 : ℝ) ^ (searchDepth + 3)) ^ 2) hRP hCR hinj
    (fun τ => by
      unfold sourceVolume
      positivity)
    (thinHost_volume_average hB σ (isoBlock_pos i) lo hi
      (hE.trans (pieceBase_subset hB σ lo hi)) w (t + 1)).le
    hW' (by positivity) (fun τ => eventMass_nonneg _ _ _)
    (fun τ e he hsel hv => good_mask_mass D L hB σ hlh hhi hE W i w C (by omega) τ e he hsel hv)
  refine le_trans ?_ key
  have hCb : ((isoFactor * 2 ^ i : ℕ) : ℝ) ≤ 2 ^ 20 * (C.card : ℝ) := by
    have : isoFactor * 2 ^ i ≤ 2 ^ 20 * C.card := by omega
    exact_mod_cast this
  have hmb : 2 * (R.card : ℝ) ≤ ((isoFactor * 2 ^ i : ℕ) : ℝ) := by exact_mod_cast hlo
  have hVA : sourceVolume (t + 1) (subHost hB σ lo hi E) w * 2 ^ 24 ≤
      allowance (baseCard hB σ lo hi) W := by
    have hκ0 : (0 : ℝ) ≤ baseCard hB σ lo hi := Nat.cast_nonneg _
    unfold allowance volFactor
    nlinarith
  generalize ((isoFactor * 2 ^ i : ℕ) : ℝ) = b at hb hiso hCb hmb ⊢
  have hC' : 1 / 2 ^ 20 ≤ (C.card : ℝ) / b := by
    rw [div_le_div_iff₀ (by positivity) hb]
    linarith
  have hR' : 1 / 2 ≤ 1 - (R.card : ℝ) / b := by
    have h : (R.card : ℝ) / b ≤ 1 / 2 := by
      rw [div_le_iff₀ hb]
      linarith
    linarith
  have hV : sourceVolume (t + 1) (subHost hB σ lo hi E) w / b /
      isoAllow (baseCard hB σ lo hi) W i ≤ 1 / 2 ^ 24 := by
    rw [hiso, div_div_div_cancel_right₀ hb.ne', div_le_div_iff₀ hA (by positivity)]
    linarith
  have hprod : 1 / 2 ^ 20 * (1 / 2) ≤ (C.card : ℝ) / b * (1 - (R.card : ℝ) / b) :=
    mul_le_mul hC' hR' (by norm_num) (by positivity)
  have hfin : (1 : ℝ) / 2 ^ 22 ≤
      (C.card : ℝ) / b * (1 - (R.card : ℝ) / b) - sourceVolume (t + 1) (subHost hB σ lo hi E) w /
        b / isoAllow (baseCard hB σ lo hi) W i := by
    linarith
  rw [mul_comm (1 / 2 ^ 22 : ℝ)]
  exact mul_le_mul_of_nonneg_left hfin (by positivity)

/-- **`js:one-guess`, source mass**: when `U_{t+1} ≤ W`, a valid label displaying a source of
`C` (`s ≤ 2 |C|`, `s ≥ 1`) has probability at least a positive constant. -/
theorem oneGuess_source_mass (ht1 : 1 ≤ t) (D : NodeDuals k t) (L : Ladder k (t + 1)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
      (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi)
      (W : ℕ) (w : Fin N → Option (Fin (k + 1))) (C : Finset Hull),
      sourceVolume (t + 1) (subHost hB σ lo hi E) w ≤ W →
      C ⊆ (subHost hB σ lo hi E).sources w t →
      1 ≤ sourceCount t (subHost hB σ lo hi E) w →
      sourceCount t (subHost hB σ lo hi E) w ≤ 2 * C.card →
        c₁ ≤ eventMass (oneGuess D L ht1 hB σ lo hi E hlh hhi hE W)
          (showsIn t (subHost hB σ lo hi E) C) w := by
  obtain ⟨c₂, hc₂, hiso⟩ := isolation_mass_ge D L
  refine ⟨c₂ / 2, by positivity, ?_⟩
  intro N B hB σ lo hi E hlh hhi hE W w C hU hCR hs1 hsC
  have hsκ := sourceCount_le_baseCard (t := t) hB σ hE w
  have hrM := goodScale_add_le hsκ
  have hlt := goodScale_lt (sourceCount t (subHost hB σ lo hi E) w)
  have hle := goodScale_le (sourceCount t (subHost hB σ lo hi E) w)
  have hr1 : 1 ≤ goodScale (sourceCount t (subHost hB σ lo hi E) w) := Nat.le_add_left 1 _
  have hw := scale_window_ge ht1 D hB σ lo hi E hlh hhi hE W w hU hs1
  unfold prepEventMass at hw
  unfold oneGuess
  rw [DenseSampler.eventMass_bind]
  calc c₂ / 2 = c₂ * (1 / 2) := by ring
    _ ≤ c₂ * ∑ i, _ := mul_le_mul_of_nonneg_left hw hc₂.le
    _ = ∑ i, c₂ * _ := Finset.mul_sum _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hgood
      · rw [mul_comm c₂]
        apply mul_le_mul_of_nonneg_left _ (Preparation.prob_nonneg _ w i)
        rw [branch, ite_eq_right (by omega), ite_eq_left (by omega)]
        have hp1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) hgood.1
        have hp2 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : i.val ≤
          goodScale (sourceCount t (subHost hB σ lo hi E) w) + 11)
        rw [pow_add] at hp2
        refine hiso N B hB σ lo hi E hlh hhi hE W i.val w C hU hCR hsC ?_ ?_
        · unfold isoFactor
          omega
        · unfold isoFactor
          omega
      · rw [mul_zero]
        exact mul_nonneg (Preparation.prob_nonneg _ w i) (eventMass_nonneg _ _ w)

end MonoidProduct.Jones.SourceSampling
