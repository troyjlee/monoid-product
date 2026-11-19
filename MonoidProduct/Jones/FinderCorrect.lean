/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.FinderSteps

/-!
# Correctness of the capped eligible finder

`square-root-products-and-optimization.tex`, proof of `jf:eligible-finder`: "The canonical
answer is correct with any chosen fixed small error when `U_t ≤ W`."

* `procs_correct`: at every level `q ≤ t` there is a constant `K` such that, on every word and
  every sub-host `[lo, hi]` with eligible starts in the thinned base and `U_q ≤ W`, the crossing
  list at a cut returns the eligible crossing events, and the finder returns the first (or last)
  eligible event, each with error at most `K 2^{-e}` at accuracy offset `e`.

The proof is by induction on the level, with the constants `K_0 = 1` and
`K_{q+1} = 2 (2 K_q + q + 1) + 2`, independent of the word, the host, the mask and `W`.

* Level `0`: no level-`0` event crosses a cut, so the empty crossing list is exact; the finder is
  the level-zero search with `e + 4` rounds, error `(1/6561)^(e+5) ≤ 2^{-e}`.
* The crossing list at level `q + 1`, error `(2 K_q + q + 1) 2^{-e}`: the crossing list of level
  `q` (`U_q ≤ U_{q+1} ≤ W`) and the last eligible level-`q` event of the left half (fresh fuel;
  restriction does not increase `U_q`) are each correct with error `K_q 2^{-e}`.  Their starts,
  at most `q + 1`, are eligible starts of `[lo, hi]`, so the truncation keeps all of them and the
  span guard keeps the events there (an eligible event is no longer than `U_{q+1} ≤ W`); each
  guarded search errs at most `5 (1/8)^(e+7)`, and the filtered answers are the crossing events
  (`crossing_succ`).
* The finder at level `q + 1` (`findRec_correct`, induction on the fuel for all offsets): a leaf
  has at most three eligible starts (spacing of the thinned base) and its answer is the extreme
  event at them (`sourcePairs_eq_biUnion`).  Otherwise the detector of the near half errs at most
  `(1/4)^(e+4)`: its count is positive exactly when the near half has an eligible event, and its
  volume is at most `W`.  On the correct answer the bisection identities
  (`extremePair_split_first`, `extremePair_split_last`) name the branch taken: the recursion into
  the near half at offset `e + 1`; or the crossing list (error `K_C 2^{-e}`, by the crossing part
  of the same level) and its extreme member; or the recursion into the far half.  With
  `K = 2 K_C + 2` the errors close: `(1/4)^(e+4) + K_C 2^{-e} + K 2^{-(e+1)} ≤ K 2^{-e}`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.EligibleFinding

open Finset MonoidProduct.FixedHeight.CarrierThinning MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector DenseHost RecordRecovery
open scoped BigOperators

variable {k t : ℕ}

/-! ### Error arithmetic -/

/-- `c a^(e + j) ≤ 2^{-e}` when `0 ≤ a ≤ 1/2` and `c a^j ≤ 1`. -/
private theorem small_le {a c : ℝ} (j e : ℕ) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2)
    (hcj : c * a ^ j ≤ 1) : c * a ^ (e + j) ≤ (1 / 2 : ℝ) ^ e := by
  have h1 : a ^ e ≤ (1 / 2 : ℝ) ^ e := pow_le_pow_left₀ ha0 ha e
  have h2 : 0 ≤ a ^ e := pow_nonneg ha0 e
  rw [pow_add]
  nlinarith [mul_le_mul_of_nonneg_right hcj h2]

/-- The level constants: `1` at level `0`; at level `q + 1`, twice the crossing constant
`2 K_q + q + 1` plus two. -/
private noncomputable def kc : ℕ → ℝ
  | 0 => 1
  | q + 1 => 2 * (2 * kc q + (q + 1)) + 2

private theorem kc_nonneg (q : ℕ) : 0 ≤ kc q := by
  induction q with
  | zero => simp [kc]
  | succ q ih => simp only [kc]; positivity

/-! ### Probability steps -/

section Prob

variable {I S R : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype R]
  [DecidableEq R]

/-- A Boolean answer is `YES` with the complementary probability of `NO`. -/
private theorem prob_some_unit (P : Preparation I S (Option Unit)) (x : I → S) :
    P.prob x (some ()) = 1 - P.prob x none := by
  have h := P.sum_prob x
  rw [Fintype.sum_option] at h
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h
  linarith

/-- A detector followed by a branch: when the detector errs with probability at most `ε` on the
correct side of `near`, and the branch taken on the correct answer errs at most `δ`. -/
private theorem det_bind (P : Preparation I S (Option Unit)) (Q : Option Unit → Preparation I S R)
    (x : I → S) (r : R) (near : Prop) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hno : near → P.prob x none ≤ ε) (hyes : ¬ near → P.prob x (some ()) ≤ ε)
    (h1 : near → 1 - δ ≤ (Q (some ())).prob x r) (h2 : ¬ near → 1 - δ ≤ (Q none).prob x r) :
    1 - ε - δ ≤ (P.bind Q).prob x r := by
  by_cases h : near
  · refine ColoredInversion.bind_correct_of_label P Q x (some ()) r hδ ?_ (h1 h)
    rw [prob_some_unit]
    linarith [hno h]
  · refine ColoredInversion.bind_correct_of_label P Q x none r hδ ?_ (h2 h)
    have := prob_some_unit P x
    linarith [hyes h]

end Prob

/-! ### Starts of eligible events -/

/-- A member of `pick` lies in the set. -/
private theorem pick_mem {N : ℕ} {last : Bool} {s : Finset (Fin N × Fin N)} {p : Fin N × Fin N}
    (hp : p ∈ (pick last s).toFinset) : p ∈ s := by
  unfold pick at hp
  split_ifs at hp with h h'
  · rw [Option.mem_toFinset, Option.mem_def, Option.some_inj] at hp
    subst hp
    exact (s.exists_max_image (fun p => p.1) h).choose_spec.1
  · rw [Option.mem_toFinset, Option.mem_def, Option.some_inj] at hp
    subst hp
    exact (s.exists_min_image (fun p => p.1) h).choose_spec.1
  · simp at hp

section Host

variable {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (w : Fin N → Option (Fin (k + 1)))

/-- An eligible event starts at an eligible start of the host. -/
private theorem start_mem (q lo hi : ℕ) (hhi : hi < N) (E : Finset ℕ) {p : Fin N × Fin N}
    (hp : p ∈ sourcePairs w q (subHost hB σ lo hi E)) :
    p.1.val ∈ E ∧ lo ≤ p.1.val ∧ p.1.val ≤ hi := by
  rw [sourcePairs_eq_biUnion hB σ w q lo hi hhi E] at hp
  obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
  rw [Option.mem_toFinset, Option.mem_def, eventAtPair_eq_some_iff] at hpa
  simp only [mem_filter, mem_univ, true_and] at ha
  rw [hpa.1]
  exact ha

/-- Only the starts below `hi` count. -/
private theorem count_filter {q : ℕ} (hq : 1 ≤ q) (lo hi : ℕ) (E : Finset ℕ) :
    sourceCount q (subHost hB σ lo hi (E.filter fun z => z < hi)) w =
      sourceCount q (subHost hB σ lo hi E) w := by
  unfold sourceCount
  rw [sources_filter_lt hB σ w hq lo hi E]

/-- The half has an eligible event exactly when the detector's count is positive. -/
private theorem near_iff {q : ℕ} (hq : 1 ≤ q) (lo hi : ℕ) (hhi : hi < N) (E : Finset ℕ) :
    (sourcePairs w q (subHost hB σ lo hi E)).Nonempty ↔
      0 < sourceCount q (subHost hB σ lo hi (E.filter fun z => z < hi)) w := by
  rw [count_filter hB σ w hq]
  exact sourcePairs_nonempty_iff w q _ hhi

/-- A host of at most `B` letters has at most three eligible starts in the thinned base. -/
private theorem startsIn_card_le (lo hi : ℕ) (E : Finset ℕ) (hlen : hi + 1 - lo ≤ B)
    (hE : E ⊆ (denseThin N hB σ).base) : (startsIn (N := N) lo hi E).card ≤ 3 := by
  have hsub : (startsIn (N := N) lo hi E).map Fin.valEmbedding ⊆
      (denseThin N hB σ).base.filter fun z => lo ≤ z ∧ z ≤ hi := by
    intro z hz
    simp only [mem_map, startsIn, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hz
    obtain ⟨a, ⟨haE, hla, hah⟩, rfl⟩ := hz
    exact mem_filter.mpr ⟨hE haE, hla, hah⟩
  have h := (card_le_card hsub).trans (base_window_card_le hB σ lo hi)
  rw [card_map] at h
  have h1 : (hi + 1 - lo) / B ≤ 1 := Nat.div_le_of_le_mul (by omega)
  omega

/-! ### Leaves -/

/-- **A leaf is correct**: on a host of at most `B` letters, the events at the (at most three)
eligible starts are found within the span guard, and their extreme one is the answer. -/
private theorem leaf_correct (L : Ladder k t) (W : ℝ) (q : ℕ) (hq1 : 1 ≤ q) (hqt : q ≤ t)
    (last : Bool) (lo hi : ℕ) (E : Finset ℕ) (e : ℕ) (hhi : hi < N) (hlen : hi + 1 - lo ≤ B)
    (hE : E ⊆ (denseThin N hB σ).base) (hvol : sourceVolume q (subHost hB σ lo hi E) w ≤ W) :
    1 - (1 / 2 : ℝ) ^ e ≤
      (leaf W L q hqt last lo hi E e).prob w (extremePair last w q (subHost hB σ lo hi E)) := by
  have hcard := startsIn_card_le hB σ lo hi E hlen hE
  have hε : (0 : ℝ) ≤ 5 * (1 / 8 : ℝ) ^ (rounds e + 3) := by positivity
  have hcol := collect_correct (fun a : Fin N => eventAt W L q hqt lo hi a.val (rounds e))
    (fun a : Fin N => eventAtPair w q lo hi a.val) (startsIn (N := N) lo hi E).toList hε w (by
      intro a ha
      have ha' : a ∈ startsIn (N := N) lo hi E := mem_toList.mp ha
      simp only [startsIn, mem_filter, mem_univ, true_and] at ha'
      refine eventAt_correct W L q hqt lo hi a.val (rounds e) w ha'.2.1 ha'.2.2 hhi ?_
      intro p hp
      exact Nat.le_floor ((eventAtPair_guard hB σ w hq1 lo hi ha'.1 hp).trans hvol))
  rw [toList_toFinset, length_toList] at hcol
  have hkey : extremePair last w q (subHost hB σ lo hi E) =
      pick last ((startsIn (N := N) lo hi E).biUnion
        fun a => (eventAtPair w q lo hi a.val).toFinset) := by
    unfold extremePair
    rw [sourcePairs_eq_biUnion hB σ w q lo hi hhi E]
    rfl
  rw [hkey]
  unfold leaf
  refine le_trans ?_ (QuotientSearch.relabel_prob_ge _ (pick last) w _)
  have h5 : 15 * (1 / 8 : ℝ) ^ (e + 7) ≤ (1 / 2 : ℝ) ^ e :=
    small_le 7 e (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((startsIn (N := N) lo hi E).card : ℝ) ≤ 3 := by exact_mod_cast hcard
  have hr : rounds e + 3 = e + 7 := rfl
  rw [hr] at hcol hε
  nlinarith

/-! ### Crossing lists -/

/-- **The crossing list of level `q + 1` is correct**, given the correctness of level `q`. -/
private theorem cross_succ_correct (D : NodeDuals k t) (L : Ladder k t) (W : ℝ) (q : ℕ)
    (hqt : q + 1 ≤ t) {Kq : ℝ} (hKq : 0 ≤ Kq)
    (hc : ∀ (lo hi m : ℕ) (E : Finset ℕ) (e : ℕ), lo ≤ m → m < hi → hi < N →
        E ⊆ (denseThin N hB σ).base → sourceVolume q (subHost hB σ lo hi E) w ≤ W →
          1 - Kq * (1 / 2 : ℝ) ^ e ≤
            ((procs D hB σ W L q (Nat.le_of_succ_le hqt)).cross lo hi m E e).prob w
              (crossingPairs w q (subHost hB σ lo hi E) m))
    (hf : ∀ (last : Bool) (fuel lo hi : ℕ) (E : Finset ℕ) (e : ℕ), lo ≤ hi → hi < N →
        hi + 1 - lo ≤ 2 ^ fuel → E ⊆ (denseThin N hB σ).base →
        sourceVolume q (subHost hB σ lo hi E) w ≤ W →
          1 - Kq * (1 / 2 : ℝ) ^ e ≤
            ((procs D hB σ W L q (Nat.le_of_succ_le hqt)).find last fuel lo hi E e).prob w
              (extremePair last w q (subHost hB σ lo hi E)))
    (lo hi m : ℕ) (E : Finset ℕ) (e : ℕ) (hlm : lo ≤ m) (hmh : m < hi) (hhi : hi < N)
    (hE : E ⊆ (denseThin N hB σ).base) (hvol : sourceVolume (q + 1) (subHost hB σ lo hi E) w ≤ W) :
    1 - (2 * Kq + (q + 1)) * (1 / 2 : ℝ) ^ e ≤
      ((procs D hB σ W L (q + 1) hqt).cross lo hi m E e).prob w
        (crossingPairs w (q + 1) (subHost hB σ lo hi E) m) := by
  have hvolq : sourceVolume q (subHost hB σ lo hi E) w ≤ W :=
    (sourceVolume_le_succ w q _).trans hvol
  have hLE : leftElig E lo m ⊆ E := filter_subset _ _
  have hvolL : sourceVolume q (subHost hB σ lo m (leftElig E lo m)) w ≤ W :=
    (sourceVolume_subHost_le hB σ w q le_rfl hmh.le hLE).trans hvolq
  have hfuel : m + 1 - lo ≤ 2 ^ topFuel N := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
    unfold topFuel
    omega
  have hc' := hc lo hi m E e hlm hmh hhi hE hvolq
  have hf' := hf true (topFuel N) lo m (leftElig E lo m) e hlm (by omega) hfuel (hLE.trans hE)
    hvolL
  set CS := crossingPairs w q (subHost hB σ lo hi E) m with hCS
  set LP := extremePair true w q (subHost hB σ lo m (leftElig E lo m)) with hLP
  set S := CS.image Prod.fst ∪ LP.toFinset.image Prod.fst with hS
  have hScard : S.card ≤ q + 1 := by
    have h1 : LP.toFinset.card ≤ 1 := by cases LP <;> simp
    calc S.card ≤ (CS.image Prod.fst).card + (LP.toFinset.image Prod.fst).card :=
          card_union_le _ _
      _ ≤ CS.card + LP.toFinset.card := add_le_add card_image_le card_image_le
      _ ≤ q + 1 := add_le_add (crossingPairs_card_le w q _ m) h1
  have hmemS : ∀ a ∈ S, a.val ∈ E ∧ lo ≤ a.val ∧ a.val ≤ hi := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
      exact start_mem hB σ w q lo hi hhi E (mem_filter.mp hp).1
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
      have h := start_mem hB σ w q lo m (by omega) (leftElig E lo m) (pick_mem hp)
      simp only [leftElig, mem_filter] at h
      exact ⟨h.1.1, h.2.1, by omega⟩
  have hε : (0 : ℝ) ≤ 5 * (1 / 8 : ℝ) ^ (rounds e + 3) := by positivity
  have hcol := collect_correct
    (fun a : Fin N => eventAt W L (q + 1) hqt lo hi a.val (rounds e))
    (fun a : Fin N => eventAtPair w (q + 1) lo hi a.val) S.toList hε w (by
      intro a ha
      obtain ⟨haE, hla, hah⟩ := hmemS a (mem_toList.mp ha)
      refine eventAt_correct W L (q + 1) hqt lo hi a.val (rounds e) w hla hah hhi ?_
      intro p hp
      exact Nat.le_floor ((eventAtPair_guard hB σ w (Nat.succ_pos q) lo hi haE hp).trans hvol))
  rw [toList_toFinset, length_toList] at hcol
  have htake : S.toList.take (q + 1) = S.toList :=
    List.take_of_length_le (by rw [length_toList]; exact hScard)
  have hkey : (S.biUnion fun a => (eventAtPair w (q + 1) lo hi a.val).toFinset).filter
      (fun p => p.1.val ∈ E ∧ p.1.val ≤ m ∧ m < p.2.val) =
        crossingPairs w (q + 1) (subHost hB σ lo hi E) m :=
    (crossing_succ hB σ w q hlm hmh hhi E).symm
  have h5 : (q + 1 : ℝ) * (5 * (1 / 8 : ℝ) ^ (rounds e + 3)) ≤ (q + 1) * (1 / 2 : ℝ) ^ e :=
    mul_le_mul_of_nonneg_left
      (small_le 7 e (by norm_num) (by norm_num) (by norm_num)) (by positivity)
  have hScard' : (S.card : ℝ) ≤ q + 1 := by exact_mod_cast hScard
  have hcol' : 1 - (q + 1) * (1 / 2 : ℝ) ^ e ≤
      ((collect (fun a : Fin N => eventAt W L (q + 1) hqt lo hi a.val (rounds e))
        (S.toList.take (q + 1))).relabel
          fun found => found.filter fun p => p.1.val ∈ E ∧ p.1.val ≤ m ∧ m < p.2.val).prob w
        (crossingPairs w (q + 1) (subHost hB σ lo hi E) m) := by
    rw [htake, ← hkey]
    refine le_trans ?_ (QuotientSearch.relabel_prob_ge _ _ w _)
    nlinarith
  dsimp only [procs]
  refine le_trans ?_ (ColoredInversion.bind_correct_of_label _ _ w CS _
    (δ := Kq * (1 / 2 : ℝ) ^ e + (q + 1) * (1 / 2 : ℝ) ^ e) (by positivity) hc' ?_)
  · linarith
  refine le_trans ?_ (ColoredInversion.bind_correct_of_label _ _ w LP _
    (δ := (q + 1) * (1 / 2 : ℝ) ^ e) (by positivity) hf' hcol')
  linarith

/-! ### Bisection -/

/-- **Bisection is correct** at a level `q ≥ 1`, for a crossing list with error `K_C 2^{-e}`: by
induction on the fuel, the error is at most `(2 K_C + 2) 2^{-e}`. -/
private theorem findRec_correct (D : NodeDuals k t) (L : Ladder k t) (W : ℝ) (q : ℕ)
    (hq1 : 1 ≤ q) (hqt : q ≤ t)
    (cross : ℕ → ℕ → ℕ → Finset ℕ → ℕ →
      Preparation (Fin N) (Option (Fin (k + 1))) (Finset (Fin N × Fin N)))
    {KC : ℝ} (hKC : 0 ≤ KC)
    (hcross : ∀ (lo hi m : ℕ) (E : Finset ℕ) (e : ℕ), lo ≤ m → m < hi → hi < N →
        E ⊆ (denseThin N hB σ).base → sourceVolume q (subHost hB σ lo hi E) w ≤ W →
          1 - KC * (1 / 2 : ℝ) ^ e ≤
            (cross lo hi m E e).prob w (crossingPairs w q (subHost hB σ lo hi E) m))
    (last : Bool) (fuel : ℕ) :
    ∀ (lo hi : ℕ) (E : Finset ℕ) (e : ℕ), lo ≤ hi → hi < N → hi + 1 - lo ≤ 2 ^ fuel →
      E ⊆ (denseThin N hB σ).base → sourceVolume q (subHost hB σ lo hi E) w ≤ W →
        1 - (2 * KC + 2) * (1 / 2 : ℝ) ^ e ≤
          (findRec D hB σ W L q hq1 hqt cross last fuel lo hi E e).prob w
            (extremePair last w q (subHost hB σ lo hi E)) := by
  have hleaf : ∀ (lo hi : ℕ) (E : Finset ℕ) (e : ℕ), hi < N → hi + 1 - lo ≤ B →
      E ⊆ (denseThin N hB σ).base → sourceVolume q (subHost hB σ lo hi E) w ≤ W →
        1 - (2 * KC + 2) * (1 / 2 : ℝ) ^ e ≤
          (leaf W L q hqt last lo hi E e).prob w (extremePair last w q (subHost hB σ lo hi E)) := by
    intro lo hi E e hhi hlen hE hvol
    have := leaf_correct hB σ w L W q hq1 hqt last lo hi E e hhi hlen hE hvol
    have : (1 / 2 : ℝ) ^ e ≤ (2 * KC + 2) * (1 / 2 : ℝ) ^ e := by
      have : 0 ≤ (1 / 2 : ℝ) ^ e := by positivity
      nlinarith
    linarith
  induction fuel with
  | zero =>
    intro lo hi E e hlh hhi hlen hE hvol
    exact hleaf lo hi E e hhi (by rw [pow_zero] at hlen; omega) hE hvol
  | succ f ih =>
    intro lo hi E e hlh hhi hlen hE hvol
    rw [findRec]
    have h4 : (1 / 4 : ℝ) ^ rounds e ≤ (1 / 2 : ℝ) ^ e := by
      have := small_le (c := 1) (a := 1 / 4) 4 e (by norm_num) (by norm_num) (by norm_num)
      simpa [rounds] using this
    have hx : (2 * KC + 2) * (1 / 2 : ℝ) ^ (e + 1) = (KC + 1) * (1 / 2 : ℝ) ^ e := by
      rw [pow_succ]; ring
    have hx0 : 0 ≤ (1 / 2 : ℝ) ^ e := by positivity
    have harith : 1 - (2 * KC + 2) * (1 / 2 : ℝ) ^ e ≤
        1 - (1 / 4 : ℝ) ^ rounds e -
          (KC * (1 / 2 : ℝ) ^ e + (2 * KC + 2) * (1 / 2 : ℝ) ^ (e + 1)) := by
      rw [hx]; nlinarith
    have hδ1 : 0 ≤ (2 * KC + 2) * (1 / 2 : ℝ) ^ (e + 1) := by positivity
    have hδ2 : 0 ≤ KC * (1 / 2 : ℝ) ^ e := by positivity
    split_ifs with hsmall hlast
    · exact hleaf lo hi E e hhi hsmall hE hvol
    · subst hlast
      set m := (lo + hi) / 2 with hm
      have hlm : lo ≤ m := by omega
      have hmh : m < hi := by omega
      have hpow : hi + 1 - lo ≤ 2 * 2 ^ f := by rw [pow_succ] at hlen; omega
      rw [extremePair_split_last hB σ w q hlm hmh hhi E]
      have hRE : rightElig E m hi ⊆ E := filter_subset _ _
      have hLE : leftElig E lo m ⊆ E := filter_subset _ _
      have hvolR := (sourceVolume_subHost_le hB σ w q (by omega : lo ≤ m + 1) le_rfl hRE).trans hvol
      have hvolL := (sourceVolume_subHost_le hB σ w q le_rfl hmh.le hLE).trans hvol
      have hdet : ((rightElig E m hi).filter fun z => z < hi) ⊆ pieceBase hB σ (m + 1) hi := by
        intro z hz
        simp only [rightElig, mem_filter] at hz
        exact mem_filter.mpr ⟨hE hz.1.1, hz.1.2.1, hz.2⟩
      have hdetE : ((rightElig E m hi).filter fun z => z < hi) ⊆ E :=
        (filter_subset _ _).trans hRE
      refine le_trans harith (det_bind _ _ w _
        (sourcePairs w q (subHost hB σ (m + 1) hi (rightElig E m hi))).Nonempty
        (by positivity) ?_ ?_ ?_ ?_)
      · intro hn
        exact detector_false_no D hB σ W q hq1 hqt (m + 1) hi _ (rounds e) w (by omega) hhi hdet
          ((near_iff hB σ w hq1 (m + 1) hi hhi _).mp hn)
      · intro hn
        refine detector_false_yes D hB σ W q hq1 hqt (m + 1) hi _ (rounds e) w ?_
          ((sourceVolume_subHost_le hB σ w q (by omega) le_rfl hdetE).trans hvol)
        by_contra hc
        exact hn ((near_iff hB σ w hq1 (m + 1) hi hhi _).mpr (Nat.pos_of_ne_zero hc))
      · intro hn
        rw [ite_eq_left hn]
        refine le_trans ?_ (ih (m + 1) hi (rightElig E m hi) (e + 1) (by omega) hhi (by omega)
          (hRE.trans hE) hvolR)
        linarith
      · intro hn
        rw [ite_eq_right hn]
        refine le_trans ?_ (ColoredInversion.bind_correct_of_label _ _ w
          (crossingPairs w q (subHost hB σ lo hi E) m) _ hδ1
          (hcross lo hi m E e hlm hmh hhi hE hvol) ?_)
        · linarith
        split_ifs with hc
        · rw [Preparation.pure_prob, ite_eq_left rfl]
          linarith
        · exact ih lo m (leftElig E lo m) (e + 1) hlm (by omega) (by omega) (hLE.trans hE) hvolL
    · rw [Bool.not_eq_true] at hlast
      subst hlast
      set m := (lo + hi) / 2 with hm
      have hlm : lo ≤ m := by omega
      have hmh : m < hi := by omega
      have hpow : hi + 1 - lo ≤ 2 * 2 ^ f := by rw [pow_succ] at hlen; omega
      rw [extremePair_split_first hB σ w q hlm hmh hhi E]
      have hRE : rightElig E m hi ⊆ E := filter_subset _ _
      have hLE : leftElig E lo m ⊆ E := filter_subset _ _
      have hvolR := (sourceVolume_subHost_le hB σ w q (by omega : lo ≤ m + 1) le_rfl hRE).trans hvol
      have hvolL := (sourceVolume_subHost_le hB σ w q le_rfl hmh.le hLE).trans hvol
      have hdet : ((leftElig E lo m).filter fun z => z < m) ⊆ pieceBase hB σ lo m := by
        intro z hz
        simp only [leftElig, mem_filter] at hz
        exact mem_filter.mpr ⟨hE hz.1.1, hz.1.2.1, hz.2⟩
      have hdetE : ((leftElig E lo m).filter fun z => z < m) ⊆ E :=
        (filter_subset _ _).trans hLE
      refine le_trans harith (det_bind _ _ w _
        (sourcePairs w q (subHost hB σ lo m (leftElig E lo m))).Nonempty
        (by positivity) ?_ ?_ ?_ ?_)
      · intro hn
        exact detector_false_no D hB σ W q hq1 hqt lo m _ (rounds e) w hlm (by omega) hdet
          ((near_iff hB σ w hq1 lo m (by omega) _).mp hn)
      · intro hn
        refine detector_false_yes D hB σ W q hq1 hqt lo m _ (rounds e) w ?_
          ((sourceVolume_subHost_le hB σ w q le_rfl hmh.le hdetE).trans hvol)
        by_contra hc
        exact hn ((near_iff hB σ w hq1 lo m (by omega) _).mpr (Nat.pos_of_ne_zero hc))
      · intro hn
        rw [ite_eq_left hn]
        refine le_trans ?_ (ih lo m (leftElig E lo m) (e + 1) hlm (by omega) (by omega)
          (hLE.trans hE) hvolL)
        linarith
      · intro hn
        rw [ite_eq_right hn]
        refine le_trans ?_ (ColoredInversion.bind_correct_of_label _ _ w
          (crossingPairs w q (subHost hB σ lo hi E) m) _ hδ1
          (hcross lo hi m E e hlm hmh hhi hE hvol) ?_)
        · linarith
        split_ifs with hc
        · rw [Preparation.pure_prob, ite_eq_left rfl]
          linarith
        · exact ih (m + 1) hi (rightElig E m hi) (e + 1) (by omega) hhi (by omega)
            (hRE.trans hE) hvolR

end Host

/-! ### Induction on the level -/

/-- Both parts at level `q`, with the constant `kc q`. -/
private theorem procs_correct_aux (D : NodeDuals k t) (L : Ladder k t) (q : ℕ) :
    ∀ (hqt : q ≤ t) (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (W : ℝ)
      (w : Fin N → Option (Fin (k + 1))),
      (∀ (lo hi m : ℕ) (E : Finset ℕ) (e : ℕ), lo ≤ m → m < hi → hi < N →
        E ⊆ (denseThin N hB σ).base → sourceVolume q (subHost hB σ lo hi E) w ≤ W →
          1 - kc q * (1 / 2 : ℝ) ^ e ≤
            ((procs D hB σ W L q hqt).cross lo hi m E e).prob w
              (crossingPairs w q (subHost hB σ lo hi E) m)) ∧
      (∀ (last : Bool) (fuel lo hi : ℕ) (E : Finset ℕ) (e : ℕ), lo ≤ hi → hi < N →
        hi + 1 - lo ≤ 2 ^ fuel → E ⊆ (denseThin N hB σ).base →
        sourceVolume q (subHost hB σ lo hi E) w ≤ W →
          1 - kc q * (1 / 2 : ℝ) ^ e ≤
            ((procs D hB σ W L q hqt).find last fuel lo hi E e).prob w
              (extremePair last w q (subHost hB σ lo hi E))) := by
  induction q with
  | zero =>
    intro hqt N B hB σ W w
    have hK : kc 0 = 1 := rfl
    refine ⟨?_, ?_⟩
    · intro lo hi m E e _ _ _ _ _
      change _ ≤ (Preparation.pure ∅ : Preparation (Fin N) (Option (Fin (k + 1)))
        (Finset (Fin N × Fin N))).prob w _
      rw [crossing_zero, Preparation.pure_prob, ite_eq_left rfl, hK]
      have : 0 ≤ (1 / 2 : ℝ) ^ e := by positivity
      linarith
    · intro last fuel lo hi E e _ hhi _ _ _
      change _ ≤ (baseSearch last lo hi E (rounds e)).prob w _
      have h := baseSearch_correct hB σ last lo hi E (rounds e) w hhi
      have h6 : (1 / 6561 : ℝ) ^ (rounds e + 1) ≤ (1 / 2 : ℝ) ^ e := by
        have := small_le (c := 1) (a := 1 / 6561) 5 e (by norm_num) (by norm_num) (by norm_num)
        simpa [rounds] using this
      rw [hK]
      linarith
  | succ q ih =>
    intro hqt N B hB σ W w
    obtain ⟨hc, hf⟩ := ih (Nat.le_of_succ_le hqt) N B hB σ W w
    have hKq := kc_nonneg q
    have hcross := cross_succ_correct hB σ w D L W q hqt hKq hc hf
    have hK : kc (q + 1) = 2 * (2 * kc q + (q + 1)) + 2 := rfl
    have hx0 : ∀ e : ℕ, 0 ≤ (1 / 2 : ℝ) ^ e := fun e => by positivity
    refine ⟨?_, ?_⟩
    · intro lo hi m E e h1 h2 h3 h4 h5
      have := hcross lo hi m E e h1 h2 h3 h4 h5
      rw [hK]
      nlinarith [hx0 e]
    · intro last fuel lo hi E e h1 h2 h3 h4 h5
      have := findRec_correct hB σ w D L W (q + 1) (Nat.succ_pos q) hqt
        (procs D hB σ W L (q + 1) hqt).cross (by positivity) hcross last fuel lo hi E e
        h1 h2 h3 h4 h5
      rw [hK]
      exact this

/-- **Correctness of the crossing lists and the finders.** -/
theorem procs_correct (D : NodeDuals k t) (L : Ladder k t) (q : ℕ) (hqt : q ≤ t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (W : ℝ)
      (w : Fin N → Option (Fin (k + 1))),
      (∀ (lo hi m : ℕ) (E : Finset ℕ) (e : ℕ), lo ≤ m → m < hi → hi < N →
        E ⊆ (denseThin N hB σ).base → sourceVolume q (subHost hB σ lo hi E) w ≤ W →
          1 - K * (1 / 2 : ℝ) ^ e ≤
            ((procs D hB σ W L q hqt).cross lo hi m E e).prob w
              (crossingPairs w q (subHost hB σ lo hi E) m)) ∧
      (∀ (last : Bool) (fuel lo hi : ℕ) (E : Finset ℕ) (e : ℕ), lo ≤ hi → hi < N →
        hi + 1 - lo ≤ 2 ^ fuel → E ⊆ (denseThin N hB σ).base →
        sourceVolume q (subHost hB σ lo hi E) w ≤ W →
          1 - K * (1 / 2 : ℝ) ^ e ≤
            ((procs D hB σ W L q hqt).find last fuel lo hi E e).prob w
              (extremePair last w q (subHost hB σ lo hi E))) :=
  ⟨kc q, kc_nonneg q, procs_correct_aux D L q hqt⟩

end MonoidProduct.Jones.EligibleFinding
