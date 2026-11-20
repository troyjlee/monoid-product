/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.FinderSteps

/-!
# The cap of the capped eligible finder

`square-root-products-and-optimization.tex`, proof of `jf:eligible-finder`: the finder cap
`C_t b^{θ_t/2} (L W)^{1/4} (1 + log(b + 2))^{d_t}` (`jf:finder-cap`).

* `finderCap D B ℓ W = B^{θ/2} (ℓ W)^{1/4} (1 + log(B + 2))^c`.
* `procs_cost`: at every level `q ≤ t` there are `K` and `p` such that, on every word, every
  sub-host `[lo, hi]` of `ℓ = hi + 1 - lo` letters with eligible starts in the thinned base, and
  every allowance `W ≥ k ≥ 1` (`k` the size of the thinned base), the crossing list and the finder
  cost at most `K (e + 1)^p finderCap D B ℓ W` in expectation at accuracy offset `e`.
* `procs_cost_piece`: the same bound when only the thinned base in the closed interval `[lo, hi]`
  has at most `W` addresses (every host visited by the procedures lies in `[lo, hi]`);
  `procs_cost` follows.

The proof is by induction on the level; the bounds hold on every input (no promise), since the
step costs are input-independent caps.  Every factor of the cap is at least `1` once `ℓ, W ≥ 1`.

* Steps.  A window of `ℓ` letters holds at most `ℓ / B + 2 ≤ 3 ℓ` eligible starts, and at most
  `W` of them, so a level-zero search (`e + 4` rounds) costs `O((e + 1) (3 ℓ W)^{1/4})`, at
  most `O(e + 1)` caps.  A guarded event search at depth `e + 4` costs
  `33 L_C (e + 20) √(min(ℓ, ⌊W⌋ + 1)) ≤ 1320 L_C (e + 1) finderCap` (window `≤ 2 ℓ W`).  A leaf
  (`ℓ ≤ B`) runs at most three of them.  The detector on a half of a host with `ℓ > B` has a
  base of `κ` addresses with `B κ ≤ 3 ℓ` and `κ ≤ W`, so its balanced scale
  `√(posLoad · negLoad)` is at most `2 max(C, 1) finderCap` and it costs
  `O((e + 1)(1 + 2 max(C, 1)))` caps.
* Crossing list at level `q + 1`: the level-`q` crossing list, the level-`q` finder on `[lo, m]`
  (`finderCap` is monotone in `ℓ`), and at most `q + 1` event searches, each bounded uniformly
  over the outcomes of the earlier steps (`ColoredInversion.bind_cost_le`).
* Finder at level `q + 1` (`findRec_cost`), by induction on the fuel: a step costs a detector
  plus a crossing list, `K_A (e + 1)^P finderCap ℓ`, and recurses once into a half of at most
  `⌈ℓ / 2⌉ ≤ 3 ℓ / 4` letters at offset `e + 1`, where the cap shrinks by `ρ = (3/4)^{1/4}`.
  The potential is the geometric tail `tailSum P n e = ∑_{j < n} (e + j + 1)^P ρ^j`, with
  `tailSum P (n + 1) e = (e + 1)^P + ρ tailSum P n (e + 1)` and
  `tailSum P n e ≤ (e + 1)^P ∑_j (j + 1)^P ρ^j` (a convergent series).
-/

set_option linter.unusedSectionVars false

namespace MonoidProduct.Jones.EligibleFinding

open Finset MonoidProduct.FixedHeight.CarrierThinning MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector DenseHost RecordRecovery SamplerBudget
open scoped BigOperators

variable {k t : ℕ}

/-- The cap `B^{θ/2} (ℓ W)^{1/4} (1 + log(B + 2))^c`. -/
noncomputable def finderCap (D : NodeDuals k t) (B ℓ : ℕ) (W : ℝ) : ℝ :=
  (B : ℝ) ^ (D.θ / 2) * ((ℓ : ℝ) * W) ^ (1 / 4 : ℝ) * ellog B ^ D.c

/-! ### Elementary estimates -/

/-- `√x ≤ 2 y^{1/4}` when `x² ≤ 16 y`. -/
private theorem sqrt_le_two_qrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ 16 * y) :
    Real.sqrt x ≤ 2 * y ^ (1 / 4 : ℝ) := by
  have h16 : (16 * y) ^ (1 / 4 : ℝ) = 2 * y ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hy]
    congr 1
    rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← h16, Real.sqrt_eq_rpow]
  calc x ^ (1 / 2 : ℝ) = (x ^ 2) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    _ ≤ (16 * y) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)

private theorem ellog_pow_nonneg (B : ℕ) (c : ℕ) : 0 ≤ ellog B ^ c :=
  pow_nonneg (zero_le_one.trans (one_le_ellog (Nat.cast_nonneg _))) _

private theorem cap_nonneg (D : NodeDuals k t) (B ℓ : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    0 ≤ finderCap D B ℓ W :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hW) _)) (ellog_pow_nonneg _ _)

/-- The middle factor is at most the cap. -/
private theorem qrt_le_cap (D : NodeDuals k t) {B : ℕ} (hB : 0 < B) (ℓ : ℕ) {W : ℝ}
    (hW : 0 ≤ W) : ((ℓ : ℝ) * W) ^ (1 / 4 : ℝ) ≤ finderCap D B ℓ W := by
  have hs : 1 ≤ (B : ℝ) ^ (D.θ / 2) :=
    Real.one_le_rpow (by exact_mod_cast hB) (by linarith [D.θ_nonneg])
  have hg : 1 ≤ ellog B ^ D.c := one_le_pow₀ (one_le_ellog (Nat.cast_nonneg _))
  have hr : 0 ≤ ((ℓ : ℝ) * W) ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hW) _
  unfold finderCap
  calc ((ℓ : ℝ) * W) ^ (1 / 4 : ℝ) ≤ (B : ℝ) ^ (D.θ / 2) * ((ℓ : ℝ) * W) ^ (1 / 4 : ℝ) :=
        le_mul_of_one_le_left hr hs
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hs) hr) hg

private theorem one_le_cap (D : NodeDuals k t) {B : ℕ} (hB : 0 < B) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {W : ℝ} (hW : 1 ≤ W) : 1 ≤ finderCap D B ℓ W := by
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  refine le_trans ?_ (qrt_le_cap D hB ℓ (by linarith))
  exact Real.one_le_rpow (by nlinarith) (by norm_num)

private theorem cap_mono (D : NodeDuals k t) (B : ℕ) {ℓ₁ ℓ₂ : ℕ} {W : ℝ} (hW : 0 ≤ W)
    (h : ℓ₁ ≤ ℓ₂) : finderCap D B ℓ₁ W ≤ finderCap D B ℓ₂ W := by
  have h' : (ℓ₁ : ℝ) * W ≤ ℓ₂ * W :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) hW
  unfold finderCap
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (ellog_pow_nonneg _ _)
  exact Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) hW) h' (by norm_num)

/-- The contraction factor `(3/4)^{1/4}` of the cap on a half host. -/
private noncomputable def contraction : ℝ := (3 / 4 : ℝ) ^ (1 / 4 : ℝ)

private theorem contraction_nonneg : 0 ≤ contraction := Real.rpow_nonneg (by norm_num) _

private theorem contraction_lt_one : contraction < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

private theorem cap_contract (D : NodeDuals k t) (B : ℕ) {ℓ₁ ℓ₂ : ℕ} {W : ℝ} (hW : 0 ≤ W)
    (h : 4 * ℓ₁ ≤ 3 * ℓ₂) : finderCap D B ℓ₁ W ≤ contraction * finderCap D B ℓ₂ W := by
  have h' : (ℓ₁ : ℝ) * W ≤ 3 / 4 * (ℓ₂ * W) := by
    have : (4 : ℝ) * ℓ₁ ≤ 3 * ℓ₂ := by exact_mod_cast h
    nlinarith
  have hr := Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) hW) h'
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [Real.mul_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hW)] at hr
  unfold finderCap contraction
  calc (B : ℝ) ^ (D.θ / 2) * ((ℓ₁ : ℝ) * W) ^ (1 / 4 : ℝ) * ellog B ^ D.c
      ≤ (B : ℝ) ^ (D.θ / 2) * ((3 / 4 : ℝ) ^ (1 / 4 : ℝ) * ((ℓ₂ : ℝ) * W) ^ (1 / 4 : ℝ)) *
          ellog B ^ D.c :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (ellog_pow_nonneg _ _)
    _ = _ := by ring

/-! ### The geometric tail -/

/-- The partial tails `∑_{j < n} (e + j + 1)^P ρ^j`, `ρ = (3/4)^{1/4}`. -/
private noncomputable def tailSum (P n e : ℕ) : ℝ :=
  ∑ j ∈ range n, ((e : ℝ) + j + 1) ^ P * contraction ^ j

private theorem tailSum_nonneg (P n e : ℕ) : 0 ≤ tailSum P n e :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (pow_nonneg contraction_nonneg _)

private theorem tailSum_succ (P n e : ℕ) :
    tailSum P (n + 1) e = ((e : ℝ) + 1) ^ P + contraction * tailSum P n (e + 1) := by
  unfold tailSum
  rw [sum_range_succ', mul_sum]
  have h : ∀ j ∈ range n, ((e : ℝ) + ((j + 1 : ℕ) : ℝ) + 1) ^ P * contraction ^ (j + 1) =
      contraction * ((((e + 1 : ℕ) : ℝ) + j + 1) ^ P * contraction ^ j) := by
    intro j _
    push_cast
    ring
  rw [sum_congr rfl h]
  simp only [Nat.cast_zero, add_zero, pow_zero, mul_one]
  ring

private theorem pow_le_tailSum (P n e : ℕ) : ((e : ℝ) + 1) ^ P ≤ tailSum P (n + 1) e := by
  rw [tailSum_succ]
  linarith [mul_nonneg contraction_nonneg (tailSum_nonneg P n (e + 1))]

private theorem tail_summable (P : ℕ) :
    Summable fun j : ℕ => ((j : ℝ) + 1) ^ P * contraction ^ j := by
  have h := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one P
    (r := contraction) (by rw [Real.norm_of_nonneg contraction_nonneg]; exact contraction_lt_one))
  have hpos : 0 < contraction := Real.rpow_pos_of_pos (by norm_num) _
  refine (h.mul_left contraction⁻¹).congr fun j => ?_
  push_cast
  rw [pow_succ]
  field_simp

/-- The full geometric tail `∑_j (j + 1)^P ρ^j`. -/
private noncomputable def tailConst (P : ℕ) : ℝ :=
  ∑' j : ℕ, ((j : ℝ) + 1) ^ P * contraction ^ j

private theorem tailConst_nonneg (P : ℕ) : 0 ≤ tailConst P :=
  tsum_nonneg fun _ => mul_nonneg (by positivity) (pow_nonneg contraction_nonneg _)

private theorem tailSum_le (P n e : ℕ) : tailSum P n e ≤ ((e : ℝ) + 1) ^ P * tailConst P := by
  unfold tailSum tailConst
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  calc ∑ j ∈ range n, ((e : ℝ) + j + 1) ^ P * contraction ^ j
      ≤ ∑ j ∈ range n, ((e : ℝ) + 1) ^ P * (((j : ℝ) + 1) ^ P * contraction ^ j) := by
        refine sum_le_sum fun j _ => ?_
        have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        rw [← mul_assoc, ← mul_pow]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _)
          (pow_nonneg contraction_nonneg _)
        nlinarith [mul_nonneg he hj]
    _ = ((e : ℝ) + 1) ^ P * ∑ j ∈ range n, (((j : ℝ) + 1) ^ P * contraction ^ j) := by
        rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((tail_summable P).sum_le_tsum _
        fun _ _ => mul_nonneg (by positivity) (pow_nonneg contraction_nonneg _)) (by positivity)

/-! ### The steps -/

/-- The base of a sub-host contains the base of every sub-host inside it. -/
private theorem pieceBase_mono {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    {lo hi lo' hi' : ℕ} (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    pieceBase hB σ lo' hi' ⊆ pieceBase hB σ lo hi := by
  intro z hz
  obtain ⟨hzB, h1, h2⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hzB, by omega, by omega⟩

/-- The base bound passes to every sub-host inside the host. -/
private theorem piece_card_le {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) {W : ℝ}
    {lo hi lo' hi' : ℕ} (hbase : ((pieceBase hB σ lo hi).card : ℝ) ≤ W) (hlo : lo ≤ lo')
    (hhi : hi' ≤ hi) : ((pieceBase hB σ lo' hi').card : ℝ) ≤ W :=
  le_trans (by exact_mod_cast card_le_card (pieceBase_mono hB σ hlo hhi)) hbase

/-- The eligible starts of a window: at most `ℓ / B + 2` of them, and at most the base of the
window. -/
private theorem startsIn_card_le {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    {lo hi : ℕ} {E : Finset ℕ} (hE : E ⊆ (denseThin N hB σ).base) :
    (startsIn (N := N) lo hi E).card ≤ (hi + 1 - lo) / B + 2 ∧
      (startsIn (N := N) lo hi E).card ≤ (pieceBase hB σ lo (hi + 1)).card := by
  have hmap : Set.MapsTo (fun a : Fin N => a.val) (startsIn (N := N) lo hi E : Set (Fin N))
      (((denseThin N hB σ).base.filter fun z => lo ≤ z ∧ z ≤ hi : Finset ℕ) : Set ℕ) := by
    intro a ha
    simp only [startsIn, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha
    simp only [coe_filter, Set.mem_ofPred_eq]
    exact ⟨hE ha.1, ha.2⟩
  have h1 := card_le_card_of_injOn _ hmap fun a _ b _ h => Fin.ext h
  have heq : ((denseThin N hB σ).base.filter fun z => lo ≤ z ∧ z ≤ hi) =
      pieceBase hB σ lo (hi + 1) :=
    filter_congr fun z _ => by omega
  exact ⟨h1.trans (base_window_card_le hB σ lo hi), h1.trans_eq (congrArg card heq)⟩

/-- The guarded event search costs at most its bound at the left end of the host. -/
private theorem eventAt_cost_le {N : ℕ} (W : ℝ) (L : Ladder k t) (q : ℕ) (hqt : q ≤ t)
    (lo hi a d : ℕ) (w : Fin N → Option (Fin (k + 1))) :
    (eventAt W L q hqt lo hi a d).cost w ≤
      33 * L.coefficient * (d + 16) * Real.sqrt (min (hi + 1 - lo) (⌊W⌋₊ + 1) : ℕ) := by
  have hC := L.coefficient_nonneg
  by_cases h : lo ≤ a ∧ a ≤ hi ∧ hi < N
  · refine (eventAt_cost W L q hqt lo hi a d w).trans (mul_le_mul_of_nonneg_left ?_
      (by positivity))
    exact Real.sqrt_le_sqrt (by exact_mod_cast min_le_min_right _ (by omega))
  · simp only [eventAt, h, ↓reduceDIte]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

/-- The square root of the guarded window is at most twice the cap. -/
private theorem sqrt_min_le_cap (D : NodeDuals k t) {B : ℕ} (hB : 0 < B) {ℓ : ℕ} {W : ℝ}
    (hW : 1 ≤ W) : Real.sqrt (min ℓ (⌊W⌋₊ + 1) : ℕ) ≤ 2 * finderCap D B ℓ W := by
  have hfl : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le (by linarith)
  have h1 : ((min ℓ (⌊W⌋₊ + 1) : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast min_le_left _ _
  have h2 : ((min ℓ (⌊W⌋₊ + 1) : ℕ) : ℝ) ≤ W + 1 := by
    have : ((min ℓ (⌊W⌋₊ + 1) : ℕ) : ℝ) ≤ (⌊W⌋₊ : ℝ) + 1 := by
      exact_mod_cast min_le_right _ _
    linarith
  have hx : (0 : ℝ) ≤ ((min ℓ (⌊W⌋₊ + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  refine (sqrt_le_two_qrt hx (mul_nonneg hℓ0 (by linarith)) ?_).trans ?_
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) hx, mul_nonneg hℓ0 (sub_nonneg.mpr h2),
      mul_nonneg hℓ0 (sub_nonneg.mpr hW)]
  · linarith [qrt_le_cap D hB ℓ (by linarith : (0 : ℝ) ≤ W)]

/-- One guarded event search at depth `rounds e`. -/
private theorem eventAt_cost_cap (D : NodeDuals k t) {N B : ℕ} (hB : 0 < B) {W : ℝ}
    (hW : 1 ≤ W) (L : Ladder k t) (q : ℕ) (hqt : q ≤ t) (lo hi a e : ℕ)
    (w : Fin N → Option (Fin (k + 1))) :
    (eventAt W L q hqt lo hi a (rounds e)).cost w ≤
      1320 * L.coefficient * ((e : ℝ) + 1) * finderCap D B (hi + 1 - lo) W := by
  have hC := L.coefficient_nonneg
  have hcap := cap_nonneg D B (hi + 1 - lo) (by linarith : (0 : ℝ) ≤ W)
  have hs := sqrt_min_le_cap D hB (ℓ := hi + 1 - lo) hW
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  refine (eventAt_cost_le W L q hqt lo hi a (rounds e) w).trans ?_
  calc 33 * L.coefficient * ((rounds e : ℕ) + 16 : ℝ) *
        Real.sqrt (min (hi + 1 - lo) (⌊W⌋₊ + 1) : ℕ)
      ≤ 33 * L.coefficient * ((rounds e : ℕ) + 16 : ℝ) * (2 * finderCap D B (hi + 1 - lo) W) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by
        simp only [rounds]
        push_cast
        nlinarith [mul_nonneg (mul_nonneg hC hcap) he]

/-- A leaf on a host of at most `B` letters: at most three event searches. -/
private theorem leaf_cost (D : NodeDuals k t) {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    {W : ℝ} (hW : 1 ≤ W) (L : Ladder k t) (q : ℕ) (hqt : q ≤ t) (last : Bool) {lo hi : ℕ}
    {E : Finset ℕ} (e : ℕ) (w : Fin N → Option (Fin (k + 1)))
    (hℓ : hi + 1 - lo ≤ B) (hE : E ⊆ (denseThin N hB σ).base) :
    (leaf W L q hqt last lo hi E e).cost w ≤
      3960 * L.coefficient * ((e : ℝ) + 1) * finderCap D B (hi + 1 - lo) W := by
  have hC := L.coefficient_nonneg
  have hcap := cap_nonneg D B (hi + 1 - lo) (by linarith : (0 : ℝ) ≤ W)
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  change (collect _ (startsIn lo hi E).toList).cost w ≤ _
  refine (collect_cost _ _ w fun a _ =>
    eventAt_cost_cap D hB hW L q hqt lo hi a.val e w).trans ?_
  rw [length_toList]
  have h3 : (startsIn (N := N) lo hi E).card ≤ 3 := by
    have := (startsIn_card_le hB σ (lo := lo) (hi := hi) hE).1
    have : (hi + 1 - lo) / B ≤ 1 := Nat.div_le_of_le_mul (by omega)
    omega
  have h3' : ((startsIn (N := N) lo hi E).card : ℝ) ≤ 3 := by exact_mod_cast h3
  calc ((startsIn (N := N) lo hi E).card : ℝ) *
        (1320 * L.coefficient * ((e : ℝ) + 1) * finderCap D B (hi + 1 - lo) W)
      ≤ 3 * (1320 * L.coefficient * ((e : ℝ) + 1) * finderCap D B (hi + 1 - lo) W) :=
        mul_le_mul_of_nonneg_right h3' (by positivity)
    _ = _ := by ring

/-- The balanced detector scale on a base of `κ` addresses with `B κ ≤ 3 ℓ` and `κ ≤ W`. -/
private theorem detBound_le (D : NodeDuals k t) {B : ℕ} (hB : 0 < B) {κ ℓ : ℕ} {W : ℝ}
    (hW : 1 ≤ W) (h1 : B * κ ≤ 3 * ℓ) (h2 : (κ : ℝ) ≤ W) :
    detBound D B κ W ≤ 2 * max D.C 1 * finderCap D B ℓ W := by
  have hC' : 0 < max D.C 1 := lt_max_of_lt_right one_pos
  have hg := ellog_pow_nonneg B D.c
  have hs : (B : ℝ) ^ D.θ = ((B : ℝ) ^ (D.θ / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hℓW : (0 : ℝ) ≤ ℓ * W := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hr : Real.sqrt ((ℓ : ℝ) * W) = (((ℓ : ℝ) * W) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓW, Real.sqrt_eq_rpow]
    norm_num
  have hmax : max W 0 = W := max_eq_left (by linarith)
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have hkey : Real.sqrt ((B : ℝ) * κ) * Real.sqrt (κ + max W 0) ≤
      4 * (((ℓ : ℝ) * W) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [hmax, ← Real.sqrt_mul (by positivity), ← hr]
    have h1' : (B : ℝ) * κ ≤ 3 * ℓ := by exact_mod_cast h1
    have hle : (B : ℝ) * κ * (κ + W) ≤ 16 * (ℓ * W) := by
      have hBk : (0 : ℝ) ≤ B * κ := by positivity
      nlinarith [mul_le_mul h1' (by linarith : (κ : ℝ) + W ≤ 2 * W) (by linarith) (by positivity)]
    calc Real.sqrt ((B : ℝ) * κ * (κ + W)) ≤ Real.sqrt (16 * (ℓ * W)) := Real.sqrt_le_sqrt hle
      _ = 4 * Real.sqrt (ℓ * W) := by
        rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  have hprod : posLoad D B κ * negLoad D B κ W ≤ (2 * max D.C 1 * finderCap D B ℓ W) ^ 2 := by
    calc posLoad D B κ * negLoad D B κ W
        = (max D.C 1 ^ 2 * (ellog B ^ D.c) ^ 2 * ((B : ℝ) ^ (D.θ / 2)) ^ 2) *
            (Real.sqrt ((B : ℝ) * κ) * Real.sqrt (κ + max W 0)) := by
          unfold posLoad negLoad
          rw [hs]
          ring
      _ ≤ (max D.C 1 ^ 2 * (ellog B ^ D.c) ^ 2 * ((B : ℝ) ^ (D.θ / 2)) ^ 2) *
            (4 * (((ℓ : ℝ) * W) ^ (1 / 4 : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = _ := by unfold finderCap; ring
  unfold detBound
  calc Real.sqrt (posLoad D B κ * negLoad D B κ W)
      ≤ Real.sqrt ((2 * max D.C 1 * finderCap D B ℓ W) ^ 2) := Real.sqrt_le_sqrt hprod
    _ = _ := Real.sqrt_sq (mul_nonneg (by positivity) (cap_nonneg D B ℓ (by linarith)))

/-- The node detector on a half of a host of `ℓ > B` letters. -/
private theorem detector_cost_cap (D : NodeDuals k t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) {W : ℝ} (hW : 1 ≤ W) (q : ℕ) (hq1 : 1 ≤ q) (hqt : q ≤ t)
    (lo' hi' : ℕ) (hκ2 : ((pieceBase hB σ lo' hi').card : ℝ) ≤ W) (E' : Finset ℕ) (e : ℕ)
    (w : Fin N → Option (Fin (k + 1))) {ℓ : ℕ}
    (hℓ : hi' - lo' ≤ ℓ) (hBℓ : B ≤ ℓ) {P : ℕ} (hP : 1 ≤ P) :
    (detector D hB σ W q hq1 hqt lo' hi' E' (rounds e)).cost w ≤
      65536 * (1 + 2 * max D.C 1) * ((e : ℝ) + 1) ^ P * finderCap D B ℓ W := by
  have hκ1 : B * (pieceBase hB σ lo' hi').card ≤ 3 * ℓ := by
    have h := pieceBase_card_le hB σ lo' hi'
    have hd := Nat.mul_div_le (hi' - lo') B
    calc B * (pieceBase hB σ lo' hi').card ≤ B * ((hi' - lo') / B + 2) :=
          Nat.mul_le_mul_left _ h
      _ = B * ((hi' - lo') / B) + 2 * B := by ring
      _ ≤ 3 * ℓ := by omega
  have hdet := detBound_le D hB hW hκ1 hκ2
  have hC' : 0 < max D.C 1 := lt_max_of_lt_right one_pos
  have hℓ1 : 1 ≤ ℓ := le_trans hB hBℓ
  have hcap1 := one_le_cap D hB hℓ1 hW
  have he1 : (1 : ℝ) ≤ e + 1 := by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  have hpow : (e : ℝ) + 1 ≤ ((e : ℝ) + 1) ^ P := by
    simpa using pow_le_pow_right₀ he1 hP
  have hdb : 0 ≤ detBound D B (pieceBase hB σ lo' hi').card W := Real.sqrt_nonneg _
  refine (detector_cost D hB σ W q hq1 hqt lo' hi' E' (rounds e) w).trans ?_
  calc 16384 * ((rounds e : ℕ) : ℝ) * (1 + detBound D B (pieceBase hB σ lo' hi').card W)
      ≤ (16384 * (4 * ((e : ℝ) + 1) ^ P)) * ((1 + 2 * max D.C 1) * finderCap D B ℓ W) := by
        refine mul_le_mul ?_ ?_ (by linarith) (by positivity)
        · simp only [rounds]
          push_cast
          linarith
        · nlinarith
    _ = _ := by ring

/-- The cost bound of the procedures of one level, with constants `K` and `p`, on every host
whose base has at most `W` addresses. -/
private def LevelBound (D : NodeDuals k t) (L : Ladder k t) (q : ℕ) (hqt : q ≤ t) (K : ℝ)
    (p : ℕ) : Prop :=
  ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (W : ℝ)
      (w : Fin N → Option (Fin (k + 1))), 1 ≤ W →
      (∀ (lo hi m : ℕ) (E : Finset ℕ) (e : ℕ), lo ≤ m → m < hi → hi < N →
        E ⊆ (denseThin N hB σ).base → ((pieceBase hB σ lo (hi + 1)).card : ℝ) ≤ W →
          ((procs D hB σ W L q hqt).cross lo hi m E e).cost w ≤
            K * ((e : ℝ) + 1) ^ p * finderCap D B (hi + 1 - lo) W) ∧
      (∀ (last : Bool) (fuel lo hi : ℕ) (E : Finset ℕ) (e : ℕ), lo ≤ hi → hi < N →
        hi + 1 - lo ≤ 2 ^ fuel → E ⊆ (denseThin N hB σ).base →
        ((pieceBase hB σ lo (hi + 1)).card : ℝ) ≤ W →
          ((procs D hB σ W L q hqt).find last fuel lo hi E e).cost w ≤
            K * ((e : ℝ) + 1) ^ p * finderCap D B (hi + 1 - lo) W)

/-! ### Level zero -/

private theorem level_zero (D : NodeDuals k t) (L : Ladder k t) (h0 : 0 ≤ t) :
    LevelBound D L 0 h0 47185930 1 := by
  intro N B hB σ W w hW
  refine ⟨fun lo hi m E e _ _ _ _ _ => ?_, fun last fuel lo hi E e hlh _ _ hE hbase => ?_⟩
  · exact mul_nonneg (by positivity) (cap_nonneg D B _ (by linarith))
  · change (baseSearch last lo hi E (rounds e)).cost w ≤ _
    refine (baseSearch_cost last lo hi E (rounds e) w).trans ?_
    obtain ⟨h1, h2⟩ := startsIn_card_le hB σ (lo := lo) (hi := hi) hE
    have h3 : (startsIn (N := N) lo hi E).card ≤ 3 * (hi + 1 - lo) := by
      have := Nat.div_le_self (hi + 1 - lo) B
      omega
    have hcap := cap_nonneg D B (hi + 1 - lo) (by linarith : (0 : ℝ) ≤ W)
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    have hsq : Real.sqrt ((startsIn (N := N) lo hi E).card : ℝ) ≤
        2 * finderCap D B (hi + 1 - lo) W := by
      have h3' : ((startsIn (N := N) lo hi E).card : ℝ) ≤ 3 * ((hi + 1 - lo : ℕ) : ℝ) := by
        exact_mod_cast h3
      have h2' : ((startsIn (N := N) lo hi E).card : ℝ) ≤ W :=
        le_trans (by exact_mod_cast h2) hbase
      have hx : (0 : ℝ) ≤ (startsIn (N := N) lo hi E).card := Nat.cast_nonneg _
      have hℓ0 : (0 : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := Nat.cast_nonneg _
      refine (sqrt_le_two_qrt (y := ((hi + 1 - lo : ℕ) : ℝ) * W) hx
        (mul_nonneg hℓ0 (by linarith)) ?_).trans ?_
      · nlinarith [mul_le_mul h3' h2' hx (by positivity)]
      · linarith [qrt_le_cap D hB (hi + 1 - lo) (by linarith : (0 : ℝ) ≤ W)]
    calc ((rounds e + 1 : ℕ) : ℝ) * (4718593 * Real.sqrt ((startsIn (N := N) lo hi E).card : ℝ))
        ≤ ((rounds e + 1 : ℕ) : ℝ) * (4718593 * (2 * finderCap D B (hi + 1 - lo) W)) := by
          gcongr
      _ ≤ _ := by
          simp only [rounds]
          push_cast
          nlinarith [mul_nonneg he hcap]

/-! ### The crossing list at the next level -/

/-- The constant of the crossing list at level `q + 1`. -/
private noncomputable def crossConst (L : Ladder k t) (q : ℕ) (Kq : ℝ) : ℝ :=
  2 * Kq + (q + 1) * (1320 * L.coefficient)

private theorem cross_succ_cost (D : NodeDuals k t) (L : Ladder k t) (q : ℕ) (h : q + 1 ≤ t)
    {Kq : ℝ} (hKq : 0 ≤ Kq) {pq : ℕ} (ih : LevelBound D L q (Nat.le_of_succ_le h) Kq pq)
    {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) {W : ℝ}
    (w : Fin N → Option (Fin (k + 1))) (hW : 1 ≤ W) (lo hi m : ℕ) (E : Finset ℕ) (e : ℕ)
    (hlm : lo ≤ m) (hmh : m < hi) (hhi : hi < N) (hE : E ⊆ (denseThin N hB σ).base)
    (hbase : ((pieceBase hB σ lo (hi + 1)).card : ℝ) ≤ W) :
    ((procs D hB σ W L (q + 1) h).cross lo hi m E e).cost w ≤
      crossConst L q Kq * ((e : ℝ) + 1) ^ (pq + 1) * finderCap D B (hi + 1 - lo) W := by
  obtain ⟨hc, hf⟩ := ih N B hB σ W w hW
  have hC := L.coefficient_nonneg
  have hcap := cap_nonneg D B (hi + 1 - lo) (by linarith : (0 : ℝ) ≤ W)
  have he1 : (1 : ℝ) ≤ e + 1 := by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  have hpow : ((e : ℝ) + 1) ^ pq ≤ ((e : ℝ) + 1) ^ (pq + 1) :=
    pow_le_pow_right₀ he1 (Nat.le_succ _)
  have hpow1 : (e : ℝ) + 1 ≤ ((e : ℝ) + 1) ^ (pq + 1) := by
    simpa using pow_le_pow_right₀ he1 (Nat.succ_le_succ (Nat.zero_le pq))
  have h1 := hc lo hi m E e hlm hmh hhi hE hbase
  have h2 : ((procs D hB σ W L q (Nat.le_of_succ_le h)).find true (topFuel N) lo m
      (leftElig E lo m) e).cost w ≤ Kq * ((e : ℝ) + 1) ^ pq * finderCap D B (hi + 1 - lo) W := by
    refine (hf true (topFuel N) lo m (leftElig E lo m) e hlm (by omega) ?_
      ((filter_subset _ _).trans hE) (piece_card_le hB σ hbase le_rfl (by omega))).trans ?_
    · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
      unfold topFuel
      omega
    · exact mul_le_mul_of_nonneg_left (cap_mono D B (by linarith) (by omega))
        (mul_nonneg hKq (pow_nonneg (by linarith) _))
  have hev := eventAt_cost_cap D (N := N) hB hW L (q + 1) h lo hi
  refine (ColoredInversion.bind_cost_le _ _ w h1 fun cs =>
    ColoredInversion.bind_cost_le _ _ w h2
      (D := (q + 1) * (1320 * L.coefficient * ((e : ℝ) + 1) * finderCap D B (hi + 1 - lo) W))
      fun l => ?_).trans ?_
  · refine (collect_cost _ _ w fun a _ => hev a.val e w).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast List.length_take_le _ _
  · have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hKq) hcap
    have hB' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow1 (by positivity : (0 : ℝ) ≤ (q + 1) * (1320 * L.coefficient)))
      hcap
    unfold crossConst
    nlinarith

/-! ### Bisection -/

/-- The constant of the finder at a level `q ≥ 1`, from that of its crossing list. -/
private noncomputable def findConst (D : NodeDuals k t) (L : Ladder k t) (KX : ℝ) : ℝ :=
  KX + 65536 * (1 + 2 * max D.C 1) + 3960 * L.coefficient

/-- **Bisection cost**: by induction on the fuel, with the geometric tail as potential. -/
private theorem findRec_cost (D : NodeDuals k t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) {W : ℝ} (L : Ladder k t) (q : ℕ) (hq1 : 1 ≤ q) (hqt : q ≤ t)
    (cross : ℕ → ℕ → ℕ → Finset ℕ → ℕ →
      Preparation (Fin N) (Option (Fin (k + 1))) (Finset (Fin N × Fin N)))
    (w : Fin N → Option (Fin (k + 1))) (hW : 1 ≤ W) {KX : ℝ} (hKX : 0 ≤ KX) {P : ℕ}
    (hP : 1 ≤ P)
    (hcross : ∀ (lo hi m : ℕ) (E : Finset ℕ) (e : ℕ), lo ≤ m → m < hi → hi < N →
      E ⊆ (denseThin N hB σ).base → ((pieceBase hB σ lo (hi + 1)).card : ℝ) ≤ W →
        (cross lo hi m E e).cost w ≤ KX * ((e : ℝ) + 1) ^ P * finderCap D B (hi + 1 - lo) W)
    (last : Bool) (fuel : ℕ) : ∀ (lo hi : ℕ) (E : Finset ℕ) (e : ℕ), lo ≤ hi → hi < N →
      hi + 1 - lo ≤ 2 ^ fuel → E ⊆ (denseThin N hB σ).base →
      ((pieceBase hB σ lo (hi + 1)).card : ℝ) ≤ W →
        (findRec D hB σ W L q hq1 hqt cross last fuel lo hi E e).cost w ≤
          findConst D L KX * tailSum P (fuel + 1) e * finderCap D B (hi + 1 - lo) W := by
  have hC := L.coefficient_nonneg
  have hC' : 0 < max D.C 1 := lt_max_of_lt_right one_pos
  have hKA : 0 ≤ findConst D L KX := by unfold findConst; positivity
  have hW0 : (0 : ℝ) ≤ W := by linarith
  have hpow : ∀ e : ℕ, (e : ℝ) + 1 ≤ ((e : ℝ) + 1) ^ P := fun e => by
    simpa using pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)] :
      (1 : ℝ) ≤ e + 1) hP
  have hleaf : ∀ (n lo hi : ℕ) (E : Finset ℕ) (e : ℕ), hi + 1 - lo ≤ B →
      E ⊆ (denseThin N hB σ).base →
        (leaf W L q hqt last lo hi E e).cost w ≤
          findConst D L KX * tailSum P (n + 1) e * finderCap D B (hi + 1 - lo) W := by
    intro n lo hi E e hℓ hE
    refine (leaf_cost D hB σ hW L q hqt last e w hℓ hE).trans ?_
    have h3960 : 3960 * L.coefficient ≤ findConst D L KX := by unfold findConst; linarith
    refine mul_le_mul_of_nonneg_right ?_ (cap_nonneg D B _ hW0)
    exact mul_le_mul h3960 ((hpow e).trans (pow_le_tailSum P n e)) (by positivity) hKA
  induction fuel with
  | zero =>
    intro lo hi E e hlh hhi hfuel hE _
    exact hleaf 0 lo hi E e (by simp at hfuel; omega) hE
  | succ f ih =>
    intro lo hi E e hlh hhi hfuel hE hbase
    have hcap := cap_nonneg D B (hi + 1 - lo) hW0
    have hhalf : ∀ (lo' hi' : ℕ) (E' : Finset ℕ), lo' ≤ hi' → hi' < N →
        hi' + 1 - lo' ≤ 2 ^ f → E' ⊆ (denseThin N hB σ).base → lo ≤ lo' → hi' ≤ hi →
        4 * (hi' + 1 - lo') ≤ 3 * (hi + 1 - lo) →
          (findRec D hB σ W L q hq1 hqt cross last f lo' hi' E' (e + 1)).cost w ≤
            findConst D L KX * tailSum P (f + 1) (e + 1) *
              (contraction * finderCap D B (hi + 1 - lo) W) := by
      intro lo' hi' E' h1 h2 h3 h4 h6 h7 h5
      exact (ih lo' hi' E' (e + 1) h1 h2 h3 h4 (piece_card_le hB σ hbase h6 (by omega))).trans
        (mul_le_mul_of_nonneg_left (cap_contract D B hW0 h5)
          (mul_nonneg hKA (tailSum_nonneg _ _ _)))
    have hR : 0 ≤ findConst D L KX * tailSum P (f + 1) (e + 1) *
        (contraction * finderCap D B (hi + 1 - lo) W) :=
      mul_nonneg (mul_nonneg hKA (tailSum_nonneg _ _ _)) (mul_nonneg contraction_nonneg hcap)
    have hX : 0 ≤ KX * ((e : ℝ) + 1) ^ P * finderCap D B (hi + 1 - lo) W := by positivity
    have hsum : findConst D L KX * tailSum P (f + 1 + 1) e * finderCap D B (hi + 1 - lo) W =
        65536 * (1 + 2 * max D.C 1) * ((e : ℝ) + 1) ^ P * finderCap D B (hi + 1 - lo) W +
          (KX * ((e : ℝ) + 1) ^ P * finderCap D B (hi + 1 - lo) W +
            findConst D L KX * tailSum P (f + 1) (e + 1) *
              (contraction * finderCap D B (hi + 1 - lo) W)) +
          3960 * L.coefficient * ((e : ℝ) + 1) ^ P * finderCap D B (hi + 1 - lo) W := by
      rw [tailSum_succ]
      unfold findConst
      ring
    have hL : 0 ≤ 3960 * L.coefficient * ((e : ℝ) + 1) ^ P * finderCap D B (hi + 1 - lo) W := by
      positivity
    rw [findRec]
    split_ifs with hℓB hlast
    · exact hleaf (f + 1) lo hi E e hℓB hE
    · have hfuel' : hi + 1 - lo ≤ 2 * 2 ^ f := by rw [pow_succ] at hfuel; omega
      refine (ColoredInversion.bind_cost_le _ _ w
        (detector_cost_cap D hB σ hW q hq1 hqt ((lo + hi) / 2 + 1) hi
          (piece_card_le hB σ hbase (by omega) (by omega)) _ e w
          (ℓ := hi + 1 - lo) (by omega) (by omega) hP)
        (D := KX * ((e : ℝ) + 1) ^ P * finderCap D B (hi + 1 - lo) W +
          findConst D L KX * tailSum P (f + 1) (e + 1) *
            (contraction * finderCap D B (hi + 1 - lo) W)) fun d => ?_).trans ?_
      · rcases d with _ | u
        · refine ColoredInversion.bind_cost_le _ _ w
            (hcross lo hi ((lo + hi) / 2) E e (by omega) (by omega) hhi hE hbase) fun cs => ?_
          split_ifs
          · exact hR
          · exact hhalf _ _ _ (by omega) (by omega) (by omega)
              ((filter_subset _ _).trans hE) le_rfl (by omega) (by omega)
        · exact (hhalf _ _ _ (by omega) hhi (by omega) ((filter_subset _ _).trans hE)
            (by omega) le_rfl (by omega)).trans (le_add_of_nonneg_left hX)
      · linarith
    · have hfuel' : hi + 1 - lo ≤ 2 * 2 ^ f := by rw [pow_succ] at hfuel; omega
      refine (ColoredInversion.bind_cost_le _ _ w
        (detector_cost_cap D hB σ hW q hq1 hqt lo ((lo + hi) / 2)
          (piece_card_le hB σ hbase le_rfl (by omega)) _ e w
          (ℓ := hi + 1 - lo) (by omega) (by omega) hP)
        (D := KX * ((e : ℝ) + 1) ^ P * finderCap D B (hi + 1 - lo) W +
          findConst D L KX * tailSum P (f + 1) (e + 1) *
            (contraction * finderCap D B (hi + 1 - lo) W)) fun d => ?_).trans ?_
      · rcases d with _ | u
        · refine ColoredInversion.bind_cost_le _ _ w
            (hcross lo hi ((lo + hi) / 2) E e (by omega) (by omega) hhi hE hbase) fun cs => ?_
          split_ifs
          · exact hR
          · exact hhalf _ _ _ (by omega) hhi (by omega) ((filter_subset _ _).trans hE)
              (by omega) le_rfl (by omega)
        · exact (hhalf _ _ _ (by omega) (by omega) (by omega)
            ((filter_subset _ _).trans hE) le_rfl (by omega) (by omega)).trans
            (le_add_of_nonneg_left hX)
      · linarith

/-! ### The next level -/

private theorem level_succ (D : NodeDuals k t) (L : Ladder k t) (q : ℕ) (h : q + 1 ≤ t)
    {Kq : ℝ} (hKq : 0 ≤ Kq) {pq : ℕ} (ih : LevelBound D L q (Nat.le_of_succ_le h) Kq pq) :
    LevelBound D L (q + 1) h (crossConst L q Kq +
      findConst D L (crossConst L q Kq) * tailConst (pq + 1)) (pq + 1) := by
  intro N B hB σ W w hW
  have hC := L.coefficient_nonneg
  have hKX : 0 ≤ crossConst L q Kq := by unfold crossConst; positivity
  have hKA : 0 ≤ findConst D L (crossConst L q Kq) := by
    unfold findConst
    have : 0 < max D.C 1 := lt_max_of_lt_right one_pos
    positivity
  have hT := tailConst_nonneg (pq + 1)
  have hcross := cross_succ_cost D L q h hKq ih hB σ w hW
  refine ⟨fun lo hi m E e hlm hmh hhi hE hbase =>
      (hcross lo hi m E e hlm hmh hhi hE hbase).trans ?_,
    fun last fuel lo hi E e hlh hhi hfuel hE hbase => ?_⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (cap_nonneg D B _ (by linarith))
    linarith [mul_nonneg hKA hT]
  · refine (findRec_cost D hB σ L (q + 1) (by omega) h _ w hW hKX (by omega : 1 ≤ pq + 1)
      hcross last fuel lo hi E e hlh hhi hfuel hE hbase).trans ?_
    have hcap := cap_nonneg D B (hi + 1 - lo) (by linarith : (0 : ℝ) ≤ W)
    have hts := tailSum_le (pq + 1) (fuel + 1) e
    have h1 : findConst D L (crossConst L q Kq) * tailSum (pq + 1) (fuel + 1) e ≤
        findConst D L (crossConst L q Kq) * tailConst (pq + 1) * ((e : ℝ) + 1) ^ (pq + 1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hts.trans_eq (mul_comm _ _)) hKA
    refine mul_le_mul_of_nonneg_right (h1.trans ?_) hcap
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hKX) (by positivity)

/-- **The finder cap on a sub-host**: the bound of `procs_cost` when only the thinned base in the
closed interval `[lo, hi]` (`pieceBase hB σ lo (hi + 1)`) has at most `W` addresses; every host
visited by the procedures lies in `[lo, hi]`. -/
theorem procs_cost_piece (D : NodeDuals k t) (L : Ladder k t) (q : ℕ) (hqt : q ≤ t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ p : ℕ, ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (W : ℝ)
      (w : Fin N → Option (Fin (k + 1))), 1 ≤ W →
      (∀ (lo hi m : ℕ) (E : Finset ℕ) (e : ℕ), lo ≤ m → m < hi → hi < N →
        E ⊆ (denseThin N hB σ).base → ((pieceBase hB σ lo (hi + 1)).card : ℝ) ≤ W →
          ((procs D hB σ W L q hqt).cross lo hi m E e).cost w ≤
            K * ((e : ℝ) + 1) ^ p * finderCap D B (hi + 1 - lo) W) ∧
      (∀ (last : Bool) (fuel lo hi : ℕ) (E : Finset ℕ) (e : ℕ), lo ≤ hi → hi < N →
        hi + 1 - lo ≤ 2 ^ fuel → E ⊆ (denseThin N hB σ).base →
        ((pieceBase hB σ lo (hi + 1)).card : ℝ) ≤ W →
          ((procs D hB σ W L q hqt).find last fuel lo hi E e).cost w ≤
            K * ((e : ℝ) + 1) ^ p * finderCap D B (hi + 1 - lo) W) := by
  induction q with
  | zero => exact ⟨47185930, by norm_num, 1, level_zero D L hqt⟩
  | succ q ih =>
    obtain ⟨Kq, hKq, pq, hq⟩ := ih (Nat.le_of_succ_le hqt)
    refine ⟨_, ?_, pq + 1, level_succ D L q hqt hKq hq⟩
    have hC := L.coefficient_nonneg
    have hKX : 0 ≤ crossConst L q Kq := by unfold crossConst; positivity
    have hKA : 0 ≤ findConst D L (crossConst L q Kq) := by
      unfold findConst
      have : 0 < max D.C 1 := lt_max_of_lt_right one_pos
      positivity
    exact add_nonneg hKX (mul_nonneg hKA (tailConst_nonneg _))

/-- **The cap of the crossing lists and the finders.** -/
theorem procs_cost (D : NodeDuals k t) (L : Ladder k t) (q : ℕ) (hqt : q ≤ t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ p : ℕ, ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (W : ℝ)
      (w : Fin N → Option (Fin (k + 1))), 1 ≤ W →
      ((denseThin N hB σ).base.card : ℝ) ≤ W →
      (∀ (lo hi m : ℕ) (E : Finset ℕ) (e : ℕ), lo ≤ m → m < hi → hi < N →
        E ⊆ (denseThin N hB σ).base →
          ((procs D hB σ W L q hqt).cross lo hi m E e).cost w ≤
            K * ((e : ℝ) + 1) ^ p * finderCap D B (hi + 1 - lo) W) ∧
      (∀ (last : Bool) (fuel lo hi : ℕ) (E : Finset ℕ) (e : ℕ), lo ≤ hi → hi < N →
        hi + 1 - lo ≤ 2 ^ fuel → E ⊆ (denseThin N hB σ).base →
          ((procs D hB σ W L q hqt).find last fuel lo hi E e).cost w ≤
            K * ((e : ℝ) + 1) ^ p * finderCap D B (hi + 1 - lo) W) := by
  obtain ⟨K, hK, p, h⟩ := procs_cost_piece D L q hqt
  refine ⟨K, hK, p, fun N B hB σ W w hW hbase => ?_⟩
  have hp : ∀ lo hi : ℕ, ((pieceBase hB σ lo hi).card : ℝ) ≤ W := fun lo hi =>
    le_trans (by exact_mod_cast card_le_card (pieceBase_subset hB σ lo hi)) hbase
  obtain ⟨hc, hf⟩ := h N B hB σ W w hW
  exact ⟨fun lo hi m E e h1 h2 h3 h4 => hc lo hi m E e h1 h2 h3 h4 (hp _ _),
    fun last fuel lo hi E e h1 h2 h3 h4 => hf last fuel lo hi E e h1 h2 h3 h4 (hp _ _)⟩

end MonoidProduct.Jones.EligibleFinding
