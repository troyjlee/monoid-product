import MonoidProduct.Tropical.HiddenAtoms.Utri.MacroLocator
import MonoidProduct.Tropical.HiddenAtoms.Utri.MacroOr
import MonoidProduct.Tropical.HiddenAtoms.Utri.SmallWidth

set_option linter.style.header false

/-!
# The width step and hidden unitriangular products of every width

The end of `hid:sources` (`hid:threshold-cost`) and the pure induction of
`square-root-products-and-optimization.tex`, completing `hid:unitriangular`.

* `thresholdBound_step`: the full products of pure width `k + 3` with coefficient `C` give the
  top thresholds of pure width `k + 4` with coefficient `thresholdConst C = 10^12 accConst C`.
  For a host of mass `L ≥ 1` the dyadic tree has depth `D = ⌈log₂ L⌉`, so `2^D < 2L`.  First
  the last hull `q` of the whole tree (`lastHull`, `80 a √(2^D)`); without a hull the
  threshold is false (`not_threshold_of_no_hull`).  Otherwise, on the fiber of `q`, the hidden
  neighbour OR (`hasProfile_neighborOr`, `10^7 c' √L`) on the macro-atom partition, whose
  locator (`hasLocator_macroPart`) has coefficient `c' = locConst C (1 + K) c`; it is the top
  threshold by `threshold_iff_target`.  An empty host costs nothing.
* `pureBound_step`: the numerical completion (`pureBound_of_thresholdBound`) turns this into
  the full products of pure width `k + 4`.
* `pureConst k`: the coefficients of the pure induction, from `pureBound_zero`, `pureBound_one`,
  `pureBound_two`, `pureBound_three` and the width step; `pureBound_all k`.
* `utriBound_all k` (`hid:unitriangular`): hidden unitriangular products of every width `k`
  with coefficient `utriConst k = 2^(k+1) ∑_{r ≤ k} pureConst r`, uniform over all finite
  numerical alphabets, and `qQueryOn_product_le_utriConst`, the bounded-error native query
  cap `8192 (1 + utriConst k (1 + K) c √L)`.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.ExactHistory

variable {k : ℕ}

/-- The coefficient of the top thresholds of the width step. -/
def thresholdConst (C : ℝ) : ℝ := 10 ^ 12 * accConst C

theorem thresholdConst_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ thresholdConst C := by
  unfold thresholdConst
  have := accConst_nonneg hC
  positivity

/-- Depth of the dyadic tree. -/
private theorem ws_clog {n : ℕ} (hn : 1 ≤ n) :
    n ≤ 2 ^ Nat.clog 2 n ∧ 2 ^ Nat.clog 2 n ≤ 2 * n := by
  refine ⟨Nat.le_pow_clog (by norm_num) n, ?_⟩
  rcases Nat.lt_or_ge 1 n with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have h2 := Nat.clog_pos (b := 2) (by norm_num) h
    have h3 : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
      rw [← pow_succ']
      congr 1
      rw [Nat.pred_eq_sub_one]
      omega
    omega
  · have : n = 1 := by omega
    subst this
    simp [Nat.clog_one_right]

/-- **Top thresholds of pure width `k + 4`** from the full products of pure width `k + 3`
(`hid:threshold-cost`). -/
theorem thresholdBound_step {C : ℝ} (hC : 0 ≤ C) (hP : PureBound (k + 3) C) :
    ThresholdBound (k + 4) (thresholdConst C) := by
  intro X P I S _ _ _ _ A read c K hc hK hS L hL τ
  classical
  have ha : 0 ≤ accConst C * (1 + K) * c :=
    mul_nonneg (mul_nonneg (accConst_nonneg hC) (by linarith)) hc
  have hlh := A.lo_le_hi
  rcases Nat.eq_zero_or_pos (A.hi - A.lo) with h0 | hpos
  · have hfalse : ∀ x, decide ((τ : Trop) < topEntry (product A L x)) = false := by
      intro x
      have : product A L x = tone (k + 4) := hprod_of_le L (by simp only; omega)
      rw [this, topEntry_succ]
      simp [tone]
    refine (HasProfile.const read _ fun x y => by rw [hfalse x, hfalse y]).mono fun _ => ?_
    rw [h0]
    simp
  · obtain ⟨hD1, hD2⟩ := ws_clog hpos
    set D := Nat.clog 2 (A.hi - A.lo)
    have hD : A.hi ≤ A.lo + 2 ^ D := by omega
    have hf := hasProfile_lastHull (D := D) hP hC hc hK hS hL τ (a := A.lo)
      (b := A.lo + 2 ^ D) le_rfl (by omega) le_rfl
    have hc' : 0 ≤ locConst C * (1 + K) * c :=
      mul_nonneg (mul_nonneg (locConst_nonneg hC) (by linarith)) hc
    have hd0 : 0 ≤ 10 ^ 7 * (locConst C * (1 + K) * c) *
        Real.sqrt ((A.hi - A.lo : ℕ) : ℝ) := by positivity
    have hseq := hf.seq (g := fun x => decide ((τ : Trop) < topEntry (product A L x)))
      (d := fun _ => 10 ^ 7 * (locConst C * (1 + K) * c) * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ))
      fun o => ?_
    · refine (hseq.output _ fun x y hxy => congrArg Prod.snd hxy).mono fun _ => ?_
      rw [Nat.add_sub_cancel_left]
      have hsn := Real.sqrt_nonneg ((A.hi - A.lo : ℕ) : ℝ)
      have hs : Real.sqrt ((2 ^ D : ℕ) : ℝ) ≤ 2 * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact_mod_cast (by omega : 2 ^ D ≤ 4 * (A.hi - A.lo))
      unfold thresholdConst locConst
      linarith [mul_le_mul_of_nonneg_left hs ha, mul_nonneg ha hsn]
    · rcases o with _ | q
      · refine (HasProfile.const _ _ fun y z => ?_).mono fun _ => hd0
        have hy := not_threshold_of_no_hull hL hD (lastHull_root_eq_none_iff.1 y.2)
        have hz := not_threshold_of_no_hull hL hD (lastHull_root_eq_none_iff.1 z.2)
        simp only [hy, hz, decide_false]
      · have hloc := hasLocator_macroPart hP hC hc hK hS hL τ q hD
          (fun y : {x // lastHull (D := D) A L τ x A.lo (A.lo + 2 ^ D) = some q} => y.1)
          fun y => lastHull_root_eq_some_iff.1 y.2
        have h : HasProfile
            (fun y : {x // lastHull (D := D) A L τ x A.lo (A.lo + 2 ^ D) = some q} => read y.1)
            (fun y => target (macroPart A L τ q) (vFlag τ) (eFlag τ) (A.lo, A.hi) y.1)
            (fun _ => 10 ^ 7 * (locConst C * (1 + K) * c) *
              Real.sqrt ((A.hi - A.lo : ℕ) : ℝ)) :=
          hasProfile_neighborOr hloc hc' (vFlag τ) (eFlag τ)
        have e : ∀ y : {x // lastHull (D := D) A L τ x A.lo (A.lo + 2 ^ D) = some q},
            target (macroPart A L τ q) (vFlag τ) (eFlag τ) (A.lo, A.hi) y.1 =
              decide ((τ : Trop) < topEntry (product A L y.1)) := fun y => by
          rw [Bool.eq_iff_iff, decide_eq_true_iff]
          exact (threshold_iff_target hL (lastHull_root_eq_some_iff.1 y.2)).symm
        exact h.ofKer fun y z => by rw [e y, e z]

/-- **The width step**: full products of pure width `k + 4` from those of width `k + 3`. -/
theorem pureBound_step {C : ℝ} (hC : 0 ≤ C) (hP : PureBound (k + 3) C) :
    PureBound (k + 4) (completionConst C (thresholdConst C)) :=
  pureBound_of_thresholdBound (k := k + 2) hC (thresholdConst_nonneg hC) hP
    (thresholdBound_step hC hP)

/-- The coefficients of the pure induction. -/
noncomputable def pureConst : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => widthTwoConst
  | 3 => widthThreeConst
  | k + 4 => completionConst (pureConst (k + 3)) (thresholdConst (pureConst (k + 3)))

theorem pureConst_nonneg : ∀ k, 0 ≤ pureConst k
  | 0 => le_rfl
  | 1 => le_rfl
  | 2 => widthTwoConst_nonneg
  | 3 => widthThreeConst_nonneg
  | k + 4 => by
    have h := pureConst_nonneg (k + 3)
    have ht := thresholdConst_nonneg h
    change 0 ≤ completionConst _ _
    unfold completionConst
    positivity

/-- **Pure hidden products of every width** (`hid:pure-base` and the width step). -/
theorem pureBound_all : ∀ k, PureBound k (pureConst k)
  | 0 => pureBound_zero
  | 1 => pureBound_one
  | 2 => pureBound_two
  | 3 => pureBound_three
  | k + 4 => pureBound_step (pureConst_nonneg (k + 3)) (pureBound_all (k + 3))

/-- The coefficient of hidden unitriangular products of width `k`. -/
noncomputable def utriConst (k : ℕ) : ℝ := 2 ^ (k + 1) * ∑ r ∈ range (k + 1), pureConst r

theorem utriConst_nonneg (k : ℕ) : 0 ≤ utriConst k := by
  unfold utriConst
  have := sum_nonneg fun r (_ : r ∈ range (k + 1)) => pureConst_nonneg r
  positivity

/-- **Hidden unitriangular products of every width** (`hid:unitriangular`): on every strong
hidden-atom interface, the full product of unitriangular letters of width `k` has profile
`utriConst k (1 + K) c √L`; the coefficient is fixed before the partition, the source and the
letters, hence uniform over all finite numerical alphabets. -/
theorem utriBound_all (k : ℕ) : UtriBound k (utriConst k) := by
  have hsum : 0 ≤ ∑ r ∈ range (k + 1), pureConst r :=
    sum_nonneg fun r _ => pureConst_nonneg r
  refine utriBound_of_pureBound hsum fun r hr => (pureBound_all r).mono ?_
  exact single_le_sum (f := pureConst) (fun r _ => pureConst_nonneg r)
    (mem_range.2 (Nat.lt_succ_of_le hr))

/-- **The bounded-error query cap of hidden unitriangular products of every width**, on the
original physical source. -/
theorem qQueryOn_product_le_utriConst {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I]
    [DecidableEq I] [Fintype S] [DecidableEq S] (A : Partition X P) (read : X → I → S)
    {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (hS : A.HasStrongInterface read c K)
    (L : ℕ × ℕ × P → TMat k) (hL : ∀ w, IsUtri (L w)) :
    (QuantumQueryComplexity.qQueryOn read (product A L) (1 / 3) : ℝ) ≤
      8192 * (1 + utriConst k * (1 + K) * c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ)) :=
  qQueryOn_product_le (utriBound_all k) (utriConst_nonneg k) A read hc hK hS L hL

end MonoidProduct.HiddenAtoms.Unitriangular
