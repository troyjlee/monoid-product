import MonoidProduct.Stock.ColoredContinuationGeometry
import MonoidProduct.Stock.ColoredContinuationScalar
import MonoidProduct.Stock.ColoredContinuationProfiles

/-! Uniform physical continuation savings for actual guarded erasures. -/
namespace MonoidProduct.ColoredInversion

open scoped BigOperators
open StochasticWeights

variable {V : Type*} [LinearOrder V] {n : ℕ}

/-- The real-valued physical lengths used by the stochastic norm weights. -/
def erasureRealLengths (l r : Fin (n + 1)) (i : Fin 2) : ℝ := erasureLengths l r i

/-- Real and natural total surviving lengths agree exactly. -/
theorem erasureRealLengths_sum (l r : Fin (n + 1)) :
    (∑ i, erasureRealLengths l r i) = (erasureRemaining l r : ℝ) := by
  simp [erasureRealLengths, erasureRemaining]

/-- The real total length is precisely the parent length minus erased length. -/
theorem erasureRealLengths_sum_eq (l r : Fin (n + 1)) (hlr : l.val ≤ r.val) :
    (∑ i, erasureRealLengths l r i) = (n : ℝ) - (r.val - l.val : ℕ) := by
  rw [erasureRealLengths_sum, erasureRemaining_eq l r hlr]
  rw [Nat.cast_sub (show r.val - l.val ≤ n by have := r.isLt; omega)]

/-- Both actual real-valued child lengths are positive for a small erasure. -/
theorem small_erasure_real_pos (hn : 0 < n) (x : CWord n V) (p : Fin n)
    (l r : Fin (n + 1)) (hv : PrimaryValid x (.erase p l r))
    (hd : 8 * (r.val - l.val) ≤ n) (i : Fin 2) : 0 < erasureRealLengths l r i := by
  unfold erasureRealLengths
  exact_mod_cast valid_small_erasure_child_pos hn x p l r hv hd i

/-- Small actual erasures satisfy the balanced proportions required by the moment lemma. -/
theorem small_erasure_proportion_lower (hn : 0 < n) (x : CWord n V) (p : Fin n)
    (l r : Fin (n + 1)) (hv : PrimaryValid x (.erase p l r))
    (hd : 8 * (r.val - l.val) ≤ n) (i : Fin 2) :
    1 / 4 ≤ physicalQ (erasureRealLengths l r) i := by
  have hL := small_erasure_real_pos hn x p l r hv hd
  have hS := physical_total_pos hL
  have hlen : (n : ℝ) ≤ 4 * erasureRealLengths l r i := by
    unfold erasureRealLengths
    exact_mod_cast valid_small_erasure_child_lower x p l r hv hd i
  have he := erasureRealLengths_sum_eq l r (hv.2.1.trans hv.2.2.1.le)
  unfold physicalQ
  apply (le_div_iff₀ hS).mpr
  nlinarith [Nat.cast_nonneg (r.val - l.val) (α := ℝ)]

/-- Potential loss and central contraction control the exact normalized potential term. -/
theorem valid_small_erasure_root_mix_lower (hn : 0 < n) (x : CWord n V) (p : Fin n)
    (l r : Fin (n + 1)) (hv : PrimaryValid x (.erase p l r))
    (hd : 8 * (r.val - l.val) ≤ n) :
    (8 / 7 : ℝ) * (potential x - 2 * (r.val - l.val : ℕ) * Real.sqrt n) / n ≤
      Real.sqrt (∑ i, erasureRealLengths l r i) *
        mix (physicalQ (erasureRealLengths l r))
          (physicalF (erasureRealLengths l r) (erasurePotentials x l r)) := by
  have hL := small_erasure_real_pos hn x p l r hv hd
  rw [physical_root_mix_eq hL]
  apply weighted_potential_lower (erasureRealLengths l r) (erasurePotentials x l r)
    (Nat.cast_pos.mpr hn) (physical_total_pos hL)
  · rw [erasureRealLengths_sum_eq l r (hv.2.1.trans hv.2.2.1.le)]
    exact sub_le_self _ (Nat.cast_nonneg _)
  · exact hL
  · intro i
    unfold erasureRealLengths
    exact_mod_cast valid_erasure_child_upper x p l r hv i
  · intro i
    exact (erasurePotentials_bounds x l r i).1
  · exact valid_erasure_potential_loss x p l r hv

/-- The normalized stochastic saving yields the full physical profile saving
for each fixed valid small primary erasure. -/
theorem valid_small_erasure_saving {B v : ℝ} (hB : 0 ≤ B) (hn : 0 < n)
    (x : CWord n V) (p : Fin n) (l r : Fin (n + 1))
    (hv : PrimaryValid x (.erase p l r)) (hd : 8 * (r.val - l.val) ≤ n)
    (hcont : v ≤ 10000 * B * Real.sqrt (∑ i, erasureRealLengths l r i) -
      theta * B * (Real.sqrt (∑ i, erasureRealLengths l r i) *
        mix (physicalQ (erasureRealLengths l r))
          (physicalF (erasureRealLengths l r) (erasurePotentials x l r)))) :
    v ≤ profile B x - B * potential x / n / 10 := by
  have hlr := hv.2.1.trans hv.2.2.1.le
  have hdL : (r.val - l.val : ℕ) ≤ n := by have := r.isLt; omega
  apply ContinuationBudget.small_erasure_saving_physical (Φ := potential x) (Nat.cast_pos.mpr hn)
    (Nat.cast_nonneg _) (Nat.cast_le.mpr hdL) (intervalPotential_nonneg x 0 n) hB
  have hm := mul_le_mul_of_nonneg_left
    (valid_small_erasure_root_mix_lower hn x p l r hv hd)
    (show 0 ≤ theta * B by unfold theta; positivity)
  rw [erasureRealLengths_sum_eq l r hlr] at hcont hm
  norm_num [theta] at hm hcont
  have hg := hcont.trans (sub_le_sub_left hm
    (10000 * B * Real.sqrt ((n : ℝ) - (r.val - l.val : ℕ))))
  convert hg using 1 <;> ring

/-- The crude continuation estimate suffices for every large actual erasure,
including erasures with an empty child. -/
theorem valid_large_erasure_saving {B v : ℝ} (hB : 0 ≤ B) (hn : 0 < n)
    (x : CWord n V) (p : Fin n) (l r : Fin (n + 1))
    (hv : PrimaryValid x (.erase p l r)) (hd : n ≤ 8 * (r.val - l.val))
    (hcont : v ≤ 10000 * B * Real.sqrt (∑ i, erasureRealLengths l r i) / (1 - beta)) :
    v ≤ profile B x - B * potential x / n / 10 := by
  have hd' : (n : ℝ) / 8 ≤ (r.val - l.val : ℕ) := by
    have hh : (n : ℝ) ≤ 8 * (r.val - l.val : ℕ) := by exact_mod_cast hd
    linarith
  apply ContinuationBudget.large_erasure_saving_physical (Nat.cast_pos.mpr hn)
    (d := (r.val - l.val : ℕ)) hd'
    (potential_le x) hB
  simpa only [erasureRealLengths_sum_eq l r (hv.2.1.trans hv.2.2.1.le)] using hcont

/-- Terminal primary labels have zero continuation and the same physical saving. -/
theorem terminal_profile_saving {B : ℝ} (hB : 0 ≤ B) (hn : 0 < n) (x : CWord n V) :
    (0 : ℝ) ≤ profile B x - B * potential x / n / 10 :=
  ContinuationBudget.terminal_saving_physical (Nat.cast_pos.mpr hn) (potential_le x) hB

/-- The first physical profile is exactly the actual prefix child's profile. -/
theorem erasureChildProfile_left (B : ℝ) (x : CWord n V) (l r : Fin (n + 1)) :
    physicalChildProfile B (erasureRealLengths l r) (erasurePotentials x l r) 0 =
      profile B (subword x 0 l.val (by have := l.isLt; omega)) := by
  simp [physicalChildProfile, erasureRealLengths, erasureLengths, erasurePotentials, profile]

/-- The second physical profile is exactly the actual suffix child's profile. -/
theorem erasureChildProfile_right (B : ℝ) (x : CWord n V) (l r : Fin (n + 1)) :
    physicalChildProfile B (erasureRealLengths l r) (erasurePotentials x l r) 1 =
      profile B (subword x r.val n le_rfl) := by
  simp [physicalChildProfile, erasureRealLengths, erasureLengths, erasurePotentials, profile]

/-- Every actual small negative-side continuation saves potential, separately
for each supported auxiliary outcome. -/
theorem valid_small_negative_continuation {B : ℝ} (hB : 0 ≤ B) (hn : 0 < n)
    (x : CWord n V) (p : Fin n) (l r : Fin (n + 1))
    (hv : PrimaryValid x (.erase p l r)) (hd : 8 * (r.val - l.val) ≤ n)
    (u : Fin 2 → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    (∑ i, gamma (physicalQ (erasureRealLengths l r)) u i *
      physicalChildProfile B (erasureRealLengths l r) (erasurePotentials x l r) i) ≤
      profile B x - B * potential x / n / 10 := by
  apply valid_small_erasure_saving hB hn x p l r hv hd
  exact physical_negative_continuation_saving hB
    (small_erasure_real_pos hn x p l r hv hd) (erasurePotentials_bounds x l r) hu

/-- The selected positive child saves the same physical potential after averaging
its actual auxiliary law. The selected child index is fixed outside that law. -/
theorem valid_small_positive_continuation {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) {B : ℝ} (hB : 0 ≤ B) (hn : 0 < n)
    (x : CWord n V) (p : Fin n) (l r : Fin (n + 1))
    (hv : PrimaryValid x (.erase p l r)) (hd : 8 * (r.val - l.val) ≤ n)
    (u : Ω → Fin 2 → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hws : ∑ ω, w ω = 1)
    (hu : ∀ ω i, 0 ≤ u ω i ∧ u ω i ≤ 1)
    (hmean : ∀ i, physicalF (erasureRealLengths l r) (erasurePotentials x l r) i ≤
        expect w (fun ω => u ω i) ∧ expect w (fun ω => u ω i) ≤
          (1 + epsilon) * physicalF (erasureRealLengths l r) (erasurePotentials x l r) i)
    (hsecond : ∀ i, expect w (fun ω => (u ω i) ^ 2) ≤
      (1 + epsilon) * physicalF (erasureRealLengths l r) (erasurePotentials x l r) i)
    (k : Fin 2) :
    expect w (fun ω => physicalChildProfile B (erasureRealLengths l r)
      (erasurePotentials x l r) k / gamma (physicalQ (erasureRealLengths l r)) (u ω) k) ≤
      profile B x - B * potential x / n / 10 := by
  apply valid_small_erasure_saving hB hn x p l r hv hd
  exact physical_positive_continuation_saving w (erasureRealLengths l r)
    (erasurePotentials x l r) u hB (small_erasure_real_pos hn x p l r hv hd)
    (erasurePotentials_bounds x l r) hw hws
    (small_erasure_proportion_lower hn x p l r hv hd) hu hmean hsecond k

/-- The negative side of any large two-child erasure meets the same saving. -/
theorem valid_large_negative_continuation {B : ℝ} (hB : 0 ≤ B) (hn : 0 < n)
    (x : CWord n V) (p : Fin n) (l r : Fin (n + 1))
    (hv : PrimaryValid x (.erase p l r)) (hd : n ≤ 8 * (r.val - l.val))
    (hL : ∀ i, 0 < erasureRealLengths l r i)
    (u : Fin 2 → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    (∑ i, gamma (physicalQ (erasureRealLengths l r)) u i *
      physicalChildProfile B (erasureRealLengths l r) (erasurePotentials x l r) i) ≤
      profile B x - B * potential x / n / 10 := by
  apply valid_large_erasure_saving hB hn x p l r hv hd
  apply (physical_negative_continuation_crude hB hL (erasurePotentials_bounds x l r) hu).trans
  have hden : 0 < 1 - beta := by norm_num [beta]
  apply (le_div_iff₀ hden).mpr
  have hh : 0 ≤ 10000 * B * Real.sqrt (∑ i, erasureRealLengths l r i) := by positivity
  norm_num [beta] at hh ⊢
  linarith

/-- The selected positive child of a large two-child erasure meets the saving
pointwise, so no moment condition is needed in this case. -/
theorem valid_large_positive_continuation {B : ℝ} (hB : 0 ≤ B) (hn : 0 < n)
    (x : CWord n V) (p : Fin n) (l r : Fin (n + 1))
    (hv : PrimaryValid x (.erase p l r)) (hd : n ≤ 8 * (r.val - l.val))
    (hL : ∀ i, 0 < erasureRealLengths l r i)
    (u : Fin 2 → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (k : Fin 2) :
    physicalChildProfile B (erasureRealLengths l r) (erasurePotentials x l r) k /
      gamma (physicalQ (erasureRealLengths l r)) u k ≤
      profile B x - B * potential x / n / 10 := by
  apply valid_large_erasure_saving hB hn x p l r hv hd
  exact physical_positive_continuation_crude hB hL (erasurePotentials_bounds x l r) hu k

/-- A lone surviving child's weight-one profile also satisfies the large-erasure
saving, including the physical empty-child boundary cases. -/
theorem valid_large_single_child_continuation {B : ℝ} (hB : 0 ≤ B) (hn : 0 < n)
    (x : CWord n V) (p : Fin n) (l r : Fin (n + 1))
    (hv : PrimaryValid x (.erase p l r)) (hd : n ≤ 8 * (r.val - l.val))
    {m : ℕ} (z : CWord m V) (hm : m ≤ erasureRemaining l r) :
    profile B z ≤ profile B x - B * potential x / n / 10 := by
  apply valid_large_erasure_saving hB hn x p l r hv hd
  have hroot : Real.sqrt (m : ℝ) ≤ Real.sqrt (∑ i, erasureRealLengths l r i) := by
    rw [erasureRealLengths_sum]
    exact Real.sqrt_le_sqrt (Nat.cast_le.mpr hm)
  apply ((profile_bounds B hB z).2.trans
    (mul_le_mul_of_nonneg_left hroot (by positivity))).trans
  have hden : 0 < 1 - beta := by norm_num [beta]
  apply (le_div_iff₀ hden).mpr
  have hh : 0 ≤ 10000 * B * Real.sqrt (∑ i, erasureRealLengths l r i) := by positivity
  norm_num [beta] at hh ⊢
  linarith

end MonoidProduct.ColoredInversion
