import MonoidProduct.Dyck.M2.StratifiedPhysical

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Deterministic physical density of every stratified mask

A nonempty subwindow contains every selected site of its interior whole blocks.
Only the two boundary blocks can be partially omitted. The conclusion holds
for every mask, rather than with high probability.
-/
namespace MonoidProduct.M2

/-- Interior whole blocks of a physical subwindow. -/
def interiorBlocks {k : ℕ} (b : ℕ) (J : Window) : Finset (Fin k) :=
  Finset.univ.filter fun i => J.lo / b + 1 ≤ i.val ∧ i.val < J.hi / b

/-- A subwindow's upper block quotient cannot exceed the public block count. -/
theorem window_block_quotient_le {k b : ℕ} (hb : 0 < b) {J : Window}
    (hJ : J.Within (hostWindow (k * b))) : J.hi / b ≤ k := by
  have hhi : J.hi ≤ k * b := hJ.2
  exact (Nat.div_le_div_right hhi).trans_eq (Nat.mul_div_cancel k hb)

/-- Interior whole-block count is the corresponding integer quotient interval. -/
theorem interiorBlocks_card {k b : ℕ} (hb : 0 < b) {J : Window}
    (hJ : J.Within (hostWindow (k * b))) :
    (interiorBlocks (k := k) b J).card = J.hi / b - (J.lo / b + 1) := by
  have hhi := window_block_quotient_le hb hJ
  have he : (interiorBlocks (k := k) b J).card =
      (Finset.Ico (J.lo / b + 1) (J.hi / b)).card := by
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ he
      exact Fin.ext he
    · intro t ht
      have hh := Finset.mem_Ico.mp ht
      exact ⟨⟨t, lt_of_lt_of_le hh.2 hhi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩, rfl⟩
  simpa only [Nat.card_Ico] using he

/-- Each interior whole block contributes its selected physical site to the subwindow. -/
theorem interiorBlock_selected_mem {k b : ℕ} (σ : StratifiedMask k b) (J : Window)
    (i : Fin k) (hi : i ∈ interiorBlocks b J) :
    (stratifiedEmb σ i).val ∈ eligible J (stratifiedPhysicalMask σ) := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (σ i).isLt
  obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hi).2
  have hdivlo := Nat.mod_add_div J.lo b
  have hmodlo := Nat.mod_lt J.lo hb
  have hdivhi := Nat.mod_add_div J.hi b
  have hmodhi := Nat.zero_le (J.hi % b)
  have hleft := Nat.mul_le_mul_left b hlo
  have hright := Nat.mul_le_mul_left b (show i.val + 1 ≤ J.hi / b from hhi)
  have hoff := (σ i).isLt
  refine mem_eligible.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  · rw [stratifiedEmb_val]
    nlinarith
  · rw [stratifiedEmb_val]
    nlinarith

/-- Counting the selected sites of whole blocks gives a pointwise local eligible-count lower bound. -/
theorem interiorBlocks_le_eligible {k b : ℕ} (σ : StratifiedMask k b) (J : Window) :
    (interiorBlocks (k := k) b J).card ≤ eligibleSize J (stratifiedPhysicalMask σ) := by
  have he : (interiorBlocks (k := k) b J).card =
      ((interiorBlocks (k := k) b J).image (fun i => (stratifiedEmb σ i).val)).card := by
    rw [Finset.card_image_of_injective _ (fun i j h => (stratifiedEmb_strictMono σ).injective (Fin.ext h))]
  rw [he]
  apply Finset.card_le_card
  intro t ht
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
  exact interiorBlock_selected_mem σ J i hi

/-- At most two partially occupied boundary blocks supplement the full-block count. -/
theorem stratified_window_length_le {k b : ℕ} (hb : 0 < b) (σ : StratifiedMask k b)
    {J : Window} (hJ : J.Within (hostWindow (k * b))) :
    J.length ≤ b * (eligibleSize J (stratifiedPhysicalMask σ) + 2) := by
  by_cases hne : J.lo < J.hi
  · have hi := interiorBlocks_le_eligible σ J
    rw [interiorBlocks_card hb hJ] at hi
    have hquot : J.hi / b ≤ J.lo / b + eligibleSize J (stratifiedPhysicalMask σ) + 1 := by omega
    have hmul := Nat.mul_le_mul_left b hquot
    have hdivlo := Nat.mod_add_div J.lo b
    have hdivhi := Nat.mod_add_div J.hi b
    have hmodlo := Nat.zero_le (J.lo % b)
    have hmodhi := Nat.mod_lt J.hi hb
    have hsub : J.length + J.lo = J.hi := by dsimp [Window.length]; omega
    nlinarith
  · have hzero : J.length = 0 := by dsimp [Window.length]; omega
    rw [hzero]
    exact Nat.zero_le _

/-- Every stratified mask satisfies the required density property on every
physical subwindow containing at least one eligible coordinate. -/
theorem stratifiedPhysicalMask_density {k b : ℕ} (hb : 0 < b) (σ : StratifiedMask k b) :
    EligibleDensity b (hostWindow (k * b)) (stratifiedPhysicalMask σ) := by
  refine ⟨hb, ?_⟩
  intro J hJ hpos
  have h := stratified_window_length_le hb σ hJ
  have hc : eligibleSize J (stratifiedPhysicalMask σ) + 2 ≤
      4 * eligibleSize J (stratifiedPhysicalMask σ) := by omega
  have hm := Nat.mul_le_mul_left b hc
  calc
    _ ≤ b * (eligibleSize J (stratifiedPhysicalMask σ) + 2) := h
    _ ≤ b * (4 * eligibleSize J (stratifiedPhysicalMask σ)) := hm
    _ = _ := by ring

end MonoidProduct.M2
