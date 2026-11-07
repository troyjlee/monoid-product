import MonoidProduct.Dyck.M2.StratifiedDensity

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Public eligible-count caps for shrinking physical windows -/
namespace MonoidProduct.M2

/-- Dividing a selected physical coordinate by block size recovers its block. -/
theorem stratifiedEmb_div {k b : ℕ} (hb : 0 < b) (σ : StratifiedMask k b) (i : Fin k) :
    (stratifiedEmb σ i).val / b = i.val := by
  rw [stratifiedEmb_val, Nat.add_comm, Nat.add_mul_div_left _ _ hb,
    Nat.div_eq_of_lt (σ i).isLt, Nat.zero_add]

/-- The block quotient is injective on the physical selected mask. -/
theorem stratified_block_injOn {k b : ℕ} (hb : 0 < b) (σ : StratifiedMask k b) :
    Set.InjOn (fun t : ℕ => t / b) (stratifiedPhysicalMask σ) := by
  intro u hu v hv he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  change (stratifiedEmb σ i).val / b = (stratifiedEmb σ j).val / b at he
  rw [stratifiedEmb_div hb, stratifiedEmb_div hb] at he
  have hij : i = j := Fin.ext he
  rw [hij]

/-- A local physical window meets at most the quotient interval's number of blocks. -/
theorem stratified_local_count_quotient {k b : ℕ} (hb : 0 < b) (σ : StratifiedMask k b)
    (J : Window) :
    eligibleSize J (stratifiedPhysicalMask σ) ≤ J.hi / b + 1 - J.lo / b := by
  classical
  have hi : Set.InjOn (fun t : ℕ => t / b) (eligible J (stratifiedPhysicalMask σ)) := by
    intro u hu v hv he
    exact stratified_block_injOn hb σ (mem_eligible.mp hu).1 (mem_eligible.mp hv).1 he
  have hcard := Finset.card_image_iff.mpr hi
  have hsub : (eligible J (stratifiedPhysicalMask σ)).image (fun t => t / b) ⊆
      Finset.Ico (J.lo / b) (J.hi / b + 1) := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    have hju := (mem_eligible.mp hu).2
    exact Finset.mem_Ico.mpr ⟨Nat.div_le_div_right hju.1,
      Nat.lt_succ_of_le (Nat.div_le_div_right hju.2.le)⟩
  have h := Finset.card_le_card hsub
  rw [hcard, Nat.card_Ico] at h
  exact h

/-- An interval of physical length at most one block contains at most three eligible sites. -/
theorem stratified_local_count_small {k b : ℕ} (hb : 0 < b) (σ : StratifiedMask k b)
    (J : Window) (hlen : J.length ≤ b) :
    eligibleSize J (stratifiedPhysicalMask σ) ≤ 3 := by
  by_cases hJ : J.lo ≤ J.hi
  · have hq := stratified_local_count_quotient hb σ J
    have hdivlo := Nat.mod_add_div J.lo b
    have hdivhi := Nat.mod_add_div J.hi b
    have hmlo := Nat.mod_lt J.lo hb
    have hmhi := Nat.zero_le (J.hi % b)
    have hquot : J.lo / b ≤ J.hi / b := Nat.div_le_div_right hJ
    have hlen' : J.hi ≤ J.lo + b := by dsimp [Window.length] at hlen; omega
    have hstep : J.hi / b ≤ J.lo / b + 2 := by
      by_contra hn
      have hgt : J.lo / b + 3 ≤ J.hi / b := by omega
      have hm := Nat.mul_le_mul_left b hgt
      nlinarith
    omega
  · have he : eligible J (stratifiedPhysicalMask σ) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hh := (mem_eligible.mp hi).2
      omega
    simp [eligibleSize, he]

/-- For windows at least one block long, the public eligible count has the
linear physical-length cap needed by each detector in the shrinking finder. -/
theorem stratified_local_count_large {k b : ℕ} (hb : 0 < b) (σ : StratifiedMask k b)
    (J : Window) (hlen : b ≤ J.length) :
    b * eligibleSize J (stratifiedPhysicalMask σ) ≤ 3 * J.length := by
  have hJ : J.lo ≤ J.hi := by dsimp [Window.length] at hlen; omega
  have hq := stratified_local_count_quotient hb σ J
  have hquot : J.lo / b ≤ J.hi / b := Nat.div_le_div_right hJ
  have he : (J.hi / b + 1 - J.lo / b) + J.lo / b = J.hi / b + 1 := by omega
  have hm := Nat.mul_le_mul_left b hq
  have hdivlo := Nat.mod_add_div J.lo b
  have hdivhi := Nat.mod_add_div J.hi b
  have hmlo := Nat.mod_lt J.lo hb
  have hmhi := Nat.zero_le (J.hi % b)
  have hlen' : J.length + J.lo = J.hi := by dsimp [Window.length]; omega
  have hehe := congrArg (fun t => b * t) he
  nlinarith

end MonoidProduct.M2
