import MonoidProduct.Dyck.M2.CentralPhysicalResets
import MonoidProduct.Dyck.M2.StratifiedMaskIsolation
import MonoidProduct.Dyck.M2.EligibleFinder

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Semantic bridge from fresh-mask isolation to a central signed reset -/
namespace MonoidProduct.M2
open MonoidProduct.Infix MonoidProduct.Infix.SeparatorRanks

/-- Selecting a block-coordinate site means exactly physical eligibility. -/
theorem stratified_selects_iff_mem {k b : ℕ} (σ : StratifiedMask k b) (q : StratifiedSite k b) :
    σ.Selects q ↔ (finProdFinEquiv q).val ∈ stratifiedPhysicalMask σ := by
  constructor
  · intro h
    refine Finset.mem_image.mpr ⟨q.1, Finset.mem_univ _, ?_⟩
    change (finProdFinEquiv (q.1, σ q.1)).val = (finProdFinEquiv q).val
    rw [show σ q.1 = q.2 from h]
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have he : (i, σ i) = q := finProdFinEquiv.injective (Fin.ext hi)
    rw [← he]
    rfl

/-- An isolated real reset makes the physical eligible predicate positive. -/
theorem isolated_physical_reset_positive {k b : ℕ} (x : M2Word (k * b))
    (σ : StratifiedMask k b) (e : StratifiedSite k b)
    (he : e ∈ physicalResetSites x) (hi : σ.Isolates (physicalResetSites x) e) :
    0 < localResetCount x (hostWindow (k * b)) (stratifiedPhysicalMask σ) := by
  change 0 < eligibleResetCount (extendWord x) _ _
  rw [← stratifiedResetCount_physical]
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hi.1⟩⟩

/-- A globally valid central signed pair is the successful output event for isolation. -/
def CentralResetEvent {n : ℕ} (x : M2Word n) : EligibleLabel n → Prop
  | .pair i j b => resetLabelValid x (i, j, b) ∧ i ∈ centralMarks (resetMarkerWord x)
  | _ => False

/-- On a uniquely central-isolating mask, every valid eligible pair is the central reset.
No distributional promise about the finder's choice of witness is necessary. -/
theorem isolated_pair_central {k b : ℕ} (x : M2Word (k * b))
    (σ : StratifiedMask k b) (hiso : σ.IsolatesIn (physicalResetSites x) (centralPhysicalResetSites x))
    (p : EligibleLabel (k * b)) (hp : p.isPair = true)
    (hv : p.LocalValid (hostWindow (k * b)) (stratifiedPhysicalMask σ) 0 x) :
    CentralResetEvent x p := by
  obtain ⟨e, he, hiso⟩ := hiso
  cases p with
  | zero => simp [EligibleLabel.isPair] at hp
  | fail => simp [EligibleLabel.isPair] at hp
  | split i j => simp [EligibleLabel.isPair] at hp
  | pair i j c =>
    obtain ⟨hi, hj, hpair, hxi, hxj⟩ := hv
    let q : StratifiedSite k b := finProdFinEquiv.symm i
    have hq : q ∈ physicalResetSites x := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [show finProdFinEquiv q = i from Equiv.apply_symm_apply _ _]
      exact (resetAt_true_iff x i).mpr ⟨j, hpair, hxi.trans hxj.symm⟩
    have hsel : σ.Selects q := (stratified_selects_iff_mem σ q).mpr (by
      rw [show finProdFinEquiv q = i from Equiv.apply_symm_apply _ _]
      exact (mem_eligible.mp hi).1)
    have hqe : q = e := hiso.2 q hq hsel
    have hcent : i ∈ centralMarks (resetMarkerWord x) := by
      have hqe' : q ∈ centralPhysicalResetSites x := hqe.symm ▸ he
      obtain ⟨z, hz, hzi⟩ := Finset.mem_image.mp hqe'
      have hzq : z = i := finProdFinEquiv.symm.injective hzi
      simpa only [hzq] using hz
    exact ⟨⟨hpair, hxi, hxj⟩, hcent⟩

/-- Every central signed pair is valid and progresses for every fixed terminal cutoff. -/
theorem centralResetEvent_progress {n : ℕ} (M : ℕ) (x : M2Word n) (p : EligibleLabel n)
    (hp : CentralResetEvent x p) :
    ∃ q : ResetLabel n, p = .pair q.1 q.2.1 q.2.2 ∧ resetLabelValid x q ∧
      ResetProgress M x (some (.inl q)) := by
  cases p with
  | zero => contradiction
  | fail => contradiction
  | split i j => contradiction
  | pair i j b =>
    exact ⟨(i,j,b), rfl, hp.1, central_reset_label_progress x (i,j,b) hp.1 hp.2⟩

end MonoidProduct.M2
