import MonoidProduct.Dyck.M2.ResetGeometryReindex
import MonoidProduct.Dyck.M2.ResetGeometryRetained

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Retained-endpoint physical subwords for capped reset-count evaluation -/
namespace MonoidProduct.M2

/-- Physical prefix embedding retaining its right endpoint. -/
def retainedLeftEmb {n : ℕ} (i : Fin n) (a : Fin (i.val + 1)) : Fin n :=
  ⟨a.val, by have := a.isLt; have := i.isLt; omega⟩

/-- Physical suffix embedding retaining its left endpoint. -/
def retainedRightEmb {n : ℕ} (j : Fin n) (a : Fin (n - j.val)) : Fin n :=
  ⟨j.val + a.val, by have := a.isLt; have := j.isLt; omega⟩

theorem retainedLeftEmb_injective {n : ℕ} (i : Fin n) : Function.Injective (retainedLeftEmb i) := by
  intro a b h
  apply Fin.ext
  have hv := congrArg (fun z : Fin n => z.val) h
  exact hv

theorem retainedRightEmb_injective {n : ℕ} (j : Fin n) : Function.Injective (retainedRightEmb j) := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  dsimp [retainedRightEmb] at this
  omega

def retainedLeftWord {n : ℕ} (x : M2Word n) (i : Fin n) : M2Word (i.val + 1) :=
  x ∘ retainedLeftEmb i

def retainedRightWord {n : ℕ} (x : M2Word n) (j : Fin n) : M2Word (n - j.val) :=
  x ∘ retainedRightEmb j

theorem retainedLeft_eq_physical {n : ℕ} (x : M2Word n) (i : Fin n) :
    retainedLeftWord x i = physicalWindowWord (extendWord x) ((hostWindow n).leftChild i.val) := by
  funext a
  simpa only [retainedLeftWord, Function.comp_apply, physicalWindowWord,
    Window.leftChild, hostWindow, Nat.zero_add, retainedLeftEmb]
    using (extendWord_fin x (retainedLeftEmb i a)).symm

theorem retainedRight_eq_physical {n : ℕ} (x : M2Word n) (j : Fin n) :
    retainedRightWord x j = physicalWindowWord (extendWord x) ((hostWindow n).rightChild j.val) := by
  funext a
  exact (extendWord_fin x (retainedRightEmb j a)).symm

/-- Retained endpoint subword reset counts add with the selected pivot reset. -/
theorem resetCount_retained_split {n : ℕ} (x : M2Word n) (p : ResetLabel n)
    (hp : resetLabelValid x p) :
    resetCount x = resetCount (retainedLeftWord x p.1) +
      resetCount (retainedRightWord x p.2.1) + 1 := by
  have hl := resetCount_physicalWindowWord_host x ((hostWindow n).leftChild p.1.val)
    (by dsimp [Window.leftChild, hostWindow]; omega)
  have hr := resetCount_physicalWindowWord_host x ((hostWindow n).rightChild p.2.1.val) le_rfl
  have hl' := (congrArg (@resetCount (p.1.val + 1))
    (retainedLeft_eq_physical x p.1)).trans hl
  have hr' := (congrArg (@resetCount (n - p.2.1.val))
    (retainedRight_eq_physical x p.2.1)).trans hr
  rw [hl', hr']
  apply eligibleResetCount_same_split
  · exact mem_eligible.mpr ⟨Finset.mem_range.mpr p.1.isLt, Nat.zero_le _, p.1.isLt⟩
  · exact mem_positions.mpr ⟨Nat.zero_le _, p.2.1.isLt⟩
  · exact hp.1
  · simpa using hp.2.1.trans hp.2.2.symm

/-- The retained endpoint product factorization discards only the idle open gap. -/
theorem lazyProduct_retained_split {n : ℕ} (x : M2Word n) (p : ResetLabel n)
    (hp : resetLabelValid x p) :
    lazyProduct n x = lazyProduct (p.1.val + 1) (retainedLeftWord x p.1) *
      lazyProduct (n - p.2.1.val) (retainedRightWord x p.2.1) := by
  rw [← windowProduct_host]
  have hij := hp.1.1
  rw [windowProduct_cut (extendWord x) (hostWindow n) (p.1.val + 1)
    (by simp [hostWindow]) (by dsimp [hostWindow]; omega)]
  change windowProduct (extendWord x) ⟨0, p.1.val + 1⟩ *
    windowProduct (extendWord x) ⟨p.1.val + 1, n⟩ = _
  rw [windowProduct_cut (extendWord x) ⟨p.1.val + 1, n⟩ p.2.1.val
    (by dsimp; omega) (by exact p.2.1.isLt.le)]
  have hgap : windowProduct (extendWord x) ⟨p.1.val + 1, p.2.1.val⟩ = 1 := by
    apply windowProduct_idle
    intro t ht
    have ht' := mem_positions.mp ht
    exact hp.1.2.2.2 t (by dsimp at ht'; omega) ht'.2
  rw [hgap, one_mul, windowProduct_eq_lazyProduct, windowProduct_eq_lazyProduct,
    retainedLeft_eq_physical, retainedRight_eq_physical]
  rfl

end MonoidProduct.M2
