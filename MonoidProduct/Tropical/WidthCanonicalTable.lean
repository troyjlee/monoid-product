import MonoidProduct.Tropical.WidthParametricPathTables
import MonoidProduct.Tropical.WidthParametricCanonical

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Tropical.CappedProduct

/-- Every finite proper entry lifts its attaining original boundary vector from
one of the two previous-width full tables. No current-width solver is assumed. -/
theorem principalBoundary_valid {k n : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    {letter : S → TMat (k + 2)} (hL : ∀ a, IsUtri (letter a))
    {x : Fin n → S} {A B : FullTable (k + 1) n}
    (hA : A.Valid (fun a => leadingPrincipal (letter a)) x)
    (hB : B.Valid (fun a => trailingPrincipal (letter a)) x)
    (s t : Fin (k + 2)) (hp : ¬ (s = 0 ∧ t = Fin.last (k + 1)))
    (hf : linProd letter n x s t ≠ ⊥) :
    principalBoundary A B s t ∈ tpathMono n s t ∧
      tpathWeight letter x (principalBoundary A B s t) = linProd letter n x s t := by
  have hst : s ≤ t := le_of_not_gt (fun h => hf ((isUtri_linProd hL n x).below s t h))
  by_cases hl : s.val < k + 1 ∧ t.val < k + 1
  · let a : Fin (k + 1) := ⟨s.val, hl.1⟩
    let b : Fin (k + 1) := ⟨t.val, hl.2⟩
    have ha : a.castSucc = s := Fin.ext rfl
    have hb : b.castSucc = t := Fin.ext rfl
    have hm : A.matrix a b = linProd letter n x s t := by
      rw [hA.1, ← leadingPrincipal_linProd hL]
      change linProd letter n x a.castSucc b.castSucc = _
      rw [ha, hb]
    have hv := hA.2 a b (hm ▸ hf)
    simp only [principalBoundary, dite_eq_left hl]
    refine ⟨?_, ?_⟩
    · simpa only [ha, hb] using leading_path_mem hv.1
    · exact hv.2.trans hm
  · have hr : 0 < s.val ∧ 0 < t.val := by
      have hs : s.val ≤ t.val := hst
      have ht : t.val = k + 1 := by omega
      have hs0 : s.val ≠ 0 := by
        intro hz
        apply hp
        exact ⟨Fin.ext hz, Fin.ext ht⟩
      omega
    let a : Fin (k + 1) := ⟨s.val - 1, by omega⟩
    let b : Fin (k + 1) := ⟨t.val - 1, by omega⟩
    have ha : a.succ = s := Fin.ext (by simp only [Fin.val_succ]; dsimp [a]; omega)
    have hb : b.succ = t := Fin.ext (by simp only [Fin.val_succ]; dsimp [b]; omega)
    have hm : B.matrix a b = linProd letter n x s t := by
      rw [hB.1, ← trailingPrincipal_linProd hL]
      change linProd letter n x a.succ b.succ = _
      rw [ha, hb]
    have hv := hB.2 a b (hm ▸ hf)
    simp only [principalBoundary, dite_eq_right hl, dite_eq_left hr]
    refine ⟨?_, ?_⟩
    · simpa only [ha, hb] using trailing_path_mem hv.1
    · exact hv.2.trans hm


end MonoidProduct.Tropical.CappedProduct
