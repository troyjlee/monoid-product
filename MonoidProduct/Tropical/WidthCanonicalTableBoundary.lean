import MonoidProduct.Tropical.PureTransitionProduct
import Mathlib.Order.Interval.Finset.Fin

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.PureTransitionCodes

/-- The original boundary state is the number of transitions strictly before
that boundary. This decoder uses only the retained original-position tuple. -/
def boundary {k n : ℕ} (p : Positions k n) (i : Fin (n + 1)) : Fin (k + 1) :=
  ⟨(Finset.univ.filter fun r => (p r).val < i.val).card, by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin k))
      (fun r => (p r).val < i.val)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega⟩

/-- The tuple boundary starts at zero, ends at the last state, and is monotone,
including the empty tuple and empty word. -/
theorem boundary_mem {k n : ℕ} (p : Positions k n) :
    boundary p ∈ tpathMono n 0 (Fin.last k) := by
  refine mem_tpathMono.mpr ⟨?_, ?_, ?_⟩
  · apply Fin.ext
    simp [boundary]
  · apply Fin.ext
    simp [boundary, (p _).isLt]
  · intro i
    change (Finset.univ.filter fun r => (p r).val < i.val).card ≤
      (Finset.univ.filter fun r => (p r).val < i.val + 1).card
    apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact Nat.lt_trans hr (Nat.lt_succ_self _)

/-- At a selected transition the boundary is its source state. -/
theorem boundary_at {k n : ℕ} {p : Positions k n} (hp : StrictMono p) (r : Fin k) :
    boundary p (p r).castSucc = r.castSucc := by
  apply Fin.ext
  change (Finset.univ.filter fun s => (p s).val < (p r).val).card = r.val
  have he : (Finset.univ.filter fun s => (p s).val < (p r).val) = Finset.Iio r := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact hp.lt_iff_lt
  rw [he, Fin.card_Iio]

/-- Immediately after a selected transition the boundary is its target state. -/
theorem boundary_after {k n : ℕ} {p : Positions k n} (hp : StrictMono p) (r : Fin k) :
    boundary p (p r).succ = r.succ := by
  apply Fin.ext
  change (Finset.univ.filter fun s => (p s).val < (p r).val + 1).card = r.val + 1
  have he : (Finset.univ.filter fun s => (p s).val < (p r).val + 1) = Finset.Iic r := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
      Nat.lt_succ_iff]
    exact hp.le_iff_le
  rw [he, Fin.card_Iic]

/-- Away from retained transition positions, the boundary remains stationary. -/
theorem boundary_stay {k n : ℕ} (p : Positions k n) (i : Fin n)
    (hi : ∀ r, p r ≠ i) : boundary p i.castSucc = boundary p i.succ := by
  apply Fin.ext
  change (Finset.univ.filter fun r => (p r).val < i.val).card =
    (Finset.univ.filter fun r => (p r).val < i.val + 1).card
  apply congrArg Finset.card
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hn : (p r).val ≠ i.val := fun h => hi r (Fin.ext h)
  change (p r).val < i.val ↔ (p r).val < i.val + 1
  omega

/-- Summing the original path edges gives exactly the retained adjacent fields.
All unselected letters contribute their zero diagonal, with no extra queries. -/
theorem boundary_weight {S : Type} [Fintype S] [DecidableEq S] {k n : ℕ}
    {letter : S → TMat (k + 1)} (hL : ∀ a, IsPure (letter a))
    (x : Fin n → S) {p : Positions k n} (hp : StrictMono p) :
    tpathWeight letter x (boundary p) =
      weight (fun r i => letter (x i) r.castSucc r.succ) p := by
  classical
  let f : Fin n → Trop := fun i => letter (x i) (boundary p i.castSucc) (boundary p i.succ)
  change ∑ i, f i = _
  have he : ∑ i ∈ Finset.univ.image p, f i = ∑ i : Fin n, f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hn : ∀ r, p r ≠ i := by
      intro r hr
      exact hi (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
    dsimp [f]
    rw [boundary_stay p i hn]
    exact (hL _).diag _
  rw [← he, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro r _
    dsimp [f]
    rw [boundary_at hp, boundary_after hp]
  · intro a _ b _ h
    exact hp.injective h

end MonoidProduct.PureTransitionCodes
