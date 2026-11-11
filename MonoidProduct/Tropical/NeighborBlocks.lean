import MonoidProduct.Tropical.BlockCross
import MonoidProduct.Tropical.PureDeletion
import MonoidProduct.Tropical.TropicalAdjacent
set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Neighboring-block threshold identity

The actual product of unitriangular blocks satisfying the deletion and
self-cross inequalities is positive exactly when a block is internally
positive or two neighboring blocks have a positive cross. For saturated
pure blocks, every required matrix inequality is derived from the widest
switching theorem. No block-product or query-algorithm identity is assumed.
-/

namespace MonoidProduct.Tropical.Deletion

variable {k s : ℕ}

/-- The exact neighboring-block identity from the matrix deletion and weak
self-cross hypotheses. The conclusion concerns the actual ordered product;
the edge disjunction uses adjacent indices and one common interior state. -/
theorem linProd_gt_iff_adjacent_cross_gt (M : Fin s → TMat k)
    (hM : ∀ a, IsUtri (M a)) {p q : Fin k} (hpq : p < q) (τ : ℝ)
    (hdom : ∀ a i j, p < i → i < j → j < q →
      M a i j + (τ : Trop) ≤ M a p j + M a i q)
    (hself : ∀ a t, p < t → t < q → (τ : Trop) ≤ M a p t + M a t q) :
    (τ : Trop) < linProd M s id p q ↔
      (∃ a, (τ : Trop) < M a p q) ∨
      (∃ a b t, a.val + 1 = b.val ∧ p < t ∧ t < q ∧
        (τ : Trop) < M a p t + M b t q) := by
  rw [linProd_gt_iff_block_cross_gt M hM hpq τ hdom]
  apply or_congr Iff.rfl
  let r : Fin s → {t : Fin k // p < t ∧ t < q} → Trop := fun a t => M a p t.1
  let c : Fin s → {t : Fin k // p < t ∧ t < q} → Trop := fun a t => M a t.1 q
  have hs : ∀ a t, (τ : Trop) ≤ r a t + c a t :=
    fun a t => hself a t.1 t.2.1 t.2.2
  have heq := Adjacent.hasCross_iff_hasAdjacentCross hs
  constructor
  · rintro ⟨a, b, t, hab, hpt, htq, hgt⟩
    obtain ⟨i, j, u, hnext, hu⟩ := heq.mp ⟨a, b, ⟨t, hpt, htq⟩, hab, hgt⟩
    exact ⟨i, j, u.1, hnext, u.2.1, u.2.2, hu⟩
  · rintro ⟨a, b, t, hab, hpt, htq, hgt⟩
    obtain ⟨i, j, u, hij, hu⟩ := heq.mpr ⟨a, b, ⟨t, hpt, htq⟩, hab, hgt⟩
    exact ⟨i, j, u.1, hij, u.2.1, u.2.2, hu⟩

/-- **Only neighboring saturated pure blocks are needed**
(`lem:ut-neighbors`, `eq:ut-neighbor-identity`). Each block is an actual pure
word product, with its own length. Strict widest-switch saturation alone
supplies the deletion and self-cross inequalities; internally positive
blocks are retained as vertex flags rather than assumed absent. Empty block
sequences are included. -/
theorem pure_blocks_gt_iff_neighbor {σ : Type} [Fintype σ]
    {letter : σ → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (len : Fin s → ℕ) (x : (a : Fin s) → Fin (len a) → σ) (τ : ℝ)
    (hsat : ∀ a, (τ : Trop) < switchingBound (linProd letter (len a) (x a))
      0 (Fin.last (k + 3)) 1 ⟨k + 2, by omega⟩) :
    let M := fun a => linProd letter (len a) (x a)
    (τ : Trop) < linProd M s id 0 (Fin.last (k + 3)) ↔
      (∃ a, (τ : Trop) < M a 0 (Fin.last (k + 3))) ∨
      (∃ a b t, a.val + 1 = b.val ∧ 0 < t ∧ t < Fin.last (k + 3) ∧
        (τ : Trop) < M a 0 t + M b t (Fin.last (k + 3))) := by
  classical
  dsimp only
  apply linProd_gt_iff_adjacent_cross_gt _
    (fun a => isUtri_linProd (fun b => (hL b).toIsUtri) (len a) (x a))
    (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega) τ
  · intro a i j hi hij hj
    exact pure_saturation_deletion_inequality hL (x a) τ (hsat a).le hi hij hj
  · intro a t ht htlast
    exact (pure_saturation_selfCross hL (x a) τ (hsat a) ht htlast).le

end MonoidProduct.Tropical.Deletion
