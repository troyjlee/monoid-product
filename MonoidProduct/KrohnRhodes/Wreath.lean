/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.KrohnRhodes.Cascade

/-!
# Wreath products of transformation monoids

* `wreath S T`: the transformations `(x, y) ↦ (σ y x, τ y)` of `X × Y` with `σ y ∈ S` and
  `τ ∈ T`; the `X`-part is transformed by an element of `S` chosen from the old `Y`-part.
* `CascadeCovered.wreath`: if finite cascades cover `S` and `T`, a finite cascade covers
  `wreath S T`.  The bits coding `Y` go below the bits coding `X`; each bit of the `X`-block may
  then read the old `Y`-bits, so the cascade chosen for `σ y` can depend on the decoded `y`.
-/

namespace MonoidProduct.KrohnRhodes

/-- The wreath product of transformation monoids: the `X`-part is transformed by an element of
`S` chosen from the old `Y`-part, the `Y`-part by an element of `T`. -/
def wreath {X Y : Type} (S : Submonoid (Function.End X)) (T : Submonoid (Function.End Y)) :
    Submonoid (Function.End (X × Y)) where
  carrier := {w | ∃ σ : Y → Function.End X, (∀ y, σ y ∈ S) ∧ ∃ τ ∈ T,
    ∀ p : X × Y, w p = (σ p.2 p.1, τ p.2)}
  one_mem' := ⟨fun _ => 1, fun _ => S.one_mem, 1, T.one_mem, fun _ => rfl⟩
  mul_mem' := by
    rintro w₁ w₂ ⟨σ₁, hσ₁, τ₁, hτ₁, hw₁⟩ ⟨σ₂, hσ₂, τ₂, hτ₂, hw₂⟩
    refine ⟨fun y => σ₁ (τ₂ y) * σ₂ y, fun y => S.mul_mem (hσ₁ _) (hσ₂ y), τ₁ * τ₂,
      T.mul_mem hτ₁ hτ₂, fun p => ?_⟩
    change w₁ (w₂ p) = _
    rw [hw₂, hw₁]
    rfl

/-- The bits of a code on `Lex (κ ⊕ ι)` indexed by the lower block `κ`. -/
private def lowBits {κ ι : Type} (b : Lex (κ ⊕ ι) → Bool) : κ → Bool :=
  fun k => b (toLex (Sum.inl k))

/-- The bits of a code on `Lex (κ ⊕ ι)` indexed by the upper block `ι`. -/
private def highBits {κ ι : Type} (b : Lex (κ ⊕ ι) → Bool) : ι → Bool :=
  fun i => b (toLex (Sum.inr i))

/-- **Cascades absorb wreath products.** -/
theorem CascadeCovered.wreath {X Y : Type} {S : Submonoid (Function.End X)}
    {T : Submonoid (Function.End Y)} (hS : CascadeCovered (S : Set (Function.End X)))
    (hT : CascadeCovered (T : Set (Function.End Y))) :
    CascadeCovered (wreath S T : Set (Function.End (X × Y))) := by
  obtain ⟨ι, _, _, DX, θX, hsX, hX⟩ := hS
  obtain ⟨κ, _, _, DY, θY, hsY, hY⟩ := hT
  refine ⟨Lex (κ ⊕ ι), inferInstance, inferInstance,
    {b | lowBits b ∈ DY ∧ highBits b ∈ DX}, fun b => (θX (highBits b), θY (lowBits b)),
    ?_, ?_⟩
  · rintro ⟨x, y⟩ -
    obtain ⟨bX, hbX, rfl⟩ := hsX (Set.mem_univ x)
    obtain ⟨bY, hbY, rfl⟩ := hsY (Set.mem_univ y)
    exact ⟨fun l => Sum.elim bY bX (ofLex l), ⟨hbY, hbX⟩, rfl⟩
  · rintro w ⟨σ, hσ, τ, hτ, hw⟩
    obtain ⟨rτ, hrτ, hτcov⟩ := hY τ hτ
    choose r hr hrcov using fun y => hX (σ y) (hσ y)
    let R : Function.End (Lex (κ ⊕ ι) → Bool) := fun b l =>
      Sum.elim (rτ (lowBits b)) (r (θY (lowBits b)) (highBits b)) (ofLex l)
    refine ⟨R, ?_, ?_⟩
    · intro l
      obtain ⟨a, rfl⟩ := toLex.surjective l
      rcases a with k | i
      · obtain ⟨c, hcdep, hc⟩ := hrτ k
        refine ⟨fun b => c (lowBits b), fun b b' hbb' => hcdep _ _ fun j hj => ?_,
          fun b => hc (lowBits b)⟩
        exact hbb' _ (Sum.Lex.inl_lt_inl_iff.2 hj)
      · choose c hcdep hc using fun y => hr y i
        refine ⟨fun b => c (θY (lowBits b)) (highBits b), fun b b' hbb' => ?_,
          fun b => hc _ (highBits b)⟩
        have hlow : lowBits b = lowBits b' :=
          funext fun k => hbb' _ (Sum.Lex.inl_lt_inr k i)
        simp only [hlow]
        exact hcdep _ _ _ fun j hj => hbb' _ (Sum.Lex.inr_lt_inr_iff.2 hj)
    · rintro b ⟨hbY, hbX⟩
      obtain ⟨hτD, hτθ⟩ := hτcov _ hbY
      obtain ⟨hσD, hσθ⟩ := hrcov (θY (lowBits b)) _ hbX
      refine ⟨⟨hτD, hσD⟩, ?_⟩
      rw [hw]
      exact Prod.ext hσθ hτθ

end MonoidProduct.KrohnRhodes
