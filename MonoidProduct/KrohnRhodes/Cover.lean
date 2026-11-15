/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Tropical.Block.RootClosure

/-!
# Covers of transformation monoids

A transformation monoid is a submonoid of `Function.End X` (functions `X → X` under
composition, acting on the left).  `Covers T S` says that the transformations in `T`, acting
on `Y`, simulate those in the set `S`, acting on `X`: there are an invariant set of codes
`D ⊆ Y` and a decoding `θ : Y → X`, onto on `D`, such that every `s ∈ S` is simulated by some
`t ∈ T` that keeps `D` and satisfies `θ (t y) = s (θ y)` on `D`.  This is the usual division of
transformation semigroups, with the domain of the partial cover made explicit.

* `Covers.refl`, `Covers.mono`, `Covers.trans`;
* `Covers.closure`: covering a generating set covers the generated submonoid;
* `Covers.divides`: a cover gives a division `Divides S T` of the monoids themselves.
-/

namespace MonoidProduct.KrohnRhodes

open MonoidProduct.BlockTriangular

/-- `T` (acting on `Y`) covers the transformations in `S` (acting on `X`). -/
def Covers {X Y : Type} (T : Submonoid (Function.End Y)) (S : Set (Function.End X)) : Prop :=
  ∃ (D : Set Y) (θ : Y → X), Set.SurjOn θ D Set.univ ∧
    ∀ s ∈ S, ∃ t ∈ T, ∀ y ∈ D, t y ∈ D ∧ θ (t y) = s (θ y)

variable {X Y Z : Type}

theorem Covers.refl (S : Submonoid (Function.End X)) : Covers S (S : Set (Function.End X)) := by
  refine ⟨Set.univ, id, fun x _ => ⟨x, Set.mem_univ x, rfl⟩, fun s hs => ⟨s, hs, ?_⟩⟩
  exact fun y _ => ⟨Set.mem_univ _, rfl⟩

theorem Covers.mono {T T' : Submonoid (Function.End Y)} {S S' : Set (Function.End X)}
    (h : Covers T S) (hT : T ≤ T') (hS : S' ⊆ S) : Covers T' S' := by
  obtain ⟨D, θ, hθ, hcov⟩ := h
  refine ⟨D, θ, hθ, fun s hs => ?_⟩
  obtain ⟨t, ht, htD⟩ := hcov s (hS hs)
  exact ⟨t, hT ht, htD⟩

/-- Covers compose. -/
theorem Covers.trans {U : Submonoid (Function.End Z)} {T : Submonoid (Function.End Y)}
    {S : Set (Function.End X)} (h₁ : Covers U (T : Set (Function.End Y))) (h₂ : Covers T S) :
    Covers U S := by
  obtain ⟨D₁, θ₁, hθ₁, hcov₁⟩ := h₁
  obtain ⟨D₂, θ₂, hθ₂, hcov₂⟩ := h₂
  refine ⟨D₁ ∩ θ₁ ⁻¹' D₂, θ₂ ∘ θ₁, fun x _ => ?_, fun s hs => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hθ₂ (Set.mem_univ x)
    obtain ⟨z, hz, rfl⟩ := hθ₁ (Set.mem_univ y)
    exact ⟨z, ⟨hz, hy⟩, rfl⟩
  · obtain ⟨t, ht, htD⟩ := hcov₂ s hs
    obtain ⟨u, hu, huD⟩ := hcov₁ t ht
    refine ⟨u, hu, fun z hz => ?_⟩
    obtain ⟨hz₁, hz₂⟩ := hz
    obtain ⟨huz, hθu⟩ := huD z hz₁
    obtain ⟨hty, hθt⟩ := htD (θ₁ z) hz₂
    refine ⟨⟨huz, ?_⟩, ?_⟩
    · simpa [Set.mem_preimage, hθu] using hty
    · simp only [Function.comp_apply, hθu, hθt]

/-- Covering a generating set covers the generated submonoid. -/
theorem Covers.closure {T : Submonoid (Function.End Y)} {S : Set (Function.End X)}
    (h : Covers T S) : Covers T (Submonoid.closure S : Set (Function.End X)) := by
  obtain ⟨D, θ, hθ, hcov⟩ := h
  refine ⟨D, θ, hθ, fun s hs => ?_⟩
  induction hs using Submonoid.closure_induction with
  | mem s hs => exact hcov s hs
  | one => exact ⟨1, T.one_mem, fun y hy => ⟨hy, rfl⟩⟩
  | mul s₁ s₂ _ _ ih₁ ih₂ =>
    obtain ⟨t₁, ht₁, h₁⟩ := ih₁
    obtain ⟨t₂, ht₂, h₂⟩ := ih₂
    refine ⟨t₁ * t₂, T.mul_mem ht₁ ht₂, fun y hy => ?_⟩
    obtain ⟨hy₂, hθ₂⟩ := h₂ y hy
    obtain ⟨hy₁, hθ₁⟩ := h₁ (t₂ y) hy₂
    refine ⟨hy₁, ?_⟩
    change θ (t₁ (t₂ y)) = s₁ (s₂ (θ y))
    rw [hθ₁, hθ₂]

/-- **A cover is a division**: `S` is a homomorphic image of a submonoid of `T`. -/
theorem Covers.divides {T : Submonoid (Function.End Y)} {S : Submonoid (Function.End X)}
    (h : Covers T (S : Set (Function.End X))) : Divides S T := by
  obtain ⟨D, θ, hθ, hcov⟩ := h
  /- The transformations of `T` that keep `D` and induce a transformation of `S`. -/
  let T' : Submonoid T :=
    { carrier := {t | (∀ y ∈ D, (t : Function.End Y) y ∈ D) ∧
        ∃ s ∈ S, ∀ y ∈ D, θ ((t : Function.End Y) y) = s (θ y)}
      one_mem' := ⟨fun y hy => hy, 1, S.one_mem, fun _ _ => rfl⟩
      mul_mem' := by
        rintro t₁ t₂ ⟨hD₁, s₁, hs₁, h₁⟩ ⟨hD₂, s₂, hs₂, h₂⟩
        refine ⟨fun y hy => hD₁ _ (hD₂ y hy), s₁ * s₂, S.mul_mem hs₁ hs₂, fun y hy => ?_⟩
        change θ ((t₁ : Function.End Y) ((t₂ : Function.End Y) y)) = s₁ (s₂ (θ y))
        rw [h₁ _ (hD₂ y hy), h₂ y hy] }
  /- The induced transformation is unique. -/
  have huniq : ∀ (t : Function.End Y) (s s' : Function.End X),
      (∀ y ∈ D, θ (t y) = s (θ y)) → (∀ y ∈ D, θ (t y) = s' (θ y)) → s = s' := by
    intro t s s' hs hs'
    funext x
    obtain ⟨y, hy, rfl⟩ := hθ (Set.mem_univ x)
    rw [← hs y hy, hs' y hy]
  let π : T' → S := fun t => ⟨t.2.2.choose, t.2.2.choose_spec.1⟩
  have hπ : ∀ t : T', ∀ y ∈ D,
      θ (((t : T) : Function.End Y) y) = ((π t : S) : Function.End X) (θ y) :=
    fun t => t.2.2.choose_spec.2
  have hπ_eq : ∀ (t : T') (s : S),
      (∀ y ∈ D, θ (((t : T) : Function.End Y) y) = (s : Function.End X) (θ y)) → π t = s :=
    fun t s hs => Subtype.ext (huniq _ _ _ (hπ t) hs)
  refine ⟨T', { toFun := π, map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · exact hπ_eq 1 1 fun _ _ => rfl
  · intro t₁ t₂
    refine hπ_eq _ _ fun y hy => ?_
    change θ (((t₁ : T) : Function.End Y) (((t₂ : T) : Function.End Y) y)) =
      ((π t₁ : S) : Function.End X) (((π t₂ : S) : Function.End X) (θ y))
    rw [hπ t₁ _ (t₂.2.1 y hy), hπ t₂ y hy]
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht, htD⟩ := hcov s hs
    refine ⟨⟨⟨t, ht⟩, fun y hy => (htD y hy).1, s, hs, fun y hy => (htD y hy).2⟩, ?_⟩
    exact hπ_eq _ _ fun y hy => (htD y hy).2

end MonoidProduct.KrohnRhodes
