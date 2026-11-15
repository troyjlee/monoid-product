/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Aperiodic.Defs
import Mathlib.Algebra.Group.Subsemigroup.Basic

/-!
# The Krohn–Rhodes decomposition of a finite aperiodic semigroup

`exists_decomposition`: a finite aperiodic semigroup `S` is right simple, or monogenic, or the
union `V ∪ T` of a proper right ideal `V` and a proper subsemigroup `T`.  Aperiodicity of a
semigroup is stated as aperiodicity of the monoid `WithOne S`.

Proof.  Take an element `m` that is maximal for the `J`-preorder and its `R`-class `R₁`.
Stability (from aperiodicity: `x = a x s b` gives `x = x s b`) shows that `S \ R₁` is a right
ideal, and that every product of elements of `R₁` lying in the `J`-class of `m` lies in `R₁`.
If `R₁ = S`, then `S` is right simple.  If `R₁` generates a proper subsemigroup, take
`V = S \ R₁` and `T = ⟨R₁⟩`.  Otherwise the `J`-class of `m` is `R₁`; if `R₁` has one element,
`S` is monogenic, and if it has at least two, then `R₁` is closed under multiplication (for
`x ≠ z` in `R₁`, `z = x w` with `w ∈ S`, so `x = x c` with `c ∈ S`; then `c` lies in the
`J`-class of `m` by maximality, hence in `R₁`, so `x ∈ x y S¹` for every `y ∈ R₁`), contradicting
`⟨R₁⟩ = S ≠ R₁`.  The `J`- and `R`-preorders are kept private to this file.
-/

namespace MonoidProduct.KrohnRhodes

section Green

variable {S : Type} [Semigroup S]

/-- Green's `J`-preorder on `S`, computed in `S¹ = WithOne S`: `x ≤_J y` iff `x ∈ S¹ y S¹`. -/
private def JLe (x y : S) : Prop := ∃ a b : WithOne S, (x : WithOne S) = a * y * b

/-- Green's `R`-preorder on `S`, computed in `S¹ = WithOne S`: `x ≤_R y` iff `x ∈ y S¹`. -/
private def RLe (x y : S) : Prop := ∃ b : WithOne S, (x : WithOne S) = y * b

private lemma jLe_refl (x : S) : JLe x x := ⟨1, 1, by simp⟩

private lemma jLe_trans {x y z : S} (hxy : JLe x y) (hyz : JLe y z) : JLe x z := by
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨c, d, hcd⟩ := hyz
  exact ⟨a * c, d * b, by rw [hab, hcd]; simp only [mul_assoc]⟩

private lemma rLe_refl (x : S) : RLe x x := ⟨1, by simp⟩

private lemma rLe_trans {x y z : S} (hxy : RLe x y) (hyz : RLe y z) : RLe x z := by
  obtain ⟨b, hb⟩ := hxy
  obtain ⟨d, hd⟩ := hyz
  exact ⟨d * b, by rw [hb, hd, mul_assoc]⟩

private lemma RLe.jLe {x y : S} (h : RLe x y) : JLe x y := by
  obtain ⟨b, hb⟩ := h
  exact ⟨1, b, by rw [hb, one_mul]⟩

private lemma rLe_mul_right (x s : S) : RLe (x * s) x := ⟨s, WithOne.coe_mul x s⟩

omit [Semigroup S] in
/-- An element of `S¹` is `1` or an element of `S`. -/
private lemma eq_one_or_exists_coe (b : WithOne S) : b = 1 ∨ ∃ w : S, b = w :=
  WithOne.cases_on b (Or.inl rfl) fun w => Or.inr ⟨w, rfl⟩

/-- A product `s * b` with `s ∈ S` and `b ∈ S¹` lies in `S`. -/
private lemma exists_coe_eq_coe_mul (s : S) (b : WithOne S) :
    ∃ u : S, (s : WithOne S) * b = u := by
  obtain rfl | ⟨w, rfl⟩ := eq_one_or_exists_coe b
  · exact ⟨s, mul_one _⟩
  · exact ⟨s * w, (WithOne.coe_mul s w).symm⟩

/-- **Stability.** In an aperiodic semigroup, `x ≤_J x s` forces `x ≤_R x s`. -/
private lemma rLe_of_jLe_mul [IsAperiodicMonoid (WithOne S)] {x s : S} (h : JLe x (x * s)) :
    RLe x (x * s) := by
  obtain ⟨a, b, hab⟩ := h
  have hsand : a * (x : WithOne S) * (s * b) = x := by
    calc a * (x : WithOne S) * (s * b) = a * ↑(x * s) * b := by
          rw [WithOne.coe_mul]; simp only [mul_assoc]
      _ = x := hab.symm
  exact ⟨b, by rw [WithOne.coe_mul, mul_assoc, sandwich_right hsand]⟩

/-- A finite nonempty semigroup has a `J`-maximal element. -/
private lemma exists_jLe_max [Finite S] [Nonempty S] : ∃ m : S, ∀ y, JLe m y → JLe y m := by
  let r : S → S → Prop := fun y x => JLe x y ∧ ¬ JLe y x
  have : IsTrans S r :=
    ⟨fun _ _ _ hab hbc => ⟨jLe_trans hbc.1 hab.1, fun hac => hbc.2 (jLe_trans hab.1 hac)⟩⟩
  have : Std.Irrefl r := ⟨fun _ h => h.2 h.1⟩
  obtain ⟨m, -, hm⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ Set.univ_nonempty
  exact ⟨m, fun y hy => by_contra fun h => hm y trivial ⟨hy, h⟩⟩

end Green

/-- **The decomposition lemma.** -/
theorem exists_decomposition (S : Type) [Semigroup S] [Finite S]
    [IsAperiodicMonoid (WithOne S)] :
    (∀ s t : S, ∃ u, s * u = t) ∨ (∃ a : S, Subsemigroup.closure {a} = ⊤) ∨
      ∃ (V : Set S) (T : Subsemigroup S), (∀ v ∈ V, ∀ s : S, v * s ∈ V) ∧ V ≠ Set.univ ∧
        (T : Set S) ≠ Set.univ ∧ V ∪ T = Set.univ := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · exact Or.inl fun s => isEmptyElim s
  obtain ⟨m, hm⟩ := exists_jLe_max (S := S)
  -- the `R`-class of the `J`-maximal element `m`
  set R₁ : Set S := {y | RLe y m ∧ RLe m y} with hR₁
  have hmR : m ∈ R₁ := ⟨rLe_refl m, rLe_refl m⟩
  -- its complement is a right ideal
  have hV : ∀ v ∈ R₁ᶜ, ∀ s : S, v * s ∈ R₁ᶜ := by
    intro v hv s hvs
    apply hv
    have h1 : RLe m v := rLe_trans hvs.2 (rLe_mul_right v s)
    have h2 : JLe v (v * s) := jLe_trans (hm v h1.jLe) hvs.2.jLe
    exact ⟨rLe_trans (rLe_of_jLe_mul h2) hvs.1, h1⟩
  -- an element of `⟨R₁⟩` lying `J`-above `m` lies in `R₁`
  have hcl : ∀ z ∈ Subsemigroup.closure R₁, JLe m z → z ∈ R₁ := by
    intro z hz
    induction hz using Subsemigroup.closure_induction with
    | mem x hx => exact fun _ => hx
    | mul x y _ _ ihx _ =>
      intro hmxy
      have hx' := ihx (jLe_trans hmxy (rLe_mul_right x y).jLe)
      have h2 : JLe x (x * y) := jLe_trans hx'.1.jLe hmxy
      exact ⟨rLe_trans (rLe_mul_right x y) hx'.1, rLe_trans hx'.2 (rLe_of_jLe_mul h2)⟩
  by_cases hA : R₁ = Set.univ
  · -- `S` is a single `R`-class: right simple
    left
    intro s t
    have hss : s * s ∈ R₁ := hA ▸ Set.mem_univ _
    have ht : t ∈ R₁ := hA ▸ Set.mem_univ _
    obtain ⟨b, hb⟩ := rLe_trans ht.1 hss.2
    obtain ⟨u, hu⟩ := exists_coe_eq_coe_mul s b
    refine ⟨u, WithOne.coe_injective ?_⟩
    rw [WithOne.coe_mul, ← hu, hb, WithOne.coe_mul, mul_assoc]
  by_cases hB : (Subsemigroup.closure R₁ : Set S) = Set.univ
  swap
  · -- `R₁` generates a proper subsemigroup
    right; right
    refine ⟨R₁ᶜ, Subsemigroup.closure R₁, hV, fun h => ?_, hB, ?_⟩
    · exact (h ▸ Set.mem_univ m : m ∈ R₁ᶜ) hmR
    · refine Set.eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ R₁
      · exact Or.inr (Subsemigroup.subset_closure hx)
      · exact Or.inl hx
  have hJ : ∀ z, JLe m z → z ∈ R₁ := fun z =>
    hcl z (by rw [← SetLike.mem_coe, hB]; trivial)
  by_cases hC : ∀ x ∈ R₁, x = m
  · -- `R₁ = {m}` generates `S`: monogenic
    right; left
    refine ⟨m, eq_top_iff.2 fun x _ => ?_⟩
    have hx : x ∈ Subsemigroup.closure R₁ := by rw [← SetLike.mem_coe, hB]; trivial
    exact Subsemigroup.closure_mono (fun y hy => hC y hy) hx
  -- otherwise `R₁` is closed under multiplication, so `⟨R₁⟩ = R₁ ≠ S`
  exfalso
  push Not at hC
  obtain ⟨z, hzR, hzm⟩ := hC
  have hmul : ∀ x ∈ R₁, ∀ y ∈ R₁, x * y ∈ R₁ := by
    intro x hx y hy
    obtain ⟨z', hz'R, hz'x⟩ : ∃ z' ∈ R₁, z' ≠ x := by
      by_cases hxz : x = z
      · exact ⟨m, hmR, fun h => hzm (hxz ▸ h).symm⟩
      · exact ⟨z, hzR, fun h => hxz h.symm⟩
    obtain ⟨b₁, hb₁⟩ := rLe_trans hx.1 hz'R.2
    obtain ⟨b₂, hb₂⟩ := rLe_trans hz'R.1 hx.2
    obtain rfl | ⟨w₂, rfl⟩ := eq_one_or_exists_coe b₂
    · exact absurd (WithOne.coe_injective (by rw [hb₂, mul_one])) hz'x
    · obtain ⟨c, hc⟩ := exists_coe_eq_coe_mul w₂ b₁
      have hxc : (x : WithOne S) = x * c := by rw [← hc, ← mul_assoc, ← hb₂, ← hb₁]
      have hcR : c ∈ R₁ := hJ c (jLe_trans hx.2.jLe ⟨x, 1, by rw [mul_one, ← hxc]⟩)
      obtain ⟨b₃, hb₃⟩ := rLe_trans hcR.1 hy.2
      have hxy : RLe x (x * y) := ⟨b₃, by rw [hxc, hb₃, WithOne.coe_mul, mul_assoc]⟩
      exact ⟨rLe_trans (rLe_mul_right x y) hx.1, rLe_trans hx.2 hxy⟩
  apply hA
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : x ∈ Subsemigroup.closure R₁ := by rw [← SetLike.mem_coe, hB]; trivial
  induction hx using Subsemigroup.closure_induction with
  | mem x hx => exact hx
  | mul x y _ _ ihx ihy => exact hmul x ihx y ihy

end MonoidProduct.KrohnRhodes
