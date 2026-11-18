import MonoidProduct.Tropical.Block.RootJones
import MonoidProduct.KrohnRhodes.Main

set_option linter.style.header false

/-!
# Auinger's theorem reduced to reset cascades

With the Krohn–Rhodes theorem for finite aperiodic monoids (`KrohnRhodes.krohnRhodes_aperiodic`),
Auinger's generation theorem `AuingerGeneration` (`jg:auinger`) is equivalent to a single
statement about the Jones monoids:

* `ResetCascadeJones`: every cascade of two-state resets `resetCascade n` divides a finite
  direct product of Jones monoids.  Proved as `Jones.Auinger.resetCascadeJones` in
  `Jones/Auinger/Generation.lean`.
* `auingerGeneration_iff_resetCascadeJones`: `AuingerGeneration ↔ ResetCascadeJones`.  Forward,
  each cascade is finite and aperiodic; backward, every finite aperiodic monoid divides some
  cascade, and division is transitive.
* `divides_resetCascade_one_jones`: the case `n = 1`.  A one-bit cascade map is `id`,
  `const true` or `const false` (the reset choice for the only bit reads no bits), and this reset
  monoid embeds in `J_3`: the identity, the hook `h_0 = D_{0,0}`, and the one-cup diagram
  `D_{1,0}` (`h_0 D_{1,0} = h_0`, `D_{1,0} h_0 = D_{1,0}`, both idempotent, by
  `Diagram.oneCup_mul_of_close`).
* `productSqrtBound_of_resetCascadeJones`: `ResetCascadeJones` and the hook–identity Jones bound
  `JonesSqrtBound` give the block theorem for every configuration.
-/

namespace MonoidProduct.BlockTriangular

open MonoidProduct.Jones MonoidProduct.KrohnRhodes

/-- **Every cascade of resets divides a finite product of Jones monoids.**  Proved as
`Jones.Auinger.resetCascadeJones` in `Jones/Auinger/Generation.lean`. -/
def ResetCascadeJones : Prop :=
  ∀ n : ℕ, ∃ (ι : Type) (_ : Finite ι) (r : ι → ℕ), Divides (resetCascade n) (∀ i, Diagram (r i))

/-- **Auinger's theorem is equivalent to `ResetCascadeJones`.** -/
theorem auingerGeneration_iff_resetCascadeJones : AuingerGeneration ↔ ResetCascadeJones := by
  constructor
  · intro hA n
    exact hA (resetCascade n)
  · intro hR M _ _ _
    obtain ⟨n, hn⟩ := krohnRhodes_aperiodic M
    obtain ⟨ι, hι, r, hd⟩ := hR n
    exact ⟨ι, hι, r, hn.trans hd⟩

/-- A one-bit cascade map is `id`, `const true` or `const false`: the reset choice for the only
bit reads no bits, so it is constant. -/
theorem resetCascade_one_cases {f : Function.End (Fin 1 → Bool)}
    (hf : f ∈ resetCascade 1) :
    f = 1 ∨ f = (fun _ _ => true : Function.End (Fin 1 → Bool)) ∨
      f = (fun _ _ => false : Function.End (Fin 1 → Bool)) := by
  obtain ⟨c, hc, hfc⟩ := (mem_cascade f).1 hf 0
  have hval : ∀ x i, f x i = (c (fun _ => true)).getD (x i) := by
    intro x i
    rw [Subsingleton.elim i 0, hfc x, hc x _ fun j hj => absurd hj (Fin.not_lt_zero j)]
  rcases hcv : c (fun _ => true) with _ | _ | _
  · exact Or.inl (funext fun x => funext fun i => by rw [hval, hcv]; rfl)
  · exact Or.inr (Or.inr (funext fun x => funext fun i => by rw [hval, hcv]; rfl))
  · exact Or.inr (Or.inl (funext fun x => funext fun i => by rw [hval, hcv]; rfl))

/-- The Jones image of a one-bit transformation: `const true ↦ D_{0,0} = h_0`,
`const false ↦ D_{1,0}`, anything else `↦ 1`. -/
private noncomputable def resetJones (f : Function.End (Fin 1 → Bool)) : Diagram 3 :=
  if f (fun _ => false) 0 = true then Diagram.oneCup (n := 1) 0 0
  else if f (fun _ => true) 0 = false then Diagram.oneCup (n := 1) 1 0 else 1

private theorem resetJones_one : resetJones 1 = 1 := rfl

private theorem resetJones_true :
    resetJones (fun _ _ => true : Function.End (Fin 1 → Bool)) = Diagram.oneCup (n := 1) 0 0 :=
  rfl

private theorem resetJones_false :
    resetJones (fun _ _ => false : Function.End (Fin 1 → Bool)) = Diagram.oneCup (n := 1) 1 0 :=
  rfl

/-- One-cup diagrams on three strands with lower cup at `0` are left zeros for the image. -/
private theorem oneCup_mul_resetJones (a : Fin 2) {f : Function.End (Fin 1 → Bool)}
    (hf : f ∈ resetCascade 1) :
    Diagram.oneCup (n := 1) a 0 * resetJones f = Diagram.oneCup (n := 1) a 0 := by
  rcases resetCascade_one_cases hf with rfl | rfl | rfl
  · rw [resetJones_one, mul_one]
  · rw [resetJones_true]
    exact Diagram.oneCup_mul_of_close a 0 0 0 (by omega) (by omega)
  · rw [resetJones_false]
    exact Diagram.oneCup_mul_of_close a 0 1 0 (by simp) (by simp)

private theorem oneCup_ne_one (a b : Fin 2) : Diagram.oneCup (n := 1) a b ≠ 1 := by
  intro h
  have hr := Diagram.rank_oneCup (n := 1) a b
  rw [h, Diagram.rank_one] at hr
  omega

private theorem oneCup_zero_ne_one_zero :
    Diagram.oneCup (n := 1) 0 0 ≠ Diagram.oneCup (n := 1) 1 0 := by
  intro h
  have h₀ := (Diagram.identity 1).inflateCups_upper_cup (0 : Fin 2) 0
  have h₁ := (Diagram.identity 1).inflateCups_upper_cup (1 : Fin 2) 0
  change (Diagram.oneCup (n := 1) 0 0).Paired _ _ at h₀
  change (Diagram.oneCup (n := 1) 1 0).Paired _ _ at h₁
  rw [← h] at h₁
  have he := (Diagram.oneCup (n := 1) 0 0).paired_trans_eq h₀ h₁
  simp [Diagram.columnLeft, Diagram.columnRight] at he

/-- The embedding of the one-bit cascade in `J_3`. -/
private noncomputable def resetJonesHom : resetCascade 1 →* Diagram 3 where
  toFun f := resetJones f
  map_one' := resetJones_one
  map_mul' f g := by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    change resetJones (f * g) = resetJones f * resetJones g
    rcases resetCascade_one_cases hf with rfl | rfl | rfl
    · rw [one_mul, resetJones_one, one_mul]
    · rw [resetJones_true, oneCup_mul_resetJones 0 hg]
      rfl
    · rw [resetJones_false, oneCup_mul_resetJones 1 hg]
      rfl

private theorem resetJonesHom_injective : Function.Injective resetJonesHom := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ h
  change resetJones f = resetJones g at h
  apply Subtype.ext
  change f = g
  rcases resetCascade_one_cases hf with rfl | rfl | rfl <;>
    rcases resetCascade_one_cases hg with rfl | rfl | rfl <;>
    simp only [resetJones_one, resetJones_true, resetJones_false] at h
  all_goals first
    | rfl
    | exact absurd h (oneCup_ne_one _ _)
    | exact absurd h.symm (oneCup_ne_one _ _)
    | exact absurd h oneCup_zero_ne_one_zero
    | exact absurd h.symm oneCup_zero_ne_one_zero

/-- The one-bit cascade divides `J_3`. -/
theorem divides_resetCascade_one_jones : Divides (resetCascade 1) (Diagram 3) := by
  exact Divides.of_injective resetJonesHom resetJonesHom_injective

/-- **The block theorem for every configuration, from `ResetCascadeJones` and the hook–identity
Jones bound.** -/
theorem productSqrtBound_of_resetCascadeJones (hR : ResetCascadeJones) (hJ : JonesSqrtBound)
    (cfg : BlockConfig) : ProductSqrtBound cfg := by
  exact productSqrtBound_of_auinger_jones (auingerGeneration_iff_resetCascadeJones.2 hR) hJ cfg

end MonoidProduct.BlockTriangular
