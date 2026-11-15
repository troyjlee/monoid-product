/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.KrohnRhodes.Base
import MonoidProduct.KrohnRhodes.Wreath
import MonoidProduct.KrohnRhodes.Decomposition

/-!
# The Krohn–Rhodes theorem for finite aperiodic monoids

* `covers_wreath`: if `S = V ∪ T` with `V` a right ideal and `T` a subsemigroup, then the
  wreath product of the action monoids of `V` and `T` covers the action monoid of `S`.  A state
  of `S¹` is coded by a pair `(v, t) ∈ V¹ × T¹` with value `t v`.  An element `s ∈ T` acts by
  `(v, t) ↦ (v, s t)`; an element `s ∈ V` by `(v, t) ↦ ((s t) v, 1)`, the new `V`-part being left
  multiplication by `s t ∈ V`, chosen from the old `T`-part; constants go to constant pairs.
* `cascadeCovered_actionMonoid`: for every finite aperiodic semigroup `S`, a finite cascade
  covers `actionMonoid S`, by strong induction on `|S|` using `exists_decomposition` and the base
  cases.
* `krohnRhodes_aperiodic`: **every finite aperiodic monoid divides a cascade of two-state
  resets**, `Divides M (resetCascade n)` for some `n`.  Left multiplication by elements of `M`
  on `M¹ = WithOne M` is a faithful semigroup representation, not a monoid action (`leftMul 1`
  moves the adjoined identity); the maps `x ↦ a * x` with `a ∈ M¹` form a submonoid of
  `actionMonoid M` that maps onto `M`, which gives the division.
-/

namespace MonoidProduct.KrohnRhodes

open MonoidProduct.BlockTriangular

/-- A right ideal of `S`, as a subsemigroup. -/
def rightIdealSubsemigroup {S : Type} [Semigroup S] (V : Set S)
    (hV : ∀ v ∈ V, ∀ s : S, v * s ∈ V) : Subsemigroup S where
  carrier := V
  mul_mem' {a b} ha _ := hV a ha b

/-- Aperiodicity is inherited along an injective homomorphism. -/
private theorem isAperiodicMonoid_of_injective {M N : Type} [Monoid M] [Monoid N]
    [IsAperiodicMonoid N] (φ : M →* N) (hφ : Function.Injective φ) : IsAperiodicMonoid M where
  stabilizes a := by
    obtain ⟨K, hK, h⟩ := IsAperiodicMonoid.stabilizes (φ a)
    exact ⟨K, hK, hφ (by simpa only [map_pow] using h)⟩

/-- A subsemigroup of an aperiodic semigroup is aperiodic. -/
private theorem isAperiodicMonoid_withOne_subsemigroup {S : Type} [Semigroup S]
    [IsAperiodicMonoid (WithOne S)] (T : Subsemigroup S) : IsAperiodicMonoid (WithOne T) :=
  isAperiodicMonoid_of_injective (WithOne.mapMulHom (MulMemClass.subtype T))
    (WithOne.mapMulHom_injective Subtype.val_injective)

/-- A cover in which every code is admissible. -/
private theorem covers_of_surjective {X Y : Type} {T : Submonoid (Function.End Y)}
    {S : Set (Function.End X)} (θ : Y → X) (hθ : Function.Surjective θ)
    (h : ∀ s ∈ S, ∃ t ∈ T, ∀ y, θ (t y) = s (θ y)) : Covers T S := by
  refine ⟨Set.univ, θ, fun x _ => ?_, fun s hs => ?_⟩
  · obtain ⟨y, hy⟩ := hθ x
    exact ⟨y, Set.mem_univ y, hy⟩
  · obtain ⟨t, ht, hst⟩ := h s hs
    exact ⟨t, ht, fun y _ => ⟨Set.mem_univ _, hst y⟩⟩

/-- The transformation `(x, y) ↦ (σ y x, τ y)` lies in the wreath product. -/
private theorem mem_wreath_of {X Y : Type} {S : Submonoid (Function.End X)}
    {T : Submonoid (Function.End Y)} (σ : Y → Function.End X) (hσ : ∀ y, σ y ∈ S)
    (τ : Function.End Y) (hτ : τ ∈ T) :
    (fun p : X × Y => (σ p.2 p.1, τ p.2) : Function.End (X × Y)) ∈ wreath S T :=
  ⟨σ, hσ, τ, hτ, fun _ => rfl⟩

/-- **The `V ∪ T` cover.** -/
theorem covers_wreath {S : Type} [Semigroup S] (V : Set S) (hV : ∀ v ∈ V, ∀ s : S, v * s ∈ V)
    (T : Subsemigroup S) (hVT : V ∪ T = Set.univ) :
    Covers (wreath (actionMonoid (rightIdealSubsemigroup V hV)) (actionMonoid T))
      (actionMonoid S : Set (Function.End (WithOne S))) := by
  set V' := rightIdealSubsemigroup V hV
  let iV : WithOne V' →* WithOne S := WithOne.mapMulHom (MulMemClass.subtype V')
  let iT : WithOne T →* WithOne S := WithOne.mapMulHom (MulMemClass.subtype T)
  have hiV : ∀ v : V', iV v = ((v : S) : WithOne S) := fun _ => rfl
  have hiT : ∀ t : T, iT t = ((t : S) : WithOne S) := fun _ => rfl
  let θ : WithOne V' × WithOne T → WithOne S := fun p => iT p.2 * iV p.1
  have hθ : Function.Surjective θ := by
    intro x
    induction x using WithOne.cases_on
    · exact ⟨(1, 1), by simp [θ]⟩
    · intro s
      by_cases hs : s ∈ T
      · exact ⟨(1, ((⟨s, hs⟩ : T) : WithOne T)), by simp [θ, hiT]⟩
      · have hsV : s ∈ V := by
          have : s ∈ V ∪ (T : Set S) := hVT ▸ Set.mem_univ s
          exact this.resolve_right hs
        exact ⟨(((⟨s, hsV⟩ : V') : WithOne V'), 1), by simp [θ, hiV]⟩
  refine Covers.closure (covers_of_surjective θ hθ ?_)
  rintro f (⟨s, rfl⟩ | ⟨x, rfl⟩)
  · by_cases hs : s ∈ T
    · refine ⟨_, mem_wreath_of (fun _ => 1) (fun _ => one_mem _) (leftMul ⟨s, hs⟩)
        (leftMul_mem_actionMonoid _), fun p => ?_⟩
      simp only [θ, leftMul, map_mul, hiT, mul_assoc]
      rfl
    · have hsV : s ∈ V := by
        have : s ∈ V ∪ (T : Set S) := hVT ▸ Set.mem_univ s
        exact this.resolve_right hs
      let u : WithOne T → V' := fun y =>
        WithOne.recOneCoe ⟨s, hsV⟩ (fun t => ⟨s * t, hV s hsV t⟩) y
      have hu : ∀ y, iV (u y : WithOne V') = (s : WithOne S) * iT y := by
        intro y
        induction y using WithOne.cases_on
        · simp [u, hiV]
        · intro t
          simp [u, hiV, hiT]
      refine ⟨_, mem_wreath_of (fun y => leftMul (u y)) (fun _ => leftMul_mem_actionMonoid _)
        (fun _ => 1) (const_mem_actionMonoid _), fun p => ?_⟩
      simp only [θ, leftMul, map_mul, map_one, one_mul, hu, mul_assoc]
  · obtain ⟨p₀, hp₀⟩ := hθ x
    exact ⟨_, mem_wreath_of (fun _ _ => p₀.1) (fun _ => const_mem_actionMonoid _)
      (fun _ => p₀.2) (const_mem_actionMonoid _), fun _ => hp₀⟩

/-- **Every finite aperiodic semigroup is covered by a cascade of resets.** -/
theorem cascadeCovered_actionMonoid (S : Type) [Semigroup S] [Finite S]
    [IsAperiodicMonoid (WithOne S)] :
    CascadeCovered (actionMonoid S : Set (Function.End (WithOne S))) := by
  suffices h : ∀ (n : ℕ) (S : Type) [Semigroup S] [Finite S] [IsAperiodicMonoid (WithOne S)],
      Nat.card S = n → CascadeCovered (actionMonoid S : Set (Function.End (WithOne S))) from
    h _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S _ _ _ hn
  rcases exists_decomposition S with hrs | ⟨a, ha⟩ | ⟨V, T, hV, hVne, hTne, hVT⟩
  · exact cascadeCovered_rightZero (rightZero_of_rightSimple hrs)
  · exact cascadeCovered_monogenic a ha
  · have hcard : ∀ P : Subsemigroup S, (P : Set S) ≠ Set.univ → Nat.card P < n := by
      intro P hP
      obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).1 hP
      exact hn ▸ Finite.card_subtype_lt hx
    have := isAperiodicMonoid_withOne_subsemigroup (rightIdealSubsemigroup V hV)
    have := isAperiodicMonoid_withOne_subsemigroup T
    exact (CascadeCovered.wreath (ih _ (hcard _ hVne) _ rfl) (ih _ (hcard _ hTne) _ rfl)).of_covers
      (covers_wreath V hV T hVT)

/-- The coercion `M → WithOne M` commutes with positive powers. -/
private theorem withOne_coe_pow_succ {M : Type} [Monoid M] (m : M) (k : ℕ) :
    (m : WithOne M) ^ (k + 1) = ((m ^ (k + 1) : M) : WithOne M) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ m (k + 1), WithOne.coe_mul]

/-- Adjoining a new identity keeps a monoid aperiodic. -/
private theorem isAperiodicMonoid_withOne {M : Type} [Monoid M] [IsAperiodicMonoid M] :
    IsAperiodicMonoid (WithOne M) where
  stabilizes a := by
    refine WithOne.cases_on a ⟨1, one_pos, by simp⟩ fun m => ?_
    obtain ⟨K, hK, h⟩ := IsAperiodicMonoid.stabilizes m
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    refine ⟨k + 1, hK, ?_⟩
    rw [withOne_coe_pow_succ, withOne_coe_pow_succ, h]

/-- A monoid divides its action monoid: the left multiplications by elements of `M¹` form a
submonoid, and evaluation at `1` followed by `M¹ → M` (`1 ↦ 1`) is onto `M`. -/
private theorem divides_actionMonoid (M : Type) [Monoid M] : Divides M (actionMonoid M) := by
  let decode : WithOne M →* M := WithOne.lift (MulHom.id M)
  let T' : Submonoid (actionMonoid M) :=
    { carrier := {f | ∃ a : WithOne M, ∀ x, (f : Function.End (WithOne M)) x = a * x}
      one_mem' := ⟨1, fun x => (one_mul x).symm⟩
      mul_mem' := by
        rintro f g ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨a * b, fun x => ?_⟩
        change (f : Function.End (WithOne M)) ((g : Function.End (WithOne M)) x) = _
        rw [hb, ha, mul_assoc] }
  let π : T' →* M :=
    { toFun := fun f => decode (((f : actionMonoid M) : Function.End (WithOne M)) 1)
      map_one' := map_one decode
      map_mul' := by
        rintro ⟨f, a, ha⟩ ⟨g, b, hb⟩
        change decode ((f : Function.End (WithOne M)) ((g : Function.End (WithOne M)) 1)) =
          decode ((f : Function.End (WithOne M)) 1) * decode ((g : Function.End (WithOne M)) 1)
        rw [hb, ha, ha, mul_one, mul_one, map_mul] }
  refine ⟨T', π, fun m => ⟨⟨⟨leftMul m, leftMul_mem_actionMonoid m⟩, m, fun _ => rfl⟩, ?_⟩⟩
  change decode ((m : WithOne M) * 1) = m
  rw [mul_one]
  exact WithOne.lift_coe _ _

/-- **The Krohn–Rhodes theorem for finite aperiodic monoids**: every finite aperiodic monoid
divides a cascade of two-state resets. -/
theorem krohnRhodes_aperiodic (M : Type) [Monoid M] [Finite M] [IsAperiodicMonoid M] :
    ∃ n : ℕ, Divides M (resetCascade n) := by
  have := isAperiodicMonoid_withOne (M := M)
  obtain ⟨n, hn⟩ := (cascadeCovered_iff _).1 (cascadeCovered_actionMonoid M)
  exact ⟨n, (divides_actionMonoid M).trans hn.divides⟩

end MonoidProduct.KrohnRhodes
