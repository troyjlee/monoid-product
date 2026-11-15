/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.KrohnRhodes.Cover

/-!
# Cascades of two-state resets

For a linearly ordered index type `ι`, `cascade ι` is the monoid of transformations of the bit
vectors `ι → Bool` in which every bit `i` is kept, set to `true` or set to `false`, the choice
depending only on the old bits below `i`.  This is the iterated wreath product of copies of the
two-state reset monoid `U₂ = {id, const true, const false}` (the flip-flop); `resetCascade n` is
the case `ι = Fin n`.

* `cascade ι` is a submonoid, and it is aperiodic for finite `ι` (`isAperiodicMonoid_cascade`):
  bit `i` is stable once the bits below it are.
* `CascadeCovered S`: some finite cascade covers `S`.  It is inherited along covers
  (`CascadeCovered.of_covers`), and a finite cascade can always be indexed by `Fin n`
  (`cascadeCovered_iff`).  Wreath products are in `KrohnRhodes/Wreath.lean`.
-/

namespace MonoidProduct.KrohnRhodes

/-- The bit `i` of `f x` is kept or reset, the choice depending only on the bits of `x` below
`i`. -/
def IsCascadeMap {ι : Type} [LinearOrder ι] (f : (ι → Bool) → ι → Bool) : Prop :=
  ∀ i : ι, ∃ c : (ι → Bool) → Option Bool,
    (∀ x y : ι → Bool, (∀ j, j < i → x j = y j) → c x = c y) ∧
      ∀ x : ι → Bool, f x i = (c x).getD (x i)

/-- The bits of `f x` below `i` depend only on the bits of `x` below `i`. -/
private theorem IsCascadeMap.apply_eq_of_lt {ι : Type} [LinearOrder ι]
    {f : (ι → Bool) → ι → Bool} (hf : IsCascadeMap f) {i : ι} {x y : ι → Bool}
    (h : ∀ j, j < i → x j = y j) : ∀ j, j < i → f x j = f y j := by
  intro j hj
  obtain ⟨c, hc, hfc⟩ := hf j
  rw [hfc x, hfc y, hc x y fun k hk => h k (hk.trans hj), h j hj]

/-- **The cascade of two-state resets** indexed by `ι`. -/
def cascade (ι : Type) [LinearOrder ι] : Submonoid (Function.End (ι → Bool)) where
  carrier := {f | IsCascadeMap f}
  one_mem' := fun _ => ⟨fun _ => none, fun _ _ _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    intro f g hf hg i
    obtain ⟨cf, hcf, hf'⟩ := hf i
    obtain ⟨cg, hcg, hg'⟩ := hg i
    refine ⟨fun x => (cf (g x)).or (cg x), fun x y hxy => ?_, fun x => ?_⟩
    · exact congrArg₂ Option.or (hcf (g x) (g y) (IsCascadeMap.apply_eq_of_lt hg hxy))
        (hcg x y hxy)
    · change f (g x) i = ((cf (g x)).or (cg x)).getD (x i)
      rw [hf' (g x), hg' x]
      cases cf (g x) <;> rfl

theorem mem_cascade {ι : Type} [LinearOrder ι] (f : Function.End (ι → Bool)) :
    f ∈ cascade ι ↔ IsCascadeMap f := Iff.rfl

/-- The cascade on `n` bits. -/
abbrev resetCascade (n : ℕ) : Submonoid (Function.End (Fin n → Bool)) := cascade (Fin n)

instance finite_cascade (ι : Type) [LinearOrder ι] [Finite ι] : Finite (cascade ι) := by
  have : Finite (Function.End (ι → Bool)) := inferInstanceAs (Finite ((ι → Bool) → ι → Bool))
  infer_instance

/-- Along the iterates of a cascade map, bit `i` is constant from step `1 + #{j | j < i}` on. -/
private theorem IsCascadeMap.iterate_stable {ι : Type} [LinearOrder ι] [Finite ι]
    {f : Function.End (ι → Bool)} (hf : IsCascadeMap f) (x : ι → Bool) (i : ι) :
    ∀ k, (Set.Iio i).ncard + 1 ≤ k → (f ^ k) x i = (f ^ ((Set.Iio i).ncard + 1)) x i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
  set r := (Set.Iio i).ncard
  /- The bits below `i` are stable from step `r` on. -/
  have hbelow : ∀ k, r ≤ k → ∀ j, j < i → (f ^ k) x j = (f ^ r) x j := by
    intro k hk j hj
    have hrj : (Set.Iio j).ncard + 1 ≤ r := Set.ncard_lt_ncard (Set.Iio_ssubset_Iio hj)
    rw [ih j hj k (hrj.trans hk), ih j hj r hrj]
  obtain ⟨c, hc, hfc⟩ := hf i
  have hstep : ∀ k, r ≤ k → (f ^ (k + 1)) x i = (c ((f ^ r) x)).getD ((f ^ k) x i) := by
    intro k hk
    rw [pow_succ']
    change f ((f ^ k) x) i = _
    rw [hfc, hc _ _ (hbelow k hk)]
  intro k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hstep k (by omega), hstep r le_rfl]
  cases hcr : c ((f ^ r) x) with
  | some b => rfl
  | none =>
    /- Bit `i` is kept from step `r` on. -/
    have hkeep : ∀ m, r ≤ m → (f ^ m) x i = (f ^ r) x i := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hrm ihm => rw [hstep m hrm, hcr, Option.getD_none, ihm]
    simp only [Option.getD_none]
    exact hkeep k (by omega)

/-- **Cascades are aperiodic.** -/
instance isAperiodicMonoid_cascade (ι : Type) [LinearOrder ι] [Finite ι] :
    IsAperiodicMonoid (cascade ι) := by
  refine ⟨fun f => ⟨Nat.card ι + 1, Nat.succ_pos _, Subtype.ext ?_⟩⟩
  rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]
  funext x i
  have hr : (Set.Iio i).ncard + 1 ≤ Nat.card ι + 1 := Nat.succ_le_succ (Set.ncard_le_card _)
  rw [IsCascadeMap.iterate_stable f.2 x i _ hr,
    IsCascadeMap.iterate_stable f.2 x i _ (hr.trans (Nat.le_succ _))]

/-- Some finite cascade covers the transformations in `S`. -/
def CascadeCovered {X : Type} (S : Set (Function.End X)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι), Covers (cascade ι) S

/-- Reindexing a cascade along an order isomorphism of the index types. -/
private theorem covers_cascade_of_orderIso {κ ι : Type} [LinearOrder κ] [LinearOrder ι]
    (e : κ ≃o ι) : Covers (cascade κ) (cascade ι : Set (Function.End (ι → Bool))) := by
  refine ⟨Set.univ, fun b => b ∘ e.symm, fun x _ => ⟨x ∘ e, Set.mem_univ _, ?_⟩,
    fun f hf => ⟨fun b => f (b ∘ e.symm) ∘ e, fun i => ?_, fun b _ => ⟨Set.mem_univ _, ?_⟩⟩⟩
  · funext j
    simp
  · obtain ⟨c, hc, hfc⟩ := hf (e i)
    refine ⟨fun b => c (b ∘ e.symm), fun x y hxy => hc _ _ fun j hj => ?_, fun b => ?_⟩
    · exact hxy (e.symm j) (by simpa using e.symm.strictMono hj)
    · change f (b ∘ e.symm) (e i) = _
      rw [hfc]
      simp
  · funext j
    change f (b ∘ e.symm) (e (e.symm j)) = f (b ∘ e.symm) j
    rw [e.apply_symm_apply]

theorem cascadeCovered_iff {X : Type} (S : Set (Function.End X)) :
    CascadeCovered S ↔ ∃ n : ℕ, Covers (resetCascade n) S := by
  constructor
  · rintro ⟨ι, _, _, h⟩
    exact ⟨Fintype.card ι,
      (covers_cascade_of_orderIso (Fintype.orderIsoFinOfCardEq ι rfl)).trans h⟩
  · rintro ⟨n, h⟩
    exact ⟨Fin n, inferInstance, inferInstance, h⟩

theorem CascadeCovered.of_covers {X Y : Type} {T : Submonoid (Function.End Y)}
    {S : Set (Function.End X)} (hT : CascadeCovered (T : Set (Function.End Y)))
    (h : Covers T S) : CascadeCovered S := by
  obtain ⟨ι, _, _, hT⟩ := hT
  exact ⟨ι, inferInstance, inferInstance, hT.trans h⟩

end MonoidProduct.KrohnRhodes
