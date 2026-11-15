import MonoidProduct.Tropical.Block.DiagonalRoot

set_option linter.style.header false

/-!
# Closure of the diagonal square-root family under division and finite products

`jg:division-closure` of `square-root-products-and-optimization.tex`: the class of finite monoids
with a square-root full-product bound is closed under finite direct products, submonoids and
homomorphic images.  Here the bound is the clean dual form `DiagonalRootFamily M A` (one
coefficient for every finite record alphabet and every length), and every closure step is a
statement about dual solutions, with an explicit coefficient:

* `DiagonalRootFamily.of_self`: the monoid itself as the record alphabet suffices; a record is
  relabelled by the fixed letter map at a factor `2` (`2 A`).  `DiagonalRootFamily.self` is the
  converse, at the same coefficient.
* `comap`, `submonoid`, `ofMulEquiv`: along an injective homomorphism (a submonoid, an
  isomorphism) the coefficient is unchanged: the two products have the same level sets.
* `map`: along a surjective homomorphism `π : M →* Q`, a fixed lift of each letter, the product in
  `M`, then `π` applied to the output: coefficient `2 A` (output post-processing).
* `of_divides`: `N` divides `M` (a homomorphic image of a submonoid): coefficient `2 A`.
* `prod`, `pi`: the coordinate products computed on one shared history: coefficient
  `2 (A + B)`, respectively `2 ∑ᵢ Aᵢ` over a finite index type.

`Divides N M` is division of monoids; `Divides.refl`, `Divides.of_injective`,
`Divides.of_surjective` and `Divides.trans` make it a preorder containing submonoids and quotients.
`HasRootFamily M` (some coefficient exists; the decidable equality is the classical one) is then
closed under all of these (`HasRootFamily.of_divides`, `HasRootFamily.pi`, ...), i.e. the monoids
with a root family form a pseudovariety, once its members are finite.
-/

namespace MonoidProduct.BlockTriangular

open QuantumQueryComplexity

/-- **Division of monoids**: `N` is a homomorphic image of a submonoid of `M`. -/
def Divides (N M : Type) [Monoid N] [Monoid M] : Prop :=
  ∃ (T : Submonoid M) (π : T →* N), Function.Surjective π

namespace Divides

variable {N M K : Type} [Monoid N] [Monoid M] [Monoid K]

theorem refl (M : Type) [Monoid M] : Divides M M := by
  exact ⟨⊤, (⊤ : Submonoid M).subtype, fun m => ⟨⟨m, Submonoid.mem_top m⟩, rfl⟩⟩

/-- A monoid embedded in `M` divides `M` (its image is a submonoid). -/
theorem of_injective (φ : N →* M) (hφ : Function.Injective φ) : Divides N M := by
  have hbij : Function.Bijective φ.mrangeRestrict :=
    ⟨fun a b hab => hφ (congrArg Subtype.val hab), φ.mrangeRestrict_surjective⟩
  exact ⟨MonoidHom.mrange φ, (MulEquiv.ofBijective _ hbij).symm.toMonoidHom,
    (MulEquiv.ofBijective _ hbij).symm.surjective⟩

/-- A homomorphic image of `M` divides `M`. -/
theorem of_surjective (π : M →* N) (hπ : Function.Surjective π) : Divides N M := by
  refine ⟨⊤, π.comp (⊤ : Submonoid M).subtype, fun n => ?_⟩
  obtain ⟨m, hm⟩ := hπ n
  exact ⟨⟨m, Submonoid.mem_top m⟩, hm⟩

/-- Division is transitive. -/
theorem trans (h₁ : Divides N M) (h₂ : Divides M K) : Divides N K := by
  obtain ⟨T, π, hπ⟩ := h₁
  obtain ⟨U, ρ, hρ⟩ := h₂
  let e := (T.comap ρ).equivMapOfInjective U.subtype Subtype.val_injective
  refine ⟨(T.comap ρ).map U.subtype, (π.comp (ρ.submonoidComap T)).comp e.symm.toMonoidHom,
    ?_⟩
  exact (hπ.comp (ρ.submonoidComap_surjective T hρ)).comp e.symm.surjective

end Divides

namespace DiagonalRootFamily

variable {M N Q : Type} [Monoid M] [DecidableEq M] [Monoid N] [DecidableEq N] [Monoid Q]
  [DecidableEq Q] {A B : ℝ}

/-- A diagonal family keeps its bound under a larger coefficient. -/
theorem mono (h : DiagonalRootFamily M A) (hAB : A ≤ B) : DiagonalRootFamily M B := by
  intro S _ _ δ n
  exact (h S δ n).mono (mul_le_mul_of_nonneg_right hAB (Real.sqrt_nonneg _))

/-- The family on the monoid itself as the record alphabet. -/
theorem self [Finite M] (h : DiagonalRootFamily M A) (n : ℕ) :
    HasDual (orderedProd : (Fin n → M) → M) (A * Real.sqrt n) := by
  have := Fintype.ofFinite M
  exact h M (fun m => m) n

/-- **Records relabelled by a fixed letter map**: a square-root dual for the products of words
over the monoid itself gives the diagonal family, at a factor `2` for the relabelling. -/
theorem of_self [Finite M]
    (h : ∀ n : ℕ, HasDual (orderedProd : (Fin n → M) → M) (A * Real.sqrt n)) :
    DiagonalRootFamily M (2 * A) := by
  have := Fintype.ofFinite M
  intro S _ _ δ n
  have hw := (h n).weighted_const (zero_le_two (α := ℝ))
  have hc := HasWeightedDual.composeShared (g := fun (i : Fin n) (x : Fin n → S) => δ (x i)) hw
    (fun _ => zero_le_two) fun i => hasDual_ofCoord i δ
  rw [mul_assoc]
  exact hc

/-- **Submonoids** (`jg:division-closure`): along an injective homomorphism `N →* M` the
coefficient is unchanged. -/
theorem comap (h : DiagonalRootFamily M A) (φ : N →* M) (hφ : Function.Injective φ) :
    DiagonalRootFamily N A := by
  intro S _ _ δ n
  refine (h S (fun s => φ (δ s)) n).ofKer fun x y => ?_
  rw [← map_orderedProd φ, ← map_orderedProd φ]
  exact hφ.eq_iff

/-- A submonoid inherits the family, at the same coefficient. -/
theorem submonoid (h : DiagonalRootFamily M A) (T : Submonoid M) [DecidableEq T] :
    DiagonalRootFamily T A := by
  exact h.comap T.subtype Subtype.val_injective

/-- An isomorphic monoid has the family, at the same coefficient. -/
theorem ofMulEquiv (h : DiagonalRootFamily M A) (e : M ≃* N) : DiagonalRootFamily N A := by
  exact h.comap e.symm.toMonoidHom e.symm.injective

/-- **Homomorphic images** (`jg:division-closure`): lift each letter once, multiply in `M`, apply
`π` to the output; coefficient `2 A`. -/
theorem map (h : DiagonalRootFamily M A) (π : M →* Q) (hπ : Function.Surjective π) :
    DiagonalRootFamily Q (2 * A) := by
  intro S _ _ δ n
  have hc := (h S (fun s => Function.surjInv hπ (δ s)) n).postcomp
    (mul_nonneg h.nonneg (Real.sqrt_nonneg _)) π
  rw [mul_assoc]
  refine hc.ofEq fun x => ?_
  rw [map_orderedProd π]
  simp only [Function.surjInv_eq hπ]

/-- **Division** (`jg:division-closure`): coefficient `2 A`. -/
theorem of_divides (h : DiagonalRootFamily M A) (hd : Divides N M) :
    DiagonalRootFamily N (2 * A) := by
  obtain ⟨T, π, hπ⟩ := hd
  exact (h.submonoid T).map π hπ

/-- **Binary direct products**: both coordinates on one shared history, `2 (A + B)`. -/
theorem prod (hM : DiagonalRootFamily M A) (hN : DiagonalRootFamily N B) :
    DiagonalRootFamily (M × N) (2 * (A + B)) := by
  intro S _ _ δ n
  have h₀ : HasDual (fun x : Fin n → S => ((orderedProd fun i => (δ (x i)).1, 1) : M × N))
      (A * Real.sqrt n) := (hM S (fun s => (δ s).1) n).ofKer fun x y => by simp
  have h₁ : HasDual (fun x : Fin n → S => ((1, orderedProd fun i => (δ (x i)).2) : M × N))
      (B * Real.sqrt n) := (hN S (fun s => (δ s).2) n).ofKer fun x y => by simp
  have hc := HasDual.combine₂ (fun a b : M × N => (a.1, b.2))
    (mul_nonneg hM.nonneg (Real.sqrt_nonneg _)) (mul_nonneg hN.nonneg (Real.sqrt_nonneg _)) h₀ h₁
  rw [mul_assoc, add_mul]
  refine hc.ofEq fun x => ?_
  refine Prod.ext ?_ ?_
  · exact (map_orderedProd (MonoidHom.fst M N) _).symm
  · exact (map_orderedProd (MonoidHom.snd M N) _).symm

/-- **Finite direct products** (`jg:division-closure`): all coordinates on one shared history,
`2 ∑ᵢ Aᵢ`.  The decidable equality of the product is arbitrary. -/
theorem pi {ι : Type} [Fintype ι] {F : ι → Type} [∀ i, Monoid (F i)]
    [∀ i, DecidableEq (F i)] [DecidableEq ((i : ι) → F i)] {A : ι → ℝ}
    (h : ∀ i, DiagonalRootFamily (F i) (A i)) :
    DiagonalRootFamily ((i : ι) → F i) (2 * ∑ i, A i) := by
  classical
  intro S _ _ δ n
  have hg (p : ι) : HasDual (fun x : Fin n → S =>
      (⟨p, orderedProd fun j => δ (x j) p⟩ : (i : ι) × F i)) (A p * Real.sqrt n) :=
    (h p S (fun s => δ s p) n).ofKer fun x y => by simp
  have hc := HasDual.combine' (fun z : ι → (i : ι) × F i => z)
    (fun p => mul_nonneg (h p).nonneg (Real.sqrt_nonneg _)) hg
  rw [mul_assoc, Finset.sum_mul]
  refine hc.ofKer fun x y => ?_
  simp only [funext_iff, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  refine forall_congr' fun p => ?_
  have key (z : Fin n → (i : ι) → F i) : orderedProd z p = orderedProd fun j => z j p :=
    map_orderedProd (Pi.evalMonoidHom F p) z
  rw [key, key]

end DiagonalRootFamily

/-- **Some diagonal square-root family exists** for `M` (with the classical decidable equality;
`hasRootFamily_iff` removes this choice). -/
def HasRootFamily (M : Type) [Monoid M] : Prop :=
  ∃ A : ℝ, @DiagonalRootFamily M _ (Classical.decEq M) A

/-- The decidable equality in `HasRootFamily` is immaterial. -/
theorem hasRootFamily_iff {M : Type} [Monoid M] [DecidableEq M] :
    HasRootFamily M ↔ ∃ A : ℝ, DiagonalRootFamily M A := by
  rename_i inst
  obtain rfl : Classical.decEq M = inst := Subsingleton.elim _ _
  exact Iff.rfl

namespace HasRootFamily

variable {M N Q : Type} [Monoid M] [Monoid N] [Monoid Q]

/-- A trivial monoid. -/
theorem of_subsingleton (M : Type) [Monoid M] [Subsingleton M] : HasRootFamily M := by
  refine hasRootFamily_iff.2 ⟨0, fun S _ _ δ n => ?_⟩
  rw [zero_mul]
  exact hasDual_const fun _ _ => Subsingleton.elim _ _

theorem comap (h : HasRootFamily M) (φ : N →* M) (hφ : Function.Injective φ) :
    HasRootFamily N := by
  classical
  obtain ⟨A, hA⟩ := hasRootFamily_iff.1 h
  exact hasRootFamily_iff.2 ⟨A, hA.comap φ hφ⟩

theorem submonoid (h : HasRootFamily M) (T : Submonoid M) : HasRootFamily T := by
  exact h.comap T.subtype Subtype.val_injective

theorem ofMulEquiv (h : HasRootFamily M) (e : M ≃* N) : HasRootFamily N := by
  exact h.comap e.symm.toMonoidHom e.symm.injective

theorem map (h : HasRootFamily M) (π : M →* Q) (hπ : Function.Surjective π) :
    HasRootFamily Q := by
  classical
  obtain ⟨A, hA⟩ := hasRootFamily_iff.1 h
  exact hasRootFamily_iff.2 ⟨2 * A, hA.map π hπ⟩

/-- **Closure under division.** -/
theorem of_divides (h : HasRootFamily M) (hd : Divides N M) : HasRootFamily N := by
  obtain ⟨T, π, hπ⟩ := hd
  exact (h.submonoid T).map π hπ

theorem prod (hM : HasRootFamily M) (hN : HasRootFamily N) : HasRootFamily (M × N) := by
  classical
  obtain ⟨A, hA⟩ := hasRootFamily_iff.1 hM
  obtain ⟨B, hB⟩ := hasRootFamily_iff.1 hN
  exact hasRootFamily_iff.2 ⟨2 * (A + B), hA.prod hB⟩

/-- **Closure under finite direct products.** -/
theorem pi {ι : Type} [Finite ι] {F : ι → Type} [∀ i, Monoid (F i)]
    (h : ∀ i, HasRootFamily (F i)) : HasRootFamily ((i : ι) → F i) := by
  classical
  have := Fintype.ofFinite ι
  choose A hA using fun i => hasRootFamily_iff.1 (h i)
  exact hasRootFamily_iff.2 ⟨2 * ∑ i, A i, DiagonalRootFamily.pi hA⟩

/-- **Divisors of finite direct products** of monoids with root families have root families. -/
theorem of_divides_pi {ι : Type} [Finite ι] {F : ι → Type} [∀ i, Monoid (F i)]
    (h : ∀ i, HasRootFamily (F i)) (hd : Divides N ((i : ι) → F i)) : HasRootFamily N := by
  exact (pi h).of_divides hd

end HasRootFamily

end MonoidProduct.BlockTriangular
