import MonoidProduct.Tropical.Block.DiagonalRoot
import MonoidProduct.Tropical.Block.Green
import MonoidProduct.Tropical.HiddenAtoms.UnitAtoms
import MonoidProduct.Tropical.HiddenAtoms.Utri.Defs
import MonoidProduct.Tropical.ProfileCompose

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Weighted products of intervals and the higher-class families

The setting of `alg:section` of [MS1]: a word of block
letters read through a letter map `letter : S → BlockLetter cfg` from the physical records
`read : X → Fin n → S`, on a finite promise `X`.

The proofs work for a word in any monoid `V` equipped with a projection to
a finite monoid `W`. The block specialization takes the diagonal tuple.
For the sharp aperiodic bound the projection is a Rees quotient.

* `wprod letter read x lo hi`: the weighted product of the positions `[lo, hi)`, with identity
  padding past the end of the word (the manuscript's known identity padding, free of queries);
  `dprod` its diagonal tuple (`project_wprod`).
* `ClassFamily cfg a C`: one coefficient `C` such that, for every finite record alphabet, letter
  map, length `n` and finite promise on which the diagonal tuple of the whole word lies in the
  `J`-class of `a`, the full weighted product has a clean factorization with profile `C √n` on
  the physical records.  `AboveFamily cfg a C`: the same for every class strictly `J`-above `a`
  (the induction hypothesis `C_{>J}` of `alg:hull-gap`).  These are hypotheses here, not theorems.
* `ClassFamily.window`: the family on a window `[lo, hi)` of the word (pulled back along the
  window's coordinate embedding; padding is free), profile `C √(hi - lo)`.
* `hasProfile_dprod`: the diagonal tuple of any window from `DiagonalRootFamily cfg.Diag A`,
  profile `A √(hi - lo)`.
* `checkedProd a letter read x lo hi`: the weighted product of `[lo, hi)` when its diagonal tuple
  lies strictly `J`-above `a`, and the identity otherwise.  Its factorization first computes the
  diagonal tuple and calls the promised routine of that tuple's class only on its fiber, so every
  call to a higher-class product is preceded by a diagonal-class check in the exact history
  (`hasProfile_checkedProd`, profile `2 (A + C) √(hi - lo)` at every input).
* `hasProfile_wprod_succ`: one position is read directly (load two).
-/

namespace MonoidProduct.BlockTriangular

/-- Block letters are compared through their matrices. -/
noncomputable instance (cfg : BlockConfig) : DecidableEq (BlockLetter cfg) := fun X Y =>
  decidable_of_iff (X.mat = Y.mat) BlockLetter.ext_iff.symm

/-- Data used by the dyadic hull algorithm. Its diagonal map can be any
monoid homomorphism with finite codomain, including a Rees quotient. -/
class HullProjection (V : Type) [Monoid V] (W : outParam Type) [Monoid W] where
  /-- Projection of a letter. -/
  project : V →* W

noncomputable instance (cfg : BlockConfig) :
    HullProjection (BlockLetter cfg) cfg.Diag where
  project := BlockLetter.diagHom

namespace Hulls

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory

variable {V : Type} [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    {S X : Type} {n : ℕ}

/-- **The weighted product of the positions `[lo, hi)`**, with identity padding past the end
of the word. -/
noncomputable def wprod (letter : S → V) (read : X → Fin n → S) (x : X)
    (lo hi : ℕ) : V :=
  rangeProd (fun i => letter (read x i)) lo hi

/-- **The diagonal tuple of the positions `[lo, hi)`**: the ordered product of the diagonal
tuples of the letters. -/
noncomputable def dprod (letter : S → V) (read : X → Fin n → S) (x : X)
    (lo hi : ℕ) : W :=
  rangeProd (fun i => HullProjection.project (letter (read x i))) lo hi

/-- An interval starting past the end of a word is identity padding. -/
private lemma fa_rangeProd_of_le {M : Type*} [Monoid M] (y : Fin n → M) {lo hi : ℕ}
    (h : n ≤ lo) : rangeProd y lo hi = 1 := by
  unfold rangeProd
  refine List.prod_eq_one fun c hc => ?_
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
  exact padAt_of_le y (by omega)

/-- Clipping an interval to the word does not change its product. -/
private lemma fa_rangeProd_clip {M : Type*} [Monoid M] (y : Fin n → M) (lo hi : ℕ) :
    rangeProd y lo hi = rangeProd y (min lo n) (min hi n) := by
  rcases le_total hi lo with h | h
  · rw [rangeProd_eq_one_of_le y h, rangeProd_eq_one_of_le y (by omega)]
  rcases le_total hi n with h' | h'
  · rw [min_eq_left h', min_eq_left (h.trans h')]
  rcases le_total lo n with h'' | h''
  · rw [min_eq_left h'', min_eq_right h', ← rangeProd_split y h'' h',
      fa_rangeProd_of_le y le_rfl, mul_one]
  · rw [min_eq_right h'', min_eq_right h', rangeProd_self, fa_rangeProd_of_le y h'']

/-- A clipped window is the whole product of the shifted word. -/
private lemma fa_rangeProd_window {M : Type*} [Monoid M] (y : Fin n → M) (lo hi : ℕ) :
    rangeProd y lo hi = rangeProd (fun j : Fin (min hi n - min lo n) =>
      y ⟨min lo n + j, by omega⟩) 0 (min hi n - min lo n) := by
  rw [fa_rangeProd_clip y lo hi, rangeProd, rangeProd, Nat.sub_zero]
  refine congrArg List.prod (List.map_congr_left fun k hk => ?_)
  rw [List.mem_range] at hk
  rw [padAt_of_lt _ (by omega), padAt_of_lt _ (by omega)]
  simp

/-- A clipped window with its right end pushed to its left end when empty. -/
private lemma fa_rangeProd_max {M : Type*} [Monoid M] (y : Fin n → M) (lo hi : ℕ) :
    rangeProd y lo hi = rangeProd y (min lo n) (max (min lo n) (min hi n)) := by
  rw [fa_rangeProd_clip y lo hi]
  rcases le_total (min lo n) (min hi n) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, rangeProd_self, rangeProd_eq_one_of_le y h]

variable {letter : S → V} {read : X → Fin n → S} {x : X}

/-- Projecting a window product agrees with multiplying the projected letters. -/
theorem project_wprod (lo hi : ℕ) :
    HullProjection.project (wprod letter read x lo hi) = dprod letter read x lo hi :=
  by
    rw [wprod, dprod, rangeProd, rangeProd, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply]
    by_cases h : lo + e < n
    · rw [padAt_of_lt _ h, padAt_of_lt _ h]
    · rw [padAt_of_le _ (by omega), padAt_of_le _ (by omega), map_one]

theorem wprod_split {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    wprod letter read x lo mid * wprod letter read x mid hi = wprod letter read x lo hi :=
  rangeProd_split _ h1 h2

theorem dprod_split {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    dprod letter read x lo mid * dprod letter read x mid hi = dprod letter read x lo hi :=
  rangeProd_split _ h1 h2

/-- Positions past the end of the word are identity padding. -/
theorem wprod_clip (lo hi : ℕ) :
    wprod letter read x lo hi = wprod letter read x (min lo n) (min hi n) :=
  fa_rangeProd_clip _ lo hi

theorem dprod_clip (lo hi : ℕ) :
    dprod letter read x lo hi = dprod letter read x (min lo n) (min hi n) :=
  fa_rangeProd_clip _ lo hi

/-- A single position of the word is its letter. -/
theorem wprod_succ {i : ℕ} (hi : i < n) :
    wprod letter read x i (i + 1) = letter (read x ⟨i, hi⟩) :=
  rangeProd_singleton _ hi

/-- A window past the end of the word is the identity. -/
theorem wprod_of_le {lo hi : ℕ} (h : n ≤ lo) : wprod letter read x lo hi = 1 :=
  fa_rangeProd_of_le _ h

/-- **`J`-monotonicity of interval products**: the diagonal tuple of an interval lies `J`-above
the diagonal tuple of any interval containing it. -/
theorem twoIdeal_dprod_subset {lo lo' hi' hi : ℕ} (h1 : lo ≤ lo') (h2 : lo' ≤ hi')
    (h3 : hi' ≤ hi) :
    twoIdeal (dprod letter read x lo hi) ⊆ twoIdeal (dprod letter read x lo' hi') := by
  rw [← dprod_split h1 (h2.trans h3), ← dprod_split h2 h3, ← mul_assoc]
  exact (twoIdeal_mul_subset_left _ _).trans (twoIdeal_mul_subset_right _ _)

/-! ## The higher-class families -/

/-- **Weighted products in one `J`-class**: one coefficient `C` such that, for every finite
record alphabet `S`, letter map, finite promise `X` and length `n` such that the diagonal tuple
of the whole word lies in the `J`-class of `a` at every input of the promise, the full weighted
product has a clean factorization with profile `C √n` on the physical records. -/
def ProjectedFamily (V : Type) [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    (a : W) (C : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (letter : S → V) (X : Type) [Fintype X]
    (n : ℕ) (read : X → Fin n → S),
    (∀ x, twoIdeal (dprod letter read x 0 n) = twoIdeal a) →
      HasProfile read (fun x => wprod letter read x 0 n) (fun _ => C * Real.sqrt n)

/-- **Weighted products strictly above a class**: the family of every `J`-class strictly above
the class of `a`, with one coefficient (`C_{>J}` of `alg:hull-gap`). -/
def ProjectedAbove (V : Type) [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    (a : W) (C : ℝ) : Prop :=
  ∀ b : W, twoIdeal a ⊂ twoIdeal b → ProjectedFamily V b C

/-- **A checked higher-class product**: the weighted product of `[lo, hi)` when its diagonal
tuple lies strictly `J`-above `a`, and the identity otherwise. -/
noncomputable def checkedProd (a : W) (letter : S → V)
    (read : X → Fin n → S) (x : X) (lo hi : ℕ) : V :=
  if twoIdeal a ⊂ twoIdeal (dprod letter read x lo hi) then wprod letter read x lo hi else 1

theorem checkedProd_eq {a : W} {lo hi : ℕ}
    (h : twoIdeal a ⊂ twoIdeal (dprod letter read x lo hi)) :
    checkedProd a letter read x lo hi = wprod letter read x lo hi :=
  ite_eq_left h

variable [Finite S] [DecidableEq S] [Fintype X]

/-- **A class family on a window** `[lo, hi)` of the word, on any promise where the window's
diagonal tuple lies in the class; positions past the word are identity padding. -/
theorem ProjectedFamily.window {b : W} {C : ℝ} (h : ProjectedFamily V b C) (hC : 0 ≤ C)
    (letter : S → V) (read : X → Fin n → S) (lo hi : ℕ)
    (hb : ∀ x, twoIdeal (dprod letter read x lo hi) = twoIdeal b) :
    HasProfile read (fun x => wprod letter read x lo hi)
      (fun _ => C * Real.sqrt ((hi - lo : ℕ) : ℝ)) := by
  classical
  have := Fintype.ofFinite S
  have hm : min hi n - min lo n ≤ hi - lo := by omega
  let emb : Fin (min hi n - min lo n) → Fin n := fun j => ⟨min lo n + j, by omega⟩
  have hemb : Function.Injective emb := fun j j' hj =>
    Fin.ext (by simpa [emb] using congrArg Fin.val hj)
  have h1 := h S letter X (min hi n - min lo n) (fun x j => read x (emb j)) fun x => by
    rw [← hb x]
    exact congrArg twoIdeal
      (fa_rangeProd_window (fun i => HullProjection.project (letter (read x i))) lo hi).symm
  have h2 := HasProfile.of_hasDualOn
    (HasDualOn.pullbackCoord hemb (h1.hasDualOn fun _ => le_rfl))
  have key (x : X) : wprod letter read x lo hi =
      wprod letter (fun x j => read x (emb j)) x 0 (min hi n - min lo n) :=
    fa_rangeProd_window _ lo hi
  refine (h2.ofKer fun x y => ?_).mono fun _ => ?_
  · rw [key x, key y]
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.2 hm)) hC

/-- **Diagonal tuples of windows** from the diagonal square-root family. -/
theorem hasProfile_dprod {A : ℝ} (hA : DiagonalRootFamily W A)
    (letter : S → V) (read : X → Fin n → S) (lo hi : ℕ) :
    HasProfile read (fun x => dprod letter read x lo hi)
      (fun _ => A * Real.sqrt ((hi - lo : ℕ) : ℝ)) := by
  have hw := hA.window (fun s => HullProjection.project (letter s)) read
    (le_max_left (min lo n) (min hi n)) (max_le (min_le_right lo n) (min_le_right hi n))
  have key (x : X) : dprod letter read x lo hi = rangeProd
      (fun i => HullProjection.project (letter (read x i))) (min lo n)
        (max (min lo n) (min hi n)) :=
    fa_rangeProd_max _ lo hi
  have hm : max (min lo n) (min hi n) - min lo n ≤ hi - lo := by omega
  classical
  refine (hw.ofKer fun x y => ?_).mono fun _ => ?_
  · rw [key x, key y]
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.2 hm)) hA.nonneg

/-- **The paid checked product**: the diagonal tuple first, then, on each of its fibers lying
strictly above `a`, the promised routine of that class.  Profile `2 (A + C) √(hi - lo)` at
every input. -/
theorem hasProfile_checkedProd {a : W} {A C : ℝ} (hA : DiagonalRootFamily W A)
    (hC : 0 ≤ C) (hF : ProjectedAbove V a C) (letter : S → V)
    (read : X → Fin n → S) (lo hi : ℕ) :
    HasProfile read (fun x => checkedProd a letter read x lo hi)
      (fun _ => 2 * (A + C) * Real.sqrt ((hi - lo : ℕ) : ℝ)) := by
  classical
  have hs := (hasProfile_dprod hA letter read lo hi).descriptorCompose
    (g := fun x => checkedProd a letter read x lo hi)
    (d := fun _ => C * Real.sqrt ((hi - lo : ℕ) : ℝ)) fun d => by
      by_cases had : twoIdeal a ⊂ twoIdeal d
      · have hz (z : {x // dprod letter read x lo hi = d}) :
            checkedProd a letter read z.1 lo hi = wprod letter read z.1 lo hi :=
          checkedProd_eq (by rw [z.2]; exact had)
        refine ((hF d had).window hC letter (fiberRead read _ d) lo hi
          fun z => congrArg twoIdeal z.2).ofKer fun z w => ?_
        rw [hz z, hz w]
        rfl
      · have hz (z : {x // dprod letter read x lo hi = d}) :
            checkedProd a letter read z.1 lo hi = 1 := by
          simp [checkedProd, z.2, had]
        exact (HasProfile.const _ _ fun z w => by rw [hz z, hz w]).mono
          fun _ => mul_nonneg hC (Real.sqrt_nonneg _)
  exact (hs.output (fun x => checkedProd a letter read x lo hi)
    fun x y hxy => congrArg Prod.snd hxy).mono fun _ => le_of_eq (by ring)

omit [Finite S] in
/-- **One position**, read directly (a constant past the word). -/
theorem hasProfile_wprod_succ (letter : S → V) (read : X → Fin n → S) (i : ℕ) :
    HasProfile read (fun x => wprod letter read x i (i + 1)) (fun _ => 2) := by
  by_cases hi : i < n
  · exact HiddenAtoms.hasProfile_of_read read ⟨i, hi⟩ _ fun x y h => by
      rw [wprod_succ hi, wprod_succ hi, h]
  · classical
    exact (HasProfile.const read (fun x => wprod letter read x i (i + 1)) fun x y => by
      rw [wprod_of_le (by omega), wprod_of_le (by omega)]).mono fun _ => by norm_num

/-- The class family specialized to block triangular products. -/
abbrev ClassFamily (cfg : BlockConfig) (a : cfg.Diag) (C : ℝ) :=
  ProjectedFamily (BlockLetter cfg) a C

/-- Families strictly above the designated class for block triangular products. -/
abbrev AboveFamily (cfg : BlockConfig) (a : cfg.Diag) (C : ℝ) :=
  ProjectedAbove (BlockLetter cfg) a C

/-- Restrict a block class family to a window. -/
theorem ClassFamily.window {bCfg : BlockConfig} {b : bCfg.Diag} {C : ℝ}
    (h : ClassFamily bCfg b C) (hC : 0 ≤ C)
    (l : S → BlockLetter bCfg) (r : X → Fin n → S) (lo hi : ℕ)
    (hb : ∀ x, twoIdeal (dprod l r x lo hi) = twoIdeal b) :
    HasProfile r (fun x => wprod l r x lo hi) (fun _ => C * Real.sqrt ((hi - lo : ℕ) : ℝ)) :=
  ProjectedFamily.window h hC l r lo hi hb

section Block
variable {bCfg : BlockConfig} {letter : S → BlockLetter bCfg} {read : X → Fin n → S} {x : X}

omit [Finite S] [DecidableEq S] [Fintype X] in
/-- Diagonal projection commutes with the ordered product of a window. -/
theorem diagHom_wprod (lo hi : ℕ) :
    BlockLetter.diagHom (wprod letter read x lo hi) = dprod letter read x lo hi :=
  diagHom_rangeProd (fun i => letter (read x i)) lo hi
end Block

end Hulls

end MonoidProduct.BlockTriangular
