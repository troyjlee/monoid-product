import MonoidProduct.Infix.Purification
import MonoidProduct.Infix.SeparatorStructure
import MonoidProduct.Infix.SeparatorScaling
import MonoidProduct.Infix.SeparatorProfile
import QuantumQueryComplexity.Pullback

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Concrete child factors at a separator

Child vectors are placed at their actual physical coordinates using `spread`.
The negative input uses both children, whereas the positive input chooses its
leftmost positive child. Reciprocal physical-length scales cancel exactly.
-/

namespace MonoidProduct.Infix

open QuantumQueryComplexity
open scoped Matrix

/-- A finite real vector family indexed by words and their physical positions. -/
structure InfixFamily (n : ℕ) where
  /-- Finite workspace coordinates. -/
  dim : Type
  /-- The finite enumeration of workspace coordinates. -/
  fintypeDim : Fintype dim
  /-- One family, used on both sides of an oriented constraint. -/
  vec : Word n → Fin n → dim → ℝ

attribute [instance] InfixFamily.fintypeDim

/-- Squared vector load on one input. -/
def InfixFamily.load {n : ℕ} (F : InfixFamily n) (x : Word n) : ℝ :=
  ∑ i, ∑ a, F.vec x i a * F.vec x i a

/-- Exact oriented feasibility. Equal-output pairs are unconstrained. -/
def InfixFamily.Feasible {n : ℕ} (F : InfixFamily n) : Prop :=
  ∀ x y, inf n x = true → inf n y = false → filteredSum F.vec F.vec x y = 1

/-- Loads are nonnegative. -/
theorem InfixFamily.load_nonneg {n : ℕ} (F : InfixFamily n) (x : Word n) :
    0 ≤ F.load x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Physical embedding of a strict left child. -/
def leftEmb {n : ℕ} (k : Fin n) (i : Fin k.val) : Fin n := ⟨i.val, by omega⟩

/-- Physical embedding of a strict right child. -/
def rightEmb {n : ℕ} (k : Fin n) (i : Fin (n - (k.val + 1))) : Fin n :=
  ⟨k.val + 1 + i.val, by omega⟩

theorem leftEmb_injective {n : ℕ} (k : Fin n) : Function.Injective (leftEmb k) := by
  intro i j h
  exact Fin.ext (congrArg (fun z : Fin n => z.val) h)

theorem rightEmb_injective {n : ℕ} (k : Fin n) : Function.Injective (rightEmb k) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  dsimp [rightEmb] at this
  omega

section Lift
variable {ι κ σ K : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] [Fintype K]

/-- Lift a block vector family to its actual parent query coordinates. -/
noncomputable def liftFamily (e : κ → ι) (u : (κ → σ) → κ → K → ℝ) :
    (ι → σ) → ι → K → ℝ := fun x i a => spread e (fun j => u (x ∘ e) j a) i

/-- Injective placement exactly preserves the filtered cross inner product. -/
theorem filteredSum_liftFamily {e : κ → ι} (he : Function.Injective e)
    (u v : (κ → σ) → κ → K → ℝ) (x y : ι → σ) :
    filteredSum (liftFamily e u) (liftFamily e v) x y =
      filteredSum u v (x ∘ e) (y ∘ e) := by
  let T : κ → ℝ := fun j => ∑ a, u (x ∘ e) j a * v (y ∘ e) j a
  have hpt (i : ι) : (∑ a, liftFamily e u x i a * liftFamily e v y i a) =
      spread e T i := by
    simp only [liftFamily, spread_mul_spread he]
    simp only [spread, T]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hm (i : ι) : (if x i = y i then 0 else spread e T i) =
      spread e (fun j => if x (e j) = y (e j) then 0 else T j) i := by
    by_cases h : ∃ j, e j = i
    · obtain ⟨j, hj⟩ := h
      rw [spread_eq_of_mem he hj, spread_eq_of_mem he hj, hj]
    · push Not at h
      rw [spread_eq_zero h, spread_eq_zero h]
      simp
  simp only [filteredSum, hpt, hm, sum_spread he]
  rfl

/-- Injective placement exactly preserves each input's squared load. -/
theorem load_liftFamily {e : κ → ι} (he : Function.Injective e)
    (u : (κ → σ) → κ → K → ℝ) (x : ι → σ) :
    (∑ i, ∑ a, liftFamily e u x i a * liftFamily e u x i a) =
      ∑ j, ∑ a, u (x ∘ e) j a * u (x ∘ e) j a := by
  simp only [liftFamily, spread_mul_spread he]
  rw [Finset.sum_comm]
  simp only [sum_spread he]
  exact Finset.sum_comm
end Lift

/-- Coefficient of the left child: both on negative inputs, only the chosen
positive child on positive inputs. -/
noncomputable def leftCoefficient {n : ℕ} (k : Fin n) (x : Word n) : ℝ :=
  if inf n x then
    if inf k.val (leftWord x k) then 1 / separatorScale n k.val else 0
  else separatorScale n k.val

/-- The right child is chosen on a positive input exactly when the left is
negative. This choice is input-dependent but the scale itself is not. -/
noncomputable def rightCoefficient {n : ℕ} (k : Fin n) (x : Word n) : ℝ :=
  if inf n x then
    if inf k.val (leftWord x k) then 0 else 1 / separatorScale n ((n - (k.val + 1) : ℕ) : ℝ)
  else separatorScale n ((n - (k.val + 1) : ℕ) : ℝ)

/-- The explicit continuation family at a separator, with physical coordinate
pullback and orthogonal child workspaces. -/
noncomputable abbrev splitFamily {n : ℕ} (k : Fin n)
    (L : InfixFamily k.val) (R : InfixFamily (n - (k.val + 1))) : InfixFamily n where
  dim := L.dim ⊕ R.dim
  fintypeDim := inferInstance
  vec x i := Sum.elim
    (fun a => leftCoefficient k x * liftFamily (leftEmb k) L.vec x i a)
    (fun a => rightCoefficient k x * liftFamily (rightEmb k) R.vec x i a)

/-- The load splits into the two scaled child loads, without any extra factor. -/
theorem splitFamily_load {n : ℕ} (k : Fin n)
    (L : InfixFamily k.val) (R : InfixFamily (n - (k.val + 1))) (x : Word n) :
    (splitFamily k L R).load x =
      leftCoefficient k x ^ 2 * L.load (leftWord x k) +
      rightCoefficient k x ^ 2 * R.load (rightWord x k) := by
  simp only [InfixFamily.load, splitFamily, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp_rw [show ∀ (c a : ℝ), c * a * (c * a) = c ^ 2 * (a * a) by intros; ring]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    load_liftFamily (leftEmb_injective k), load_liftFamily (rightEmb_injective k)]
  rfl

/-- Filtered continuation cross products split into their two scaled child terms. -/
theorem splitFamily_filteredSum {n : ℕ} (k : Fin n)
    (L : InfixFamily k.val) (R : InfixFamily (n - (k.val + 1))) (x y : Word n) :
    filteredSum (splitFamily k L R).vec (splitFamily k L R).vec x y =
      leftCoefficient k x * leftCoefficient k y * filteredSum L.vec L.vec
        (leftWord x k) (leftWord y k) +
      rightCoefficient k x * rightCoefficient k y * filteredSum R.vec R.vec
        (rightWord x k) (rightWord y k) := by
  have hterm (i : Fin n) :
      (if x i = y i then 0 else ∑ a,
        (splitFamily k L R).vec x i a * (splitFamily k L R).vec y i a) =
      leftCoefficient k x * leftCoefficient k y *
        (if x i = y i then 0 else ∑ a,
          liftFamily (leftEmb k) L.vec x i a * liftFamily (leftEmb k) L.vec y i a) +
      rightCoefficient k x * rightCoefficient k y *
        (if x i = y i then 0 else ∑ a,
          liftFamily (rightEmb k) R.vec x i a * liftFamily (rightEmb k) R.vec y i a) := by
    split_ifs
    · ring
    · simp only [splitFamily, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;> ring
  simp only [filteredSum, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ * filteredSum (liftFamily (leftEmb k) L.vec) (liftFamily (leftEmb k) L.vec) x y +
    _ * filteredSum (liftFamily (rightEmb k) R.vec) (liftFamily (rightEmb k) R.vec) x y = _
  rw [filteredSum_liftFamily (leftEmb_injective k),
    filteredSum_liftFamily (rightEmb_injective k)]
  rfl

/-- A common valid split preserves exact oriented feasibility of the children. -/
theorem splitFamily_constraint {n : ℕ} (k : Fin n)
    {L : InfixFamily k.val} {R : InfixFamily (n - (k.val + 1))}
    (hL : L.Feasible) (hR : R.Feasible) {x y : Word n}
    (hxk : x k = 1) (hyk : y k = 1) (hx : inf n x = true) (hy : inf n y = false) :
    filteredSum (splitFamily k L R).vec (splitFamily k L R).vec x y = 1 := by
  obtain ⟨hyl, hyr⟩ := negative_children hyk hy
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  rw [splitFamily_filteredSum]
  by_cases hxl : inf k.val (leftWord x k) = true
  · have hl : 0 < (k.val : ℝ) := by
      have := length_two_le_of_positive hxl
      exact_mod_cast (by omega : 0 < k.val)
    simp only [leftCoefficient, rightCoefficient, hx, hy, hxl,
      ite_true, Bool.false_eq_true, ite_false, zero_mul, add_zero]
    rw [hL _ _ hxl hyl]
    have hs := separatorScale_cancel hn hl
    nlinarith
  · have hxl' : inf k.val (leftWord x k) = false := Bool.eq_false_iff.mpr hxl
    have hxr := (inf_split_iff hxk).mp hx
    have hxr' : inf (n - (k.val + 1)) (rightWord x k) = true := hxr.resolve_left hxl
    have hr : 0 < ((n - (k.val + 1) : ℕ) : ℝ) := by
      have := length_two_le_of_positive hxr'
      exact_mod_cast (by omega : 0 < n - (k.val + 1))
    simp only [leftCoefficient, rightCoefficient, hx, hy, hxl',
      ite_true, Bool.false_eq_true, ite_false, zero_mul, zero_add]
    rw [hR _ _ hxr' hyr]
    have hs := separatorScale_cancel hn hr
    nlinarith


/-- Actual continuation loads obey the physically weighted maximum child bound. -/
theorem splitFamily_load_le {n : ℕ} (k : Fin n)
    (L : InfixFamily k.val) (R : InfixFamily (n - (k.val + 1))) (x : Word n)
    (hxk : x k = 1) {KL KR : ℝ} (hKL : 0 ≤ KL) (hKR : 0 ≤ KR)
    (hL : L.load (leftWord x k) ≤ Real.sqrt (k.val : ℝ) * KL)
    (hR : R.load (rightWord x k) ≤ Real.sqrt ((n - (k.val + 1) : ℕ) : ℝ) * KR) :
    (splitFamily k L R).load x ≤ Real.sqrt (n : ℝ) * max KL KR := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  have hlen : (k.val : ℝ) + ((n - (k.val + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by omega : k.val + (n - (k.val + 1)) ≤ n)
  rw [splitFamily_load]
  cases hx : inf n x with
  | false =>
      simp only [leftCoefficient, rightCoefficient, hx, Bool.false_eq_true, ite_false]
      exact separatorScale_negative_pair_bound hn (by positivity) (by positivity) hlen
        hKL hKR hL hR
  | true =>
      by_cases hl : inf k.val (leftWord x k) = true
      · have hlenL : 0 < (k.val : ℝ) := by
          have := length_two_le_of_positive hl
          exact_mod_cast (by omega : 0 < k.val)
        simp only [leftCoefficient, rightCoefficient, hx, hl, ite_true, zero_pow two_ne_zero,
          zero_mul, add_zero]
        rw [separatorScale_reciprocal_sq]
        exact (separatorScale_positive_bound hn hlenL hL).trans
          (mul_le_mul_of_nonneg_left (le_max_left KL KR) (Real.sqrt_nonneg _))
      · have hl' : inf k.val (leftWord x k) = false := Bool.eq_false_iff.mpr hl
        have hr : inf (n - (k.val + 1)) (rightWord x k) = true :=
          ((inf_split_iff hxk).mp hx).resolve_left hl
        have hlenR : 0 < ((n - (k.val + 1) : ℕ) : ℝ) := by
          have := length_two_le_of_positive hr
          exact_mod_cast (by omega : 0 < n - (k.val + 1))
        simp only [leftCoefficient, rightCoefficient, hx, hl', ite_true,
          Bool.false_eq_true, ite_false, zero_pow two_ne_zero, zero_mul, zero_add]
        rw [separatorScale_reciprocal_sq]
        exact (separatorScale_positive_bound hn hlenR hR).trans
          (mul_le_mul_of_nonneg_left (le_max_right KL KR) (Real.sqrt_nonneg _))

/-- Child-profile bounds propagate through the explicit continuation vectors.
The count bound `r` can be the parent count or the balanced-progress bound. -/
theorem splitFamily_profile {n : ℕ} (k : Fin n)
    (L : InfixFamily k.val) (R : InfixFamily (n - (k.val + 1))) (x : Word n)
    (hxk : x k = 1) (A B : ℝ) (hB : 0 ≤ B) (hAB : B ≤ A) (r : ℕ)
    (hcL : twoCount (leftWord x k) ≤ r) (hcR : twoCount (rightWord x k) ≤ r)
    (hL : L.load (leftWord x k) ≤ Real.sqrt (k.val : ℝ) *
      separatorProfile A B (twoCount (leftWord x k)))
    (hR : R.load (rightWord x k) ≤ Real.sqrt ((n - (k.val + 1) : ℕ) : ℝ) *
      separatorProfile A B (twoCount (rightWord x k))) :
    (splitFamily k L R).load x ≤ Real.sqrt (n : ℝ) * separatorProfile A B r := by
  have hnon (m : ℕ) : 0 ≤ separatorProfile A B m := by
    have := separatorProfile_lower A B hB m
    linarith
  apply (splitFamily_load_le k L R x hxk (hnon _) (hnon _) hL hR).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact max_le (separatorProfile_mono A B hB hcL) (separatorProfile_mono A B hB hcR)

/-- The PSD Gram of a single oriented family, with two identical side copies. -/
noncomputable def InfixFamily.gram {n : ℕ} (F : InfixFamily n) :
    Matrix (GramIdxOn (Word n) (Fin n)) (GramIdxOn (Word n) (Fin n)) ℝ :=
  let V := Matrix.of fun (z : GramIdxOn (Word n) (Fin n)) (a : F.dim) => F.vec z.1 z.2.1 a
  V * Vᴴ

/-- The single-family Gram is positive semidefinite. -/
theorem InfixFamily.gram_posSemidef {n : ℕ} (F : InfixFamily n) : F.gram.PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

/-- Entries of the explicit continuation Gram. -/
theorem InfixFamily.gram_apply {n : ℕ} (F : InfixFamily n)
    (z w : GramIdxOn (Word n) (Fin n)) :
    F.gram z w = ∑ a, F.vec z.1 z.2.1 a * F.vec w.1 w.2.1 a := by
  simp [InfixFamily.gram, Matrix.mul_apply]

/-- The query-filtered Gram is precisely the oriented vector constraint. -/
theorem InfixFamily.gramROn {n : ℕ} (F : InfixFamily n) (x y : Word n) :
    gramROn id F.gram x y = filteredSum F.vec F.vec x y := by
  simp only [gramROn_apply, InfixFamily.gram_apply, filteredSum, id_eq]

/-- Both query-Gram sides have exactly the original input-dependent load. -/
theorem InfixFamily.gramCostOn {n : ℕ} (F : InfixFamily n) (b : Bool) (x : Word n) :
    gramCostOn F.gram b x = F.load x := by
  simp only [QuantumQueryComplexity.gramCostOn, InfixFamily.gram_apply, InfixFamily.load]


/-- Convert a PSD oriented query Gram to one finite family, choosing the first
side on positive inputs and the second side on negative inputs. No cost is lost. -/
theorem exists_infixFamily_of_gram {n : ℕ}
    {G : Matrix (GramIdxOn (Word n) (Fin n)) (GramIdxOn (Word n) (Fin n)) ℝ}
    (hG : G.PosSemidef)
    (hfactor : ∀ x y, inf n x = true → inf n y = false → gramROn id G x y = 1) :
    ∃ F : InfixFamily n, F.Feasible ∧
      ∀ x, F.load x = if inf n x then gramCostOn G false x else gramCostOn G true x := by
  obtain ⟨d, u, v, hfactor', hu, hv⟩ := Purification.exists_kernel_vectors
    (id : Word n → Fin n → Fin 3) hG
  let F : InfixFamily n :=
    ⟨Fin d, inferInstance, fun x i a => if inf n x then u x i a else v x i a⟩
  refine ⟨F, ?_, ?_⟩
  · intro x y hx hy
    simpa only [F, filteredSum, hx, hy, ite_true, Bool.false_eq_true, ite_false, id_eq]
      using (hfactor' x y).trans (hfactor x y hx hy)
  · intro x
    cases hx : inf n x
    · simpa only [F, InfixFamily.load, hx, Bool.false_eq_true, ite_false] using hv x
    · simpa only [F, InfixFamily.load, hx, ite_true] using hu x

/-- The empty interval has an exact zero-load family. -/
noncomputable def emptyInfixFamily : InfixFamily 0 :=
  ⟨Empty, inferInstance, fun _ _ a => nomatch a⟩

/-- Empty words are negative, so feasibility of the zero family is vacuous. -/
theorem emptyInfixFamily_feasible : emptyInfixFamily.Feasible := by
  intro x y hx _
  have := length_two_le_of_positive hx
  omega

/-- The empty family has zero load. -/
theorem emptyInfixFamily_load (x : Word 0) : emptyInfixFamily.load x = 0 := by
  simp [InfixFamily.load]

/-- A uniform bound on a single exact oriented family yields the standard dual. -/
theorem InfixFamily.hasDual {n : ℕ} (F : InfixFamily n) (hF : F.Feasible)
    {c : ℝ} (hc : 0 ≤ c) (hload : ∀ x, F.load x ≤ c) : HasDual (inf n) c := by
  have h := hasDual_of_oriented (inf n) F.vec F.vec hF hc hc
    (fun x _ => hload x) (fun x _ => hload x)
  simpa only [Real.sqrt_mul_self hc] using h

end MonoidProduct.Infix
