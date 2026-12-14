import MonoidProduct.Aperiodic.Sharp.DegreeBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Block sensitivity on finite alphabets

For a fixed input, switch each of a list of disjoint changes with probability
`(1-X)/2`. The probability of keeping the same output is a polynomial in
`X` of degree at most the degree of the output indicator. At the right endpoint
its derivative equals half the number of changes, so the endpoint extremal
theorem for Chebyshev polynomials bounds block sensitivity by `2d²`.
-/

namespace MonoidProduct.Sharp.Degree
open Polynomial
noncomputable section

variable {ι V Y : Type} [DecidableEq ι]

/-- A block together with values to write on its coordinates. -/
abbrev Change (ι V : Type) := Finset ι × (ι → V)

/-- Write on the designated coordinates and keep all the rest. -/
def overwrite (b : Change ι V) (x : ι → V) : ι → V :=
  fun i => if i ∈ b.1 then b.2 i else x i

/-- A list of pairwise disjoint changes. -/
def Separate (L : List (Change ι V)) : Prop :=
  L.Pairwise fun b c => Disjoint b.1 c.1

/-- Block sensitivity at every input is at most `k`. -/
def SensBound (f : (ι → V) → Y) (k : ℕ) : Prop :=
  ∀ x (L : List (Change ι V)), Separate L →
    (∀ b ∈ L, f (overwrite b x) ≠ f x) → L.length ≤ k

private def weight : ℝ[X] := (1 - X) * C (1 / 2)

/-- Polynomial expectation of a rational observable. -/
private def bern : List (Change ι V) → ((ι → V) → ℚ) → (ι → V) → ℝ[X]
  | [], f, x => C (f x)
  | b :: L, f, x =>
      bern L f x + weight * (bern L (fun y => f (overwrite b y)) x - bern L f x)

private theorem bern_add (L : List (Change ι V)) (f g : (ι → V) → ℚ) (x : ι → V) :
    bern L (fun y => f y + g y) x = bern L f x + bern L g x := by
  induction L generalizing f g with
  | nil => simp [bern]
  | cons b L ih =>
    simp only [bern, ih]
    ring

private theorem bern_one (L : List (Change ι V)) (f : (ι → V) → ℚ) (x : ι → V) :
    (bern L f x).eval 1 = f x := by
  induction L with
  | nil => simp [bern]
  | cons b L ih => simp [bern, weight, ih]

private theorem bern_range (L : List (Change ι V)) (f : (ι → V) → ℚ) (x : ι → V)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (z : ℝ) (hz : z ∈ Set.Icc (-1) 1) :
    0 ≤ (bern L f x).eval z ∧ (bern L f x).eval z ≤ 1 := by
  induction L generalizing f with
  | nil => simp only [bern, eval_C]; exact_mod_cast hf x
  | cons b L ih =>
    rw [bern, eval_add, eval_mul, eval_sub]
    have hw : 0 ≤ weight.eval z ∧ weight.eval z ≤ 1 := by
      simp only [weight, eval_mul, eval_sub, eval_one, eval_X, eval_C]
      constructor <;> linarith [hz.1,hz.2]
    have h0 := ih f hf
    have h1 := ih (fun y => f (overwrite b y)) (fun y => hf _)
    constructor
    · nlinarith [mul_nonneg hw.1 h1.1, mul_nonneg (sub_nonneg.mpr hw.2) h0.1]
    · nlinarith [mul_le_mul_of_nonneg_left h1.2 hw.1,
        mul_le_mul_of_nonneg_left h0.2 (sub_nonneg.mpr hw.2)]

private theorem bern_derivative (L : List (Change ι V)) (f : (ι → V) → ℚ) (x : ι → V)
    (hf : f x = 1) (hs : ∀ b ∈ L, f (overwrite b x) = 0) :
    (derivative (bern L f x)).eval 1 = (L.length : ℝ) / 2 := by
  induction L with
  | nil => simp [bern]
  | cons b L ih =>
    specialize ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    rw [bern, map_add, derivative_mul, eval_add, ih, eval_add, eval_mul, eval_mul, eval_sub,
      bern_one, bern_one, hf, hs b (by simp)]
    simp [weight, derivative_mul]
    ring

private theorem bern_degree_local (L : List (Change ι V)) (hL : Separate L)
    (s u : Finset ι) (hu : ∀ b ∈ L, b.1 ⊆ u)
    (f : (ι → V) → ℚ) (x : ι → V)
    (hf : ∀ x y, (∀ i ∈ s, x i = y i) → (∀ i ∉ u, x i = y i) → f x = f y) :
    (bern L f x).natDegree ≤ s.card := by
  induction L generalizing s u f with
  | nil => simp [bern]
  | cons b L ih =>
    obtain ⟨hb, hL'⟩ := List.pairwise_cons.mp hL
    have hbu := hu b (by simp)
    have hut : ∀ c ∈ L, c.1 ⊆ u := fun c hc => hu c (List.mem_cons_of_mem _ hc)
    by_cases hd : Disjoint s b.1
    · have he : (fun y => f (overwrite b y)) = f := by
        funext y
        refine hf _ _ (fun i hi => ?_) (fun i hi => ?_)
        · simp [overwrite, Finset.disjoint_left.mp hd hi]
        · simp [overwrite, show i ∉ b.1 from fun h => hi (hbu h)]
      rw [bern, he, sub_self, mul_zero, add_zero]
      exact ih hL' s u hut f hf
    obtain ⟨i,his,hib⟩ := Finset.not_disjoint_iff.mp hd
    have hut' : ∀ c ∈ L, c.1 ⊆ u.erase i := by
      intro c hc j hj
      exact Finset.mem_erase.mpr ⟨fun he => Finset.disjoint_left.mp (hb c hc) hib
        (he ▸ hj), hut c hc hj⟩
    have h0 := ih hL' (s.erase i) (u.erase i) hut' f (by
      intro y z h k
      refine hf y z (fun j hj => ?_) (fun j hj => k j (by simp [hj]))
      by_cases e : j = i
      · exact k j (by simp [e])
      · exact h j (Finset.mem_erase.mpr ⟨e,hj⟩))
    have h1 := ih hL' (s.erase i) (u.erase i) hut' (fun y => f (overwrite b y)) (by
      intro y z h k
      refine hf _ _ (fun j hj => ?_) (fun j hj => ?_)
      · by_cases hjb : j ∈ b.1
        · simp [overwrite, hjb]
        · have hji : j ≠ i := fun he => hjb (he.symm ▸ hib)
          simp [overwrite, hjb, h j (Finset.mem_erase.mpr ⟨hji,hj⟩)]
      · have hjb : j ∉ b.1 := fun hz => hj (hbu hz)
        simp [overwrite, hjb, k j (by simp [hj])])
    have hw : weight.natDegree ≤ 1 := by
      unfold weight
      exact natDegree_mul_le.trans (by
        rw [natDegree_C, add_zero]
        exact (natDegree_sub_le _ _).trans (by simp))
    have he := Finset.card_erase_add_one his
    rw [bern]
    refine (natDegree_add_le _ _).trans (max_le (h0.trans (by omega)) ?_)
    exact natDegree_mul_le.trans ((Nat.add_le_add hw
      ((natDegree_sub_le _ _).trans (max_le h1 h0))).trans (by omega))

private theorem bern_degree {d : ℕ} {f : (ι → V) → ℚ} (hf : Degree d f)
    (L : List (Change ι V)) (hL : Separate L) (x : ι → V) [Fintype ι] :
    (bern L f x).natDegree ≤ d := by
  induction hf with
  | localize f s hs h =>
    exact (bern_degree_local L hL s Finset.univ (fun _ _ => Finset.subset_univ _) f x
      (fun y z hyz _ => h y z hyz)).trans hs
  | add _ _ ih ig =>
    rw [bern_add]
    exact (natDegree_add_le _ _).trans (max_le ih ig)

/-- Uniform block sensitivity from the polynomial degree of each output indicator. -/
theorem sensitivity [Fintype ι] [DecidableEq Y] {d : ℕ} {f : (ι → V) → Y}
    (hf : ∀ y, Degree d (fun x => if f x = y then 1 else 0)) : SensBound f (2 * d ^ 2) := by
  intro x L hL hs
  let g : (ι → V) → ℚ := fun y => if f y = f x then 1 else 0
  have hr (y : ι → V) : 0 ≤ g y ∧ g y ≤ 1 := by unfold g; split <;> norm_num
  have hp := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k := 1) (P := bern L g x) (n := d) (le_refl 1)
    (degree_le_of_natDegree_le (bern_degree (hf (f x)) L hL x)) (fun z hz => by
      obtain ⟨hl,hh⟩ := bern_range L g x hr z hz
      rwa [abs_of_nonneg hl])
  simp only [Function.iterate_one, Chebyshev.derivative_T_eval_one] at hp
  rw [bern_derivative L g x (by simp [g]) (fun b hb => by simp [g, hs b hb])] at hp
  push_cast at hp
  have hh : (L.length : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by linarith
  exact_mod_cast hh

end
end MonoidProduct.Sharp.Degree
