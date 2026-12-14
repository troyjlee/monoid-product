import MonoidProduct.Aperiodic.Sharp.DegreeTree
import MonoidProduct.Tropical.ProfileCompose

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Evaluating low-degree functions of records with exact histories

The universal-sensitive-set argument is the finite-alphabet version of
Midrijanis's degree bound for deterministic decision trees. Every iteration
queries a set of at most `d` records and lowers block sensitivity by one.
A representative of each transcript is retained until the final output
mask, so the costs of all selected calls add.
-/

namespace MonoidProduct.Sharp
open Tropical.ExactHistory

namespace Degree

variable {ι V Y X I S : Type} [Fintype ι] [Fintype V] [Fintype Y] [Fintype X] [Fintype I]
  [DecidableEq ι] [DecidableEq V] [DecidableEq Y] [DecidableEq S]
  {d k : ℕ} {f : (ι → V) → Y} {read : X → I → S} {h : X → ι → V} {C : ℝ}

/-- All coordinates in a given set, with the set fixed before the call. -/
private def record (s : Finset ι) (h : X → ι → V) (x : X) : (↥s → V) :=
  fun i => h x i

private theorem record_profile (s : Finset ι)
    (hh : ∀ i, HasProfile read (fun x => h x i) (fun _ => C)) :
    HasProfile read (record s h) (fun _ => (s.card : ℝ) * C) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact HasProfile.const _ _ (fun x y => funext fun i => (Finset.notMem_empty _ i.2).elim)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (ih.pair (hh i)).ofKer ?_
    intro x y
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨he,hi'⟩
      funext j
      obtain ⟨j,hj⟩ := j
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi'
      · exact congrFun he ⟨j,hj⟩
    · intro he
      exact ⟨funext fun j => congrFun he ⟨j, Finset.mem_insert_of_mem j.2⟩,
        congrFun he ⟨i,Finset.mem_insert_self _ _⟩⟩

variable [DecidableEq X]

private theorem constant_tag (hc : ∀ x y, f x = f y) (hC : 0 ≤ C) :
    ∃ tag : X → X, HasProfile read tag (fun _ => (k:ℝ) * d * C) ∧
      ∀ x, f (h (tag x)) = f (h x) := by
  classical
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    exact ⟨fun _ => x₀, (HasProfile.const read (fun _ => x₀) (fun _ _ => rfl)).mono
      (fun _ => by positivity),
      fun _ => hc _ _⟩
  · exact ⟨id, (HasProfile.const read id (fun x _ => (hX ⟨x⟩).elim)).mono
      (fun x => (hX ⟨x⟩).elim), fun _ => rfl⟩

/-- Represent a full transcript by an input with the same transcript.
The representative lies in the same fiber of every prefix of the transcript. -/
private theorem transcript (hf : ∀ y, Degree d (fun x => if f x = y then 1 else 0))
    (hb : SensBound f k) (hC : 0 ≤ C)
    (hh : ∀ i, HasProfile read (fun x => h x i) (fun _ => C)) :
    ∃ tag : X → X, HasProfile read tag (fun _ => (k:ℝ) * d * C) ∧
      ∀ x, f (h (tag x)) = f (h x) := by
  classical
  induction k generalizing X f with
  | zero =>
    apply constant_tag _ hC
    intro x y
    by_contra hn
    have hb' := hb x [(Finset.univ,y)] (by simp [Separate]) (by
      intro b hmem
      obtain rfl := List.mem_singleton.mp hmem
      have hy : overwrite (Finset.univ,y) x = y := by funext i; simp [overwrite]
      rw [hy]
      exact Ne.symm hn)
    simp at hb'
  | succ k ih =>
    by_cases hc : ∀ x y, f x = f y
    · exact constant_tag hc hC
    push Not at hc
    obtain ⟨x₀,y₀,hne⟩ := hc
    obtain ⟨s,hs,hw⟩ := witness hf hne
    let F (a : ↥s → V) := {x : X // record s h x = a}
    have branches (a : ↥s → V) :
        ∃ head : F a → F a,
          HasProfile (fun x : F a => read x.1) head (fun _ => (k:ℝ) * d * C) ∧
          ∀ x, f (h (head x).1) = f (h x.1) := by
      let w (i : ι) := if hi : i ∈ s then a ⟨i,hi⟩ else x₀ i
      let g := fun z => f (overwrite (s,w) z)
      have hg (y) : Degree d (fun x => if g x = y then 1 else 0) :=
        (hf y).restrict (s,w)
      have hfix (x : F a) : g (h x.1) = f (h x.1) := by
        refine congrArg f ?_
        funext j
        by_cases hj : j ∈ s
        · simpa [overwrite, w, hj, record] using (congrFun x.2 ⟨j,hj⟩).symm
        · simp [overwrite, hj]
      obtain ⟨head,hhead,he⟩ := ih (h := fun z : F a => h z.1)
        (read := fun z : F a => read z.1) hg (hb.restrict hw w)
        (fun i => (hh i).comap fun z : F a => z.1)
      exact ⟨head,hhead,fun x => (hfix _).symm.trans ((he x).trans (hfix x))⟩
    choose head hd he using branches
    let tag (x : X) := (head (record s h x) ⟨x, rfl⟩).1
    have htag (a) (x : F a) : tag x.1 = (head a x).1 := by
      obtain ⟨x,hx⟩ := x
      subst a
      rfl
    have hstay (x : X) : record s h (tag x) = record s h x :=
      (head (record s h x) ⟨x, rfl⟩).2
    refine ⟨tag, ?_, fun x => he _ ⟨x,rfl⟩⟩
    have hp := (record_profile s hh).seq (g := tag)
      (d := fun _ => (k:ℝ) * d * C) (fun a => by
        refine (hd a).ofKer (fun x y => ?_)
        rw [htag a x, htag a y]
        exact Subtype.ext_iff)
    refine (hp.ofKer (g := tag) ?_).mono ?_
    · intro x y
      rw [Prod.mk.injEq]
      exact ⟨And.right, fun hxy => ⟨(hstay x).symm.trans
        ((congrArg (record s h) hxy).trans (hstay y)), hxy⟩⟩
    · intro x
      have hs' : (s.card : ℝ) ≤ d := by exact_mod_cast hs
      push_cast
      linarith [mul_le_mul_of_nonneg_right hs' hC]

end Degree

/-- A degree-`d` finite-valued function of any number of derived records
of profile `C` has profile `4d³ C`, independent of all alphabet sizes. -/
theorem degree_profile_strong {ι V Y X I S : Type} [Fintype ι] [Fintype V] [Fintype Y]
    [Fintype X] [Fintype I] [DecidableEq ι] [DecidableEq V] [DecidableEq Y] [DecidableEq S]
    {d : ℕ} {f : (ι → V) → Y} {read : X → I → S} {h : X → ι → V} {C : ℝ}
    (hf : ∀ y, Degree d (fun x => if f x = y then 1 else 0))
    (hC : 0 ≤ C) (hh : ∀ i, HasProfile read (fun x => h x i) (fun _ => C)) :
    HasProfile read (fun x => f (h x)) (fun _ => 4 * (d : ℝ) ^ 3 * C) := by
  classical
  obtain ⟨tag, hp, he⟩ := Degree.transcript hf (Degree.sensitivity hf) hC hh
  refine (hp.output _ (fun x y hxy =>
    (he x).symm.trans ((congrArg (fun z => f (h z)) hxy).trans (he y)))).mono ?_
  intro x
  push_cast
  exact le_of_eq (by ring)

/-- The `8d³ C` profile for positive degree used by the product recursion. -/
theorem degree_profile {ι V Y X I S : Type} [Fintype ι] [Fintype V] [Fintype Y]
    [Fintype X] [Fintype I] [DecidableEq ι] [DecidableEq V] [DecidableEq Y] [DecidableEq S]
    {d : ℕ} {f : (ι → V) → Y} {read : X → I → S} {h : X → ι → V} {C : ℝ}
    (hd : 1 ≤ d) (hf : ∀ y, Degree d (fun x => if f x = y then 1 else 0))
    (hC : 0 ≤ C) (hh : ∀ i, HasProfile read (fun x => h x i) (fun _ => C)) :
    HasProfile read (fun x => f (h x)) (fun _ => 8 * (d : ℝ) ^ 3 * C) := by
  classical
  refine (degree_profile_strong hf hC hh).mono (fun _ => ?_)
  have hp : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le 1).trans hd
  linarith [mul_nonneg (pow_nonneg hp 3) hC]

end MonoidProduct.Sharp
