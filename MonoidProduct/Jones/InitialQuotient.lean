/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.EventRecordsHook
import MonoidProduct.Jones.BaseFinder

/-!
# The constructed level-zero quotient family

The level-zero rank quotient of `J_{k+2}` is `R_0 = J_{k+2} / I_k`.  The product of a
hook–identity word in `R_0` is zero exactly when some letter is a hook, and the identity
otherwise (`initial_wordProd_eq`).  So first-active search, the constructed physical finder of
`BaseFinder`, computes it: `initialFamily k` is an actual `RankProductFamily` for `R_0` on the
hook–identity alphabet, with coefficient `4718593`.  No product oracle is assumed.

This is the ordinary first/last-active search that `lem:records` uses at level one: the record
recovery of `RecordRecovery` needs supplied quotient families only for the levels `1, …, q`.
-/

namespace MonoidProduct.Jones.RecordRecovery

open QuotientSearch RankFinder
open MonoidProduct.Infix.CappedQueryStopped MonoidProduct.Infix.CappedQueryStopped.Preparation

variable {k : ℕ}

/-- The level-zero threshold `k` of `J_{k+2}` is always a possible rank. -/
instance initialFact : Fact ((k + 2) % 2 ≤ k) := ⟨by omega⟩

/-- **The level-zero product**: a hook–identity word has product zero in `R_0 = J_{k+2}/I_k`
exactly when some letter is a hook, and the identity otherwise. -/
theorem initial_wordProd_eq {N : ℕ} (w : Fin N → Option (Fin (k + 1))) :
    MonoidProduct.wordProd (Diagram.rankProjection (n := k + 2) k ∘ Diagram.hookLetter (k + 2)) w =
      if ∃ i, (w i).isSome then 0 else 1 := by
  have hprod : MonoidProduct.wordProd
      (Diagram.rankProjection (n := k + 2) k ∘ Diagram.hookLetter (k + 2)) w =
      Diagram.rankProjection k (List.ofFn fun i => Diagram.hookLetter (k + 2) (w i)).prod := by
    rw [MonoidProduct.wordProd, MonoidProduct.orderedProd_eq_prod_ofFn, map_list_prod,
      List.map_ofFn]
    rfl
  rw [hprod]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hi
    rw [Diagram.rankProjection_eq_zero_iff]
    have hmem : Diagram.hookLetter (k + 2) (some a) ∈
        List.ofFn fun i => Diagram.hookLetter (k + 2) (w i) :=
      List.mem_ofFn.mpr ⟨i, by rw [ha]⟩
    refine (Diagram.rank_prod_le_of_mem hmem).trans ?_
    simp [Diagram.hookLetter]
  · have h1 : (List.ofFn fun i => Diagram.hookLetter (k + 2) (w i)).prod = 1 := by
      refine List.prod_eq_one fun d hd => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      show Diagram.hookLetter (k + 2) (w i) = 1
      rcases hw : w i with _ | a
      · rfl
      · exact absurd ⟨i, by rw [hw]; rfl⟩ h
    rw [h1, map_one]

/-- **The constructed level-zero family**: first-active search over all positions, with the
outcome "a hook was found" read as the `R_0` product `0` and "none" as `1`. -/
noncomputable def initialFamily (k : ℕ) :
    RankProductFamily (w := k + 2) (p := k) (Diagram.hookLetter (k + 2)) where
  coefficient := 4718593
  nonneg := by norm_num
  trial n depth :=
    (BaseFinder.eligibleFinder (Finset.univ : Finset (Fin n)) false
      (fun s : Option (Fin (k + 1)) => s.isSome) depth).relabel
      (fun o => if o.isSome then 0 else 1)
  cost n depth x := by
    have h := BaseFinder.eligibleFinder_cost (Finset.univ : Finset (Fin n)) Finset.univ le_rfl
      false (fun s : Option (Fin (k + 1)) => s.isSome) depth x
    rw [Finset.card_univ, Fintype.card_fin] at h
    refine h.trans (le_of_eq ?_)
    push_cast
    ring
  correct n depth x := by
    have h := BaseFinder.eligibleFinder_correct (Finset.univ : Finset (Fin n)) false
      (fun s : Option (Fin (k + 1)) => s.isSome) depth x
    have hge := relabel_prob_ge (BaseFinder.eligibleFinder (Finset.univ : Finset (Fin n)) false
      (fun s : Option (Fin (k + 1)) => s.isSome) depth)
      (fun o => if o.isSome then (0 : Diagram.RankQuotient (k + 2) k) else 1) x
      (BaseFinder.eligibleCanonical Finset.univ false (fun s : Option (Fin (k + 1)) => s.isSome) x)
    have hval : (if (BaseFinder.eligibleCanonical Finset.univ false
        (fun s : Option (Fin (k + 1)) => s.isSome) x).isSome then
          (0 : Diagram.RankQuotient (k + 2) k) else 1) =
        MonoidProduct.wordProd
          (Diagram.rankProjection (n := k + 2) k ∘ Diagram.hookLetter (k + 2)) x := by
      rw [initial_wordProd_eq]
      cases hc : BaseFinder.eligibleCanonical Finset.univ false
          (fun s : Option (Fin (k + 1)) => s.isSome) x with
      | none =>
        have hn := (BaseFinder.canonical_none_iff _ false _ x).mp hc
        have hall : ¬ ∃ i, (x i).isSome := by
          rintro ⟨i, hi⟩
          obtain ⟨j, hj⟩ := BaseFinder.exists_publicCoordinate Finset.univ i (Finset.mem_univ i)
          have hz := hn j
          rw [hj, hi] at hz
          contradiction
        simp [hall]
      | some i =>
        obtain ⟨-, hi, -⟩ :=
          (BaseFinder.eligibleCanonical_some_iff Finset.univ false _ x i).mp hc
        have hex : ∃ i, (x i).isSome := ⟨i, hi⟩
        simp [hex]
    have hpow : (1 / 6561 : ℝ) ^ (depth + 1) ≤ (1 / 8 : ℝ) ^ (depth + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [← hval]
    linarith

/-- The constructed family has coefficient `4718593`. -/
theorem initialFamily_coefficient : (initialFamily k).coefficient = 4718593 := rfl

end MonoidProduct.Jones.RecordRecovery
