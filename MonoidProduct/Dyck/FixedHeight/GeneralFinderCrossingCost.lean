import MonoidProduct.Dyck.FixedHeight.GeneralFinderPhysical

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Measured crossing-list composition on original physical coordinates -/
namespace MonoidProduct.FixedHeight.GeneralFinder
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.ColoredInversion

/-- An absent source costs nothing; every present source has the public pivot cap. -/
theorem finishCandidate_cost {q n : ℕ} (B : NativeBlockFamily q)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ)
    (e : Option (SourceHull n)) (x : Word n) :
    (finishCandidate B J S hhi W t e).cost x ≤
      generalEventSearchConstant B*(t+16)*Real.sqrt ((min J.length W:ℕ):ℝ) := by
  cases e with
  | none => change (0:ℝ) ≤ _; positivity [generalEventSearchConstant_pos B]
  | some e => exact pivot_cost B J S hhi W t e.1 x

/-- Optional source authentication retains the canonical pivot success budget. -/
theorem finishCandidate_correct {q n : ℕ} (B : NativeBlockFamily q)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ)
    (e : Option (SourceHull n)) (x : Word n) :
    1-5*(1/8:ℝ)^(t+3) ≤ (finishCandidate B J S hhi W t e).prob x
      (finishCandidateSpec q J S hhi W x e) := by
  cases e with
  | none =>
    simp only [finishCandidate, finishCandidateSpec, Preparation.pure_prob, ite_true]
    have : 0 ≤ (1/8:ℝ)^(t+3) := by positivity
    linarith
  | some e => exact pivot_correct B J S hhi W t e.1 x

/-- Crossing composition sums actual source caps and only one pivot cap per level. -/
theorem crossingList_cost {q n : ℕ} (B : NativeBlockFamily q) (right : Bool)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ)
    (Ps : List (Preparation (Fin n) LazyLetter (Option (SourceHull n)))) (x : Word n) :
    (crossingList B right J S hhi W t Ps).cost x ≤
      (Ps.map (fun P => P.cost x)).sum + Ps.length *
        (generalEventSearchConstant B*(t+16)*Real.sqrt ((min J.length W:ℕ):ℝ)) := by
  induction Ps with
  | nil => simp [crossingList, Preparation.pure]
  | cons P Ps ih =>
    have ha (e) := bind_cost_le (finishCandidate B J S hhi W t e)
      (fun a => (crossingList B right J S hhi W t Ps).relabel (chooseHull right a)) x
      (finishCandidate_cost B J S hhi W t e x) (fun _ => ih)
    have h := bind_cost_le P _ x (le_refl _) ha
    change (P.bind _).cost x ≤ _
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Crossing-list correctness adds the error of each actual source search and
its fresh pivot. No compressed rank or successful-history assumption is used. -/
theorem crossingList_correct {q n : ℕ} (B : NativeBlockFamily q) (right : Bool)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ) (x : Word n)
    (Ps : List (Preparation (Fin n) LazyLetter (Option (SourceHull n))))
    (ss : List (Option (SourceHull n))) (errs : List ℝ)
    (hnon : ∀ e ∈ errs, 0 ≤ e)
    (hgood : List.Forall₂ (fun P z => 1-z.2 ≤ P.prob x z.1) Ps (ss.zip errs))
    (hlen : ss.length = errs.length) :
    1-(errs.sum+Ps.length*(5*(1/8:ℝ)^(t+3))) ≤
      (crossingList B right J S hhi W t Ps).prob x (crossingListSpec q right J S hhi W x ss) := by
  induction Ps generalizing ss errs with
  | nil =>
    cases ss with
    | nil =>
      have : errs = [] := by simpa using hlen.symm
      subst errs
      simp [crossingList, crossingListSpec, Preparation.pure_prob]
    | cons s ss =>
      cases errs with
      | nil => simp at hlen
      | cons e errs => cases hgood
  | cons P Ps ih =>
    cases ss with
    | nil =>
      have : errs = [] := by simpa using hlen.symm
      subst errs
      cases hgood
    | cons s ss =>
      cases errs with
      | nil => simp at hlen
      | cons e errs =>
        have hgood' := List.forall₂_cons.mp hgood
        have hn : ∀ z ∈ errs, 0 ≤ z := fun z hz => hnon z (List.mem_cons_of_mem _ hz)
        have ht := ih ss errs hn hgood'.2 (by simpa using hlen)
        have hp := bind_correct_of_label (finishCandidate B J S hhi W t s)
          (fun a => (crossingList B right J S hhi W t Ps).relabel (chooseHull right a))
          x (finishCandidateSpec q J S hhi W x s) _
          (add_nonneg (List.sum_nonneg hn) (by positivity))
          (finishCandidate_correct B J S hhi W t s x) (ht.trans (relabel_prob_ge _ _ x _))
        rw [sub_sub] at hp
        have h := bind_correct_of_label P
          (fun source => (finishCandidate B J S hhi W t source).bind fun a =>
            (crossingList B right J S hhi W t Ps).relabel (chooseHull right a))
          x s _ (by positivity [List.sum_nonneg hn]) hgood'.1 hp
        change _ ≤ (P.bind _).prob x _
        simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, crossingListSpec]
        linarith

end MonoidProduct.FixedHeight.GeneralFinder
