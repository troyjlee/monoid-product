import MonoidProduct.Tropical.ParametricShortHost
import MonoidProduct.Tropical.PaidStatePromises
import MonoidProduct.Tropical.ParametricRecursionBudget
import MonoidProduct.Tropical.NeighborORPromised

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Actual promised-state short bases for the original physical-path recursion. -/
namespace MonoidProduct.DyadicNode.ParametricShortBase
open QuantumQueryComplexity Tropical Tropical.LocalQuery Tropical.NeighborLocalAlgorithm
open Tropical.NeighborORContinuation Tropical.NeighborORPreparation Tropical.ExactHistory
open ParametricPaidHistoryFullBlocks PaidPrimaryHistory
open Tropical.LocalQuery.WidthParametricPayload
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] {L k : ℕ}
    (H : SmallerOutput S k)
    {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))

/-- Validity requires both public endpoints to be ordered original cuts. -/
abbrev valid (u : State) (x : X) : Prop :=
  PaidStatePromises.Valid (fun x => Saturated letter (read x) τ) h
    (fun x => not_saturated_leaf hL (read x) τ) u x

/-- The semantic Boolean target is the original physical induced-path OR of
true canonical payloads. Feasibility will be asserted only on valid states. -/
noncomputable def target (q : DyadicNode L) (u : State) (x : X) : Bool := by
  classical
  exact decide (physicalPath (physicalIntegralCuts (h x)
    (not_saturated_leaf hL (read x) τ)) u
    (fun i => ParametricTerminationBlocks.vertex H τ
      (output H letter τ q (descriptor (Saturated letter (read x) τ) (h x) i) (read x)))
    (fun i => ParametricTerminationBlocks.edge H τ
      (output H letter τ q (descriptor (Saturated letter (read x) τ) (h x) i) (read x))
      (output H letter τ q (descriptor (Saturated letter (read x) τ) (h x) (i + 1)) (read x))))

/-- Actual original-block potential on valid states, using only proof-side
interval choice. Invalid states receive zero, not invented host geometry. -/
noncomputable def potential (u : State) (x : X) : ℝ := by
  classical
  exact if hx : valid hL read τ h u x then
    let ab := PaidStatePromises.interval (fun x => Saturated letter (read x) τ) h
      (fun x => not_saturated_leaf hL (read x) τ) u ⟨x, hx⟩
    NeighborBlockGeometry.potential (physicalFamily (Saturated letter (read x) τ) (h x))
      ab.1 ab.2
  else 0

/-- The public physical rank and actual original potential determine the same
reciprocal budget used in the recursive preparation ledger. -/
noncomputable def profile (u : State) (x : X) : ℝ :=
  ReciprocalWeightBudget.budget (ParametricRecursionBudget.coefficient H.coefficient) (rank u : ℝ)
    (potential hL read τ h u x)

/-- Any ordered original-cut realization gives the same state potential.
Thus later child ledgers need not use the proof-side chosen interval. -/
theorem potential_of_cuts (u : State) (x : X) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ hullCount (Saturated letter (read x) τ))
    (haeq : (physicalIntegralCuts (h x) (not_saturated_leaf hL (read x) τ)).cut a = u.1)
    (hbeq : (physicalIntegralCuts (h x) (not_saturated_leaf hL (read x) τ)).cut b = u.2) :
    potential hL read τ h u x =
      NeighborBlockGeometry.potential (physicalFamily (Saturated letter (read x) τ) (h x))
        a b := by
  classical
  have hx : valid hL read τ h u x := ⟨a, b, hab, hb, haeq, hbeq⟩
  let ab := PaidStatePromises.interval (fun x => Saturated letter (read x) τ) h
    (fun x => not_saturated_leaf hL (read x) τ) u ⟨x, hx⟩
  have hs := PaidStatePromises.interval_spec (fun x => Saturated letter (read x) τ) h
    (fun x => not_saturated_leaf hL (read x) τ) u ⟨x, hx⟩
  change ab.1 ≤ ab.2 ∧ ab.2 ≤ hullCount (Saturated letter (read x) τ) ∧
    _ = u.1 ∧ _ = u.2 at hs
  let C := physicalIntegralCuts (h x) (not_saturated_leaf hL (read x) τ)
  have hc := h x
  have inj (i j : ℕ) (hi : i ≤ hullCount (Saturated letter (read x) τ))
      (hj : j ≤ hullCount (Saturated letter (read x) τ)) (he : C.cut i = C.cut j) : i = j := by
    apply Nat.le_antisymm
    · exact (cut_le C (by omega) (by omega)).mp he.le
    · exact (cut_le C (by omega) (by omega)).mp he.ge
  have ha : ab.1 = a := inj _ _ (by omega) (by omega) (hs.2.2.1.trans haeq.symm)
  have hb' : ab.2 = b := inj _ _ hs.2.1 hb (hs.2.2.2.trans hbeq.symm)
  simp only [potential, dite_eq_left hx]
  change NeighborBlockGeometry.potential _ ab.1 ab.2 = _
  rw [ha, hb']

/-- Equal valid endpoints have the constant-false original physical-path target. -/
theorem target_empty (q : DyadicNode L) (u : State) (hu : rank u = 0)
    (x : X) (hx : valid hL read τ h u x) : target H hL read τ h q u x = false := by
  have ho := PaidStatePromises.ordered _ _ _ hx
  have he : u.1 = u.2 := by unfold rank at hu; omega
  have hn := physicalPath_empty (physicalIntegralCuts (h x)
    (not_saturated_leaf hL (read x) τ)) u.1
    (fun i => ParametricTerminationBlocks.vertex H τ
      (output H letter τ q (descriptor (Saturated letter (read x) τ) (h x) i) (read x)))
    (fun i => ParametricTerminationBlocks.edge H τ
      (output H letter τ q (descriptor (Saturated letter (read x) τ) (h x) i) (read x))
      (output H letter τ q (descriptor (Saturated letter (read x) τ) (h x) (i + 1)) (read x)))
  have hu' : u = (u.1, u.1) := by ext <;> simp [he]
  simp only [target, decide_eq_false_iff_not]
  simpa only [← hu'] using hn

/-- Zero rank has zero reciprocal budget, independently of off-promise data. -/
theorem profile_empty (u : State) (hu : rank u = 0) (x : X) :
    profile H hL read τ h u x = 0 := by
  simp [profile, hu, ReciprocalWeightBudget.budget]

/-- At a valid positive-length state the chosen potential is exactly the
potential of the genuine retained original host. -/
theorem potential_host (u : State) (hu : 0 < rank u)
    (x : {x // valid hL read τ h u x}) :
    potential hL read τ h u x.val =
      ((PaidStatePromises.host (fun x => Saturated letter (read x) τ) h
        (fun x => not_saturated_leaf hL (read x) τ) u hu).host x).pot := by
  simp only [potential, dite_eq_left x.property]
  rfl

/-- The paid all-cell decision agrees with the semantic state target on the
promised domain, without querying membership in that domain. -/
theorem terminal_eq_target (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (u : State) (hu : 0 < rank u) (x : {x // valid hL read τ h u x}) :
    ParametricShortHost.terminalBit H τ
      (ParametricShortHost.history H letter τ q u.1 (rank u) (read x.val)) =
      target H hL read τ h q u x.val := by
  classical
  let G := PaidStatePromises.host (fun x => Saturated letter (read x) τ) h
    (fun x => not_saturated_leaf hL (read x) τ) u hu
  apply Bool.eq_iff_iff.mpr
  rw [ParametricShortHost.terminalBit_correct H hL
    (fun z : {x // valid hL read τ h u x} => read z.val) τ q
    (fun z => hq z.val) (fun z => h z.val) G x]
  simp only [target, decide_eq_true_eq]
  have hs := PaidStatePromises.interval_spec (fun x => Saturated letter (read x) τ) h
    (fun x => not_saturated_leaf hL (read x) τ) u x
  have hc := h x.val
  have he : u = ((G.cuts x).cut (G.host x).left, (G.cuts x).cut (G.host x).right) := by
    exact Prod.ext hs.2.2.1.symm hs.2.2.2.symm
  have hcuts : G.cuts x = physicalIntegralCuts (h x.val)
      (not_saturated_leaf hL (read x.val) τ) := rfl
  simp only [hcuts] at he
  simpa only [hcuts, ← he] using (physicalPath_cuts (G.cuts x)
    (a := (G.host x).left) (b := (G.host x).right) (by
    have := (G.host x).ordered
    have := (G.host x).bounded
    omega) (G.host x).bounded
    (fun i => ParametricTerminationBlocks.vertex H τ
      (output H letter τ q (descriptor (Saturated letter (read x.val) τ) (h x.val) i)
        (read x.val)))
    (fun i => ParametricTerminationBlocks.edge H τ
      (output H letter τ q (descriptor (Saturated letter (read x.val) τ) (h x.val) i)
        (read x.val))
      (output H letter τ q (descriptor (Saturated letter (read x.val) τ) (h x.val) (i + 1))
        (read x.val)))).symm

open Classical in
/-- A Boolean exact profile gives actual feasible single-family vectors by
orientation; this helper does not assume a parent or recursive child family. -/
theorem family_of_bool_profile {Y I A : Type} [Fintype Y] [Fintype I] [DecidableEq A]
    (read : Y → I → A) (f : Y → Bool) (c : Y → ℝ) (hf : HasProfile read f c) :
    ∃ F : Family Y I, F.FeasibleOn read (fun _ => True) f ∧ ∀ x, F.load x ≤ c x := by
  obtain ⟨K, hK, Q, hQ⟩ := hf
  let := hK
  refine ⟨oriented f Q, ?_, oriented_load_le f Q hQ⟩
  intro x y _ _ hx hy
  rw [oriented_cross f Q hx hy]
  simp [hx, hy]

open Classical in
/-- Actual all-cell discovery constructs the promised short-state base family.
The final Boolean mask costs at most two; zero extension makes no feasibility
claim off-promise. The full original reciprocal budget pays every valid load. -/
theorem base_family (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (u : State) (hu : rank u ≤ 16) :
    ∃ F : Family X (Fin (2 ^ L)),
      F.FeasibleOn read (valid hL read τ h u) (target H hL read τ h q u) ∧
      ∀ x, valid hL read τ h u x → F.load x ≤ profile H hL read τ h u x := by
  classical
  by_cases hz : rank u = 0
  · refine ⟨zeroFamily, ?_, ?_⟩
    · intro x y hx _ ht _
      rw [target_empty H hL read τ h q u hz x hx] at ht
      cases ht
    · intro x _
      rw [zeroFamily_load, profile_empty H hL read τ h u hz x]
  · have hp : 0 < rank u := Nat.pos_of_ne_zero hz
    let G := PaidStatePromises.host (fun x => Saturated letter (read x) τ) h
      (fun x => not_saturated_leaf hL (read x) τ) u hp
    have ht := (ParametricShortHost.supported_terminal H hL
      (fun z : {x // valid hL read τ h u x} => read z.val) τ q
      (fun z => hq z.val) (fun z => h z.val) G hu).supportedProfile
    have hb := ht.output (fun z => target H hL read τ h q u z.val) (by
      intro x y he
      have hs := congrArg Prod.snd he
      rw [terminal_eq_target H hL read τ h q hq u hp x,
        terminal_eq_target H hL read τ h q hq u hp y] at hs
      exact hs)
    obtain ⟨F, hF, hload⟩ := family_of_bool_profile _ _ _ hb.hasProfile
    refine ⟨NeighborORPromised.extend (valid hL read τ h u) F,
      NeighborORPromised.extend_feasible _ F read (target H hL read τ h q u) hF, ?_⟩
    intro x hx
    rw [NeighborORPromised.extend_load _ F x hx]
    have hl := hload ⟨x, hx⟩
    have hs := NeighborBlockGeometry.potential_bounds
      (physicalFamily (Saturated letter (read x) τ) (h x))
      (G.host ⟨x, hx⟩).ordered (G.host ⟨x, hx⟩).bounded
    have hm := (G.cuts ⟨x, hx⟩).length_eq
      (G.host ⟨x, hx⟩).ordered (G.host ⟨x, hx⟩).bounded
    rw [G.length_eq ⟨x, hx⟩] at hm
    have hbnd := ParametricRecursionBudget.short_cost_le_budget H.nonneg
      (P := potential hL read τ h u x)
      (show 0 < (rank u : ℝ) by exact_mod_cast hp) (by
        rw [potential_host hL read τ h u hp ⟨x, hx⟩]
        change (G.host ⟨x, hx⟩).pot ≤ _
        simpa only [NeighborAuxiliaryLedger.Host.pot, ← hm] using hs.2)
    change F.load ⟨x, hx⟩ ≤ ReciprocalWeightBudget.budget _ _ _
    apply le_trans hl
    convert hbnd using 1; ring

end MonoidProduct.DyadicNode.ParametricShortBase
