import MonoidProduct.Tropical.HiddenAtoms.Cip.Preparation
import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Recursion

set_option linter.style.header false

/-!
# Hidden colored inversion: the recursion

`hid:cip` of `square-root-products-and-optimization.tex`: on the hidden-atom
interface with only a containing-atom locator of coefficient `c`, colored inversion
over the atoms of the host has clean cost `cipConst c √L` (`hasProfile_cip`),
`cipConst = 10^8 (1 + cr)`, independent of the partition, the records and the finite
value alphabet; `qQueryOn_cip_le` is the native bounded-error cap.  The proof is the
recursion of `adv:erasure` on whole-atom subhosts with the budget
`B (10000 √L - Φ / L)`, `B = κ c`, `Φ = ∑ d √R`.

* Base states (`rank u ≤ 16`): the located atoms of all ticks determine the target
  (`cip_congr`); after the output mask this costs `2 L c √L` (`base_family`).
* Other states: the nested public seeds are a uniform pivot of the middle quarter and
  one uniform tick per child; the children are named by the band outcome alone
  (`branch`); the two ledgers are `preparation` and `continuation_saved`
  (`localData`).
* The root `[lo, hi)` is valid for every input.
-/

namespace MonoidProduct.HiddenAtoms.Cip

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical
open MonoidProduct.Tropical.ExactHistory MonoidProduct.Tropical.PublicCellSeeds
open MonoidProduct.Tropical.NeighborORContinuation
open MonoidProduct.HiddenAtoms.NeighborOr (State valid rank subStarts qLen pivot)
open MonoidProduct.ColoredInversion (CRecord)

/-- The colored-inversion coefficient `cipConst = 10^4 κ = 10^8 (1 + cr)`. -/
noncomputable def cipConst : ℝ := 10 ^ 4 * kap

/-! ## Branching -/

/-- The children are named by an erasure outcome. -/
theorem branch_some {u : State} {lab : Lab} {l t : State} (h : branch u lab = some (l, t)) :
    ∃ w v, lab = .erase w v ∧ (u.1, w) = l ∧ (v, u.2) = t := by
  cases lab with
  | term b => simp [branch] at h
  | erase w v =>
    simp only [branch, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨w, v, rfl, h.1, h.2⟩

/-- No children are named exactly by a terminal outcome. -/
theorem branch_none {u : State} {lab : Lab} (h : branch u lab = none) : ∃ b, lab = .term b := by
  cases lab with
  | term b => exact ⟨b, rfl⟩
  | erase w v => simp [branch] at h

/-! ## The base case -/

section Local

variable {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I] [DecidableEq S]
  {A : Partition X P} {read : X → I → S} {c : ℝ}

/-- **The base case**: a subhost of mass at most `16` is solved by locating all its
ticks, within its budget. -/
theorem base_family (hloc : A.HasLocator read c) (hc : 0 ≤ c) (rec : ℕ × ℕ × P → CRecord ℝ)
    (u : State) (hu : rank u ≤ 16) :
    ∃ F : Family X I, F.FeasibleOn read (valid A u) (cip A rec u) ∧
      ∀ x, valid A u x → F.load x ≤ budget A rec (kap * c) u x := by
  classical
  by_cases hz : rank u = 0
  · refine ⟨NeighborORPreparation.zeroFamily, ?_, ?_⟩
    · intro x y _ _ ht _
      have hf : cip A rec u x = false := by
        simp only [cip, decide_eq_false_iff_not]
        rintro ⟨s, hs, -⟩
        obtain ⟨-, hs1, hs2⟩ := NeighborOr.mem_subStarts.1 hs
        unfold rank at hz
        omega
      rw [hf] at ht
      cases ht
    · intro x _
      simp [budget, ReciprocalWeightBudget.budget, hz, NeighborORPreparation.zeroFamily_load]
  have hp : 0 < rank u := Nat.pos_of_ne_zero hz
  have hb := (NeighborOr.hasProfile_ticks hloc u (rank u) le_rfl).output
    (fun x => cip A rec u x.1) fun x y hxy => cip_congr x.2 y.2 fun p h1 h2 => by
      have h := NeighborOr.ticks_eq_iff.1 hxy (p - u.1) (by unfold rank; omega)
      rwa [Nat.add_sub_cancel' h1] at h
  obtain ⟨F, hF, hload⟩ := NeighborOr.family_of_profile _ _ _ hb
  refine ⟨NeighborORPromised.extend (valid A u) F,
    NeighborORPromised.extend_feasible _ F read _ hF, fun x hx => ?_⟩
  rw [NeighborORPromised.extend_load _ F x hx]
  refine (hload ⟨x, hx⟩).trans ?_
  have hterm : ∀ k ∈ range (rank u),
      c * Real.sqrt (A.mass x (u.1 + k)) ≤ c * Real.sqrt (rank u) := by
    intro k hk
    have hk' := mem_range.1 hk
    have hm := NeighborOr.mass_le_rank hx (p := u.1 + k) (by omega)
      (by unfold rank at hk'; omega)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hm)) hc
  have hs := sum_le_sum hterm
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  have hbud := base_le_budget hc hp hu (phi_le (rec := rec) hx)
  unfold budget
  dsimp only
  linarith

/-! ## One round -/

/-- **The local data of a non-base state** for the promised recursion. -/
noncomputable def localData (hloc : A.HasLocator read c) (hc : 0 ≤ c)
    (rec : ℕ × ℕ × P → CRecord ℝ) (u : State) (h17 : 17 ≤ rank u) :
    NeighborORPromised.LocalData (R := Fin (qLen u) × (Seed (rank u) × Seed (rank u)))
      (P := FiniteRange.PrimaryLabel (primaryOn A rec u))
      (A := FiniteRange.AuxiliaryLabel (auxOn A rec u))
      read (valid A) (cip A rec) rank (budget A rec (kap * c)) u :=
  have : Nonempty (Fin (qLen u)) := ⟨⟨0, NeighborOr.qLen_pos h17⟩⟩
  NeighborPromisedSeeds.localData read (valid A) (cip A rec) rank (budget A rec (kap * c)) u
    (weight (Fin (qLen u))) (weight (Seed (rank u) × Seed (rank u)))
    (weight_nonneg _) (weight_nonneg _) (weight_sum _) (weight_sum _)
    (FiniteRange.primaryLabel (primaryOn A rec u)) (FiniteRange.auxiliaryLabel (auxOn A rec u))
    (fun _ a => branch u a.val)
    (fun _ a l t h => by
      obtain ⟨w, v, hlab, rfl, rfl⟩ := branch_some h
      obtain ⟨⟨r', x'⟩, hx'⟩ := a.2
      have hx'' : primary A rec u r' x'.1 = .erase w v := hx'.trans hlab
      have hb := band_contract x'.2 r' hx''
      simp only [rank] at hb h17 ⊢
      omega)
    (fun r a l t h x hxa => by
      obtain ⟨w, v, hlab, rfl, rfl⟩ := branch_some h
      have ha : primary A rec u r x.1 = .erase w v := (congrArg Subtype.val hxa).trans hlab
      obtain ⟨-, -, haw, -, -, hvb, hw, hv, -, -⟩ :=
        classify_erase x.2 (NeighborOr.start_pivot_mem x.2 r) ha
      exact ⟨⟨haw, x.2.2.1, hw⟩, ⟨hvb, hv, x.2.2.2⟩⟩)
    (fun r a h x y hxa hya => by
      obtain ⟨b, hab⟩ := branch_none h
      have hx : primary A rec u r x.1 = .term b := (congrArg Subtype.val hxa).trans hab
      have hy : primary A rec u r y.1 = .term b := (congrArg Subtype.val hya).trans hab
      rw [classify_term x.2 (NeighborOr.start_pivot_mem x.2 r) hx,
        classify_term y.2 (NeighborOr.start_pivot_mem y.2 r) hy])
    (fun r a l t h x hxa => by
      obtain ⟨w, v, hlab, rfl, rfl⟩ := branch_some h
      have ha : primary A rec u r x.1 = .erase w v := (congrArg Subtype.val hxa).trans hlab
      exact cip_split x.2 (NeighborOr.start_pivot_mem x.2 r) ha)
    (fun _ _ a b => weights u a.val b.val) (fun _ _ a b j => weights_pos u a.val b.val j)
    (fun r x => pcost A rec c u x.1 (A.start x.1 (pivot u r)))
    (fun r t x => acost A rec c u r t x.1)
    (fun r t => by convert history (rec := rec) hloc hc u r t)
    (fun _ x => kap * c * phi A rec x.1 u / rank u / 10)
    (fun x => preparation x.2 h17 hc)
    (fun child hchild r x => continuation_saved (mul_nonneg kap_pos.le hc) h17 child
      hchild r x.2)

/-- Finite seed and label types for every non-base state. -/
theorem exists_localData (hloc : A.HasLocator read c) (hc : 0 ≤ c)
    (rec : ℕ × ℕ × P → CRecord ℝ) (u : State) (h17 : 17 ≤ rank u) :
    ∃ (R P' A' : Type) (_ : Fintype R) (_ : Fintype P') (_ : DecidableEq P') (_ : Fintype A')
      (_ : DecidableEq A'), Nonempty (NeighborORPromised.LocalData (R := R) (P := P')
        (A := A') read (valid A) (cip A rec) rank (budget A rec (kap * c)) u) :=
  ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨localData hloc hc rec u h17⟩⟩

end Local

/-! ## The root -/

/-- **Hidden colored inversion** (`hid:cip`): with a locator of coefficient `c`,
colored inversion over the atoms of the host has clean cost `cipConst c √L` at every
input, where `L = hi - lo` is the host mass. -/
theorem hasProfile_cip {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I]
    [DecidableEq S] {A : Partition X P} {read : X → I → S} {c : ℝ}
    (hloc : A.HasLocator read c) (hc : 0 ≤ c) (rec : ℕ × ℕ × P → CRecord ℝ) :
    HasProfile read (fun x => cip A rec (A.lo, A.hi) x)
      (fun _ => cipConst * c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ)) := by
  classical
  have h := NeighborORPromised.root_profile read (valid A) (cip A rec) rank
    (budget A rec (kap * c)) (fun u => rank u ≤ 16) (fun u hu => base_family hloc hc rec u hu)
    (fun u hu => exists_localData hloc hc rec u (by omega)) (A.lo, A.hi)
    (fun x => ⟨A.lo_le_hi, A.lo_mem x, A.hi_mem x⟩)
  refine h.mono fun x => ?_
  have hΦ := phi_nonneg (A := A) (rec := rec) (x := x) (A.lo, A.hi)
  have hd : 0 ≤ phi A rec x (A.lo, A.hi) / ((A.hi - A.lo : ℕ) : ℝ) :=
    div_nonneg hΦ (Nat.cast_nonneg _)
  have hB : 0 ≤ kap * c := mul_nonneg kap_pos.le hc
  change kap * c * (10000 * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ) -
    phi A rec x (A.lo, A.hi) / ((A.hi - A.lo : ℕ) : ℝ)) ≤ _
  unfold cipConst
  nlinarith [mul_nonneg hB hd]

/-- **A bounded-error algorithm with a literal query cap** for hidden colored
inversion. -/
theorem qQueryOn_cip_le {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I]
    [DecidableEq I] [Fintype S] [DecidableEq S] {A : Partition X P} {read : X → I → S} {c : ℝ}
    (hloc : A.HasLocator read c) (hc : 0 ≤ c) (rec : ℕ × ℕ × P → CRecord ℝ) :
    (QuantumQueryComplexity.qQueryOn read (fun x => cip A rec (A.lo, A.hi) x) (1 / 3) : ℝ) ≤
      8192 * (1 + cipConst * c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ)) := by
  classical
  have h := hasProfile_cip hloc hc rec
  have hC : 0 ≤ cipConst * c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ) := by
    unfold cipConst
    have := kap_pos
    positivity
  exact QuantumQueryComplexity.qQueryOn_third_le_of_hasDualOn_uniform
    (h.hasDualOn fun _ => le_rfl) hC

end MonoidProduct.HiddenAtoms.Cip
