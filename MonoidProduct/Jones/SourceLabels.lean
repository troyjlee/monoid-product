/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.LiftSampler
import MonoidProduct.Jones.CompositeThinning

/-!
# The labels of the source sampler and their total validity

`square-root-products-and-optimization.tex`, start of the section of `js:sampler`: "A source label
displays an eligible level-`t` hull and its immediate level-`t` successor, or a genuine END. …
Its validity is local: endpoints, eligibility, guarded spans, … and physical consecutivity or
END.  It does not assert firstness or unique isolation. … EMPTY has validity `s = 0`; FAIL is
never valid."

Labels (`SLabel N`): FAIL (`none`), EMPTY, a pair `(b, e, f)` of position pairs (`b` the claimed
bridge: a target pair when `b` is true, a nontarget pair otherwise), and END `e`.  Write
`p_q = k - 2q`.  On the host `[lo, hi]` with eligible starts `E` (`svalid`):

* a pair `([a, a'], [c, c'], b)` is valid when its endpoints are ordered inside the host
  (`lo ≤ a ≤ a' < c'`, `a < c ≤ c' ≤ hi`, `a ∈ E`), both windows `[a, a' + 1)` and `[c, c' + 1)`
  are rank-minimal for `p_t` (level-`t` events), the window `[a + 1, c')` has rank above `p_t`
  (no level-`t` event starts strictly between: consecutivity), and the window `[a, c' + 1)` has
  rank at most `p_{t+1}` exactly when `b` is true (the bridge);
* END `[a, a']` is valid when `lo ≤ a ≤ a' ≤ hi < N`, `a ∈ E`, `[a, a' + 1)` is rank-minimal for
  `p_t` and `[a + 1, hi + 1)` has rank above `p_t` (no later level-`t` event in the host);
* EMPTY is valid when there is no eligible level-`t` source.

`svalid_sound`: valid labels are sound in the sense of `Lifting.SourceLabel.Sound`.

The validity duals (`svalidDual`) are exact: the rank conditions are minimal-interval and
first-interval checks of the product families of `R_t` and `R_{t+1}` (`Ladder k (t + 1)`), cost
`O(C √span)`, combined by `Transfer.BoolDual.band` (loads add) and `Transfer.BoolDual.bnot`;
EMPTY uses the level-`t` dual of the host itself, negated.  `svload` is the load bound.

Departure (same statement): the bridge is checked by the rank of the window `[a, c' + 1)` with
the family of `R_{t+1}` instead of from the derivative records and the cup-bridge rule; labels
carry no records or products, which the lifting does not use.  `R_{t+1}` is available at this
point of the paired induction of `jt:jones` (the ladder through `R_{t+1}` is built from `𝓘_t`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones

namespace Transfer

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  {f g : (I → S) → Bool}

omit [DecidableEq I] [Fintype S] in
/-- The filtered sum of one vector family is symmetric. -/
private theorem filteredSum_self_comm {K : Type} [Fintype K] (v : (I → S) → I → K → ℝ)
    (x y : I → S) :
    QuantumQueryComplexity.filteredSum v v x y = QuantumQueryComplexity.filteredSum v v y x := by
  unfold QuantumQueryComplexity.filteredSum
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x i = y i
  · simp [h]
  · simp only [h, ↓reduceIte, Ne.symm h]
    exact Finset.sum_congr rfl fun d _ => mul_comm _ _

/-- The dual of a predicate is a dual of its negation, with the same loads. -/
def BoolDual.bnot (D : BoolDual f) : BoolDual (fun x => !f x) where
  dim := D.dim
  vec := D.vec
  feasible x y hx hy := by
    rw [filteredSum_self_comm]
    exact D.feasible y x (by simpa using hy) (by simpa using hx)

omit [DecidableEq I] [Fintype S] in
@[simp] theorem BoolDual.bnot_load (D : BoolDual f) (x : I → S) : D.bnot.load x = D.load x :=
  rfl

/-- **The dual of a conjunction**: the loads add. -/
noncomputable def BoolDual.band (Df : BoolDual f) (Dg : BoolDual g) :
    BoolDual (fun x => f x && g x) where
  dim := Df.dim ⊕ Dg.dim
  vec x i := Sum.elim (fun d => if f x = true ∧ g x = false then 0 else Df.vec x i d)
    (fun d => if f x = true then Dg.vec x i d else 0)
  feasible x y hx hy := by
    have hfx : f x = true := by simp_all
    have hgx : g x = true := by simp_all
    unfold QuantumQueryComplexity.filteredSum
    by_cases hfy : f y = true
    · have hgy : g y = false := by simpa [hfy] using hy
      rw [← Dg.feasible x y hgx hgy]
      unfold QuantumQueryComplexity.filteredSum
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp_all [Fintype.sum_sum_type]
    · have hfy' : f y = false := by simpa using hfy
      rw [← Df.feasible x y hfx hfy']
      unfold QuantumQueryComplexity.filteredSum
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp_all [Fintype.sum_sum_type]

/-- The loads of the conjunction dual add. -/
theorem BoolDual.band_load (Df : BoolDual f) (Dg : BoolDual g) (x : I → S) :
    (Df.band Dg).load x ≤ Df.load x + Dg.load x := by
  unfold BoolDual.load BoolDual.band
  dsimp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun d _ => ?_
    split_ifs
    · simp only [mul_zero]
      exact mul_self_nonneg _
    · exact le_rfl
  · refine Finset.sum_le_sum fun d _ => ?_
    split_ifs
    · exact le_rfl
    · simp only [mul_zero]
      exact mul_self_nonneg _

/-- Transport a dual along an equality of predicates. -/
def BoolDual.cast (D : BoolDual f) (h : f = g) : BoolDual g := h ▸ D

omit [DecidableEq I] [Fintype S] in
@[simp] theorem BoolDual.cast_load (D : BoolDual f) (h : f = g) (x : I → S) :
    (D.cast h).load x = D.load x := by
  subst h
  rfl

end Transfer

namespace SourceSampling

open Finset QuantumQueryComplexity MonoidProduct.FixedHeight.CarrierThinning
open Continuation SourceDetector ThresholdDetector DenseHost EligibleFinding RecordRecovery
open Lifting Transfer
open scoped BigOperators

variable {k t : ℕ}

/-- **Source labels**: `none` is FAIL, `some (inl ())` EMPTY, `some (inr (inl (b, e, f)))` the
pair of hulls `e`, `f` with claimed bridge `b`, and `some (inr (inr e))` END `e`. -/
abbrev SLabel (N : ℕ) :=
  Option (Unit ⊕ ((Bool × (Fin N × Fin N) × (Fin N × Fin N)) ⊕ (Fin N × Fin N)))

/-- Labels have decidable equality (built in steps, below the instance size limit). -/
instance instDecidableEqSLabel (N : ℕ) : DecidableEq (SLabel N) := by
  haveI : DecidableEq (Fin N × Fin N) := inferInstance
  haveI : DecidableEq (Bool × (Fin N × Fin N) × (Fin N × Fin N)) := inferInstance
  haveI : DecidableEq ((Bool × (Fin N × Fin N) × (Fin N × Fin N)) ⊕ (Fin N × Fin N)) :=
    inferInstance
  haveI : DecidableEq (Unit ⊕ ((Bool × (Fin N × Fin N) × (Fin N × Fin N)) ⊕ (Fin N × Fin N))) :=
    inferInstance
  exact inferInstance

/-- The EMPTY label. -/
abbrev emptyLabel {N : ℕ} : SLabel N := some (Sum.inl ())

/-- The hull `[a, b]` of a position pair. -/
def pairHull' {N : ℕ} (p : Fin N × Fin N) : Hull := ⟨p.1.val, p.2.val⟩

/-- The meaning of a label. -/
def slabelKind {N : ℕ} : SLabel N → SourceLabel
  | none => .fail
  | some (Sum.inl ()) => .empty
  | some (Sum.inr (Sum.inl (true, e, f))) => .target (pairHull' e) (pairHull' f)
  | some (Sum.inr (Sum.inl (false, e, f))) => .split (pairHull' e) (pairHull' f)
  | some (Sum.inr (Sum.inr e)) => .last (pairHull' e)

/-- The displayed source of a pair or END label. -/
def slabelPivot {N : ℕ} : SLabel N → Option Hull
  | some (Sum.inr (Sum.inl (_, e, _))) => some (pairHull' e)
  | some (Sum.inr (Sum.inr e)) => some (pairHull' e)
  | _ => none

/-- The rank threshold `p_q = k - 2q` of level `q`. -/
abbrev pth (k q : ℕ) : ℕ := k - 2 * q

/-- The public guard of a pair label on `[lo, hi]` with eligible starts `E`. -/
def PairGuard {N : ℕ} (lo hi : ℕ) (E : Finset ℕ) (e f : Fin N × Fin N) : Prop :=
  lo ≤ e.1.val ∧ e.1.val ≤ e.2.val ∧ e.2.val < f.2.val ∧ e.1.val < f.1.val ∧
    f.1.val ≤ f.2.val ∧ f.2.val ≤ hi ∧ e.1.val ∈ E

/-- The public guard of an END label. -/
def EndGuard {N : ℕ} (lo hi : ℕ) (E : Finset ℕ) (e : Fin N × Fin N) : Prop :=
  lo ≤ e.1.val ∧ e.1.val ≤ e.2.val ∧ e.2.val ≤ hi ∧ hi < N ∧ e.1.val ∈ E

instance {N : ℕ} (lo hi : ℕ) (E : Finset ℕ) (e f : Fin N × Fin N) :
    Decidable (PairGuard lo hi E e f) := by
  unfold PairGuard; infer_instance

instance {N : ℕ} (lo hi : ℕ) (E : Finset ℕ) (e : Fin N × Fin N) :
    Decidable (EndGuard lo hi E e) := by
  unfold EndGuard; infer_instance

/-- The actual stacked product of the window `[a, b)`. -/
noncomputable abbrev win {N : ℕ} (w : Fin N → Option (Fin (k + 1))) (a b : ℕ) : Diagram (k + 2) :=
  MonoidProduct.winProd (Diagram.hookLetter (k + 2)) w a b

/-- The rank-minimality of the window `[a, b)` for `p_q`. -/
abbrev RMin {N : ℕ} (q : ℕ) (w : Fin N → Option (Fin (k + 1))) (a b : ℕ) : Prop :=
  RankFinder.RankMinimal (pth k q) (Diagram.hookLetter (k + 2)) w a b

/-- **Validity of a pair**: ordered endpoints, two level-`t` events, consecutivity, and the
claimed bridge. -/
noncomputable def pairValid (t : ℕ) {N : ℕ} (lo hi : ℕ) (E : Finset ℕ) (b : Bool)
    (e f : Fin N × Fin N) (w : Fin N → Option (Fin (k + 1))) : Bool := by
  classical
  exact decide (PairGuard lo hi E e f ∧ RMin t w e.1.val (e.2.val + 1) ∧
    RMin t w f.1.val (f.2.val + 1) ∧ pth k t < (win w (e.1.val + 1) f.2.val).rank ∧
    ((win w e.1.val (f.2.val + 1)).rank ≤ pth k (t + 1) ↔ b = true))

/-- **Validity of an END**: a level-`t` event with no later level-`t` event in the host. -/
noncomputable def endValid (t : ℕ) {N : ℕ} (lo hi : ℕ) (E : Finset ℕ) (e : Fin N × Fin N)
    (w : Fin N → Option (Fin (k + 1))) : Bool := by
  classical
  exact decide (EndGuard lo hi E e ∧ RMin t w e.1.val (e.2.val + 1) ∧
    pth k t < (win w (e.1.val + 1) (hi + 1)).rank)

/-- **The total validity of a label** on the host `x = [lo, hi]` with eligible starts `E`. -/
noncomputable def svalid (t : ℕ) {N : ℕ} (x : Node) : SLabel N →
    (Fin N → Option (Fin (k + 1))) → Bool
  | none => fun _ => false
  | some (Sum.inl ()) => fun w => decide (sourceCount t x w = 0)
  | some (Sum.inr (Sum.inl (b, e, f))) => pairValid t x.lo x.hi x.eligible b e f
  | some (Sum.inr (Sum.inr e)) => endValid t x.lo x.hi x.eligible e

/-- A hull whose window is rank-minimal for `p_t` and which lies in `[lo, hi]` is a level-`t`
interval event. -/
private theorem pairHull_mem (ht : 2 * t + k % 2 ≤ k) {N : ℕ} (w : Fin N → Option (Fin (k + 1)))
    (lo hi : ℕ) (e : Fin N × Fin N) (he : RMin t w e.1.val (e.2.val + 1)) (hlo : lo ≤ e.1.val)
    (hhi : e.2.val ≤ hi) : pairHull' e ∈ intervalEvents w t lo hi := by
  simp only [intervalEvents, Volumes.window, Finset.mem_filter, pairHull']
  exact ⟨(mem_jonesEvents_iff_rankMinimal w ht _ _).mpr he, hlo, hhi⟩

/-- A window containing a level-`t` interval event has rank at most `p_t`. -/
private theorem rank_le_of_event (ht : 2 * t + k % 2 ≤ k) {N : ℕ}
    (w : Fin N → Option (Fin (k + 1))) (lo hi : ℕ) {g : Hull}
    (hg : g ∈ intervalEvents w t lo hi) {A B : ℕ} (hA : A ≤ g.start) (hB : g.finish + 1 ≤ B) :
    (win w A B).rank ≤ pth k t := by
  have := levelFact ht
  have hgJ : g ∈ jonesEvents w t := Volumes.window_subset _ _ _ hg
  have hR := (mem_jonesEvents_iff_rankMinimal w ht g.start g.finish).mp hgJ
  exact (RankFinder.rank_le_iff_contains (Diagram.hookLetter (k + 2)) w ⟨A, B⟩).mpr
    ⟨g.start, g.finish + 1, hR, hA, hB⟩

/-- The two hulls of a valid pair are consecutive level-`t` events of the host. -/
private theorem pair_consecutive (ht : 2 * t + k % 2 ≤ k) {N : ℕ}
    (w : Fin N → Option (Fin (k + 1))) (lo hi : ℕ) (E : Finset ℕ) (e f : Fin N × Fin N)
    (hg : PairGuard lo hi E e f) (he : RMin t w e.1.val (e.2.val + 1))
    (hf : RMin t w f.1.val (f.2.val + 1)) (hc : pth k t < (win w (e.1.val + 1) f.2.val).rank) :
    Consecutive (intervalEvents w t lo hi) (pairHull' e) (pairHull' f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hg
  have hF := pairHull_mem ht w lo hi f hf (by omega) h6
  refine ⟨pairHull_mem ht w lo hi e he h1 (by omega), hF, h4, fun g hg hlt => ?_⟩
  by_contra hgf
  have hfin := (intervalEvents_strictlyOrdered w t lo hi).2 g hg _ hF (not_le.mp hgf)
  simp only [pairHull'] at hlt hfin
  exact absurd (rank_le_of_event ht w lo hi hg (A := e.1.val + 1) (B := f.2.val) (by omega)
    (by omega)) (not_le.mpr hc)

/-- The rank bridge of a pair is the rank condition of the window `[a, c' + 1)`. -/
private theorem rankBridge_pair (hk : 2 * (t + 1) + k % 2 ≤ k) {N : ℕ}
    (w : Fin N → Option (Fin (k + 1))) (e f : Fin N × Fin N) :
    rankBridge w t (pairHull' e) (pairHull' f) ↔
      (win w e.1.val (f.2.val + 1)).rank ≤ pth k (t + 1) := by
  unfold rankBridge
  simp only [pairHull', win, pth]
  rw [hookProd_eq_winProd]
  omega

/-- **Valid labels are sound** (`2 (t + 1) + k mod 2 ≤ k`). -/
theorem svalid_sound (hk : 2 * (t + 1) + k % 2 ≤ k) {N : ℕ} (x : Node) (o : SLabel N)
    (w : Fin N → Option (Fin (k + 1))) (h : svalid (k := k) t x o w = true) :
    (slabelKind o).Sound w t x := by
  have ht : 2 * t + k % 2 ≤ k := by omega
  rcases o with _ | (⟨⟩ | (⟨b, e, f⟩ | e))
  · exact absurd h (by simp [svalid])
  · have h0 : sourceCount t x w = 0 := by simpa only [svalid, decide_eq_true_eq] using h
    exact Finset.card_eq_zero.mp h0
  · simp only [svalid, pairValid, decide_eq_true_eq] at h
    obtain ⟨hg, he, hf, hc, hb⟩ := h
    have hcon := pair_consecutive ht w x.lo x.hi x.eligible e f hg he hf hc
    have hel : (pairHull' e).start ∈ x.eligible := hg.2.2.2.2.2.2
    have hbr := (rankBridge_pair hk w e f).trans hb
    cases b
    · exact ⟨hcon, hel, fun hr => absurd (hbr.mp hr) (by simp)⟩
    · exact ⟨hcon, hel, hbr.mpr rfl⟩
  · simp only [svalid, endValid, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, -, h5⟩, he, hc⟩ := h
    refine ⟨pairHull_mem ht w x.lo x.hi e he h1 h3, h5, fun g hg => ?_⟩
    by_contra hge
    have hfin := (Volumes.within_window _ _ _ g hg).2
    simp only [pairHull'] at hge
    exact absurd (rank_le_of_event ht w x.lo x.hi hg (A := e.1.val + 1) (B := x.hi + 1)
      (by omega) (by omega)) (not_le.mpr hc)

/-- The validity constant `8544 C`, `C` the coefficient bound of the ladder. -/
noncomputable def validConst (L : Ladder k (t + 1)) : ℝ := 8544 * L.coefficient

/-- The validity load of a non-EMPTY label: `8544 C √(c' + 1 - a)` for a pair,
`8544 C √(hi + 1 - a)` for an END, `0` for FAIL and EMPTY. -/
noncomputable def svloadNE (L : Ladder k (t + 1)) {N : ℕ} (hi : ℕ) : SLabel N → ℝ
  | some (Sum.inr (Sum.inl (_, e, f))) =>
      validConst L * Real.sqrt ((f.2.val + 1 - e.1.val : ℕ) : ℝ)
  | some (Sum.inr (Sum.inr e)) => validConst L * Real.sqrt ((hi + 1 - e.1.val : ℕ) : ℝ)
  | _ => 0

/-- The non-EMPTY validity loads are nonnegative. -/
theorem svloadNE_nonneg (L : Ladder k (t + 1)) {N : ℕ} (hi : ℕ) (o : SLabel N) :
    0 ≤ svloadNE L hi o := by
  have hC : 0 ≤ validConst L := by
    unfold validConst
    linarith [L.coefficient_nonneg]
  rcases o with _ | (⟨⟩ | (⟨b, e, f⟩ | e))
  · exact le_rfl
  · exact le_rfl
  · exact mul_nonneg hC (Real.sqrt_nonneg _)
  · exact mul_nonneg hC (Real.sqrt_nonneg _)

section Duals

variable {N : ℕ}

/-- A chosen oriented dual of a dual solution. -/
private noncomputable def chosenDual {g : (Fin N → Option (Fin (k + 1))) → Bool} {c : ℝ}
    (h : HasDual g c) : BoolDual g :=
  (BoolDual.ofHasDual h).choose

private theorem chosenDual_load {g : (Fin N → Option (Fin (k + 1))) → Bool} {c : ℝ}
    (h : HasDual g c) (w : Fin N → Option (Fin (k + 1))) : (chosenDual h).load w ≤ c :=
  (BoolDual.ofHasDual h).choose_spec w

private theorem band_load_le {g₁ g₂ : (Fin N → Option (Fin (k + 1))) → Bool}
    (D₁ : BoolDual g₁) (D₂ : BoolDual g₂) (w : Fin N → Option (Fin (k + 1))) {c₁ c₂ : ℝ}
    (h₁ : D₁.load w ≤ c₁) (h₂ : D₂.load w ≤ c₂) : (D₁.band D₂).load w ≤ c₁ + c₂ :=
  (BoolDual.band_load D₁ D₂ w).trans (add_le_add h₁ h₂)

open Classical in
/-- The exact dual of the rank-minimality of the window `[a, b)` for `p_q`, `q ≤ t + 1`. -/
private noncomputable def rminDual (L : Ladder k (t + 1)) (q : ℕ) (hq : q ≤ t + 1)
    (a b : Fin (N + 1)) :
    BoolDual (fun w : Fin N → Option (Fin (k + 1)) => decide (RMin (k := k) q w a.val b.val)) :=
  haveI := levelFact (k := k) (t := q) (by have := L.levelOK; omega)
  (chosenDual (QuotientSearch.minimalValid_hasDual (L.blocks q hq) a b)).cast (by
    funext w
    rw [Bool.eq_iff_iff]
    simp only [QuotientSearch.minimalValid, decide_eq_true_eq,
      RankFinder.minimal_iff_rankMinimal])

private theorem rminDual_load (L : Ladder k (t + 1)) (q : ℕ) (hq : q ≤ t + 1)
    (a b : Fin (N + 1)) (w : Fin N → Option (Fin (k + 1))) :
    (rminDual L q hq a b).load w ≤ 48 * L.coefficient * Real.sqrt ((b.val - a.val : ℕ) : ℝ) := by
  have := levelFact (k := k) (t := q) (by have := L.levelOK; omega)
  have hC : (L.blocks q hq).coefficient ≤ L.coefficient := L.coefficient_le q hq
  unfold rminDual
  rw [BoolDual.cast_load]
  refine (chosenDual_load _ w).trans ?_
  gcongr

/-- The exact dual of `p_q < rank [a, b)`, `q ≤ t + 1`. -/
private noncomputable def aboveDual (L : Ladder k (t + 1)) (q : ℕ) (hq : q ≤ t + 1) (a b : ℕ)
    (hb : b ≤ N) :
    BoolDual (fun w : Fin N → Option (Fin (k + 1)) => decide (pth k q < (win w a b).rank)) :=
  haveI := levelFact (k := k) (t := q) (by have := L.levelOK; omega)
  (chosenDual (QuotientSearch.firstSpec_valid_hasDual (L.blocks q hq) ⟨a, b⟩ hb none)).cast (by
    funext w
    rw [Bool.eq_iff_iff]
    simp only [QuotientSearch.outputValid, decide_eq_true_eq]
    rw [QuotientSearch.firstSpec_none, ne_eq, RankFinder.product_zero_iff, not_le])

private theorem aboveDual_load (L : Ladder k (t + 1)) (q : ℕ) (hq : q ≤ t + 1) (a b : ℕ)
    (hb : b ≤ N) (w : Fin N → Option (Fin (k + 1))) :
    (aboveDual L q hq a b hb).load w ≤ 4224 * L.coefficient * Real.sqrt ((b - a : ℕ) : ℝ) := by
  have := levelFact (k := k) (t := q) (by have := L.levelOK; omega)
  have hC : (L.blocks q hq).coefficient ≤ L.coefficient := L.coefficient_le q hq
  unfold aboveDual
  rw [BoolDual.cast_load]
  refine (chosenDual_load _ w).trans ?_
  change 4224 * (L.blocks q hq).coefficient * Real.sqrt ((b - a : ℕ) : ℝ) ≤ _
  gcongr

/-- The exact dual of the claimed bridge: `rank [a, c) ≤ p_{t+1}` exactly when `b` is true. -/
private noncomputable def bridgeDual (L : Ladder k (t + 1)) (b : Bool) (a c : ℕ) (hc : c ≤ N) :
    BoolDual (fun w : Fin N → Option (Fin (k + 1)) =>
      decide ((win w a c).rank ≤ pth k (t + 1) ↔ b = true)) :=
  match b with
  | true => (aboveDual L (t + 1) le_rfl a c hc).bnot.cast (by
      funext w
      rw [Bool.eq_iff_iff]
      simp)
  | false => (aboveDual L (t + 1) le_rfl a c hc).cast (by
      funext w
      rw [Bool.eq_iff_iff]
      simp)

private theorem bridgeDual_load (L : Ladder k (t + 1)) (b : Bool) (a c : ℕ) (hc : c ≤ N)
    (w : Fin N → Option (Fin (k + 1))) :
    (bridgeDual L b a c hc).load w ≤ 4224 * L.coefficient * Real.sqrt ((c - a : ℕ) : ℝ) := by
  cases b
  · exact (BoolDual.cast_load _ _ w).trans_le (aboveDual_load L (t + 1) le_rfl a c hc w)
  · exact ((BoolDual.cast_load _ _ w).trans (BoolDual.bnot_load _ w)).trans_le
      (aboveDual_load L (t + 1) le_rfl a c hc w)

/-- The EMPTY validity dual: a source dual with the orientation reversed. -/
private def emptyDual {x : Node} (F : SourceDual (sourceCount (k := k) (N := N) t x)) :
    BoolDual (fun w : Fin N → Option (Fin (k + 1)) => decide (sourceCount t x w = 0)) where
  dim := F.dim
  vec := F.vec
  feasible y z hy hz := by
    rw [filteredSum_self_comm]
    exact F.feasible z y (Nat.pos_of_ne_zero (by simpa using hz)) (by simpa using hy)

private theorem emptyDual_load {x : Node} (F : SourceDual (sourceCount (k := k) (N := N) t x))
    (w : Fin N → Option (Fin (k + 1))) : (emptyDual F).load w = F.load w :=
  rfl

/-- The pair validity dual: under the public guard, the conjunction of the two rank-minimality
checks, the consecutivity check and the bridge check. -/
private noncomputable def pairDual (L : Ladder k (t + 1)) (lo hi : ℕ) (E : Finset ℕ) (b : Bool)
    (e f : Fin N × Fin N) : BoolDual (pairValid (k := k) t lo hi E b e f) :=
  if hG : PairGuard lo hi E e f then
    ((rminDual L t (Nat.le_succ t) e.1.castSucc e.2.succ).band
      ((rminDual L t (Nat.le_succ t) f.1.castSucc f.2.succ).band
        ((aboveDual L t (Nat.le_succ t) (e.1.val + 1) f.2.val f.2.isLt.le).band
          (bridgeDual L b e.1.val (f.2.val + 1) f.2.isLt)))).cast (by
      funext w
      rw [Bool.eq_iff_iff]
      simp only [pairValid, hG, true_and, Bool.and_eq_true, decide_eq_true_eq, Fin.val_castSucc,
        Fin.val_succ])
  else BoolDual.const fun w w' => by simp [pairValid, hG]

private theorem pairDual_load (L : Ladder k (t + 1)) (lo hi : ℕ) (E : Finset ℕ) (b : Bool)
    (e f : Fin N × Fin N) (w : Fin N → Option (Fin (k + 1))) :
    (pairDual L lo hi E b e f).load w ≤ svloadNE L hi (some (Sum.inr (Sum.inl (b, e, f)))) := by
  have hC := L.coefficient_nonneg
  unfold pairDual
  split_ifs with hG
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hG
    rw [BoolDual.cast_load]
    refine (band_load_le _ _ w (rminDual_load L t _ _ _ w)
      (band_load_le _ _ w (rminDual_load L t _ _ _ w)
        (band_load_le _ _ w (aboveDual_load L t _ _ _ _ w) (bridgeDual_load L b _ _ _ w)))).trans
      ?_
    simp only [Fin.val_castSucc, Fin.val_succ, svloadNE, validConst]
    have hs : ∀ m : ℕ, m ≤ f.2.val + 1 - e.1.val →
        Real.sqrt (m : ℝ) ≤ Real.sqrt ((f.2.val + 1 - e.1.val : ℕ) : ℝ) :=
      fun m hm => Real.sqrt_le_sqrt (by exact_mod_cast hm)
    have s1 := hs (e.2.val + 1 - e.1.val) (by omega)
    have s2 := hs (f.2.val + 1 - f.1.val) (by omega)
    have s3 := hs (f.2.val - (e.1.val + 1)) (by omega)
    nlinarith [mul_le_mul_of_nonneg_left s1 hC, mul_le_mul_of_nonneg_left s2 hC,
      mul_le_mul_of_nonneg_left s3 hC]
  · rw [BoolDual.const_load]
    exact svloadNE_nonneg L hi _

/-- The END validity dual: under the public guard, the conjunction of the rank-minimality check
and the check that no later level-`t` event lies in the host. -/
private noncomputable def endDual (L : Ladder k (t + 1)) (lo hi : ℕ) (E : Finset ℕ)
    (e : Fin N × Fin N) : BoolDual (endValid (k := k) t lo hi E e) :=
  if hG : EndGuard lo hi E e then
    ((rminDual L t (Nat.le_succ t) e.1.castSucc e.2.succ).band
      (aboveDual L t (Nat.le_succ t) (e.1.val + 1) (hi + 1) hG.2.2.2.1)).cast (by
      funext w
      rw [Bool.eq_iff_iff]
      simp only [endValid, hG, true_and, Bool.and_eq_true, decide_eq_true_eq, Fin.val_castSucc,
        Fin.val_succ])
  else BoolDual.const fun w w' => by simp [endValid, hG]

private theorem endDual_load (L : Ladder k (t + 1)) (lo hi : ℕ) (E : Finset ℕ)
    (e : Fin N × Fin N) (w : Fin N → Option (Fin (k + 1))) :
    (endDual L lo hi E e).load w ≤ svloadNE L hi (some (Sum.inr (Sum.inr e))) := by
  have hC := L.coefficient_nonneg
  unfold endDual
  split_ifs with hG
  · obtain ⟨h1, h2, h3, h4, -⟩ := hG
    rw [BoolDual.cast_load]
    refine (band_load_le _ _ w (rminDual_load L t _ _ _ w)
      (aboveDual_load L t _ _ _ _ w)).trans ?_
    simp only [Fin.val_castSucc, Fin.val_succ, svloadNE, validConst]
    have hs : ∀ m : ℕ, m ≤ hi + 1 - e.1.val →
        Real.sqrt (m : ℝ) ≤ Real.sqrt ((hi + 1 - e.1.val : ℕ) : ℝ) :=
      fun m hm => Real.sqrt_le_sqrt (by exact_mod_cast hm)
    have s1 := hs (e.2.val + 1 - e.1.val) (by omega)
    have s2 := hs (hi + 1 - (e.1.val + 1)) (by omega)
    have s0 := Real.sqrt_nonneg ((hi + 1 - e.1.val : ℕ) : ℝ)
    nlinarith [mul_le_mul_of_nonneg_left s1 hC, mul_le_mul_of_nonneg_left s2 hC,
      mul_nonneg hC s0]
  · rw [BoolDual.const_load]
    exact svloadNE_nonneg L hi _

/-- The level-`t` dual of the host itself, the EMPTY validity dual. -/
noncomputable abbrev hostDual (ht1 : 1 ≤ t) (D : NodeDuals k t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) :
    SourceDual (sourceCount (k := k) (N := N) t (subHost hB σ lo hi E)) :=
  D.dual t ht1 le_rfl N B hB σ lo hi E hlh hhi hE

/-- **The validity load** of a label: its non-EMPTY load, and for EMPTY the load of the level-`t`
dual of the host. -/
noncomputable def svload (ht1 : 1 ≤ t) (D : NodeDuals k t) (L : Ladder k (t + 1)) {N B : ℕ}
    (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi)
    (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi) (o : SLabel N)
    (w : Fin N → Option (Fin (k + 1))) : ℝ :=
  if o = emptyLabel then (hostDual ht1 D hB σ lo hi E hlh hhi hE).load w else svloadNE L hi o

/-- **The validity duals** of the labels. -/
noncomputable def svalidDual (ht1 : 1 ≤ t) (D : NodeDuals k t) (L : Ladder k (t + 1)) {N B : ℕ}
    (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi)
    (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi) (o : SLabel N) :
    BoolDual (svalid (k := k) t (subHost hB σ lo hi E) o) :=
  match o with
  | none => BoolDual.const fun _ _ => rfl
  | some (Sum.inl ()) => emptyDual (hostDual ht1 D hB σ lo hi E hlh hhi hE)
  | some (Sum.inr (Sum.inl (b, e, f))) => pairDual L lo hi E b e f
  | some (Sum.inr (Sum.inr e)) => endDual L lo hi E e

/-- The validity duals have the validity loads. -/
theorem svalidDual_load (ht1 : 1 ≤ t) (D : NodeDuals k t) (L : Ladder k (t + 1)) {N B : ℕ}
    (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi)
    (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi) (o : SLabel N)
    (w : Fin N → Option (Fin (k + 1))) :
    (svalidDual ht1 D L hB σ lo hi E hlh hhi hE o).load w ≤
      svload ht1 D L hB σ lo hi E hlh hhi hE o w := by
  match o with
  | none =>
    have h0 : (svalidDual ht1 D L hB σ lo hi E hlh hhi hE none).load w = 0 :=
      BoolDual.const_load (fun _ _ => rfl) w
    rw [h0]
    simp [svload, svloadNE]
  | some (Sum.inl ()) =>
    change (emptyDual (hostDual ht1 D hB σ lo hi E hlh hhi hE)).load w ≤ _
    rw [emptyDual_load]
    simp [svload]
  | some (Sum.inr (Sum.inl (b, e, f))) =>
    refine (pairDual_load L lo hi E b e f w).trans (le_of_eq ?_)
    simp [svload]
  | some (Sum.inr (Sum.inr e)) =>
    refine (endDual_load L lo hi E e w).trans (le_of_eq ?_)
    simp [svload]

end Duals

end SourceSampling

end MonoidProduct.Jones
