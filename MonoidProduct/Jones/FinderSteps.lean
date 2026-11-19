/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.FinderGeometry
import MonoidProduct.Jones.DenseSampler

/-!
# The capped eligible finder: hypotheses, steps and procedures

`square-root-products-and-optimization.tex`, Lemma `jf:eligible-finder`: "Assume `𝓘_t`.  For a
physical host of gap length `L`, a public scale-`b` base, and a public allowance `W ≥ k ≥ 1`,
first and last eligible level-`t` events can be found with cap
`C_t b^{θ_t/2} (L W)^{1/4} (1 + log(b + 2))^{d_t}`.  The canonical answer is correct with any
chosen fixed small error when `U_t ≤ W`."

* `NodeDuals k t`: the one-dual statements of `𝓘_t` (`js:profile`, loads `js:invariant`) at every
  level `1 ≤ q ≤ t`, on every sub-host `[lo, hi]` of the word with its thinned dense base in
  `[lo, hi)` (scale `B`) and every eligible subset `E` of that base.
* The steps.
  - `detector`: the node detector (`jf:node-detector`): the level-`q` dual restricted to negative
    inputs with `U_q ≤ W` and positive inputs with an eligible event, balanced and extracted as
    a native capped algorithm (`ThresholdDetector.exists_promiseTrial`), error `(1/4)^r`.
  - `eventAt`: the level-`q` event starting at `a` in `[lo, hi]`, by one first-minimal-interval
    search of `R_q` (`jf:quotient-bisection`) on the window `[a, min(hi, a + ⌊W⌋)]`: the public
    span guard.  The event at an eligible start is no longer than `U_q`, so the guard keeps it
    when `U_q ≤ W`.
  - `baseSearch`: level zero, the first or last eligible hook (`BaseFinder.eligibleFinder`).
  - `collect`: run a search at every start of a public list and collect the answers.
* The procedures `procs q`, by recursion on the level.
  - `cross`: the crossing list at a cut `m` of `[lo, hi]`.  At level `0` it is empty.  At level
    `q + 1`: the crossing list of level `q`, the last eligible level-`q` event of `[lo, m]`
    (`find` of level `q`), then the level-`(q+1)` events at their starts (at most `q + 1`), kept
    when eligible and crossing.
  - `find last fuel lo hi E e`: the first (or last) eligible event.  At level `0`, `baseSearch`.
    At a level `q ≥ 1`, bisection (`findRec`): on a host of at most `B` letters (or out of fuel)
    the events at all eligible starts (`leaf`); otherwise the detector of the near half (left for
    first, right for last), a recursion there on YES, and on NO the crossing list, its extreme
    member if nonempty, else a recursion on the far half.
  The offset `e` sets the accuracy: detectors run `e + 4` rounds and searches have depth `e + 4`.
  Bisection into a half at the same level increments `e`, so the errors along one level sum
  geometrically; the lower-level crossing list and last finder called by a crossing list keep
  `e`, which the level-dependent error constant absorbs.

Correctness is `FinderCorrect.procs_correct`, cost `FinderCost.procs_cost`, and the assembled
finder `FinderAssembly.eligibleFinder_of_nodeDuals`.

Departure (same statement): successor searches and bridge tests are one first-minimal-interval
search of `R_q` at the candidate start (the next-level event at that start), instead of a
successor search of `R_{q-1}`, record recovery and the cup-bridge rule; no record is needed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.EligibleFinding

open Finset QuantumQueryComplexity MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector ThresholdDetector SamplerBudget DenseHost RecordRecovery
open scoped BigOperators

/-! ### The hypotheses -/

/-- **The level duals of `𝓘_t` on the sub-hosts of the thinned dense hosts** (`js:profile`): at
every level `1 ≤ q ≤ t`, on every sub-host `[lo, hi]` of a word of `N` letters whose public base
is the dense base thinned at block size `B` restricted to `[lo, hi)` (scale `B`, `k` addresses),
and for every eligible subset `E` of that base, one exact dual for `r_q > 0` with the loads of
`js:invariant`: `C B^θ (1 + log(B + 2))^c √(k + U_q)` when `r_q = 0` and
`C (1 + log(B + 2))^c √(B k) / r_q^δ` when `r_q > 0`.  The constants are common to the levels
(`θ_q ≤ θ_t` is maintained in the manuscript). -/
structure NodeDuals (k t : ℕ) where
  /-- The negative exponent. -/
  θ : ℝ
  /-- The count saving. -/
  δ : ℝ
  /-- The constant. -/
  C : ℝ
  /-- The logarithm power. -/
  c : ℕ
  θ_nonneg : 0 ≤ θ
  θ_lt : θ < 1 / 2
  δ_pos : 0 < δ
  C_pos : 0 < C
  /-- The dual at each level, sub-host and eligible subset. -/
  dual : ∀ (q : ℕ), 1 ≤ q → q ≤ t → ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ), lo ≤ hi → hi ≤ N - 1 → E ⊆ pieceBase hB σ lo hi →
      SourceDual (sourceCount (k := k) (N := N) q (subHost hB σ lo hi E))
  /-- Its loads without an eligible event. -/
  neg : ∀ (q : ℕ) (hq1 : 1 ≤ q) (hqt : q ≤ t) (N B : ℕ) (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (w : Fin N → Option (Fin (k + 1))),
    sourceCount q (subHost hB σ lo hi E) w = 0 →
      (dual q hq1 hqt N B hB σ lo hi E hlh hhi hE).load w ≤
        C * (B : ℝ) ^ θ * ellog B ^ c *
          Real.sqrt ((pieceBase hB σ lo hi).card + sourceVolume q (subHost hB σ lo hi E) w)
  /-- Its loads with `r_q > 0` eligible events. -/
  pos : ∀ (q : ℕ) (hq1 : 1 ≤ q) (hqt : q ≤ t) (N B : ℕ) (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (w : Fin N → Option (Fin (k + 1))),
    0 < sourceCount q (subHost hB σ lo hi E) w →
      (dual q hq1 hqt N B hB σ lo hi E hlh hhi hE).load w ≤
        C * ellog B ^ c * Real.sqrt (B * (pieceBase hB σ lo hi).card) /
          (sourceCount q (subHost hB σ lo hi E) w : ℝ) ^ δ

variable {k t : ℕ}

/-! ### Collecting answers -/

section Collect

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  {α β : Type} [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Run `f` at every member of a public list and collect the answers that are present. -/
noncomputable def collect (f : α → Preparation I S (Option β)) :
    List α → Preparation I S (Finset β)
  | [] => Preparation.pure ∅
  | a :: l => (f a).bind fun o =>
      (collect f l).relabel fun s => match o with
        | some b => insert b s
        | none => s

/-- `collect` returns the answers of all the searches, each with its own error. -/
theorem collect_correct (f : α → Preparation I S (Option β)) (g : α → Option β) (l : List α)
    {ε : ℝ} (hε : 0 ≤ ε) (x : I → S) (hf : ∀ a ∈ l, 1 - ε ≤ (f a).prob x (g a)) :
    1 - l.length * ε ≤
      (collect f l).prob x (l.toFinset.biUnion fun a => (g a).toFinset) := by
  induction l with
  | nil => simp [collect, Preparation.pure_prob]
  | cons a l ih =>
    have hfa := hf a List.mem_cons_self
    have hl := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
    let Q : Option β → Preparation I S (Finset β) := fun o =>
      (collect f l).relabel fun s => match o with
        | some b => insert b s
        | none => s
    have hQ : 1 - l.length * ε ≤
        (Q (g a)).prob x ((a :: l).toFinset.biUnion fun a => (g a).toFinset) := by
      refine hl.trans (le_of_le_of_eq (QuotientSearch.relabel_prob_ge (collect f l)
        (fun s : Finset β => match g a with
          | some b => insert b s
          | none => s) x _) ?_)
      congr 1
      rw [List.toFinset_cons, Finset.biUnion_insert]
      cases g a <;> simp
    have h := ColoredInversion.bind_correct_of_label (f a) Q x (g a) _
      (mul_nonneg (Nat.cast_nonneg _) hε) hfa hQ
    rw [collect, List.length_cons]
    push_cast
    linarith

/-- `collect` costs at most the sum of the search costs. -/
theorem collect_cost (f : α → Preparation I S (Option β)) (l : List α) (x : I → S) {c : ℝ}
    (hf : ∀ a ∈ l, (f a).cost x ≤ c) : (collect f l).cost x ≤ l.length * c := by
  induction l with
  | nil =>
    change (0 : ℝ) ≤ _
    simp
  | cons a l ih =>
    have hl := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
    rw [collect, List.length_cons]
    refine (ColoredInversion.bind_cost_le _ _ x (hf a List.mem_cons_self)
      (fun _ => hl)).trans ?_
    push_cast
    linarith

end Collect

/-! ### The steps -/

section Steps

variable (D : NodeDuals k t) {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (W : ℝ)

/-- The positive load bound of the level duals on a base of `κ` addresses. -/
noncomputable def posLoad (B κ : ℕ) : ℝ := max D.C 1 * ellog B ^ D.c * Real.sqrt (B * κ)

/-- The negative load bound at allowance `W`. -/
noncomputable def negLoad (B κ : ℕ) (W : ℝ) : ℝ :=
  max D.C 1 * (B : ℝ) ^ D.θ * ellog B ^ D.c * Real.sqrt (κ + max W 0)

/-- The balanced detector scale `√(posLoad · negLoad)`. -/
noncomputable def detBound (B κ : ℕ) (W : ℝ) : ℝ := Real.sqrt (posLoad D B κ * negLoad D B κ W)

/-- The node detector exists: the level-`q` dual on the sub-host, restricted to the promise and
balanced (`jf:node-detector`). -/
theorem detector_exists (q : ℕ) (hq1 : 1 ≤ q) (hqt : q ≤ t) (lo hi : ℕ) (E : Finset ℕ)
    (hlh : lo ≤ hi) (hhi : hi < N) (hE : E ⊆ pieceBase hB σ lo hi)
    (hκ : 0 < (pieceBase hB σ lo hi).card) (r : ℕ) :
    ∃ T : OTrial (Fin N) (Option (Fin (k + 1))) Unit,
      (T.q : ℝ) ≤ 16384 * r * (1 + detBound D B (pieceBase hB σ lo hi).card W) ∧
      (∀ w, 0 < sourceCount q (subHost hB σ lo hi E) w → T.pr w none ≤ (1 / 4 : ℝ) ^ r) ∧
      (∀ w, sourceCount q (subHost hB σ lo hi E) w = 0 →
        sourceVolume q (subHost hB σ lo hi E) w ≤ W → T.pr w (some ()) ≤ (1 / 4 : ℝ) ^ r) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hκpos : (0 : ℝ) < (pieceBase hB σ lo hi).card := by exact_mod_cast hκ
  have hell : 0 < ellog B ^ D.c := pow_pos (one_pos.trans_le (one_le_ellog hBpos.le)) _
  have hC1 : 0 < max D.C 1 := lt_max_of_lt_right one_pos
  have hP : 0 < posLoad D B (pieceBase hB σ lo hi).card :=
    mul_pos (mul_pos hC1 hell) (Real.sqrt_pos.mpr (mul_pos hBpos hκpos))
  have hN : 0 < negLoad D B (pieceBase hB σ lo hi).card W :=
    mul_pos (mul_pos (mul_pos hC1 (Real.rpow_pos_of_pos hBpos _)) hell)
      (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hκpos (le_max_right _ _)))
  have hpos : ∀ w, 1 ≤ sourceCount q (subHost hB σ lo hi E) w →
      (D.dual q hq1 hqt N B hB σ lo hi E hlh (by omega) hE).load w ≤
        posLoad D B (pieceBase hB σ lo hi).card := by
    intro w hw
    refine (D.pos q hq1 hqt N B hB σ lo hi E hlh (by omega) hE w hw).trans ?_
    have hr1 : (1 : ℝ) ≤ (sourceCount q (subHost hB σ lo hi E) w : ℝ) ^ D.δ :=
      Real.one_le_rpow (by exact_mod_cast hw) D.δ_pos.le
    have hX : 0 ≤ D.C * ellog B ^ D.c * Real.sqrt (B * (pieceBase hB σ lo hi).card) :=
      mul_nonneg (mul_nonneg D.C_pos.le hell.le) (Real.sqrt_nonneg _)
    refine (div_le_self hX hr1).trans ?_
    unfold posLoad
    gcongr
    exact le_max_left _ _
  have hneg : ∀ w, sourceCount q (subHost hB σ lo hi E) w = 0 →
      sourceVolume q (subHost hB σ lo hi E) w ≤ W →
      (D.dual q hq1 hqt N B hB σ lo hi E hlh (by omega) hE).load w ≤
        negLoad D B (pieceBase hB σ lo hi).card W := by
    intro w hw hU
    refine (D.neg q hq1 hqt N B hB σ lo hi E hlh (by omega) hE w hw).trans ?_
    unfold negLoad
    gcongr
    · exact le_max_left _ _
    · exact hU.trans (le_max_left _ _)
  obtain ⟨T, hT, hno, hyes⟩ := exists_promiseTrial
    (D.dual q hq1 hqt N B hB σ lo hi E hlh (by omega) hE)
    (sourceVolume q (subHost hB σ lo hi E)) one_pos hP hN hpos hneg r
  exact ⟨T, hT, fun w hw => hno w hw, hyes⟩

/-- **The node detector** of level `q` on the sub-host `[lo, hi]` with eligible starts `E`, with
`r` rounds of amplification; it answers NO without queries on an empty base. -/
noncomputable def detector (q : ℕ) (hq1 : 1 ≤ q) (hqt : q ≤ t) (lo hi : ℕ) (E : Finset ℕ)
    (r : ℕ) : Preparation (Fin N) (Option (Fin (k + 1))) (Option Unit) :=
  if h : lo ≤ hi ∧ hi < N ∧ E ⊆ pieceBase hB σ lo hi ∧ 0 < (pieceBase hB σ lo hi).card then
    Preparation.ofTrial
      (detector_exists D hB σ W q hq1 hqt lo hi E h.1 h.2.1 h.2.2.1 h.2.2.2 r).choose
  else Preparation.pure none

/-- False NO of the node detector. -/
theorem detector_false_no (q : ℕ) (hq1 : 1 ≤ q) (hqt : q ≤ t) (lo hi : ℕ) (E : Finset ℕ)
    (r : ℕ) (w : Fin N → Option (Fin (k + 1))) (hlh : lo ≤ hi) (hhi : hi < N)
    (hE : E ⊆ pieceBase hB σ lo hi) (hpos : 0 < sourceCount q (subHost hB σ lo hi E) w) :
    (detector D hB σ W q hq1 hqt lo hi E r).prob w none ≤ (1 / 4 : ℝ) ^ r := by
  unfold detector
  split_ifs with h
  · rw [Preparation.ofTrial_prob]
    exact (detector_exists D hB σ W q hq1 hqt lo hi E h.1 h.2.1 h.2.2.1 h.2.2.2
      r).choose_spec.2.1 w hpos
  · exfalso
    refine h ⟨hlh, hhi, hE, Nat.pos_of_ne_zero fun h0 => ?_⟩
    have hE0 : E = ∅ := Finset.subset_empty.mp (Finset.card_eq_zero.mp h0 ▸ hE)
    subst hE0
    simp [sourceCount, Node.sources, eligibleSources, subHost] at hpos

/-- False YES of the node detector, under the volume promise. -/
theorem detector_false_yes (q : ℕ) (hq1 : 1 ≤ q) (hqt : q ≤ t) (lo hi : ℕ) (E : Finset ℕ)
    (r : ℕ) (w : Fin N → Option (Fin (k + 1)))
    (hzero : sourceCount q (subHost hB σ lo hi E) w = 0)
    (hvol : sourceVolume q (subHost hB σ lo hi E) w ≤ W) :
    (detector D hB σ W q hq1 hqt lo hi E r).prob w (some ()) ≤ (1 / 4 : ℝ) ^ r := by
  unfold detector
  split_ifs with h
  · rw [Preparation.ofTrial_prob]
    exact (detector_exists D hB σ W q hq1 hqt lo hi E h.1 h.2.1 h.2.2.1 h.2.2.2
      r).choose_spec.2.2 w hzero hvol
  · rw [Preparation.pure_prob]
    simp

/-- The cost of the node detector. -/
theorem detector_cost (q : ℕ) (hq1 : 1 ≤ q) (hqt : q ≤ t) (lo hi : ℕ) (E : Finset ℕ) (r : ℕ)
    (w : Fin N → Option (Fin (k + 1))) :
    (detector D hB σ W q hq1 hqt lo hi E r).cost w ≤
      16384 * r * (1 + detBound D B (pieceBase hB σ lo hi).card W) := by
  unfold detector
  split_ifs with h
  · exact (detector_exists D hB σ W q hq1 hqt lo hi E h.1 h.2.1 h.2.2.1 h.2.2.2
      r).choose_spec.1
  · change (0 : ℝ) ≤ _
    unfold detBound
    positivity

end Steps

section Searches

/-- A relabeling keeps at least the probability of any output with the given image. -/
private theorem le_relabel_prob {I S O R : Type} [Fintype I] [DecidableEq I] [Fintype S]
    [DecidableEq S] [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Preparation I S O) (f : O → R) (x : I → S) (o : O) (r : R) (h : f o = r) {c : ℝ}
    (hc : c ≤ P.prob x o) : c ≤ (P.relabel f).prob x r :=
  h ▸ hc.trans (QuotientSearch.relabel_prob_ge P f x o)

variable {N : ℕ} (W : ℝ) (L : Ladder k t)

/-- **The level-`q` event at `a`** in `[lo, hi]`: one first-minimal-interval search of `R_q` on
the guarded window `[a, min(hi, a + ⌊W⌋)]`, kept when it starts at `a`. -/
noncomputable def eventAt (q : ℕ) (hqt : q ≤ t) (lo hi a d : ℕ) :
    Preparation (Fin N) (Option (Fin (k + 1))) (Option (Fin N × Fin N)) :=
  haveI := levelFact (k := k) (t := q) (by have := L.levelOK; omega)
  if h : lo ≤ a ∧ a ≤ hi ∧ hi < N then
    (QuotientSearch.findFirst (L.blocks q hqt) ⟨a, min (hi + 1) (a + ⌊W⌋₊ + 1)⟩
      (by change min (hi + 1) (a + ⌊W⌋₊ + 1) ≤ N; omega) d).relabel fun o => match o with
        | some e => if e.1.val = a then hullPair N ⟨e.1.val, e.2.val - 1⟩ else none
        | none => none
  else Preparation.pure none

/-- The guarded event search returns the event at `a` when it is within the guard. -/
theorem eventAt_correct (q : ℕ) (hqt : q ≤ t) (lo hi a d : ℕ)
    (w : Fin N → Option (Fin (k + 1))) (hla : lo ≤ a) (hah : a ≤ hi) (hhi : hi < N)
    (hguard : ∀ p, eventAtPair w q lo hi a = some p → p.2.val - p.1.val ≤ ⌊W⌋₊) :
    1 - 5 * (1 / 8 : ℝ) ^ (d + 3) ≤
      (eventAt W L q hqt lo hi a d).prob w (eventAtPair w q lo hi a) := by
  have hlev : 2 * q + k % 2 ≤ k := by have := L.levelOK; omega
  have := levelFact (k := k) (t := q) hlev
  have hJ : min (hi + 1) (a + ⌊W⌋₊ + 1) ≤ N := by omega
  have hF := QuotientSearch.findFirst_correct (L.blocks q hqt)
    ⟨a, min (hi + 1) (a + ⌊W⌋₊ + 1)⟩ hJ d w
  unfold eventAt
  rw [dite_eq_left ⟨hla, hah, hhi⟩]
  refine le_relabel_prob _ _ w _ _ ?_ hF
  cases hs : eventAtPair w q lo hi a with
  | some p =>
    obtain ⟨hp1, hpe⟩ := (eventAtPair_eq_some_iff w q lo hi a p).mp hs
    simp only [intervalEvents, Volumes.window, Finset.mem_filter] at hpe
    have hg := hguard p hs
    have hRM : RankFinder.RankMinimal (k - 2 * q) (Diagram.hookLetter (k + 2)) w a
        (p.2.val + 1) := hp1 ▸ (mem_jonesEvents_iff_rankMinimal w hlev _ _).mp hpe.1
    have hz : QuotientSearch.product
        (Diagram.rankProjection (n := k + 2) (k - 2 * q) ∘ Diagram.hookLetter (k + 2)) w
        ⟨a, min (hi + 1) (a + ⌊W⌋₊ + 1)⟩ = 0 :=
      (QuotientSearch.zero_iff_contains_minimal _).mpr ⟨a, p.2.val + 1,
        (RankFinder.minimal_iff_rankMinimal _ _ _ _).mpr hRM, le_rfl, by dsimp only; omega⟩
    obtain ⟨e, he⟩ : ∃ e, QuotientSearch.firstSpec
        (letter := Diagram.rankProjection (n := k + 2) (k - 2 * q) ∘ Diagram.hookLetter (k + 2))
        ⟨a, min (hi + 1) (a + ⌊W⌋₊ + 1)⟩ hJ w = some e :=
      Option.ne_none_iff_exists'.mp fun h => (QuotientSearch.firstSpec_none _ hJ w).mp h hz
    obtain ⟨hRMe, hlo, hhiE, hmin⟩ := RankFinder.firstSpec_sound _ _ hJ w e he
    replace hlo : a ≤ e.1.val := hlo
    replace hhiE : e.2.val ≤ min (hi + 1) (a + ⌊W⌋₊ + 1) := hhiE
    have hRM1 := hRM.1
    have hRMe1 := hRMe.1
    have he1 : e.1.val = a := le_antisymm (hmin a (p.2.val + 1) hRM le_rfl
      (show p.2.val + 1 ≤ min (hi + 1) (a + ⌊W⌋₊ + 1) by omega)) hlo
    have he2 : e.2.val = p.2.val + 1 := by
      rcases lt_trichotomy e.2.val (p.2.val + 1) with h | h | h
      · have := hRM.proper_rank_gt (Diagram.hookLetter (k + 2)) le_rfl (by omega) h.le
          (Or.inr h)
        have := hRMe.2.1
        rw [he1] at this
        omega
      · exact h
      · have := hRMe.proper_rank_gt (Diagram.hookLetter (k + 2)) he1.le (by omega) h.le
          (Or.inr h)
        have := hRM.2.1
        omega
    rw [he]
    dsimp only
    rw [ite_eq_left he1, hullPair,
      dite_eq_left (show e.1.val < N ∧ e.2.val - 1 < N by omega)]
    congr 1
    ext
    · dsimp only; omega
    · dsimp only; omega
  | none =>
    have hno := (eventAtPair_eq_none_iff w q lo hi a hhi).mp hs
    split
    · rename_i e he
      obtain ⟨hRMe, hlo, hhiE, -⟩ := RankFinder.firstSpec_sound _ _ hJ w e he
      replace hlo : a ≤ e.1.val := hlo
      replace hhiE : e.2.val ≤ min (hi + 1) (a + ⌊W⌋₊ + 1) := hhiE
      refine ite_eq_right fun he1 => hno ⟨e.1.val, e.2.val - 1⟩ ?_ he1
      simp only [intervalEvents, Volumes.window, Finset.mem_filter]
      refine ⟨(mem_jonesEvents_iff_rankMinimal w hlev _ _).mpr ?_, by omega, by omega⟩
      rwa [Nat.sub_add_cancel (by have := hRMe.1; omega)]
    · rfl

/-- The cost of the guarded event search: root of the guarded window. -/
theorem eventAt_cost (q : ℕ) (hqt : q ≤ t) (lo hi a d : ℕ)
    (w : Fin N → Option (Fin (k + 1))) :
    (eventAt W L q hqt lo hi a d).cost w ≤
      33 * L.coefficient * (d + 16) * Real.sqrt (min (hi + 1 - a) (⌊W⌋₊ + 1) : ℕ) := by
  have hC := L.coefficient_nonneg
  unfold eventAt
  split_ifs with h
  · have hlev : 2 * q + k % 2 ≤ k := by have := L.levelOK; omega
    have := levelFact (k := k) (t := q) hlev
    refine (QuotientSearch.findFirst_cost (L.blocks q hqt) _ _ d w).trans ?_
    change 33 * (L.family q hqt).coefficient * (d + 16) * _ ≤ _
    have hlen : QuotientSearch.Window.length ⟨a, min (hi + 1) (a + ⌊W⌋₊ + 1)⟩ =
        min (hi + 1 - a) (⌊W⌋₊ + 1) := by
      simp only [QuotientSearch.Window.length]
      omega
    rw [hlen]
    gcongr
    exact L.coefficient_le q hqt
  · change (0 : ℝ) ≤ _
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (by positivity))
      (Real.sqrt_nonneg _)

/-- **Level zero**: the first or last eligible hook of `[lo, hi]`. -/
noncomputable def baseSearch (last : Bool) (lo hi : ℕ) (E : Finset ℕ) (r : ℕ) :
    Preparation (Fin N) (Option (Fin (k + 1))) (Option (Fin N × Fin N)) :=
  (BaseFinder.eligibleFinder (univ.filter fun a : Fin N => a.val ∈ E ∧ lo ≤ a.val ∧ a.val ≤ hi)
    last (fun s => s.isSome) r).relabel (Option.map fun i => (i, i))

/-- The level-zero search is correct. -/
theorem baseSearch_correct {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (last : Bool)
    (lo hi : ℕ) (E : Finset ℕ) (r : ℕ) (w : Fin N → Option (Fin (k + 1))) :
    1 - (1 / 6561 : ℝ) ^ (r + 1) ≤
      (baseSearch (N := N) (k := k) last lo hi E r).prob w
        (extremePair last w 0 (subHost hB σ lo hi E)) := by
  rw [extremePair_zero hB σ w last lo hi E]
  exact le_relabel_prob _ _ w _ _ rfl (BaseFinder.eligibleFinder_correct _ last _ r w)

/-- The cost of the level-zero search. -/
theorem baseSearch_cost (last : Bool) (lo hi : ℕ) (E : Finset ℕ) (r : ℕ)
    (w : Fin N → Option (Fin (k + 1))) :
    (baseSearch (N := N) (k := k) last lo hi E r).cost w ≤
      (r + 1 : ℕ) * (4718593 * Real.sqrt
        ((univ.filter fun a : Fin N => a.val ∈ E ∧ lo ≤ a.val ∧ a.val ≤ hi).card : ℝ)) :=
  BaseFinder.eligibleFinder_cost _ _ subset_rfl last _ r w

end Searches

/-! ### The procedures -/

/-- The procedures of one level: the crossing list at a cut and the first/last finder. -/
structure Procs (N k : ℕ) where
  /-- `cross lo hi m E e`: the eligible events of `[lo, hi]` crossing `m`. -/
  cross : ℕ → ℕ → ℕ → Finset ℕ → ℕ →
    Preparation (Fin N) (Option (Fin (k + 1))) (Finset (Fin N × Fin N))
  /-- `find last fuel lo hi E e`: the first (or last) eligible event of `[lo, hi]`. -/
  find : Bool → ℕ → ℕ → ℕ → Finset ℕ → ℕ →
    Preparation (Fin N) (Option (Fin (k + 1))) (Option (Fin N × Fin N))

/-- Rounds and search depth at accuracy offset `e`. -/
def rounds (e : ℕ) : ℕ := e + 4

/-- The fuel of a fresh bisection on a word of `N` letters: `N ≤ 2 ^ topFuel N`. -/
def topFuel (N : ℕ) : ℕ := Nat.log 2 N + 1

section Procedures

variable (D : NodeDuals k t) {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (W : ℝ)
  (L : Ladder k t)

/-- The eligible starts of `[lo, hi]` as positions of the word. -/
def startsIn (lo hi : ℕ) (E : Finset ℕ) : Finset (Fin N) :=
  univ.filter fun a : Fin N => a.val ∈ E ∧ lo ≤ a.val ∧ a.val ≤ hi

/-- A leaf: the events at all eligible starts, then the extreme one. -/
noncomputable def leaf (q : ℕ) (hqt : q ≤ t) (last : Bool) (lo hi : ℕ) (E : Finset ℕ) (e : ℕ) :
    Preparation (Fin N) (Option (Fin (k + 1))) (Option (Fin N × Fin N)) :=
  (collect (fun a : Fin N => eventAt W L q hqt lo hi a.val (rounds e))
    (startsIn lo hi E).toList).relabel (pick last)

/-- **Bisection** at a level `q ≥ 1`, by recursion on the fuel, for a given crossing list. -/
noncomputable def findRec (q : ℕ) (hq1 : 1 ≤ q) (hqt : q ≤ t)
    (cross : ℕ → ℕ → ℕ → Finset ℕ → ℕ →
      Preparation (Fin N) (Option (Fin (k + 1))) (Finset (Fin N × Fin N))) (last : Bool) :
    ℕ → ℕ → ℕ → Finset ℕ → ℕ →
      Preparation (Fin N) (Option (Fin (k + 1))) (Option (Fin N × Fin N))
  | 0, lo, hi, E, e => leaf W L q hqt last lo hi E e
  | f + 1, lo, hi, E, e =>
    if hi + 1 - lo ≤ B then leaf W L q hqt last lo hi E e
    else if last then
      (detector D hB σ W q hq1 hqt ((lo + hi) / 2 + 1) hi
          ((rightElig E ((lo + hi) / 2) hi).filter fun z => z < hi) (rounds e)).bind fun d =>
        match d with
        | some _ => findRec q hq1 hqt cross last f ((lo + hi) / 2 + 1) hi
            (rightElig E ((lo + hi) / 2) hi) (e + 1)
        | none => (cross lo hi ((lo + hi) / 2) E e).bind fun cs =>
            if cs.Nonempty then Preparation.pure (pick true cs)
            else findRec q hq1 hqt cross last f lo ((lo + hi) / 2)
              (leftElig E lo ((lo + hi) / 2)) (e + 1)
    else
      (detector D hB σ W q hq1 hqt lo ((lo + hi) / 2)
          ((leftElig E lo ((lo + hi) / 2)).filter fun z => z < (lo + hi) / 2)
          (rounds e)).bind fun d =>
        match d with
        | some _ => findRec q hq1 hqt cross last f lo ((lo + hi) / 2)
            (leftElig E lo ((lo + hi) / 2)) (e + 1)
        | none => (cross lo hi ((lo + hi) / 2) E e).bind fun cs =>
            if cs.Nonempty then Preparation.pure (pick false cs)
            else findRec q hq1 hqt cross last f ((lo + hi) / 2 + 1) hi
              (rightElig E ((lo + hi) / 2) hi) (e + 1)

/-- **The procedures of level `q`**, by recursion on the level. -/
noncomputable def procs : (q : ℕ) → q ≤ t → Procs N k
  | 0, _ =>
    { cross := fun _ _ _ _ _ => Preparation.pure ∅
      find := fun last _ lo hi E e => baseSearch last lo hi E (rounds e) }
  | q + 1, h =>
    let cross : ℕ → ℕ → ℕ → Finset ℕ → ℕ →
        Preparation (Fin N) (Option (Fin (k + 1))) (Finset (Fin N × Fin N)) :=
      fun lo hi m E e =>
        ((procs q (by omega)).cross lo hi m E e).bind fun cs =>
          ((procs q (by omega)).find true (topFuel N) lo m (leftElig E lo m) e).bind fun l =>
            (collect (fun a : Fin N => eventAt W L (q + 1) h lo hi a.val (rounds e))
              ((cs.image Prod.fst ∪ l.toFinset.image Prod.fst).toList.take (q + 1))).relabel
              fun found => found.filter fun p => p.1.val ∈ E ∧ p.1.val ≤ m ∧ m < p.2.val
    { cross := cross
      find := findRec D hB σ W L (q + 1) (by omega) h cross }

end Procedures

end MonoidProduct.Jones.EligibleFinding
