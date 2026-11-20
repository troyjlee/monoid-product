/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.SourceDetector
import MonoidProduct.Jones.EventRecordsHook
import MonoidProduct.Jones.RankTransfer
import MonoidProduct.Jones.SamplerBudget

/-!
# The dense host of the transfer sampler

`square-root-products-and-optimization.tex`, proof of `jt:sampler-transfer`: "On a host `[A,B]`
with gap length `L = B - A ≥ 1`, take the dense half-open base `P = [A,B)`, eligibility `E = P`,
scale `b = 1` and `k = L`.  Positive-level events do not start at `B`, so their eligible source
count is exactly the number `m` of minimal `I_{p_t}` intervals, by Lemma `jg:event-geometry`.  The
overlap bound in that lemma gives an adequate volume allowance `W = C_t L`."

Here the host is a whole hook–identity word of `N` letters, `[0, N - 1]`.

* `denseNode N`: the dense host, base and eligibility `[0, N - 1)`; `denseThin N hB σ` is that
  host after a fresh public mask at block size `B` (scale `B`).
* `denseNode_sources`, `sourceCount_dense`: at a level `t ≥ 1` the sources of the dense host are
  all level-`t` events, and their number is the number of minimal `I_{p_t}` intervals of the
  word, `Transfer.eventCount (rankProjection (k - 2t) ∘ hookLetter)`; `eventRank_dense`: the
  event rank of a source's start is its rank among the sources.
* `denseVolume_le`: `2 U_t ≤ t (t + 1) L` (`jg:outgoing`), so `W = C_t L` is adequate.
* `hull_length_le_volume`: an eligible level-`t` event (`t ≥ 1`) is no longer than `U_t`: its hull
  is the outgoing span of the level-`(t-1)` event at the same start.
* `firstSource`: the eligible source with the least start (the canonical first eligible event).

The two inputs of `jt:sampler-transfer` that are not constructed here, stated on these hosts:

* `LevelDual k t`: the level-`t` one-dual statement of the invariant `js:profile`, with the loads
  of `js:invariant`, on the host `[0, N - 1]`, its dense base thinned at block size `B` (scale
  `B`) and eligibility equal to that base.
* `EligibleFinder k t θ`: the capped eligible finder `jf:eligible-finder` on the same hosts, with
  any allowance `W ≥ k ≥ 1`: for each error `ε > 0`, expected cost at most
  `A_ε B^{θ/2} (L W)^{1/4} (1 + log (B + 2))^d` on every input, and the first eligible level-`t`
  event with probability at least `1 - ε` whenever `U_t ≤ W`.
-/

set_option linter.unusedSectionVars false

namespace MonoidProduct.Jones.DenseHost

open Finset QuantumQueryComplexity MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector ThresholdDetector SamplerBudget QuotientSearch Transfer
open scoped BigOperators

variable {k N : ℕ}

/-- The dense public base `[0, N - 1)` of the host `[0, N - 1]`. -/
def denseBase (N : ℕ) : Finset ℕ := range (N - 1)

/-- The dense host `[0, N - 1]` at scale one: base and eligibility are `[0, N - 1)`. -/
def denseNode (N : ℕ) : Node where
  lo := 0
  hi := N - 1
  base := denseBase N
  eligible := denseBase N
  depth := fun _ => 0

/-- The dense host is a valid node. -/
theorem denseNode_valid (N : ℕ) : (denseNode N).Valid := by
  exact ⟨Nat.zero_le _, fun z hz => ⟨Nat.zero_le z, mem_range.mp hz⟩, subset_rfl⟩

/-- The dense host after a fresh public mask at block size `B`. -/
noncomputable abbrev denseThin (N : ℕ) {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) : Node :=
  thin (denseNode N) hB σ

/-- The canonical first eligible source of a node: the one with the least start. -/
noncomputable def firstSource (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node) :
    Option Hull :=
  if h : (x.sources w t).Nonempty then
    some ((x.sources w t).exists_min_image Hull.start h).choose
  else none

/-- A hull inside the word `[0, N - 1]`, as a pair of positions. -/
def hullPair (N : ℕ) (e : Hull) : Option (Fin N × Fin N) :=
  if h : e.start < N ∧ e.finish < N then some (⟨e.start, h.1⟩, ⟨e.finish, h.2⟩) else none

/-- The canonical first eligible source as a pair of positions of the word. -/
noncomputable def firstPair (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node) :
    Option (Fin N × Fin N) :=
  (firstSource w t x).bind (hullPair N)

/-- The events of a word lie in the word: its interval events on `[0, N - 1]` are all events. -/
private theorem intervalEvents_dense (w : Fin N → Option (Fin (k + 1))) (t : ℕ) :
    intervalEvents w t 0 (N - 1) = jonesEvents w t := by
  rw [intervalEvents_eq_level, jonesEvents_eq_level]
  congr 1
  refine filter_true_of_mem fun i hi => ⟨Nat.zero_le i, ?_⟩
  obtain ⟨j, -, rfl⟩ := mem_image.mp hi
  have := j.isLt
  omega

/-- The hierarchy built on no active position is empty. -/
private theorem level_empty (bridge : ℕ → Hull → Hull → Prop) (t : ℕ) :
    EventHierarchy.level ∅ bridge t = ∅ := by
  induction t with
  | zero => simp [EventHierarchy.level, EventHierarchy.points]
  | succ t ih =>
    change EventHierarchy.next (EventHierarchy.level ∅ bridge t) (bridge t) = ∅
    rw [ih]
    simp [EventHierarchy.next, EventHierarchy.pairs]

/-- Every event ends inside the word. -/
private theorem jonesEvents_finish_lt (w : Fin N → Option (Fin (k + 1))) (t : ℕ) {e : Hull}
    (he : e ∈ jonesEvents w t) : e.finish < N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : activePositions w = ∅ := by simp [activePositions]
    rw [jonesEvents_eq_level, h0, level_empty] at he
    exact absurd he (notMem_empty e)
  · rw [← intervalEvents_dense] at he
    have := (within_intervalEvents w t 0 (N - 1) e he).2
    omega

/-- Positive-level interval events have at least two letters. -/
private theorem intervalEvents_start_lt {t : ℕ} (ht1 : 1 ≤ t) (w : Fin N → Option (Fin (k + 1)))
    (A B : ℕ) {e : Hull} (he : e ∈ intervalEvents w t A B) : e.start < e.finish := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [intervalEvents_succ] at he
  obtain ⟨e', f', hef, -, rfl⟩ := EventHierarchy.mem_next.mp he
  exact hef.2.2.1.trans_le (intervalEvents_valid w s A B f' hef.2.1)

/-- At a level `t ≥ 1` the sources of the dense host are all level-`t` events. -/
theorem denseNode_sources {t : ℕ} (ht1 : 1 ≤ t) (w : Fin N → Option (Fin (k + 1))) :
    (denseNode N).sources w t = jonesEvents w t := by
  ext e
  simp only [Node.sources, eligibleSources, denseNode, denseBase, intervalEvents_dense,
    mem_filter, mem_range, and_iff_left_iff_imp]
  intro he
  rw [← intervalEvents_dense] at he
  have h1 := intervalEvents_start_lt ht1 w 0 (N - 1) he
  have h2 := (within_intervalEvents w t 0 (N - 1) e he).2
  omega

/-- The bijection `⟨a, b⟩ ↦ [a, b + 1)` between the level-`t` events and the minimal `I_{p_t}`
intervals, restricted to any condition on the start. -/
private theorem card_filter_minimalSet {t : ℕ} (ht : 2 * t + k % 2 ≤ k)
    (w : Fin N → Option (Fin (k + 1))) (P : ℕ → Prop) [DecidablePred P] :
    haveI := levelFact ht
    ((minimalSet (Diagram.rankProjection (n := k + 2) (k - 2 * t) ∘ Diagram.hookLetter (k + 2))
        w 0).filter fun p => P p.1.val).card =
      ((jonesEvents w t).filter fun e => P e.start).card := by
  have := levelFact ht
  refine card_nbij (fun p => (⟨p.1.val, p.2.val - 1⟩ : Hull)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp, hP⟩ := mem_filter.mp hp
    have hr := (RankFinder.minimal_iff_rankMinimal _ w _ _).mp (mem_minimalSet.mp hp).2
    refine mem_filter.mpr ⟨?_, hP⟩
    rw [mem_jonesEvents_iff_rankMinimal w ht, Nat.sub_add_cancel (by have := hr.1; omega)]
    exact hr
  · intro p hp q hq hpq
    simp only [Hull.mk.injEq] at hpq
    have h1 := (mem_minimalSet.mp (mem_filter.mp hp).1).2.lt
    have h2 := (mem_minimalSet.mp (mem_filter.mp hq).1).2.lt
    exact Prod.ext (Fin.ext hpq.1) (Fin.ext (by omega))
  · intro e he
    obtain ⟨he, hP⟩ := mem_filter.mp he
    have hr := (mem_jonesEvents_iff_rankMinimal w ht e.start e.finish).mp he
    have hN := jonesEvents_finish_lt w t he
    have hse := hr.1
    refine ⟨(⟨e.start, by omega⟩, ⟨e.finish + 1, by omega⟩), mem_filter.mpr
      ⟨mem_minimalSet.mpr ⟨Nat.zero_le _, (RankFinder.minimal_iff_rankMinimal _ w _ _).mpr hr⟩,
        hP⟩, ?_⟩
    simp

/-- **The source count is the event count**: at a level `t ≥ 1` the eligible sources of the dense
host are the minimal `I_{p_t}` intervals of the word. -/
theorem sourceCount_dense {t : ℕ} (ht1 : 1 ≤ t) (ht : 2 * t + k % 2 ≤ k)
    (w : Fin N → Option (Fin (k + 1))) :
    haveI := levelFact ht
    haveI : Fact (k - 2 * t < k + 2) := ⟨by omega⟩
    sourceCount t (denseNode N) w =
      eventCount
        (Diagram.rankProjection (n := k + 2) (k - 2 * t) ∘ Diagram.hookLetter (k + 2)) w := by
  have := levelFact ht
  have h := card_filter_minimalSet ht w fun _ => True
  simp only [filter_true] at h
  rw [sourceCount, denseNode_sources ht1, eventCount, h]

/-- The event rank of a start is its rank among the sources. -/
theorem eventRank_dense {t : ℕ} (ht1 : 1 ≤ t) (ht : 2 * t + k % 2 ≤ k)
    (w : Fin N → Option (Fin (k + 1))) (e : Hull) :
    haveI := levelFact ht
    haveI : Fact (k - 2 * t < k + 2) := ⟨by omega⟩
    eventRank (Diagram.rankProjection (n := k + 2) (k - 2 * t) ∘ Diagram.hookLetter (k + 2)) w
        e.start =
      (((denseNode N).sources w t).filter fun f => f.start ≤ e.start).card := by
  have := levelFact ht
  rw [denseNode_sources ht1, eventRank]
  exact card_filter_minimalSet ht w fun a => a ≤ e.start

/-- `jg:outgoing` on the dense host: `2 U_t ≤ t (t + 1) L`. -/
theorem denseVolume_le (t : ℕ) (w : Fin N → Option (Fin (k + 1))) :
    2 * sourceVolume t (denseNode N) w ≤ (t * (t + 1) : ℕ) * ((N - 1 : ℕ) : ℝ) := by
  have h := jonesVolume_le w t 0 (N - 1) (denseBase N)
  rw [Nat.sub_zero] at h
  rw [sourceVolume, Node.outVolume]
  exact_mod_cast h

/-- An eligible level-`t` event (`t ≥ 1`) is no longer than the outgoing volume `U_t`. -/
theorem hull_length_le_volume {t : ℕ} (ht1 : 1 ≤ t) (x : Node)
    (w : Fin N → Option (Fin (k + 1))) {e : Hull} (he : e ∈ x.sources w t) :
    e.finish - e.start ≤ x.outVolume w t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  obtain ⟨he, hel⟩ := mem_filter.mp he
  rw [intervalEvents_succ] at he
  obtain ⟨e', f', hef, -, rfl⟩ := EventHierarchy.mem_next.mp he
  have hS := intervalEvents_strictlyOrdered w s x.lo x.hi
  have hfB := (within_intervalEvents w s x.lo x.hi f' hef.2.1).2
  have hspan : Volumes.outSpan (intervalEvents w s x.lo x.hi) x.hi e' =
      f'.finish - e'.start := by
    rw [Volumes.outSpan, Volumes.outEnd_of_consecutive hS hfB hef]
  have he' : e' ∈ eligibleSources (intervalEvents w s x.lo x.hi) x.eligible :=
    mem_filter.mpr ⟨hef.1, hel⟩
  calc f'.finish - e'.start
      = Volumes.outSpan (intervalEvents w s x.lo x.hi) x.hi e' := hspan.symm
    _ ≤ Volumes.levelVolume (intervalEvents w s x.lo x.hi) x.hi x.eligible :=
      single_le_sum (fun _ _ => Nat.zero_le _) he'
    _ ≤ x.outVolume w (s + 1) :=
      single_le_sum (f := fun q => Volumes.levelVolume (intervalEvents w q x.lo x.hi) x.hi
        x.eligible) (fun _ _ => Nat.zero_le _) (self_mem_range_succ s)

/-- A source of the dense host at a level `t ≥ 1` has at least two letters. -/
theorem denseSource_start_lt_finish {t : ℕ} (ht1 : 1 ≤ t)
    (w : Fin N → Option (Fin (k + 1))) {e : Hull} (he : e ∈ (denseNode N).sources w t) :
    e.start < e.finish := by
  rw [denseNode_sources ht1, ← intervalEvents_dense] at he
  exact intervalEvents_start_lt ht1 w 0 (N - 1) he

/-- A source of the dense host lies in the word. -/
theorem denseSource_finish_lt (t : ℕ) (w : Fin N → Option (Fin (k + 1))) {e : Hull}
    (he : e ∈ (denseNode N).sources w t) : e.finish < N := by
  obtain ⟨he, -⟩ := mem_filter.mp he
  change e ∈ intervalEvents w t 0 (N - 1) at he
  rw [intervalEvents_dense] at he
  exact jonesEvents_finish_lt w t he

/-- A source of the dense host is a level-`t` event: its window `[start, finish + 1)` is
rank-minimal for `p_t = k - 2t`. -/
theorem denseSource_rankMinimal {t : ℕ} (ht : 2 * t + k % 2 ≤ k)
    (w : Fin N → Option (Fin (k + 1))) {e : Hull} (he : e ∈ (denseNode N).sources w t) :
    RankFinder.RankMinimal (k - 2 * t) (Diagram.hookLetter (k + 2)) w e.start (e.finish + 1) := by
  obtain ⟨he, -⟩ := mem_filter.mp he
  change e ∈ intervalEvents w t 0 (N - 1) at he
  rw [intervalEvents_dense] at he
  exact (mem_jonesEvents_iff_rankMinimal w ht e.start e.finish).mp he

/-- The dense host has at most `N - 1` sources (distinct starts in `[0, N - 1)`). -/
theorem sourceCount_dense_le (t : ℕ) (w : Fin N → Option (Fin (k + 1))) :
    sourceCount t (denseNode N) w ≤ N - 1 := by
  rw [sourceCount, ← card_range (N - 1)]
  refine card_le_card_of_injOn Hull.start (fun e he => (mem_filter.mp he).2) ?_
  intro e he f hf hef
  exact sources_start_inj w t (denseNode N) e he f hf hef

/-- The first source is a source with the least start. -/
theorem firstSource_eq_some_iff (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node)
    (e : Hull) :
    firstSource w t x = some e ↔ e ∈ x.sources w t ∧ ∀ f ∈ x.sources w t, e.start ≤ f.start := by
  unfold firstSource
  by_cases h : (x.sources w t).Nonempty
  · obtain ⟨hc, hmin⟩ := ((x.sources w t).exists_min_image Hull.start h).choose_spec
    simp only [h, ↓reduceDIte, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨hc, hmin⟩
    · rintro ⟨he, hemin⟩
      exact sources_start_inj w t x _ hc e he
        (le_antisymm (hmin e he) (hemin _ hc))
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff, not_and]
    exact fun he => absurd ⟨e, he⟩ h

/-- A single source is the first source. -/
theorem firstSource_of_sources_eq (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node)
    {e : Hull} (h : x.sources w t = {e}) : firstSource w t x = some e := by
  refine (firstSource_eq_some_iff w t x e).mpr ⟨by rw [h]; exact mem_singleton_self e, ?_⟩
  intro f hf
  rw [h, mem_singleton] at hf
  rw [hf]

/-! ### The inputs on the dense hosts -/

/-- **The level-`t` eligible-event dual on the thinned dense hosts** (`js:profile` at level `t`):
on the host `[0, N - 1]` with its dense base thinned at block size `B` (a public base of scale `B`
with `k = |P|` addresses) and eligibility equal to that base, one exact dual for `r_t > 0` with the
loads of `js:invariant`: `C B^θ (1 + log (B + 2))^c √(k + U_t)` when `r_t = 0`, and
`C (1 + log (B + 2))^c √(B k) / r_t^δ` when `r_t > 0`. -/
structure LevelDual (k t : ℕ) where
  /-- The negative exponent `θ_t`. -/
  θ : ℝ
  /-- The count saving `δ_t`. -/
  δ : ℝ
  /-- The constant `C_t`. -/
  C : ℝ
  /-- The logarithm power `c_t`. -/
  c : ℕ
  θ_nonneg : 0 ≤ θ
  θ_lt : θ < 1 / 2
  δ_pos : 0 < δ
  C_pos : 0 < C
  /-- The dual on each thinned dense host. -/
  dual : ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B),
    SourceDual (sourceCount (k := k) (N := N) t (denseThin N hB σ))
  /-- Its loads on inputs without an eligible event. -/
  neg : ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (w : Fin N → Option (Fin (k + 1))),
    sourceCount t (denseThin N hB σ) w = 0 →
      (dual N B hB σ).load w ≤ C * (B : ℝ) ^ θ * ellog B ^ c *
        Real.sqrt ((denseThin N hB σ).base.card + sourceVolume t (denseThin N hB σ) w)
  /-- Its loads on inputs with `r_t > 0` eligible events. -/
  pos : ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (w : Fin N → Option (Fin (k + 1))),
    0 < sourceCount t (denseThin N hB σ) w →
      (dual N B hB σ).load w ≤ C * ellog B ^ c *
        Real.sqrt (B * (denseThin N hB σ).base.card) /
          (sourceCount t (denseThin N hB σ) w : ℝ) ^ δ

/-- **The capped eligible finder** (`jf:eligible-finder`) on the thinned dense hosts: for each
error `ε > 0` a constant `A ε`, and for every host `[0, N - 1]`, block size `B` and public allowance
`W ≥ k ≥ 1` (`k` the size of the thinned base), a finite capped preparation whose expected cost on
every input is at most `A ε · B^{θ/2} (L W)^{1/4} (1 + log (B + 2))^d` (`L = N - 1`), and which
returns the first eligible level-`t` event as a pair of positions (or reports that there is none)
with probability at least `1 - ε` whenever `U_t ≤ W`. -/
structure EligibleFinder (k t : ℕ) (θ : ℝ) where
  /-- The logarithm power `d_t`. -/
  d : ℕ
  /-- The cap constant at each error. -/
  A : ℝ → ℝ
  /-- The finder at error `ε`, host length `N`, block size `B`, mask `σ` and allowance `W`. -/
  finder : ℝ → ∀ (N B : ℕ) (_hB : 0 < B) (_σ : Mask (denseBase N) B) (_W : ℝ),
    Preparation (Fin N) (Option (Fin (k + 1))) (Option (Fin N × Fin N))
  /-- The expected preparation cost on every input. -/
  cost : ∀ (ε : ℝ) (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (W : ℝ)
    (w : Fin N → Option (Fin (k + 1))), 0 < ε → 1 ≤ (denseThin N hB σ).base.card →
    ((denseThin N hB σ).base.card : ℝ) ≤ W →
      (finder ε N B hB σ W).cost w ≤
        A ε * (B : ℝ) ^ (θ / 2) * (((N - 1 : ℕ) : ℝ) * W) ^ (1 / 4 : ℝ) * ellog B ^ d
  /-- The canonical answer when the volume is within the allowance. -/
  correct : ∀ (ε : ℝ) (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (W : ℝ)
    (w : Fin N → Option (Fin (k + 1))), 0 < ε → 1 ≤ (denseThin N hB σ).base.card →
    ((denseThin N hB σ).base.card : ℝ) ≤ W → (sourceVolume t (denseThin N hB σ) w : ℝ) ≤ W →
      1 - ε ≤ (finder ε N B hB σ W).prob w (firstPair w t (denseThin N hB σ))

end MonoidProduct.Jones.DenseHost
