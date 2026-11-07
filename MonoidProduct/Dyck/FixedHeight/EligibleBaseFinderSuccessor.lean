import MonoidProduct.Dyck.FixedHeight.EligibleBaseDetectorEvents
import MonoidProduct.Dyck.M2.EligibleFinderWindows
import MonoidProduct.Dyck.M2.EligibleFinderPotential

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Capped whole-window physical successor search

Every call searches one entire public physical window. No expanding noisy
windows, ordinal event oracle, or adjacency inference from endpoint signs is used.
-/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2 QuantumQueryComplexity MonoidProduct.Infix
open CappedQueryStopped CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- Canonical first physical active position of a whole public window. -/
def wholeWindowMinimumSpec {n : ℕ} (H : Window) (hhi : H.hi ≤ n) (x : M2Word n) :
    Option (Fin n) := (firstActive (x ∘ windowEmb H hhi)).map (windowEmb H hhi)

/-- Actual amplified verified minimum search over the entire allowed window.
An empty public window returns NONE with no queries. -/
noncomputable def wholeWindowMinimum {n : ℕ} (H : Window) (hhi : H.hi ≤ n) (t : ℕ) :
    Preparation (Fin n) LazyLetter (Option (Fin n)) :=
  if h : 0 < H.length then
    ((finderMinimum h t).pullback (windowEmb H hhi)).relabel (Option.map (windowEmb H hhi))
  else Preparation.pure none

/-- Exact public number of queries in the independently repeated native minimum calls. -/
noncomputable def wholeWindowMinimumCap (H : Window) (t : ℕ) : ℕ :=
  if h : 0 < H.length then (t + 1) * (SuccessorSearch.minimum h activePredicate).q else 0

/-- The whole-window search pays its fixed public cap on every input. -/
theorem wholeWindowMinimum_cost_eq {n : ℕ} (H : Window) (hhi : H.hi ≤ n)
    (t : ℕ) (x : M2Word n) :
    (wholeWindowMinimum H hhi t).cost x = wholeWindowMinimumCap H t := by
  unfold wholeWindowMinimum wholeWindowMinimumCap
  split_ifs with h
  · change (finderMinimum h t).cost (x ∘ windowEmb H hhi) = _
    rw [finderMinimum, minimumRepeat_cost]
    simp only [ofTrial, ofQAlg, Nat.cast_mul]
  · simp [Preparation.pure]

/-- The actual whole-window public cap is square-root in its physical length. -/
theorem wholeWindowMinimum_cap (H : Window) (t : ℕ) :
    (wholeWindowMinimumCap H t : ℝ) ≤
      (t + 1 : ℕ) * (4718593 * Real.sqrt (H.length : ℝ)) := by
  unfold wholeWindowMinimumCap
  split_ifs with h
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (SuccessorSearch.minimum_cap h activePredicate)
      (Nat.cast_nonneg _)
  · simp only [Nat.cast_zero]
    positivity

/-- Every reported position is inside the allowed window and physically active,
including incorrect nonminimum returns. -/
theorem wholeWindowMinimum_verified {n : ℕ} (H : Window) (hhi : H.hi ≤ n)
    (t : ℕ) (x : M2Word n) (j : Fin n)
    (hj : 0 < (wholeWindowMinimum H hhi t).prob x (some j)) :
    j.val ∈ H.positions ∧ x j ≠ none := by
  unfold wholeWindowMinimum at hj
  split_ifs at hj with h
  · obtain ⟨o, ho, he⟩ := relabel_support _ _ x (some j) hj
    cases o with
    | none => simp at he
    | some q =>
      have heq : windowEmb H hhi q = j := Option.some.inj he
      have ha := finderMinimum_verified h t (x ∘ windowEmb H hhi) q ho
      subst j
      refine ⟨mem_positions.mpr ⟨?_, ?_⟩, ha⟩
      · simp only [windowEmb_val]; omega
      · have hq := q.isLt
        simp only [windowEmb_val]
        dsimp [Window.length] at hq
        omega
  · simp [pure_prob] at hj

/-- The canonical minimum of the whole allowed window is obtained with the
public depth-dependent error. This statement holds on every input. -/
theorem wholeWindowMinimum_correct {n : ℕ} (H : Window) (hhi : H.hi ≤ n)
    (t : ℕ) (x : M2Word n) :
    1 - (1 / 6561 : ℝ) ^ (t + 1) ≤
      (wholeWindowMinimum H hhi t).prob x (wholeWindowMinimumSpec H hhi x) := by
  unfold wholeWindowMinimum
  split_ifs with h
  · rw [wholeWindowMinimumSpec,
      relabel_prob_of_injective _ _ (Option.map_injective (windowEmb H hhi).injective),
      pullback_prob]
    exact finderMinimum_correct h t _
  · have he : firstActive (x ∘ windowEmb H hhi) = none :=
      (firstActive_none _).mpr fun i => by have hi := i.isLt; omega
    simp only [wholeWindowMinimumSpec, he, Option.map_none, pure_prob, ite_true]
    have hn : 0 ≤ (1 / 6561 : ℝ) ^ (t + 1) := by positivity
    linarith

/-- Public successor window after the physical start, capped by both W and the
node boundary. Returned endpoints have closed span at most W. -/
def cappedSuccessorWindow (J : Window) (W i : ℕ) : Window :=
  ⟨i + 1, min J.hi (i + W)⟩

/-- The allowed successor window stays inside the original physical input. -/
theorem cappedSuccessorWindow_hi {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (W i : ℕ) :
    (cappedSuccessorWindow J W i).hi ≤ n := (Nat.min_le_left _ _).trans hhi

/-- Both the whole search length and every returned closed endpoint span obey
the public cap, independent of oracle values and earlier errors. -/
theorem cappedSuccessorWindow_bounds {J : Window} {W i : ℕ}
    (hi : i ∈ J.positions) :
    (cappedSuccessorWindow J W i).length ≤ min J.length W ∧
      ∀ j ∈ (cappedSuccessorWindow J W i).positions,
        i < j ∧ j ∈ J.positions ∧ j - i + 1 ≤ W := by
  have hi' := mem_positions.mp hi
  constructor
  · dsimp [cappedSuccessorWindow, Window.length]
    omega
  · intro j hj
    have hj' := mem_positions.mp hj
    dsimp [cappedSuccessorWindow] at hj'
    refine ⟨by omega, mem_positions.mpr ⟨by omega, by omega⟩, by omega⟩

/-- A genuine eligible span fitting the volume allowance fits the whole search window. -/
theorem consecutive_mem_cappedWindow {x : ℕ → LazyLetter} {J : Window}
    {S : PublicMask} {W i j : ℕ} (hi : i ∈ eligible J S.starts)
    (hp : ConsecutiveActive x i j) (hj : j ∈ J.positions)
    (hV : closedVolume x J S.starts ≤ W) :
    j ∈ (cappedSuccessorWindow J W i).positions := by
  have hia : i ∈ eligibleActive x J S.starts := mem_eligibleActive.mpr ⟨hi, hp.2.1⟩
  have hc : (closedOutgoingCells x J i).card ≤ closedVolume x J S.starts := by
    unfold closedVolume
    exact Finset.single_le_sum (f := fun a => (closedOutgoingCells x J a).card)
      (fun a _ => Nat.zero_le _) hia
  rw [closedOutgoingCells_of_consecutive hp (mem_positions.mp hj).2, Nat.card_Icc] at hc
  have hij := hp.1
  have hv : j - i + 1 ≤ W := by omega
  apply mem_positions.mpr
  dsimp [cappedSuccessorWindow]
  exact ⟨by omega, lt_min (mem_positions.mp hj).2 (by omega)⟩

/-- A true physical successor in the allowed window is its exact canonical minimum. -/
theorem wholeWindowMinimumSpec_of_consecutive {n : ℕ} (J : Window) (hhi : J.hi ≤ n)
    (W : ℕ) (x : M2Word n) (i j : Fin n)
    (hp : ConsecutiveActive (extendWord x) i.val j.val)
    (hj : j.val ∈ (cappedSuccessorWindow J W i.val).positions) :
    wholeWindowMinimumSpec (cappedSuccessorWindow J W i.val)
      (cappedSuccessorWindow_hi J hhi W i.val) x = some j := by
  let H := cappedSuccessorWindow J W i.val
  let hh := cappedSuccessorWindow_hi J hhi W i.val
  have hj' := mem_positions.mp hj
  let q : Fin H.length := ⟨j.val - H.lo, by dsimp [H, Window.length]; omega⟩
  have heq : windowEmb H hh q = j := by
    apply Fin.ext
    simp only [windowEmb_val, q]
    dsimp [H] at hj' ⊢
    omega
  have hf : firstActive (x ∘ windowEmb H hh) = some q := by
    apply firstActive_eq_some
    · simpa only [Function.comp_apply, heq, extendWord_fin] using hp.2.2.1
    · intro r hr
      have ht : i.val < (windowEmb H hh r).val := by
        simp only [windowEmb_val]; dsimp [H, cappedSuccessorWindow]; omega
      have htj : (windowEmb H hh r).val < j.val := by
        have hh' : H.lo + r.val < H.lo + q.val := Nat.add_lt_add_left hr H.lo
        simpa only [← heq, windowEmb_val] using hh'
      simpa only [Function.comp_apply, extendWord_fin] using hp.2.2.2 _ ht htj
  change (firstActive (x ∘ windowEmb H hh)).map (windowEmb H hh) = some j
  rw [hf, Option.map_some, heq]

end MonoidProduct.FixedHeight.CarrierBase
