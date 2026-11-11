/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import Mathlib.Data.Finset.Sort
import MonoidProduct.Infix.SuccessorSearch
import MonoidProduct.Dyck.M2.EligibleFinderAmplification

/-!
# Constructed first/last physical level-zero finders

A public increasing list enumerates the eligible physical addresses. The
finder runs the existing native verified-minimum algorithm on this list (or
its reversal), amplifies by independent earliest-return repetition, and pulls
all query factors back to the original physical addresses. No finder success
or cost assumption is supplied: those properties are proved from the native
minimum algorithm. Empty public lists return NONE without queries.

The generic active predicate is instantiated for symbolic hook--identity
words, where NONE is identity and SOME i is the hook in position i+1. The
identification of symbolic hooks with concrete Jones diagrams is not asserted
here. Higher-level event finding and its quotient-product oracles remain open.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.BaseFinder

open QuantumQueryComplexity MonoidProduct.Infix MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped MonoidProduct.ColoredInversion
open scoped BigOperators

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The repeated checked minimum on the public logical list. Repetitions retain
all measured histories and use the actual finite native minimum trials. -/
noncomputable def localFinder {k : ℕ} (hk : 0 < k) (active : S → Bool) (t : ℕ) :
    Preparation (Fin k) S (Option (Fin k)) :=
  minimumRepeat (Preparation.ofTrial (SuccessorSearch.minimum hk (fun _ => active))) (t + 1)

/-- Every emitted local position is genuinely active, including erroneous
nonextremal outputs. Verification is a physical symbol query. -/
theorem localFinder_verified {k : ℕ} (hk : 0 < k) (active : S → Bool) (t : ℕ)
    (x : Fin k → S) (i : Fin k) (hi : 0 < (localFinder hk active t).prob x (some i)) :
    active (x i) = true := by
  have h := minimumRepeat_verified _ _ _ _ hi
  by_contra ha
  have hf : active (x i) = false := Bool.eq_false_iff.mpr ha
  have hz := SuccessorSearch.minimum_verified hk (fun _ => active) x i hf
  rw [Preparation.ofTrial_prob, hz] at h
  exact (lt_irrefl _ h).elim

/-- A wholly inactive public list returns NONE with certainty, even after
amplification. It is not merely a bounded-error negative answer. -/
theorem localFinder_empty {k : ℕ} (hk : 0 < k) (active : S → Bool) (t : ℕ)
    (x : Fin k → S) (hx : ∀ i, active (x i) = false) :
    (localFinder hk active t).prob x none = 1 := by
  have hz (i : Fin k) : (localFinder hk active t).prob x (some i) = 0 := by
    by_contra hn
    have hp := localFinder_verified hk active t x i
      (lt_of_le_of_ne ((localFinder hk active t).prob_nonneg x _) (Ne.symm hn))
    simp [hx i] at hp
  have h := (localFinder hk active t).sum_prob x
  simpa only [Fintype.sum_option, hz, Finset.sum_const_zero, add_zero] using h

/-- The actual amplified preparation returns the canonical first active index
with error at most `6561^(-(t+1))` on every input. -/
theorem localFinder_correct {k : ℕ} (hk : 0 < k) (active : S → Bool) (t : ℕ)
    (x : Fin k → S) :
    1 - (1 / 6561 : ℝ) ^ (t + 1) ≤
      (localFinder hk active t).prob x (SuccessorSearch.firstMarked (fun _ => active) x) := by
  let P := Preparation.ofTrial (SuccessorSearch.minimum hk (fun _ => active))
  cases hf : SuccessorSearch.firstMarked (fun _ => active) x with
  | none =>
    rw [localFinder_empty hk active t x ((SuccessorSearch.firstMarked_none _ x).mp hf)]
    have hp : 0 ≤ (1 / 6561 : ℝ) ^ (t + 1) := by positivity
    linarith
  | some i =>
    have hfirst := SuccessorSearch.firstMarked_some (fun _ => active) x i hf
    have hmin : ∀ j, 0 < P.prob x (some j) → i ≤ j := by
      intro j hj
      by_contra hij
      have hjf := hfirst.2 j (lt_of_not_ge hij)
      have hz := SuccessorSearch.minimum_verified hk (fun _ => active) x j hjf
      change 0 < (Preparation.ofTrial _).prob x (some j) at hj
      rw [Preparation.ofTrial_prob, hz] at hj
      exact (lt_irrefl _ hj).elim
    have he := minimumRepeat_failure P (t + 1) x i hmin
    have hc := SuccessorSearch.minimum_correct hk (fun _ => active) x i hf
    have hp := pow_le_pow_left₀ (sub_nonneg.mpr (P.prob_le_one x (some i)))
      (show 1 - P.prob x (some i) ≤ 1 / 6561 by
        dsimp only [P]
        rw [Preparation.ofTrial_prob]
        linarith) (t + 1)
    change 1 - (localFinder hk active t).prob x (some i) = _ at he
    linarith

/-- Each repetition has the native verified-minimum cap. The resulting
retained-history query cost is at most `(t+1) * 4718593 * sqrt(k)`. -/
theorem localFinder_cost {k : ℕ} (hk : 0 < k) (active : S → Bool) (t : ℕ)
    (x : Fin k → S) : (localFinder hk active t).cost x ≤
      (t + 1 : ℕ) * (4718593 * Real.sqrt (k : ℝ)) := by
  rw [localFinder, minimumRepeat_cost]
  exact mul_le_mul_of_nonneg_left (SuccessorSearch.minimum_cap hk (fun _ => active))
    (Nat.cast_nonneg _)

/-- Search order on a fixed public physical list: forward for first, reverse
for last. No input-dependent ordering or filtering is performed. -/
def coordinate {n k : ℕ} (e : Fin k → Fin n) (last : Bool) (j : Fin k) : Fin n :=
  if last then e j.rev else e j

/-- Reversing the list preserves injectivity of its physical coordinates. -/
theorem coordinate_injective {n k : ℕ} (e : Fin k → Fin n)
    (he : Function.Injective e) (last : Bool) : Function.Injective (coordinate e last) := by
  cases last
  · exact he
  · exact he.comp Fin.rev_injective

/-- Classical canonical endpoint for the given physical search order. This is
used only as a correctness specification, never as an input oracle. -/
def canonical {n k : ℕ} (e : Fin k → Fin n) (last : Bool) (active : S → Bool)
    (x : Fin n → S) : Option (Fin n) :=
  (SuccessorSearch.firstMarked (fun _ => active) (x ∘ coordinate e last)).map (coordinate e last)

/-- Constructed finite physical preparation for the first or last eligible
active letter. Every query-factor block stays at its original physical address. -/
noncomputable def finder {n k : ℕ} (e : Fin k → Fin n) (last : Bool)
    (active : S → Bool) (t : ℕ) : Preparation (Fin n) S (Option (Fin n)) :=
  if hk : 0 < k then
    ((localFinder hk active t).pullback (coordinate e last)).relabel
      (Option.map (coordinate e last))
  else Preparation.pure none

/-- Every emitted physical index belongs to the eligible public list and is
active. This guarantee holds even when the extremal choice is wrong. -/
theorem finder_verified {n k : ℕ} (e : Fin k → Fin n) (last : Bool)
    (active : S → Bool) (t : ℕ) (x : Fin n → S) (i : Fin n)
    (hi : 0 < (finder e last active t).prob x (some i)) :
    (∃ j, e j = i) ∧ active (x i) = true := by
  by_cases hk : 0 < k
  · rw [finder, dite_eq_left hk] at hi
    obtain ⟨o, ho, heq⟩ := relabel_support _ _ x (some i) hi
    cases o with
    | none => simp at heq
    | some j =>
      have hj : coordinate e last j = i := Option.some.inj heq
      have ha := localFinder_verified hk active t (x ∘ coordinate e last) j ho
      refine ⟨?_, ?_⟩
      · cases last
        · exact ⟨j, hj⟩
        · exact ⟨j.rev, hj⟩
      · simpa only [Function.comp_apply, hj] using ha
  · simp [finder, hk, Preparation.pure_prob] at hi

/-- Empty active content in the eligible list gives an exact NONE output,
including when the public list itself is empty. -/
theorem finder_empty {n k : ℕ} (e : Fin k → Fin n) (last : Bool)
    (active : S → Bool) (t : ℕ) (x : Fin n → S)
    (hx : ∀ j, active (x (e j)) = false) : (finder e last active t).prob x none = 1 := by
  have hz (i : Fin n) : (finder e last active t).prob x (some i) = 0 := by
    by_contra hn
    obtain ⟨⟨j, rfl⟩, ha⟩ := finder_verified e last active t x i
      (lt_of_le_of_ne ((finder e last active t).prob_nonneg x _) (Ne.symm hn))
    simp [hx j] at ha
  have h := (finder e last active t).sum_prob x
  simpa only [Fintype.sum_option, hz, Finset.sum_const_zero, add_zero] using h

/-- First/last canonical correctness is proved for the constructed finder,
not assumed as an interface. The error decreases exponentially with `t`. -/
theorem finder_correct {n k : ℕ} (e : Fin k → Fin n) (he : Function.Injective e)
    (last : Bool) (active : S → Bool) (t : ℕ) (x : Fin n → S) :
    1 - (1 / 6561 : ℝ) ^ (t + 1) ≤ (finder e last active t).prob x (canonical e last active x) := by
  by_cases hk : 0 < k
  · rw [finder, dite_eq_left hk, canonical,
      Preparation.relabel_prob_of_injective _ _
        (Option.map_injective (coordinate_injective e he last)),
      Preparation.pullback_prob]
    exact localFinder_correct hk active t _
  · have hk0 : k = 0 := by omega
    subst k
    have hc : canonical e last active x = none := by
      unfold canonical
      rw [(SuccessorSearch.firstMarked_none _ _).mpr (fun i => Fin.elim0 i)]
      rfl
    rw [hc, finder_empty e last active t x (fun i => Fin.elim0 i)]
    have hp : 0 ≤ (1 / 6561 : ℝ) ^ (t + 1) := by positivity
    linarith

/-- The all-input cost depends on the eligible public list length, not the
physical host length or a promised number of active letters. -/
theorem finder_cost {n k : ℕ} (e : Fin k → Fin n) (last : Bool)
    (active : S → Bool) (t : ℕ) (x : Fin n → S) :
    (finder e last active t).cost x ≤ (t + 1 : ℕ) * (4718593 * Real.sqrt (k : ℝ)) := by
  by_cases hk : 0 < k
  · rw [finder, dite_eq_left hk]
    exact localFinder_cost hk active t _
  · rw [finder, dite_eq_right hk]
    change 0 ≤ _
    positivity

/-- On an increasing public list, the canonical result is the true first or
last eligible active physical address, according to the search direction. -/
theorem canonical_extremal {n k : ℕ} (e : Fin k → Fin n) (he : StrictMono e)
    (last : Bool) (active : S → Bool) (x : Fin n → S) (i : Fin n)
    (hi : canonical e last active x = some i) :
    (∃ j, e j = i) ∧ active (x i) = true ∧
      ∀ j, active (x (e j)) = true → if last then e j ≤ i else i ≤ e j := by
  unfold canonical at hi
  cases hf : SuccessorSearch.firstMarked (fun _ => active) (x ∘ coordinate e last) with
  | none => simp [hf] at hi
  | some q =>
    simp only [hf, Option.map_some, Option.some.injEq] at hi
    subst i
    obtain ⟨hq, hbefore⟩ := SuccessorSearch.firstMarked_some
      (fun _ => active) (x ∘ coordinate e last) q hf
    cases last with
    | false =>
      refine ⟨⟨q, rfl⟩, hq, ?_⟩
      intro j hj
      change e q ≤ e j
      apply he.monotone
      by_contra hn
      have hz := hbefore j (lt_of_not_ge hn)
      simp [coordinate, hj] at hz
    | true =>
      refine ⟨⟨q.rev, rfl⟩, hq, ?_⟩
      intro j hj
      change e j ≤ e q.rev
      apply he.monotone
      by_contra hn
      have hjq : j.rev < q := by simpa using Fin.rev_lt_rev.mpr (lt_of_not_ge hn)
      have hz := hbefore j.rev hjq
      simp [coordinate, hj] at hz

/-- A canonical NONE means every eligible physical address is inactive. -/
theorem canonical_none_iff {n k : ℕ} (e : Fin k → Fin n) (last : Bool)
    (active : S → Bool) (x : Fin n → S) :
    canonical e last active x = none ↔ ∀ j, active (x (e j)) = false := by
  rw [canonical, Option.map_eq_none_iff, SuccessorSearch.firstMarked_none]
  cases last with
  | false => rfl
  | true =>
    constructor
    · intro h j
      simpa [coordinate, Function.comp_def] using h j.rev
    · intro h j
      exact h j.rev

/-- The constructed base finder supplies exact physical Gram-difference
factors with twice its explicit all-input preparation cost. -/
theorem finder_gram_data {n k : ℕ} (e : Fin k → Fin n) (last : Bool)
    (active : S → Bool) (t : ℕ) :
    let P := finder e last active t
    P.queryKernel.PosSemidef ∧ (∀ o, (P.labelKernel o).PosSemidef) ∧
    (∀ x, ∑ o, P.labelKernel o x x = 1) ∧
    (∀ x y, gramROn id P.queryKernel x y = 1 - ∑ o, P.labelKernel o x y) ∧
    (∀ side x, gramCostOn P.queryKernel side x ≤
      2 * ((t + 1 : ℕ) * (4718593 * Real.sqrt (k : ℝ)))) := by
  dsimp only
  obtain ⟨hG, hC, hn, hf, hl⟩ := (finder e last active t).gram_data
  refine ⟨hG, hC, hn, hf, ?_⟩
  intro side x
  exact (hl side x).trans (mul_le_mul_of_nonneg_left (finder_cost e last active t x) (by norm_num))


/-- Canonical increasing enumeration of a public finite eligible set. -/
noncomputable def publicCoordinate {n : ℕ} (E : Finset (Fin n)) (j : Fin E.card) : Fin n :=
  (E.orderIsoOfFin rfl j).val

/-- Public rank enumeration is strictly increasing in physical coordinates. -/
theorem publicCoordinate_strictMono {n : ℕ} (E : Finset (Fin n)) :
    StrictMono (publicCoordinate E) := by
  intro a b hab
  exact (E.orderIsoOfFin rfl).strictMono hab

/-- Every logical public index names an eligible original physical coordinate. -/
theorem publicCoordinate_mem {n : ℕ} (E : Finset (Fin n)) (j : Fin E.card) :
    publicCoordinate E j ∈ E := (E.orderIsoOfFin rfl j).property

/-- Every eligible coordinate occurs in the public enumeration. -/
theorem exists_publicCoordinate {n : ℕ} (E : Finset (Fin n)) (i : Fin n) (hi : i ∈ E) :
    ∃ j, publicCoordinate E j = i := by
  refine ⟨(E.orderIsoOfFin rfl).symm ⟨i, hi⟩, ?_⟩
  exact congrArg Subtype.val ((E.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)

/-- Actual first/last eligible-active finder for an arbitrary finite public
set. The construction itself supplies the increasing coordinate list. -/
noncomputable def eligibleFinder {n : ℕ} (E : Finset (Fin n)) (last : Bool)
    (active : S → Bool) (t : ℕ) : Preparation (Fin n) S (Option (Fin n)) :=
  finder (publicCoordinate E) last active t

/-- Canonical specification for the concrete finite-eligibility wrapper. -/
noncomputable def eligibleCanonical {n : ℕ} (E : Finset (Fin n)) (last : Bool)
    (active : S → Bool) (x : Fin n → S) : Option (Fin n) :=
  canonical (publicCoordinate E) last active x

/-- No ineligible or inactive coordinate is emitted by the concrete wrapper. -/
theorem eligibleFinder_verified {n : ℕ} (E : Finset (Fin n)) (last : Bool)
    (active : S → Bool) (t : ℕ) (x : Fin n → S) (i : Fin n)
    (hi : 0 < (eligibleFinder E last active t).prob x (some i)) :
    i ∈ E ∧ active (x i) = true := by
  obtain ⟨⟨j, rfl⟩, ha⟩ := finder_verified (publicCoordinate E) last active t x i hi
  exact ⟨publicCoordinate_mem E j, ha⟩

/-- The canonical endpoint is exactly the first/last eligible active physical
coordinate, with both membership and extremality characterized explicitly. -/
theorem eligibleCanonical_some_iff {n : ℕ} (E : Finset (Fin n)) (last : Bool)
    (active : S → Bool) (x : Fin n → S) (i : Fin n) :
    eligibleCanonical E last active x = some i ↔
      i ∈ E ∧ active (x i) = true ∧
        ∀ j ∈ E, active (x j) = true → if last then j ≤ i else i ≤ j := by
  have hf (i : Fin n) (hi : eligibleCanonical E last active x = some i) :
      i ∈ E ∧ active (x i) = true ∧
        ∀ j ∈ E, active (x j) = true → if last then j ≤ i else i ≤ j := by
    obtain ⟨⟨q, rfl⟩, ha, horder⟩ := canonical_extremal (publicCoordinate E)
      (publicCoordinate_strictMono E) last active x i hi
    refine ⟨publicCoordinate_mem E q, ha, ?_⟩
    intro j hj hja
    obtain ⟨r, rfl⟩ := exists_publicCoordinate E j hj
    exact horder r hja
  constructor
  · exact hf i
  · rintro ⟨hiE, hia, horder⟩
    cases hc : eligibleCanonical E last active x with
    | none =>
      have hn := (canonical_none_iff (publicCoordinate E) last active x).mp hc
      obtain ⟨q, hq⟩ := exists_publicCoordinate E i hiE
      have hz := hn q
      rw [hq, hia] at hz
      contradiction
    | some j =>
      obtain ⟨hjE, hja, hjorder⟩ := hf j hc
      have hi := horder j hjE hja
      have hj := hjorder i hiE hia
      have hji : j = i := by
        cases last <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hi hj
        · exact le_antisymm hj hi
        · exact le_antisymm hi hj
      rw [hji]

/-- Sorted finite eligibility requires no independent ordering or correctness
hypothesis to obtain the exponentially amplified success guarantee. -/
theorem eligibleFinder_correct {n : ℕ} (E : Finset (Fin n)) (last : Bool)
    (active : S → Bool) (t : ℕ) (x : Fin n → S) :
    1 - (1 / 6561 : ℝ) ^ (t + 1) ≤
      (eligibleFinder E last active t).prob x (eligibleCanonical E last active x) :=
  finder_correct (publicCoordinate E) (publicCoordinate_strictMono E).injective last active t x


/-- Inactive eligible addresses produce NONE with certainty even if there are
active physical letters outside eligibility. This is not a physical successor
search, so those noneligible letters are neither deleted nor moved. -/
theorem eligibleFinder_empty {n : ℕ} (E : Finset (Fin n)) (last : Bool)
    (active : S → Bool) (t : ℕ) (x : Fin n → S)
    (hx : ∀ i ∈ E, active (x i) = false) :
    (eligibleFinder E last active t).prob x none = 1 :=
  finder_empty (publicCoordinate E) last active t x
    (fun j => hx _ (publicCoordinate_mem E j))

/-- On an isolated active eligible address, either search direction returns
that actual source with the proved amplified probability. There is no
independent finder-correctness hypothesis to supply for this base case. -/
theorem eligibleFinder_unique {n : ℕ} (E : Finset (Fin n)) (last : Bool)
    (active : S → Bool) (t : ℕ) (x : Fin n → S) (i : Fin n)
    (hi : i ∈ E) (ha : active (x i) = true)
    (hunique : ∀ j ∈ E, active (x j) = true → j = i) :
    1 - (1 / 6561 : ℝ) ^ (t + 1) ≤ (eligibleFinder E last active t).prob x (some i) := by
  have hc : eligibleCanonical E last active x = some i :=
    (eligibleCanonical_some_iff E last active x i).mpr ⟨hi, ha, by
      intro j hj hja
      rw [hunique j hj hja]
      cases last <;> simp⟩
  simpa only [hc] using eligibleFinder_correct E last active t x

/-- Eligible search is bounded by the public base cardinality even when
eligibility is a proper subset. No input-dependent count is used by the finder. -/
theorem eligibleFinder_cost {n : ℕ} (P E : Finset (Fin n)) (hEP : E ⊆ P)
    (last : Bool) (active : S → Bool) (t : ℕ) (x : Fin n → S) :
    (eligibleFinder E last active t).cost x ≤
      (t + 1 : ℕ) * (4718593 * Real.sqrt (P.card : ℝ)) := by
  have h := finder_cost (publicCoordinate E) last active t x
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.sqrt_le_sqrt (by exact_mod_cast Finset.card_le_card hEP)

/-- Symbolic hook--identity alphabet on `width` strands. NONE is identity;
SOME i denotes the hook at positions i+1 and i+2 in one-based coordinates. -/
abbrev HookLetter (width : ℕ) := Option (Fin (width - 1))

/-- The constructed level-zero first/last eligible hook finder. No higher
Jones event, product oracle, or supplied finder is used in its definition. -/
noncomputable def hookFinder {width n k : ℕ} (e : Fin k → Fin n) (last : Bool) (t : ℕ) :
    Preparation (Fin n) (HookLetter width) (Option (Fin n)) :=
  finder e last Option.isSome t

/-- Every returned Jones base-event coordinate is eligible and is a nonidentity
hook, even on erroneous extremal-search histories. -/
theorem hookFinder_verified {width n k : ℕ} (e : Fin k → Fin n) (last : Bool) (t : ℕ)
    (x : Fin n → HookLetter width) (i : Fin n)
    (hi : 0 < (hookFinder e last t).prob x (some i)) :
    (∃ j, e j = i) ∧ x i ≠ none := by
  have h := finder_verified e last Option.isSome t x i hi
  refine ⟨h.1, ?_⟩
  intro hz
  have ha := h.2
  simp [hz] at ha

end MonoidProduct.Jones.BaseFinder
