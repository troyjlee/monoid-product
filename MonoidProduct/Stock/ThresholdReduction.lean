import MonoidProduct.Stock.ColoredDefs
import QuantumQueryComplexity.HasDual

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact stock-threshold reduction to colored inversion

Each price contributes a red shifted record followed by a blue unshifted
record. The same-date false positive is ruled out by a nonnegative threshold.
Known coordinate-dependent price maps are permitted, including lexicographic
tie-breaking perturbations. The physical-query transfer uses shared-input
composition and does not pretend that a reversible virtual query is free.
-/

namespace MonoidProduct.Stock.ThresholdReduction
open MonoidProduct.ColoredInversion QuantumQueryComplexity

variable {P : Type} [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]
variable {n : ℕ}

/-- The original date belonging to one of its two consecutive virtual records. -/
def recordDate (k : Fin (2 * n)) : Fin n := ⟨k.val / 2, by have := k.isLt; omega⟩

/-- Physical virtual-record position for a date and color: red first, blue second. -/
def recordSlot (i : Fin n) (blue : Bool) : Fin (2 * n) :=
  ⟨2 * i.val + if blue then 1 else 0, by have := i.isLt; cases blue <;> simp <;> omega⟩

@[simp] theorem recordDate_slot (i : Fin n) (b : Bool) : recordDate (recordSlot i b) = i := by
  apply Fin.ext
  cases b <;> simp [recordDate, recordSlot]
  omega

/-- Full-value virtual record for a chronological price array. -/
def thresholdWord (τ : P) (x : Fin n → P) : CWord (2 * n) P := fun k =>
  if k.val % 2 = 0 then .red (x (recordDate k) + τ) else .blue (x (recordDate k))

@[simp] theorem thresholdWord_redSlot (τ : P) (x : Fin n → P) (i : Fin n) :
    thresholdWord τ x (recordSlot i false) = .red (x i + τ) := by
  simp [thresholdWord, recordSlot, recordDate]

@[simp] theorem thresholdWord_blueSlot (τ : P) (x : Fin n → P) (i : Fin n) :
    thresholdWord τ x (recordSlot i true) = .blue (x i) := by
  simp only [thresholdWord, recordDate_slot]
  have hm : (recordSlot i true).val % 2 ≠ 0 := by simp [recordSlot]
  simp [hm]

/-- Every virtual colored inversion comes from strictly increasing original dates;
nonnegative thresholds eliminate the same-date red-blue pair. -/
theorem threshold_witness_iff (τ : P) (hτ : 0 ≤ τ) (x : Fin n → P) :
    (∃ a b, IsWitness (thresholdWord τ x) a b) ↔
      ∃ i j : Fin n, i < j ∧ τ < x j - x i := by
  constructor
  · rintro ⟨a, b, hab, u, v, ha, hb, huv⟩
    have ha0 : a.val % 2 = 0 := by
      by_contra h
      simp [thresholdWord, h] at ha
    have hb0 : b.val % 2 ≠ 0 := by
      intro h
      simp [thresholdWord, h] at hb
    have hu : x (recordDate a) + τ = u := by simpa [thresholdWord, ha0] using ha
    have hv : x (recordDate b) = v := by simpa [thresholdWord, hb0] using hb
    have hle : recordDate a ≤ recordDate b := by
      change a.val / 2 ≤ b.val / 2
      exact Nat.div_le_div_right (Nat.le_of_lt hab)
    have hne : recordDate a ≠ recordDate b := by
      intro h
      have ht : x (recordDate a) ≤ x (recordDate a) + τ := le_add_of_nonneg_right hτ
      rw [h] at ht hu
      rw [← hu, ← hv] at huv
      exact (not_lt_of_ge ht) huv
    refine ⟨recordDate a, recordDate b, lt_of_le_of_ne hle hne, ?_⟩
    rw [← hu, ← hv] at huv
    exact (lt_sub_iff_add_lt).mpr (by simpa [add_comm] using huv)
  · rintro ⟨i, j, hij, hgain⟩
    refine ⟨recordSlot i false, recordSlot j true, ?_, x i + τ, x j,
      thresholdWord_redSlot τ x i, thresholdWord_blueSlot τ x j, ?_⟩
    · change 2 * i.val + 0 < 2 * j.val + 1
      change i.val < j.val at hij
      omega
    · simpa [add_comm] using (lt_sub_iff_add_lt).mp hgain

/-- Exact Boolean equivalence for a nonnegative stock threshold. -/
theorem cip_threshold_eq (τ : P) (hτ : 0 ≤ τ) (x : Fin n → P) :
    CIP (2 * n) (thresholdWord τ x) =
      decide (∃ i j : Fin n, i < j ∧ τ < x j - x i) := by
  classical
  simp only [CIP, threshold_witness_iff τ hτ x]

/-- Each fixed virtual record is a known function of one physical price. -/
theorem virtual_record_hasDual {σ : Type} [Fintype σ] [DecidableEq σ]
    (value : Fin n → σ → P) (τ : P) (k : Fin (2 * n)) :
    HasDual (fun x : Fin n → σ => thresholdWord τ (fun i => value i (x i)) k) 2 := by
  exact hasDual_ofCoord (recordDate k) (fun s =>
    if k.val % 2 = 0 then CRecord.red (value (recordDate k) s + τ)
    else CRecord.blue (value (recordDate k) s))

/-- Shared-input composition charges each virtual record its physical query
cost, even though two consecutive virtual records depend on the same price. -/
theorem threshold_hasDual_of_cip [Fintype P] {σ : Type} [Fintype σ] [DecidableEq σ]
    (value : Fin n → σ → P) (τ : P) (hτ : 0 ≤ τ) {c : ℝ}
    (hcip : HasDual (CIP (2 * n) (V := P)) c) :
    HasDual (fun x : Fin n → σ =>
      decide (∃ i j : Fin n, i < j ∧ τ < value j (x j) - value i (x i))) (2 * c) := by
  have h := (hcip.weighted_const (c₀ := 2) (by norm_num)).composeShared
    (fun _ => by norm_num) (virtual_record_hasDual value τ)
  apply h.ofEq
  intro x
  exact cip_threshold_eq τ hτ (fun i => value i (x i))

/-- Mapping a full record through an order embedding preserves its color. -/
def mapRecord {V W : Type} (e : V → W) : CRecord V → CRecord W
  | .idle => .idle
  | .red v => .red (e v)
  | .blue v => .blue (e v)

/-- Chronological witnesses are invariant under an order embedding of values. -/
theorem witness_map {V W : Type} [LinearOrder V] [LinearOrder W]
    (e : V ↪o W) (x : CWord n V) (i j : Fin n) :
    IsWitness (fun k => mapRecord e (x k)) i j ↔ IsWitness x i j := by
  unfold IsWitness
  cases hi : x i <;> cases hj : x j <;> simp [hi, hj, mapRecord]

/-- Colored inversion depends only on order, not the numerical value encoding. -/
theorem cip_map {V W : Type} [LinearOrder V] [LinearOrder W]
    (e : V ↪o W) (x : CWord n V) :
    CIP n (fun k => mapRecord e (x k)) = CIP n x := by
  classical
  simp only [CIP, witness_map]

/-- Value of one virtual record, before its color is attached. -/
def virtualValue {σ : Type} (value : Fin n → σ → P) (τ : P)
    (k : Fin (2 * n)) (a : σ) : P :=
  if k.val % 2 = 0 then value (recordDate k) a + τ else value (recordDate k) a

/-- The finite set of every possible value of every virtual record. -/
def valueAlphabet {σ : Type} [Fintype σ] (value : Fin n → σ → P) (τ : P) : Finset P :=
  Finset.univ.image (fun ka : Fin (2 * n) × σ => virtualValue value τ ka.1 ka.2)

/-- Every virtual value belongs to the finite alphabet fixed before querying. -/
theorem virtualValue_mem {σ : Type} [Fintype σ] (value : Fin n → σ → P) (τ : P)
    (k : Fin (2 * n)) (a : σ) : virtualValue value τ k a ∈ valueAlphabet value τ := by
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (k, a))

/-- A virtual record with its value represented in a genuine finite alphabet. -/
def encodedRecord {σ : Type} [Fintype σ] (value : Fin n → σ → P) (τ : P)
    (k : Fin (2 * n)) (a : σ) : CRecord {p // p ∈ valueAlphabet value τ} :=
  let v := (⟨virtualValue value τ k a, virtualValue_mem value τ k a⟩ :
    {p // p ∈ valueAlphabet value τ})
  if k.val % 2 = 0 then .red v else .blue v

/-- Erasing the finite-alphabet wrapper recovers the exact numerical virtual record. -/
theorem map_encodedRecord {σ : Type} [Fintype σ] (value : Fin n → σ → P) (τ : P)
    (x : Fin n → σ) (k : Fin (2 * n)) :
    mapRecord Subtype.val (encodedRecord value τ k (x (recordDate k))) =
      thresholdWord τ (fun i => value i (x i)) k := by
  by_cases hk : k.val % 2 = 0 <;>
    simp [encodedRecord, virtualValue, mapRecord, thresholdWord, hk]

/-- A uniform finite-alphabet CIP dual bound suffices for every numerical
threshold, with arbitrary precision and known coordinate-dependent encodings. -/
theorem threshold_hasDual_of_finite_cip {σ : Type} [Fintype σ] [DecidableEq σ]
    (value : Fin n → σ → P) (τ : P) (hτ : 0 ≤ τ) {c : ℝ}
    (hcip : HasDual (CIP (2 * n) (V := {p // p ∈ valueAlphabet value τ})) c) :
    HasDual (fun x : Fin n → σ =>
      decide (∃ i j : Fin n, i < j ∧ τ < value j (x j) - value i (x i))) (2 * c) := by
  let e : {p // p ∈ valueAlphabet value τ} ↪o P := OrderEmbedding.subtype _
  have hlocal (k : Fin (2 * n)) :
      HasDual (fun x : Fin n → σ => encodedRecord value τ k (x (recordDate k))) 2 :=
    hasDual_ofCoord (recordDate k) (encodedRecord value τ k)
  have h := (hcip.weighted_const (c₀ := 2) (by norm_num)).composeShared
    (fun _ => by norm_num) hlocal
  apply h.ofEq
  intro x
  change CIP (2 * n) (fun k => encodedRecord value τ k (x (recordDate k))) = _
  rw [← cip_map e]
  have he : (fun k => mapRecord e (encodedRecord value τ k (x (recordDate k)))) =
      thresholdWord τ (fun i => value i (x i)) := by
    funext k
    exact map_encodedRecord value τ x k
  rw [he]
  exact cip_threshold_eq τ hτ (fun i => value i (x i))

end MonoidProduct.Stock.ThresholdReduction
