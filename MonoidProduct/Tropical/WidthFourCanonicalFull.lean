import MonoidProduct.Tropical.WidthFourCanonicalRaw
import MonoidProduct.Tropical.WidthFourCanonicalSemantics
import MonoidProduct.Tropical.WidthFourFullProduct

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Full canonical pure width-four product

Two canonical proper products and one publicly perturbed scalar optimization
recover all canonical positions. Three original-record queries are paid. One
explicit final norm-two output mask discards the extra full-record fields and
returns only the full matrix, canonical proper records, and top raw weights.
-/
namespace MonoidProduct.Tropical.WidthFourCanonical
open QuantumQueryComplexity LocalQuery

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The two complete overlapping canonical proper-product outputs. -/
noncomputable def properCanonicalRecords {n : ℕ} (letter : S → TMat 4)
    (x : Fin n → S) :=
  (WidthThree.canonicalWidthThree (fun a => leadingPrincipal (letter a)) x,
    WidthThree.canonicalWidthThree (fun a => trailingPrincipal (letter a)) x)

/-- Complete canonical output, including the actual matrix, all proper
canonical records, top value/code, decoded original triple, and its raw weights.
Extra fields of the paid original records are discarded by a charged mask. -/
noncomputable def canonicalWidthFour {n : ℕ} (letter : S → TMat 4)
    (x : Fin n → S) :=
  (linProd letter n x, properCanonicalRecords letter x,
    canonicalTripleDescriptor letter x, decodeTriple (n := n) (canonicalTripleDescriptor letter x),
    topRawWeights letter x)

/-- Canonical proper products and the paid top transcript determine the full
canonical output. The original optimum projection supplies the missing entry. -/
theorem canonicalWidthFour_determined {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x y : Fin n → S)
    (h : (properCanonicalRecords letter x, canonicalTopTranscript letter x) =
      (properCanonicalRecords letter y, canonicalTopTranscript letter y)) :
    canonicalWidthFour letter x = canonicalWidthFour letter y := by
  classical
  have hp := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  have hd := congrArg (fun z => z.1.1.1) ht
  have hm : linProd letter n x = linProd letter n y := by
    apply (WidthFourFullProduct.matrix_eq_iff_proper_top _ _).mpr
    constructor
    · exact (productFactor_pureFour_proper hL (m := n) (e := id) Function.injective_id
        (id : (Fin n → S) → Fin n → S)).determines x y hp
    · change linProd letter n x 0 3 = linProd letter n y 0 3
      rw [← tripleDescriptorValue_canonicalTripleDescriptor hL,
        ← tripleDescriptorValue_canonicalTripleDescriptor hL]
      exact congrArg tripleDescriptorValue hd
  have hw : topRawWeights letter x = topRawWeights letter y :=
    congrArg (fun z => (z.1.1.2.map (fun a => letter a 0 1),
      z.1.2.map (fun a => letter a 1 2), z.2.map (fun a => letter a 2 3))) ht
  exact Prod.ext hm (Prod.ext hp (Prod.ext hd (Prod.ext (congrArg decodeTriple hd) hw)))

/-- Universal coefficient including the proper factors, three paid reads,
and one explicitly charged final norm-two output mask. -/
noncomputable def canonicalDualConstant : ℝ :=
  2 * (2 * WidthThree.fullDualConstant + topTranscriptConstant)

/-- The full canonical coefficient is nonnegative. -/
theorem canonicalDualConstant_nonneg : 0 ≤ canonicalDualConstant := by
  unfold canonicalDualConstant
  positivity [WidthThree.fullDualConstant_nonneg, topTranscriptConstant_nonneg]

open Classical in
/-- Unconditional exact clean factors for the full canonical pure width-four
output at every length. No optimizer or witness-recovery premise remains. -/
theorem hasDual_canonicalWidthFour {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) :
    HasDual (canonicalWidthFour (n := n) letter)
      (canonicalDualConstant * Real.sqrt n) := by
  let P := TMat 3 × ((MaxRecord n × MaxRecord n) × WithBot WidthThree.PairScore)
  let : DecidableEq (P × P) := Classical.decEq _
  let : DecidableEq (WithBot TripleKey × Option S) := instDecidableEqProd
  let : DecidableEq ((WithBot TripleKey × Option S) × Option S) := instDecidableEqProd
  let : DecidableEq (((WithBot TripleKey × Option S) × Option S) × Option S) :=
    instDecidableEqProd
  let : DecidableEq ((P × P) × (((WithBot TripleKey × Option S) × Option S) × Option S)) :=
    instDecidableEqProd
  have hp : HasDual (properCanonicalRecords (n := n) letter)
      (2 * WidthThree.fullDualConstant * Real.sqrt n) :=
    HasDual.of_hasDualOn_id
      (productFactor_pureFour_proper hL (m := n) (e := id) Function.injective_id
        (id : (Fin n → S) → Fin n → S)).factor.hasDualOn
  have hj := hasDual_pair hp (hasDual_canonicalTopTranscript hL n)
  have hc : 0 ≤ 2 * WidthThree.fullDualConstant * Real.sqrt n +
      topTranscriptConstant * Real.sqrt n := by
    positivity [WidthThree.fullDualConstant_nonneg, topTranscriptConstant_nonneg]
  have ho := hj.postcomp_of_determined hc (canonicalWidthFour_determined hL)
  convert ho using 1
  unfold canonicalDualConstant
  ring

open Classical in
/-- The full canonical factor stays supported at the original selected physical
addresses. Both vector families vanish outside the selected arena. -/
theorem supported_canonicalWidthFour {I X : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} {e : Fin n → I}
    (he : Function.Injective e) (read : X → I → S) :
    HasSupportedDual read (fun x => canonicalWidthFour letter (fun i => read x (e i)))
      (Set.range e) (canonicalDualConstant * Real.sqrt n) :=
  supported_of_local he read (hasDual_canonicalWidthFour hL n)

open Classical in
/-- Native bounded-error query complexity for the complete canonical pure
width-four product, uniformly over finite alphabets and all lengths. -/
theorem canonicalWidthFour_qQueryOn_upper {X : Type} [Fintype X] [DecidableEq X]
    {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a)) {n : ℕ}
    (read : X → Fin n → S) :
    (qQueryOn read (fun x => canonicalWidthFour letter (read x)) (1 / 3) : ℝ) ≤
      (16384 * canonicalDualConstant) * Real.sqrt n := by
  have h := qQueryOn_third_le_of_hasDualOn_hom
    ((hasDual_canonicalWidthFour hL n).hasDualOn.comap read)
    (mul_nonneg canonicalDualConstant_nonneg (Real.sqrt_nonneg _))
  simpa only [mul_assoc, id_eq] using h

/-- A missing optimum returns the unique missing descriptor, no positions,
and no raw weights. In particular no original record is selected for recovery. -/
theorem canonicalWidthFour_missing {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → S)
    (h : linProd letter n x 0 3 = ⊥) :
    (canonicalWidthFour letter x).2.2.1 = ⊥ ∧
      (canonicalWidthFour letter x).2.2.2.1 = none ∧
      (canonicalWidthFour letter x).2.2.2.2 = (none, none, none) := by
  have hd := (canonicalTripleDescriptor_eq_bot_iff_top hL x).mpr h
  simp [canonicalWidthFour, topRawWeights, canonicalTopTranscript, hd,
    tripleAddress, decodeTriple_bot]

/-- Every nonmissing full output returns an actual strictly ordered original
triple, all three authentic raw weights, the optimal sum, and the earliest
lexicographic triple among all triples with that sum. -/
theorem canonicalWidthFour_top_spec {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → S)
    (hne : linProd letter n x 0 3 ≠ ⊥) :
    ∃ p : TriplePositions n, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
      (canonicalWidthFour letter x).2.2.2.1 = some p ∧
      (canonicalWidthFour letter x).2.2.2.2 =
        (some (letter (x p.1) 0 1), some (letter (x p.2.1) 1 2),
          some (letter (x p.2.2) 2 3)) ∧
      letter (x p.1) 0 1 + letter (x p.2.1) 1 2 + letter (x p.2.2) 2 3 =
        (canonicalWidthFour letter x).1 0 3 ∧
      ∀ q : TriplePositions n, tripleCandidate letter x q = linProd letter n x 0 3 →
        ¬ (q.1 < p.1 ∨ (q.1 = p.1 ∧
          (q.2.1 < p.2.1 ∨ (q.2.1 = p.2.1 ∧ q.2.2 < p.2.2)))) := by
  have hd : canonicalTripleDescriptor letter x ≠ ⊥ :=
    fun h => hne ((canonicalTripleDescriptor_eq_bot_iff_top hL x).mp h)
  obtain ⟨p, hij, hjk, hv, hp, hmin⟩ := canonicalTripleDescriptor_spec hL x hd
  cases he : linProd letter n x 0 3 using WithBot.recBotCoe with
  | bot => exact False.elim (hne he)
  | coe v =>
    have hkey : canonicalTripleDescriptor letter x = keyedValue (v : Trop) (tripleCode p) := by
      simpa only [he] using hp
    refine ⟨p, hij, hjk, ?_, topRawWeights_of_descriptor letter x v p hkey, hv, ?_⟩
    · exact (congrArg decodeTriple hkey).trans (decodeTriple_keyedValue v p)
    · intro q hq
      rw [← FiniteTiePerturbation.radixTripleCode_lt_iff]
      exact not_lt.mpr (hmin q (by simpa only [he] using hq))

/-- Inputs shorter than three positions return the canonical missing top label,
no triple, and no raw weights. Proper canonical products remain available. -/
theorem canonicalWidthFour_short {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → S) (hn : n < 3) :
    (canonicalWidthFour letter x).2.2.1 = ⊥ ∧
      (canonicalWidthFour letter x).2.2.2.1 = none ∧
      (canonicalWidthFour letter x).2.2.2.2 = (none, none, none) :=
  canonicalWidthFour_missing hL x ((canonicalTripleDescriptor_eq_bot_iff_top hL x).mp
    (canonicalTripleDescriptor_short hL x hn))

end MonoidProduct.Tropical.WidthFourCanonical
