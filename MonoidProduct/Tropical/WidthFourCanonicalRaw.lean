import MonoidProduct.Tropical.WidthFourCanonicalDecode

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Paid raw records at canonical width-four positions

The optimum's public code uniquely selects its three original addresses.
Three adaptive original-record queries recover their raw contents. All three
records are retained, avoiding an uncharged projection of the query history.
-/
namespace MonoidProduct.Tropical.WidthFourCanonical
open QuantumQueryComplexity LocalQuery FiniteTiePerturbation

noncomputable local instance : DecidableEq TripleKey :=
  @instDecidableEqLex (ℝ × ℤ) (@instDecidableEqProd ℝ ℤ Real.decidableEq Int.instDecidableEq)

open Classical in
/-- Decode the unique triple with the descriptor's negative radix code.
Bottom and malformed public codes select no query. -/
noncomputable def decodeTriple {n : ℕ} (r : WithBot TripleKey) : Option (TriplePositions n) :=
  r.bind fun z =>
    if h : ∃ p : TriplePositions n, -(tripleCode p : ℤ) = (ofLex z).2 then
      some h.choose else none

/-- A genuine finite descriptor decodes to exactly its three original positions. -/
theorem decodeTriple_keyedValue {n : ℕ} (v : ℝ) (p : TriplePositions n) :
    decodeTriple (keyedValue (v : Trop) (tripleCode p)) = some p := by
  have hex : ∃ q : TriplePositions n, -(tripleCode q : ℤ) = -(tripleCode p : ℤ) := ⟨p, rfl⟩
  change (if h : ∃ q : TriplePositions n, -(tripleCode q : ℤ) = -(tripleCode p : ℤ)
    then some h.choose else none) = some p
  rw [dite_eq_left hex]
  congr 1
  have he : tripleCode hex.choose = tripleCode p := by
    have hh := hex.choose_spec
    omega
  have hh := (radixTripleCode_injective _ _ _ _ _ _).mp he
  exact Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2)

/-- Missing optimum descriptors select no original addresses. -/
theorem decodeTriple_bot (n : ℕ) : decodeTriple (n := n) ⊥ = none := rfl

/-- Select one of the three decoded original addresses. -/
noncomputable def tripleAddress {n : ℕ} (r : Fin 3) (d : WithBot TripleKey) : Option (Fin n) :=
  (decodeTriple d).map fun p => if r = 0 then p.1 else if r = 1 then p.2.1 else p.2.2

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The complete paid top transcript: canonical value/code and three original
full records, in transition order. The records may contain other fields too. -/
noncomputable def canonicalTopTranscript {n : ℕ} (letter : S → TMat 4)
    (x : Fin n → S) : ((WithBot TripleKey × Option S) × Option S) × Option S :=
  (((canonicalTripleDescriptor letter x,
      (tripleAddress 0 (canonicalTripleDescriptor letter x)).map x),
      (tripleAddress 1 (canonicalTripleDescriptor letter x)).map x),
      (tripleAddress 2 (canonicalTripleDescriptor letter x)).map x)

/-- Canonical descriptor recovery is a literal projection of the paid output. -/
theorem canonicalTopTranscript_descriptor {n : ℕ} (letter : S → TMat 4)
    (x : Fin n → S) :
    (canonicalTopTranscript letter x).1.1.1 = canonicalTripleDescriptor letter x := rfl

/-- Three genuinely paid adaptive full-record reads extend the canonical
scalar descriptor. Its finite range is only an encoding, with identical kernel. -/
theorem hasDual_canonicalTopTranscript_add {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) :
    HasDual (canonicalTopTranscript (n := n) letter)
      (WidthFourScalar.scalarDualConstant * Real.sqrt n + 3) := by
  let D : Type := Set.range (canonicalTripleDescriptor (n := n) letter)
  let : Fintype D := Fintype.ofFinite D
  let label : (Fin n → S) → D := fun x => ⟨canonicalTripleDescriptor letter x, x, rfl⟩
  have hd : HasDual label (WidthFourScalar.scalarDualConstant * Real.sqrt n) :=
    (hasDual_canonicalTripleDescriptor hL n).ofKer fun _ _ =>
      ⟨Subtype.ext, fun h => congrArg Subtype.val h⟩
  have h := hasDualOn_tripleReadTranscript hd.hasDualOn
    (fun r z => tripleAddress r z.val)
  obtain ⟨K, hK, Q, hQ⟩ := h
  let P : DualPair K (canonicalTopTranscript (n := n) letter) :=
    { u := Q.u
      v := Q.v
      constraint := fun x y => by
        simpa only [tripleReadTranscript, selectedRead, canonicalTopTranscript, label, D,
          Prod.mk.injEq, Subtype.ext_iff, id_eq] using Q.constraint x y }
  exact ⟨K, hK, P, hQ⟩

/-- A uniform square-root coefficient for the complete paid top transcript. -/
noncomputable def topTranscriptConstant : ℝ := WidthFourScalar.scalarDualConstant + 3

/-- The top-transcript coefficient is nonnegative. -/
theorem topTranscriptConstant_nonneg : 0 ≤ topTranscriptConstant := by
  unfold topTranscriptConstant
  linarith [WidthFourScalar.scalarDualConstant_nonneg]

/-- The three reads fit a homogeneous square-root envelope at positive lengths;
the empty word is constant and has clean cost zero. -/
theorem hasDual_canonicalTopTranscript {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) :
    HasDual (canonicalTopTranscript (n := n) letter)
      (topTranscriptConstant * Real.sqrt n) := by
  by_cases hn : n = 0
  · subst n
    simpa using (hasDual_const (f := canonicalTopTranscript (n := 0) letter)
      (fun x y => congrArg _ (Subsingleton.elim x y)))
  · apply (hasDual_canonicalTopTranscript_add hL n).mono
    have hsq : 1 ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
    unfold topTranscriptConstant
    nlinarith

/-- Returned raw weights are evaluated from the paid original records, not
inferred from a scalar objective or obtained by additional uncharged queries. -/
noncomputable def topRawWeights {n : ℕ} (letter : S → TMat 4)
    (x : Fin n → S) : Option Trop × Option Trop × Option Trop :=
  ((canonicalTopTranscript letter x).1.1.2.map (fun a => letter a 0 1),
    (canonicalTopTranscript letter x).1.2.map (fun a => letter a 1 2),
    (canonicalTopTranscript letter x).2.map (fun a => letter a 2 3))

/-- A genuine finite descriptor selects precisely the original raw weights. -/
theorem topRawWeights_of_descriptor {n : ℕ} (letter : S → TMat 4)
    (x : Fin n → S) (v : ℝ) (p : TriplePositions n)
    (h : canonicalTripleDescriptor letter x = keyedValue (v : Trop) (tripleCode p)) :
    topRawWeights letter x =
      (some (letter (x p.1) 0 1), some (letter (x p.2.1) 1 2),
        some (letter (x p.2.2) 2 3)) := by
  simp [topRawWeights, canonicalTopTranscript, h, tripleAddress, decodeTriple_keyedValue]

end MonoidProduct.Tropical.WidthFourCanonical
