import MonoidProduct.Tropical.FiniteTiePerturbation
import MonoidProduct.Tropical.WidthFourPathCodes
import MonoidProduct.Tropical.WidthFourScalarAllLengths
import MonoidProduct.Tropical.WidthFourCanonical

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Finite-alphabet canonical width-four descriptors

A single positive public perturbation preserves every original value comparison
and breaks ties by the radix code of the original positions.
-/
namespace MonoidProduct.Tropical.WidthFourCanonical
open QuantumQueryComplexity FiniteTiePerturbation

/-- Value-first key, with smaller position codes preferred on ties. -/
abbrev TripleKey := ℝ ×ₗ ℤ

/-- Encode a possibly missing value with its negative positional code. -/
noncomputable def keyedValue (v : Trop) (c : ℕ) : WithBot TripleKey :=
  v.map (fun a => toLex (a, -(c : ℤ)))

/-- Apply a real perturbation to a possibly missing value. -/
noncomputable def penalizedValue (δ : ℝ) (v : Trop) (c : ℕ) : Trop :=
  v.map (fun a => score δ a c)

/-- A public gap scale makes the tropical perturbation preserve all comparisons
between value/code keys, including bottom. -/
theorem keyedValue_le_iff {T : Type} (value : T → Trop) (code : T → ℕ)
    {M : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ a b, (value a).unbotD 0 < (value b).unbotD 0 →
      δ * M < (value b).unbotD 0 - (value a).unbotD 0)
    (hb : ∀ a, code a ≤ M) (a b : T) :
    keyedValue (value a) (code a) ≤ keyedValue (value b) (code b) ↔
      penalizedValue δ (value a) (code a) ≤ penalizedValue δ (value b) (code b) := by
  have hlt := score_lt_iff hδ hgap (a := b) (b := a) (hb b) (hb a)
  cases ha : value a using WithBot.recBotCoe with
  | bot => simp [keyedValue, penalizedValue]
  | coe u =>
    cases hc : value b using WithBot.recBotCoe with
    | bot => simp [keyedValue, penalizedValue]
    | coe v =>
      simp only [ha, hc, WithBot.unbotD_coe] at hlt
      simp only [keyedValue, penalizedValue, WithBot.map_coe,
        WithBot.coe_le_coe]
      rw [← not_lt, ← not_lt, Prod.Lex.toLex_lt_toLex, hlt]
      simp only [neg_lt_neg_iff, Nat.cast_lt]

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The three original query positions, before requiring strict order. -/
abbrev TriplePositions (n : ℕ) := Fin n × Fin n × Fin n

/-- Original strict triple candidate value; invalid triples are missing. -/
noncomputable def tripleCandidate {n : ℕ} (letter : S → TMat 4)
    (x : Fin n → S) (p : TriplePositions n) : Trop :=
  if p.1 < p.2.1 ∧ p.2.1 < p.2.2 then
    letter (x p.1) 0 1 + letter (x p.2.1) 1 2 + letter (x p.2.2) 2 3 else ⊥

/-- Public code of a triple of original positions. -/
def tripleCode {n : ℕ} (p : TriplePositions n) : ℕ :=
  radixTripleCode n p.1 p.2.1 p.2.2

/-- Canonical top descriptor: original optimum followed by the negative radix
code of its lexicographically earliest strictly ordered attaining triple. -/
noncomputable def canonicalTripleDescriptor {n : ℕ} (letter : S → TMat 4)
    (x : Fin n → S) : WithBot TripleKey :=
  Finset.univ.sup fun p => keyedValue (tripleCandidate letter x p) (tripleCode p)

/-- All input/candidate pairs form a finite public alphabet. The perturbation
scale is chosen once from it, independently of the unknown input. -/
noncomputable def tripleScale (letter : S → TMat 4) (n : ℕ) : ℝ :=
  (exists_gap_scale (fun z : (Fin n → S) × TriplePositions n =>
    (tripleCandidate letter z.1 z.2).unbotD 0) ((n+1)^3)).choose

/-- The chosen public scale is positive. -/
theorem tripleScale_pos (letter : S → TMat 4) (n : ℕ) : 0 < tripleScale letter n :=
  (exists_gap_scale (fun z : (Fin n → S) × TriplePositions n =>
    (tripleCandidate letter z.1 z.2).unbotD 0) ((n+1)^3)).choose_spec.1

/-- The chosen public scale is smaller than every relevant positive gap. -/
theorem tripleScale_gap (letter : S → TMat 4) (n : ℕ)
    (a b : (Fin n → S) × TriplePositions n)
    (h : (tripleCandidate letter a.1 a.2).unbotD 0 <
      (tripleCandidate letter b.1 b.2).unbotD 0) :
    tripleScale letter n * (((n+1)^3 : ℕ) : ℝ) <
      (tripleCandidate letter b.1 b.2).unbotD 0 -
      (tripleCandidate letter a.1 a.2).unbotD 0 :=
  (exists_gap_scale (fun z : (Fin n → S) × TriplePositions n =>
    (tripleCandidate letter z.1 z.2).unbotD 0) ((n+1)^3)).choose_spec.2 a b h

/-- The concrete position-tagged pure letter used for the scalar call. -/
noncomputable def taggedLetter (letter : S → TMat 4) (n : ℕ)
    (z : Fin n × S) : TMat 4 :=
  widthFourPerturbedLetter (tripleScale letter n) n z.1.val (letter z.2)

/-- Positional perturbations preserve the hypotheses of the scalar theorem. -/
theorem taggedLetter_pure {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (n : ℕ) (z : Fin n × S) : IsPure (taggedLetter letter n z) :=
  widthFourPerturbedLetter_pure _ _ _ (hL z.2)

/-- Each actual perturbed candidate is exactly the finite-alphabet code penalty
of its original candidate, with invalid and missing triples still bottom. -/
theorem tripleCandidate_tagged {n : ℕ} (letter : S → TMat 4)
    (x : Fin n → S) (p : TriplePositions n) :
    tripleCandidate (taggedLetter letter n) (fun i => (i, x i)) p =
      penalizedValue (tripleScale letter n) (tripleCandidate letter x p) (tripleCode p) := by
  unfold tripleCandidate
  split_ifs with hp
  · cases ha : letter (x p.1) 0 1 using WithBot.recBotCoe <;>
      cases hb : letter (x p.2.1) 1 2 using WithBot.recBotCoe <;>
      cases hc : letter (x p.2.2) 2 3 using WithBot.recBotCoe <;>
      norm_num [taggedLetter, widthFourPerturbedLetter, penalizedValue, ha, hb, hc,
        score, tripleCode, radixTripleCode, ← WithBot.coe_add]
    ring
  · rfl

/-- The strict triple supremum is the actual pure top product entry. -/
theorem sup_tripleCandidate {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    {n : ℕ} (x : Fin n → S) :
    Finset.univ.sup (tripleCandidate letter x) = linProd letter n x 0 3 := by
  rw [linProd_pure_widthFour_top_eq hL]
  apply le_antisymm
  · apply Finset.sup_le
    intro p _
    unfold tripleCandidate
    split_ifs with hp
    · exact le_widthFourTripleValue (fun i => letter (x i) 0 1)
        (fun j => letter (x j) 1 2) (fun k => letter (x k) 2 3) hp.1 hp.2
    · exact bot_le
  · apply widthFourTripleValue_le
    intro i j k hij hjk
    simpa only [tripleCandidate, hij, hjk, and_self, ite_true] using
      (Finset.le_sup (f := tripleCandidate letter x) (Finset.mem_univ (i, j, k)))

/-- Public perturbation preserves the entire equality kernel of the canonical
value-and-position descriptor, with no output projection charge. -/
theorem canonicalTripleDescriptor_eq_iff {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x y : Fin n → S) :
    canonicalTripleDescriptor letter x = canonicalTripleDescriptor letter y ↔
      linProd (taggedLetter letter n) n (fun i => (i, x i)) 0 3 =
        linProd (taggedLetter letter n) n (fun i => (i, y i)) 0 3 := by
  classical
  by_cases hn : n = 0
  · subst n
    have hxy : x = y := Subsingleton.elim _ _
    simp [hxy]
  · have : NeZero n := ⟨hn⟩
    rw [← sup_tripleCandidate (taggedLetter_pure hL n),
      ← sup_tripleCandidate (taggedLetter_pure hL n)]
    unfold canonicalTripleDescriptor
    apply sup_eq_iff_of_pairwise_order
      (fun x p => keyedValue (tripleCandidate letter x p) (tripleCode p))
      (fun x p => tripleCandidate (taggedLetter letter n) (fun i => (i, x i)) p) _ x y
    intro x y p q
    rw [tripleCandidate_tagged, tripleCandidate_tagged]
    exact keyedValue_le_iff
      (fun z : (Fin n → S) × TriplePositions n => tripleCandidate letter z.1 z.2)
      (fun z => tripleCode z.2) (tripleScale_pos letter n) (tripleScale_gap letter n)
      (fun z => (radixTripleCode_lt z.2.1 z.2.2.1 z.2.2.2).le) (x, p) (y, q)

/-- An unconditional clean factor for the actual canonical top value and earliest
position code. The call uses a finite position-tagged alphabet and then returns
to the original physical oracle, without a free history projection. -/
theorem hasDual_canonicalTripleDescriptor {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) :
    HasDual (canonicalTripleDescriptor (n := n) letter)
      (WidthFourScalar.scalarDualConstant * Real.sqrt n) := by
  classical
  have h := hasDual_tagged_restrict (WidthFourScalar.scalar_hasDual (taggedLetter_pure hL n) n)
  exact h.ofKer fun x y => (canonicalTripleDescriptor_eq_iff hL x y).symm

end MonoidProduct.Tropical.WidthFourCanonical
