import MonoidProduct.Tropical.GenericCanonical
import MonoidProduct.Tropical.PureTransitionProduct

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Arbitrary-width canonical paths from actual perturbed scalar factors

The only analytic hypothesis is a clean factor for the actual top entry on the
finite position-tagged perturbed alphabet. The canonical positions and raw
records are derived, never supplied by a witness oracle.
-/
namespace MonoidProduct.Tropical.GenericCanonicalPath
open QuantumQueryComplexity GenericCanonical PureTransitionCodes

variable {S : Type} [Fintype S] [DecidableEq S] {k n : ℕ}

/-- A strict original-position candidate; invalid tuples are missing. -/
noncomputable def candidate (letter : S → TMat (k + 1))
    (x : Fin n → S) (p : Positions k n) : Trop :=
  if StrictMono p then weight (fun r i => letter (x i) r.castSucc r.succ) p else ⊥

/-- The original optimum and the negative radix code of its earliest tuple. -/
noncomputable def canonical (letter : S → TMat (k + 1)) (x : Fin n → S) :
    WithBot CandidateKey := descriptor (candidate letter) radixCode x

/-- The finite public perturbation scale covers every input and candidate. -/
noncomputable def scale (letter : S → TMat (k + 1)) (n : ℕ) : ℝ :=
  publicScale (candidate (n := n) letter) ((n + 1)^k)

/-- The total finite tagged alphabet, including dishonest tags off the promise. -/
noncomputable def taggedLetter (letter : S → TMat (k + 1)) (n : ℕ)
    (z : Fin n × S) : TMat (k + 1) :=
  perturbedLetter (scale letter n) n z.1.val (letter z.2)

/-- Every tagged letter is pure, even away from honestly tagged words. -/
theorem taggedLetter_pure {letter : S → TMat (k + 1)}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) (z : Fin n × S) :
    IsPure (taggedLetter letter n z) := perturbedLetter_pure _ _ _ (hL z.2)

/-- Perturbing each adjacent field adds exactly the original tuple's radix
penalty. This includes missing entries and the empty transition tuple. -/
theorem candidate_tagged (letter : S → TMat (k + 1)) (x : Fin n → S)
    (p : Positions k n) :
    candidate (taggedLetter letter n) (fun i => (i, x i)) p =
      penalizedValue (scale letter n) (candidate letter x p) (radixCode p) := by
  unfold candidate
  split_ifs with hp
  · change (∑ r, perturbedLetter (scale letter n) n (p r).val
        (letter (x (p r))) r.castSucc r.succ) = _
    rw [perturbedLetter_weight_all (scale letter n) (fun i => letter (x i)) p]
    cases he : weight (fun r i => letter (x i) r.castSucc r.succ) p
      using WithBot.recBotCoe with
    | bot => simp [penalizedValue]
    | coe a => simp [penalizedValue, FiniteTiePerturbation.score, ← WithBot.coe_add, sub_eq_add_neg]
  · rfl

/-- The perturbed maximum is the actual extreme product entry on honestly
position-tagged inputs, at every length and every number of transitions. -/
theorem perturbedMaximum_eq_top {letter : S → TMat (k + 1)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin n → S) :
    perturbedMaximum (candidate letter) radixCode ((n + 1)^k) x =
      linProd (taggedLetter letter n) n (fun i => (i, x i)) 0 (Fin.last k) := by
  rw [linProd_pure_top_eq (taggedLetter_pure hL n)]
  unfold perturbedMaximum value
  apply Finset.sup_congr rfl
  intro p _
  exact (candidate_tagged letter x p).symm

/-- Equality of original canonical descriptors is exactly equality of actual
perturbed top entries, without projecting away any history. -/
theorem canonical_eq_iff {letter : S → TMat (k + 1)}
    (hL : ∀ a, IsPure (letter a)) (x y : Fin n → S) :
    canonical letter x = canonical letter y ↔
      linProd (taggedLetter letter n) n (fun i => (i, x i)) 0 (Fin.last k) =
      linProd (taggedLetter letter n) n (fun i => (i, y i)) 0 (Fin.last k) := by
  rw [← perturbedMaximum_eq_top hL x, ← perturbedMaximum_eq_top hL y]
  exact descriptor_eq_iff (candidate letter) radixCode ((n + 1)^k)
    (fun p => (radixCode_lt p).le) x y

/-- An actual scalar factor over the whole tagged alphabet gives the canonical
original-position descriptor at unchanged cost. This is a conditional transport,
not an arbitrary-width construction of that scalar factor. -/
theorem hasDual_canonical {letter : S → TMat (k + 1)}
    (hL : ∀ a, IsPure (letter a)) {C : ℝ}
    (h : HasDual (fun x : Fin n → Fin n × S =>
      linProd (taggedLetter letter n) n x 0 (Fin.last k)) C) :
    HasDual (canonical (n := n) letter) C := by
  classical
  exact (hasDual_tagged_restrict h).ofKer fun x y => (canonical_eq_iff hL x y).symm

/-- Decode one of the original transition positions, with no query when absent. -/
noncomputable def address (r : Fin k) (d : WithBot CandidateKey) : Option (Fin n) :=
  (decode (radixCode (n := n) (k := k)) d).map fun p => p r

/-- The canonical descriptor paired with every paid original full record. -/
noncomputable def transcript (letter : S → TMat (k + 1)) (x : Fin n → S) :
    WithBot CandidateKey × (Fin k → Option S) :=
  readTranscript id (canonical letter) address x

/-- Recovering all original records adds exactly the stated upper bound of k
reads. No clean output-projection lemma is used. -/
theorem hasDual_transcript {letter : S → TMat (k + 1)}
    (hL : ∀ a, IsPure (letter a)) {C : ℝ}
    (h : HasDual (fun x : Fin n → Fin n × S =>
      linProd (taggedLetter letter n) n x 0 (Fin.last k)) C) :
    HasDual (transcript (n := n) letter) (C + k) := by
  classical
  exact HasDual.of_hasDualOn_id
    (hasDualOn_readTranscript_of_finite_range (hasDual_canonical hL h).hasDualOn address)

/-- The empty input has a constant complete transcript and needs no queries,
even when the nominal number of transition positions is positive. -/
theorem hasDual_transcript_empty (letter : S → TMat (k + 1)) :
    HasDual (transcript (n := 0) letter) 0 := by
  classical
  exact hasDual_const (fun x y => congrArg _ (Subsingleton.elim x y))

/-- A scalar square-root bound yields the complete paid transcript with the
coefficient increased by k. The zero-length branch uses zero queries directly. -/
theorem hasDual_transcript_sqrt {letter : S → TMat (k + 1)}
    (hL : ∀ a, IsPure (letter a)) (C : ℝ)
    (h : HasDual (fun x : Fin n → Fin n × S =>
      linProd (taggedLetter letter n) n x 0 (Fin.last k)) (C * Real.sqrt n)) :
    HasDual (transcript (n := n) letter) ((C + k) * Real.sqrt n) := by
  by_cases hn : n = 0
  · subst n
    simpa using hasDual_transcript_empty letter
  · apply (hasDual_transcript hL h).mono
    have hs : 1 ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- A genuine finite descriptor selects the actual original full records at
its unique radix-decoded positions, not values inferred from the objective. -/
theorem transcript_records {letter : S → TMat (k + 1)} (x : Fin n → S)
    (v : ℝ) (p : Positions k n)
    (h : canonical letter x = keyedValue (v : Trop) (radixCode p)) :
    (transcript letter x).2 = fun r => some (x (p r)) := by
  funext r
  simp [transcript, readTranscript, LocalQuery.selectedRead, h, address,
    decode_keyedValue radixCode radixCode_injective]

/-- A nonmissing canonical descriptor decodes to a strict tuple attaining the
original maximum, with minimum radix code among all attaining strict tuples. -/
theorem canonical_attaining (letter : S → TMat (k + 1)) (x : Fin n → S)
    (h : canonical letter x ≠ ⊥) :
    ∃ p : Positions k n, ∃ v : ℝ,
      StrictMono p ∧ weight (fun r i => letter (x i) r.castSucc r.succ) p = (v : Trop) ∧
      canonical letter x = keyedValue (v : Trop) (radixCode p) ∧
      decode radixCode (canonical letter x) = some p ∧
      ∀ q : Positions k n, StrictMono q →
        weight (fun r i => letter (x i) r.castSucc r.succ) q ≤ (v : Trop) ∧
        (weight (fun r i => letter (x i) r.castSucc r.succ) q = (v : Trop) →
          radixCode p ≤ radixCode q) := by
  classical
  obtain ⟨p, hp⟩ := descriptor_attained (candidate letter) radixCode x h
  change keyedValue (candidate letter x p) (radixCode p) = canonical letter x at hp
  have hm : StrictMono p := by
    by_contra hn
    exact h (by simpa [candidate, hn, keyedValue] using hp.symm)
  cases he : weight (fun r i => letter (x i) r.castSucc r.succ) p
      using WithBot.recBotCoe with
  | bot => exact False.elim (h (by simpa [candidate, hm, he, keyedValue] using hp.symm))
  | coe v =>
    have hd : canonical letter x = keyedValue (v : Trop) (radixCode p) := by
      simpa [candidate, hm, he] using hp.symm
    refine ⟨p, v, hm, he, hd, ?_, ?_⟩
    · rw [hd]
      exact decode_keyedValue radixCode radixCode_injective v p
    · intro q hq
      have hl := Finset.le_sup (f := fun q => keyedValue (candidate letter x q) (radixCode q))
        (Finset.mem_univ q)
      change keyedValue (candidate letter x q) (radixCode q) ≤ canonical letter x at hl
      rw [hd] at hl
      simp only [candidate, hq, ite_true] at hl
      cases hqv : weight (fun r i => letter (x i) r.castSucc r.succ) q
          using WithBot.recBotCoe with
      | bot => simp
      | coe w =>
        simp only [hqv, keyedValue, WithBot.map_coe, WithBot.coe_le_coe,
          Prod.Lex.toLex_le_toLex'] at hl
        constructor
        · exact WithBot.coe_le_coe.mpr hl.1
        · intro hh
          have hw : w = v := WithBot.coe_injective hh
          have hc := hl.2 hw
          simp only [neg_le_neg_iff, Nat.cast_le] at hc
          exact hc

/-- The decoded optimum has no lexicographically earlier attaining strict
competitor. The comparison is on original positions, not tagged records. -/
theorem canonical_lex_earliest (letter : S → TMat (k + 1)) (x : Fin n → S)
    (h : canonical letter x ≠ ⊥) :
    ∃ p : Positions k n, StrictMono p ∧
      decode radixCode (canonical letter x) = some p ∧
      ∀ q : Positions k n, StrictMono q →
        weight (fun r i => letter (x i) r.castSucc r.succ) q =
          weight (fun r i => letter (x i) r.castSucc r.succ) p → ¬ LexEarlier q p := by
  obtain ⟨p, v, hp, hv, _, hd, hopt⟩ := canonical_attaining letter x h
  refine ⟨p, hp, hd, fun q hq he => ?_⟩
  rw [← radixCode_lt_iff]
  exact not_lt.mpr ((hopt q hq).2 (he.trans hv))

/-- Canonical missingness is exactly missingness of the actual original top
entry, including empty words and the zero-transition diagonal case. -/
theorem canonical_eq_bot_iff {letter : S → TMat (k + 1)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin n → S) :
    canonical letter x = ⊥ ↔ linProd letter n x 0 (Fin.last k) = ⊥ := by
  classical
  rw [linProd_pure_top_eq hL]
  simp [canonical, descriptor, value, candidate, keyedValue, Finset.sup_eq_bot_iff]

/-- Missing canonical outputs select no positions and return no raw records. -/
theorem transcript_missing {letter : S → TMat (k + 1)} (x : Fin n → S)
    (h : canonical letter x = ⊥) :
    decode (radixCode (k := k) (n := n)) (canonical letter x) = none ∧
      (transcript letter x).2 = fun _ => none := by
  simp [h, decode_bot, transcript, readTranscript, LocalQuery.selectedRead, address]

end MonoidProduct.Tropical.GenericCanonicalPath
