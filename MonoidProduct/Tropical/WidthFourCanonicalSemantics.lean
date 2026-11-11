import MonoidProduct.Tropical.WidthFourCanonicalDecode

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Tropical.WidthFourCanonical

/-- Numerical projection of a canonical triple descriptor, preserving missingness. -/
noncomputable def tripleDescriptorValue (r : WithBot TripleKey) : Trop :=
  r.map (fun p => (ofLex p).1)

/-- Numerical projection preserves the value-first descriptor order. -/
theorem tripleDescriptorValue_monotone : Monotone tripleDescriptorValue := by
  intro r s h
  cases r using WithBot.recBotCoe with
  | bot => simp [tripleDescriptorValue]
  | coe r =>
    cases s using WithBot.recBotCoe with
    | bot => simp at h
    | coe s =>
      simp only [WithBot.coe_le_coe] at h
      exact WithBot.coe_le_coe.mpr (Prod.Lex.monotone_fst _ _ h)

/-- Encoding and then projecting a candidate returns its original value. -/
theorem tripleDescriptorValue_keyedValue (v : Trop) (c : ℕ) :
    tripleDescriptorValue (keyedValue v c) = v := by
  cases v using WithBot.recBotCoe <;> rfl

/-- Numerical projection is missing exactly when the descriptor is missing. -/
theorem tripleDescriptorValue_eq_bot_iff (r : WithBot TripleKey) :
    tripleDescriptorValue r = ⊥ ↔ r = ⊥ := by
  cases r using WithBot.recBotCoe <;> simp [tripleDescriptorValue]

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The canonical descriptor's numerical field is the actual pure top product. -/
theorem tripleDescriptorValue_canonicalTripleDescriptor {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → S) :
    tripleDescriptorValue (canonicalTripleDescriptor letter x) = linProd letter n x 0 3 := by
  unfold canonicalTripleDescriptor
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder tripleDescriptorValue
    tripleDescriptorValue_monotone rfl]
  simp only [Function.comp_def, tripleDescriptorValue_keyedValue]
  exact sup_tripleCandidate hL x

/-- A descriptor is missing exactly when every strict raw triple misses a field. -/
theorem canonicalTripleDescriptor_eq_bot_iff {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → S) :
    canonicalTripleDescriptor letter x = ⊥ ↔
      ∀ i j k, i < j → j < k →
        letter (x i) 0 1 = ⊥ ∨ letter (x j) 1 2 = ⊥ ∨ letter (x k) 2 3 = ⊥ := by
  rw [← tripleDescriptorValue_eq_bot_iff,
    tripleDescriptorValue_canonicalTripleDescriptor hL,
    linProd_pure_widthFour_top_eq hL, widthFourTripleValue_eq_bot_iff]

/-- Fewer than three original positions cannot have a nonmissing descriptor. -/
theorem canonicalTripleDescriptor_short {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → S) (hn : n < 3) :
    canonicalTripleDescriptor letter x = ⊥ := by
  apply (canonicalTripleDescriptor_eq_bot_iff hL x).2
  intro i j k hij hjk
  have := k.isLt
  change i.val < j.val at hij
  change j.val < k.val at hjk
  omega

/-- Every nonmissing descriptor is attained by a strict original-position triple. -/
theorem canonicalTripleDescriptor_attained {n : ℕ} (letter : S → TMat 4)
    (x : Fin n → S) (hne : canonicalTripleDescriptor letter x ≠ ⊥) :
    ∃ p : TriplePositions n, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
      tripleCandidate letter x p ≠ ⊥ ∧ canonicalTripleDescriptor letter x =
        keyedValue (tripleCandidate letter x p) (tripleCode p) := by
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    subst n
    exact hne (by simp [canonicalTripleDescriptor])
  let z : Fin n := ⟨0, hn⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨(z, z, z), Finset.mem_univ _⟩
    (fun p => keyedValue (tripleCandidate letter x p) (tripleCode p))
  have hv : tripleCandidate letter x p ≠ ⊥ := by
    intro hv
    exact hne (hp.trans (by simp [hv, keyedValue]))
  have hs : p.1 < p.2.1 ∧ p.2.1 < p.2.2 := by
    by_contra hs
    exact hv (by simp [tripleCandidate, hs])
  exact ⟨p, hs.1, hs.2, hv, hp⟩

/-- The raw value of any descriptor-attaining triple is the actual optimum. -/
theorem canonicalTripleDescriptor_attaining_optimal {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → S)
    (p : TriplePositions n)
    (hp : canonicalTripleDescriptor letter x =
      keyedValue (tripleCandidate letter x p) (tripleCode p)) :
    tripleCandidate letter x p = linProd letter n x 0 3 := by
  have h := congrArg tripleDescriptorValue hp
  rw [tripleDescriptorValue_canonicalTripleDescriptor hL,
    tripleDescriptorValue_keyedValue] at h
  exact h.symm

/-- Among all triples attaining a nonmissing optimum, the descriptor selects
one with the smallest radix code of the original positions. -/
theorem canonicalTripleDescriptor_min_code {n : ℕ} (letter : S → TMat 4)
    (x : Fin n → S) (p q : TriplePositions n)
    (hv : tripleCandidate letter x p ≠ ⊥)
    (hp : canonicalTripleDescriptor letter x =
      keyedValue (tripleCandidate letter x p) (tripleCode p))
    (hq : tripleCandidate letter x q = tripleCandidate letter x p) :
    tripleCode p ≤ tripleCode q := by
  have h : keyedValue (tripleCandidate letter x q) (tripleCode q) ≤
      canonicalTripleDescriptor letter x :=
    Finset.le_sup (f := fun p => keyedValue (tripleCandidate letter x p) (tripleCode p))
      (Finset.mem_univ q)
  rw [hp, hq] at h
  cases he : tripleCandidate letter x p using WithBot.recBotCoe with
  | bot => exact False.elim (hv he)
  | coe v =>
    simpa [keyedValue, he, Prod.Lex.toLex_le_toLex] using h

/-- No triple attaining the same nonmissing optimum is lexicographically
before a descriptor-attaining triple, in original input positions. -/
theorem canonicalTripleDescriptor_earliest {n : ℕ} (letter : S → TMat 4)
    (x : Fin n → S) (p q : TriplePositions n)
    (hv : tripleCandidate letter x p ≠ ⊥)
    (hp : canonicalTripleDescriptor letter x =
      keyedValue (tripleCandidate letter x p) (tripleCode p))
    (hq : tripleCandidate letter x q = tripleCandidate letter x p) :
    ¬ (q.1 < p.1 ∨ (q.1 = p.1 ∧
      (q.2.1 < p.2.1 ∨ (q.2.1 = p.2.1 ∧ q.2.2 < p.2.2)))) := by
  rw [← FiniteTiePerturbation.radixTripleCode_lt_iff]
  exact not_lt.mpr (canonicalTripleDescriptor_min_code letter x p q hv hp hq)

/-- The original positions are uniquely determined by their public radix code. -/
theorem tripleCode_injective {n : ℕ} : Function.Injective (@tripleCode n) := by
  intro p q h
  obtain ⟨h₁, h₂, h₃⟩ :=
    (FiniteTiePerturbation.radixTripleCode_injective p.1 p.2.1 p.2.2
      q.1 q.2.1 q.2.2).1 h
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

/-- A nonmissing canonical descriptor has exactly one attaining triple. -/
theorem canonicalTripleDescriptor_attaining_unique {n : ℕ} (letter : S → TMat 4)
    (x : Fin n → S) (p q : TriplePositions n)
    (hv : tripleCandidate letter x p ≠ ⊥)
    (hp : canonicalTripleDescriptor letter x =
      keyedValue (tripleCandidate letter x p) (tripleCode p))
    (hq : canonicalTripleDescriptor letter x =
      keyedValue (tripleCandidate letter x q) (tripleCode q)) : p = q := by
  have he := hp.symm.trans hq
  have heval := congrArg tripleDescriptorValue he
  simp only [tripleDescriptorValue_keyedValue] at heval
  have hvq : tripleCandidate letter x q ≠ ⊥ := by rwa [← heval]
  apply tripleCode_injective
  exact le_antisymm (canonicalTripleDescriptor_min_code letter x p q hv hp heval.symm)
    (canonicalTripleDescriptor_min_code letter x q p hvq hq heval)

/-- Missingness of the canonical descriptor is exactly missingness of the
actual scalar top entry, including empty and short inputs. -/
theorem canonicalTripleDescriptor_eq_bot_iff_top {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → S) :
    canonicalTripleDescriptor letter x = ⊥ ↔ linProd letter n x 0 3 = ⊥ := by
  rw [← tripleDescriptorValue_eq_bot_iff,
    tripleDescriptorValue_canonicalTripleDescriptor hL]

/-- Every nonmissing descriptor records a strict original triple whose raw
sum is the actual optimum, and whose code is least among all attaining triples.
This statement requires no quantum query factor assumptions. -/
theorem canonicalTripleDescriptor_spec {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → S)
    (hne : canonicalTripleDescriptor letter x ≠ ⊥) :
    ∃ p : TriplePositions n, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
      letter (x p.1) 0 1 + letter (x p.2.1) 1 2 + letter (x p.2.2) 2 3 =
        linProd letter n x 0 3 ∧
      canonicalTripleDescriptor letter x =
        keyedValue (linProd letter n x 0 3) (tripleCode p) ∧
      ∀ q : TriplePositions n, tripleCandidate letter x q = linProd letter n x 0 3 →
        tripleCode p ≤ tripleCode q := by
  obtain ⟨p, hij, hjk, hv, hp⟩ := canonicalTripleDescriptor_attained letter x hne
  have ho := canonicalTripleDescriptor_attaining_optimal hL x p hp
  refine ⟨p, hij, hjk, ?_, ?_, ?_⟩
  · simpa [tripleCandidate, hij, hjk] using ho
  · simpa only [ho] using hp
  · intro q hq
    exact canonicalTripleDescriptor_min_code letter x p q hv hp (hq.trans ho.symm)

end MonoidProduct.Tropical.WidthFourCanonical
