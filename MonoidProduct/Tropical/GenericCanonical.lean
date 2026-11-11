import MonoidProduct.Tropical.FiniteTiePerturbation
import MonoidProduct.Tropical.LocalQueryRead

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Canonical finite optimization and paid original-record transcripts

The perturbation is fixed from all public inputs and candidates. No optimizer
or input-dependent advice is assumed. Raw recovery retains its entire history.
-/
namespace MonoidProduct.Tropical.GenericCanonical
open QuantumQueryComplexity LocalQuery FiniteTiePerturbation

/-- Value-first key, with smaller position codes preferred on ties. -/
abbrev CandidateKey := ℝ ×ₗ ℤ

/-- Encode a possibly missing value with its negative positional code. -/
noncomputable def keyedValue (v : Trop) (c : ℕ) : WithBot CandidateKey :=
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

variable {X J : Type} [Fintype X] [Fintype J]

/-- Public scale chosen from every input/candidate pair, never from the actual input. -/
noncomputable def publicScale (value : X → J → Trop) (M : ℕ) : ℝ :=
  (exists_gap_scale (fun z : X × J => (value z.1 z.2).unbotD 0) M).choose

/-- The finite value-first optimum, preferring smaller public codes on ties. -/
noncomputable def descriptor (value : X → J → Trop) (code : J → ℕ) (x : X) :
    WithBot CandidateKey := Finset.univ.sup fun j => keyedValue (value x j) (code j)

/-- The real perturbed maximum using the single public preprocessing scale. -/
noncomputable def perturbedMaximum (value : X → J → Trop) (code : J → ℕ)
    (M : ℕ) (x : X) : Trop :=
  Finset.univ.sup fun j => penalizedValue (publicScale value M) (value x j) (code j)

/-- Canonical optimum equality is exactly perturbed scalar equality, even for
empty candidate types. The code bound is public and covers every candidate. -/
theorem descriptor_eq_iff (value : X → J → Trop) (code : J → ℕ)
    (M : ℕ) (hb : ∀ j, code j ≤ M) (x y : X) :
    descriptor value code x = descriptor value code y ↔
      perturbedMaximum value code M x = perturbedMaximum value code M y := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h => simp [descriptor, perturbedMaximum]
  | inr h =>
    unfold descriptor perturbedMaximum
    apply sup_eq_iff_of_pairwise_order
      (fun x j => keyedValue (value x j) (code j))
      (fun x j => penalizedValue (publicScale value M) (value x j) (code j)) _ x y
    intro x y i j
    exact keyedValue_le_iff (fun z : X × J => value z.1 z.2)
      (fun z => code z.2)
      (exists_gap_scale (fun z : X × J => (value z.1 z.2).unbotD 0) M).choose_spec.1
      (exists_gap_scale (fun z : X × J => (value z.1 z.2).unbotD 0) M).choose_spec.2
      (fun z => hb z.2) (x, i) (y, j)

open Classical in
/-- Decode a public candidate code. Bottom or a code outside the public range
selects no candidate. This does not inspect the oracle input. -/
noncomputable def decode (code : J → ℕ) (d : WithBot CandidateKey) : Option J :=
  d.bind fun z =>
    if h : ∃ j, -(code j : ℤ) = (ofLex z).2 then some h.choose else none

/-- An injective code recovers exactly its original candidate. -/
theorem decode_keyedValue (code : J → ℕ) (hc : Function.Injective code)
    (v : ℝ) (j : J) : decode code (keyedValue (v : Trop) (code j)) = some j := by
  have he : ∃ q, -(code q : ℤ) = -(code j : ℤ) := ⟨j, rfl⟩
  change (if h : ∃ q, -(code q : ℤ) = -(code j : ℤ)
    then some h.choose else none) = some j
  rw [dite_eq_left he]
  congr 1
  apply hc
  have hh := he.choose_spec
  omega

/-- An absent optimum cannot produce a spurious selected candidate. -/
theorem decode_bot (code : J → ℕ) : decode code ⊥ = none := rfl

/-- Every nonmissing descriptor is attained by an actual candidate, whose
public code is the returned code. Empty candidate sets give no such output. -/
theorem descriptor_attained (value : X → J → Trop) (code : J → ℕ) (x : X)
    (h : descriptor value code x ≠ ⊥) :
    ∃ j, keyedValue (value x j) (code j) = descriptor value code x := by
  classical
  have hn : (Finset.univ : Finset J).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    exact h (by simp [descriptor, he])
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hn
    (fun j => keyedValue (value x j) (code j))
  exact ⟨j, hj.symm⟩

variable {I S A : Type} [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [DecidableEq X] [DecidableEq A]

/-- A physical record carrying its public address, with no extra information. -/
def positionRead (read : X → I → S) (x : X) (i : I) : I × S := (i, read x i)

/-- Public tagging preserves the disagreement mask exactly. -/
theorem positionRead_eq_iff (read : X → I → S) (x y : X) (i : I) :
    positionRead read x i = positionRead read y i ↔ read x i = read y i := by
  simp [positionRead]

/-- Remove public position tags with identical factor vectors and loads. -/
theorem hasDualOn_of_positionRead {read : X → I → S} {f : X → A} {C : ℝ}
    (h : HasDualOn (positionRead read) f C) : HasDualOn read f C := by
  obtain ⟨K, hK, Q, hQ⟩ := h
  let P : DualPairOn read K f :=
    { u := Q.u
      v := Q.v
      constraint := fun x y => by
        simpa only [positionRead_eq_iff] using Q.constraint x y }
  exact ⟨K, hK, P, hQ⟩

/-- Restrict a total tagged-alphabet factor to honestly tagged words, without
charging an output projection or granting access to false positional labels. -/
theorem hasDual_tagged_restrict {f : (I → I × S) → A} {C : ℝ}
    (h : HasDual f C) : HasDual (fun x : I → S => f (fun i => (i, x i))) C := by
  apply HasDual.of_hasDualOn_id
  exact hasDualOn_of_positionRead (h.restrictToOn (positionRead id))

/-- Transfer the actual perturbed scalar factor to the canonical descriptor
using its identical equality kernel, without an output-projection charge. -/
theorem hasDualOn_descriptor {read : X → I → S} (value : X → J → Trop)
    (code : J → ℕ) (M : ℕ) (hb : ∀ j, code j ≤ M) {C : ℝ}
    (h : HasDualOn read (perturbedMaximum value code M) C) :
    HasDualOn read (descriptor value code) C := by
  classical
  exact h.ofKer fun x y => (descriptor_eq_iff value code M hb x y).symm

/-- The descriptor and all selected original full records, including missing
addresses. Zero selected records retains just the descriptor's information. -/
def readTranscript {k : ℕ} (read : X → I → S) (label : X → A)
    (address : Fin k → A → Option I) (x : X) : A × (Fin k → Option S) :=
  (label x, fun r => selectedRead read label (address r) x)

/-- Appending any finite vector of selected full-record reads adds at most its
length. All records and the selecting descriptor are retained. -/
theorem hasDualOn_readTranscript [Fintype A] {read : X → I → S}
    {label : X → A} {C : ℝ} (h : HasDualOn read label C)
    {k : ℕ} (address : Fin k → A → Option I) :
    HasDualOn read (readTranscript read label address) (C + k) := by
  induction k with
  | zero =>
    simpa using h.ofKer (f' := readTranscript read label address) (fun x y => by
      simp [readTranscript, funext_iff])
  | succ k ih =>
    have ht := ih (fun r => address r.succ)
    have hs := dual_append_selectedRead ht (fun z => address 0 z.1)
    have hk : (C + (k : ℝ)) + 1 = C + (k + 1 : ℕ) := by push_cast; ring
    rw [hk] at hs
    apply hs.ofKer
    intro x y
    simp only [readTranscript, selectedRead, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hl, ht⟩, hh⟩
      refine ⟨hl, funext fun r => ?_⟩
      refine Fin.cases hh (fun i => congrFun ht i) r
    · rintro ⟨hl, hv⟩
      exact ⟨⟨hl, funext fun r => congrFun hv r.succ⟩, congrFun hv 0⟩

/-- A descriptor with an arbitrary codomain still has finite reachable range.
Encoding that range and retaining every recovered record costs exactly the same
as the finite-label construction, with no assumption that all real keys are finite. -/
theorem hasDualOn_readTranscript_of_finite_range {read : X → I → S}
    {label : X → A} {C : ℝ} (h : HasDualOn read label C)
    {k : ℕ} (address : Fin k → A → Option I) :
    HasDualOn read (readTranscript read label address) (C + k) := by
  classical
  let D := Set.range label
  let : Fintype D := Fintype.ofFinite D
  let lab : X → D := fun x => ⟨label x, x, rfl⟩
  have hd : HasDualOn read lab C := h.ofKer fun _ _ =>
    ⟨fun hh => Subtype.ext hh, fun hh => congrArg Subtype.val hh⟩
  have ht := hasDualOn_readTranscript hd (fun r z => address r z.val)
  exact ht.ofKer fun x y => by
    simp only [readTranscript, selectedRead, lab, Prod.mk.injEq, Subtype.ext_iff]

/-- Generic canonical recovery: the real scalar factor yields a value/code
optimum followed by a paid vector of original records selected by that optimum.
The factor hypothesis is for the actual perturbed maximum, not a witness oracle. -/
theorem hasDualOn_canonicalTranscript {read : X → I → S}
    (value : X → J → Trop) (code : J → ℕ) (M : ℕ) (hb : ∀ j, code j ≤ M)
    {C : ℝ} (h : HasDualOn read (perturbedMaximum value code M) C)
    {k : ℕ} (address : Fin k → WithBot CandidateKey → Option I) :
    HasDualOn read (readTranscript read (descriptor value code) address) (C + k) := by
  classical
  exact hasDualOn_readTranscript_of_finite_range
    (hasDualOn_descriptor value code M hb h) address

end MonoidProduct.Tropical.GenericCanonical
