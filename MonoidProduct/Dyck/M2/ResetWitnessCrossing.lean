import MonoidProduct.Dyck.M2.ResetWitnessTrace

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Recovering the unique reset crossing a physical bisection -/

namespace MonoidProduct.M2

/-- A signed physical reset pair, with its start eligible. -/
def SignedReset (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ)
    (p : ℕ × ℕ × Bool) : Prop :=
  p.1 ∈ eligible J S ∧ p.2.1 ∈ J.positions ∧
    ConsecutiveActive x p.1 p.2.1 ∧ x p.1 = some p.2.2 ∧ x p.2.1 = some p.2.2

/-- Convert the two boundary records into a signed crossing candidate. -/
def crossingCandidate (lo L : ℕ) (S : Finset ℕ) (D : WitnessDescriptor L) :
    Option (ℕ × ℕ × Bool) :=
  match D.2.1, D.2.2 with
  | (some i, some b), (some j, some c) =>
    if lo + (Fin.rev i).val ∈ S ∧ b = c then
      some (lo + (Fin.rev i).val, lo + L + j.val, b)
    else none
  | _, _ => none

/-- Active endpoint records identify a physically consecutive pair across the cut. -/
theorem crossing_records {n lo L : ℕ} (x : Fin n → LazyLetter) (i j : Fin L)
    (hi : (lastActiveRecord (witnessSlice lo L x)).1 = some i)
    (hj : (firstActiveRecord (witnessSlice (lo + L) L x)).1 = some j) :
    ConsecutiveActive (extendWord x) (lo + (Fin.rev i).val) (lo + L + j.val) ∧
    (lastActiveRecord (witnessSlice lo L x)).2 = extendWord x (lo + (Fin.rev i).val) ∧
    (firstActiveRecord (witnessSlice (lo + L) L x)).2 = extendWord x (lo + L + j.val) := by
  obtain ⟨hvi, hai, hafter⟩ := lastActiveRecord_some (witnessSlice lo L x) i hi
  obtain ⟨hvj, haj, hbefore⟩ := firstActiveRecord_some (witnessSlice (lo + L) L x) j hj
  refine ⟨⟨by have := (Fin.rev i).isLt; omega, hai, haj, ?_⟩, hvi, hvj⟩
  intro t hit htj
  by_cases ht : t < lo + L
  · have htl : lo ≤ t := by omega
    have he : lo + (t - lo) = t := by omega
    have h := hafter ⟨t - lo, by omega⟩ (by change (Fin.rev i).val < t - lo; omega)
    simpa only [witnessSlice, he] using h
  · have he : lo + L + (t - (lo + L)) = t := by omega
    have h := hbefore ⟨t - (lo + L), by have := j.isLt; omega⟩
      (by change t - (lo + L) < j.val; omega)
    simpa only [witnessSlice, he] using h

/-- Every returned crossing candidate is an actual signed eligible reset. -/
theorem crossingCandidate_sound {n lo L : ℕ} (S : Finset ℕ) (x : Fin n → LazyLetter)
    (p : ℕ × ℕ × Bool)
    (hp : crossingCandidate lo L S (witnessDescriptor lo L S x) = some p) :
    SignedReset (extendWord x) ⟨lo, lo + L + L⟩ S p := by
  unfold crossingCandidate at hp
  cases hi : lastActiveRecord (witnessSlice lo L x) with
  | mk oi ai =>
    cases hj : firstActiveRecord (witnessSlice (lo + L) L x) with
    | mk oj aj =>
      change (match lastActiveRecord (witnessSlice lo L x),
          firstActiveRecord (witnessSlice (lo + L) L x) with
        | (some i, some b), (some j, some c) =>
          if lo + (Fin.rev i).val ∈ S ∧ b = c then
            some (lo + (Fin.rev i).val, lo + L + j.val, b) else none
        | _, _ => none) = some p at hp
      rw [hi, hj] at hp
      cases oi <;> cases ai <;> cases oj <;> cases aj <;> simp only at hp
      all_goals try contradiction
      rename_i i b j c
      split_ifs at hp with hc
      · obtain rfl := Option.some.inj hp
        have hci : (lastActiveRecord (witnessSlice lo L x)).1 = some i := by rw [hi]
        have hcj : (firstActiveRecord (witnessSlice (lo + L) L x)).1 = some j := by rw [hj]
        obtain ⟨hpair, hvi, hvj⟩ := crossing_records x i j hci hcj
        have hxi : extendWord x (lo + (Fin.rev i).val) = some b := by
          rw [hi] at hvi; exact hvi.symm
        have hxj : extendWord x (lo + L + j.val) = some b := by
          rw [hj] at hvj; simpa [hc.2] using hvj.symm
        dsimp only [SignedReset]
        exact ⟨mem_eligible.mpr ⟨hc.1, by dsimp; omega, by dsimp; have := (Fin.rev i).isLt; omega⟩,
          mem_positions.mpr ⟨by dsimp; omega, by dsimp; have := j.isLt; omega⟩, hpair, hxi, hxj⟩

/-- Every genuine reset crossing the cut is exactly the boundary-record candidate. -/
theorem crossingCandidate_complete {n lo L i j : ℕ} (S : Finset ℕ)
    (x : Fin n → LazyLetter) (b : Bool)
    (hi : lo ≤ i ∧ i < lo + L) (hj : lo + L ≤ j ∧ j < lo + L + L)
    (hiS : i ∈ S) (hp : ConsecutiveActive (extendWord x) i j)
    (hxi : extendWord x i = some b) (hxj : extendWord x j = some b) :
    crossingCandidate lo L S (witnessDescriptor lo L S x) = some (i, j, b) := by
  let a : Fin L := ⟨i - lo, by omega⟩
  let c : Fin L := ⟨j - (lo + L), by omega⟩
  have ha : lo + a.val = i := by dsimp [a]; omega
  have hc : lo + L + c.val = j := by dsimp [c]; omega
  have hla : firstActive (fun z => witnessSlice lo L x (Fin.rev z)) = some (Fin.rev a) := by
    apply firstActive_eq_some
    · simp [witnessSlice, ha, hxi]
    · intro z hz
      have hza : a.val < (Fin.rev z).val := by
        have := a.isLt
        have := z.isLt
        simp only [Fin.lt_def, Fin.val_rev] at *
        omega
      exact hp.2.2.2 (lo + (Fin.rev z).val) (by omega)
        (by have := (Fin.rev z).isLt; omega)
  have hrc : firstActive (witnessSlice (lo + L) L x) = some c := by
    apply firstActive_eq_some
    · simp [witnessSlice, hc, hxj]
    · intro z hz
      exact hp.2.2.2 (lo + L + z.val) (by omega) (by change z.val < c.val at hz; omega)
  have hlrec : lastActiveRecord (witnessSlice lo L x) = (some (Fin.rev a), some b) := by
    unfold lastActiveRecord firstActiveRecord
    rw [hla]
    simp only [selectedLetter, Option.elim_some, Fin.rev_rev]
    change (some (Fin.rev a), extendWord x (lo + a.val)) = (some (Fin.rev a), some b)
    rw [ha, hxi]
  have hrrec : firstActiveRecord (witnessSlice (lo + L) L x) = (some c, some b) := by
    unfold firstActiveRecord
    rw [hrc]
    simp [selectedLetter, witnessSlice, hc, hxj]
  unfold witnessDescriptor crossingCandidate
  simp only [hlrec, hrrec, Fin.rev_rev, ha, hc, hiS, and_self, ite_true]

end MonoidProduct.M2
