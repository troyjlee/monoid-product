import MonoidProduct.Stock.ColoredWitnessDefs

/-!
# Soundness and completeness of the canonical witness decoder

The balanced split separates witnesses into the left child, a crossing pair,
or the right child. Exact red and blue extrema detect precisely the middle
case. Strong induction proves that the retained transcript decodes to a valid
witness exactly on positive inputs.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.ColoredInversion

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

/-- The record comparison succeeds exactly on an increasing red-blue pair. -/
theorem witnessRecordsCross_eq_true (r s : CRecord V) :
    witnessRecordsCross r s = true ↔ ∃ a b, r = .red a ∧ s = .blue b ∧ a < b := by
  cases r <;> cases s <;> simp [witnessRecordsCross]

/-- The descriptor's decision is the exact decision on the balanced prefix. -/
@[simp] theorem witnessDescriptor_left (hn : 1 < n) (x : CWord n V) :
    (witnessDescriptor hn x).1 = CIP (n / 2) (witnessLeft x) := rfl

/-- Both stored extremal records are authentic records of their respective halves. -/
theorem witnessDescriptor_authentic (hn : 1 < n) (x : CWord n V) :
    witnessLeft x (witnessDescriptor hn x).2.1.1 = (witnessDescriptor hn x).2.1.2 ∧
    witnessRight x (witnessDescriptor hn x).2.2.1 = (witnessDescriptor hn x).2.2.2 :=
  ⟨rfl, rfl⟩

/-- The exact extrema detect every increasing pair crossing the balanced split. -/
theorem witnessCross_iff (hn : 1 < n) (x : CWord n V) :
    witnessCross (witnessDescriptor hn x) = true ↔
      ∃ (i : Fin (n / 2)) (j : Fin (n - n / 2)) (a b : V),
        witnessLeft x i = .red a ∧ witnessRight x j = .blue b ∧ a < b := by
  constructor
  · intro h
    obtain ⟨a, b, ha, hb, hab⟩ := (witnessRecordsCross_eq_true _ _).mp h
    exact ⟨_, _, a, b, (witnessDescriptor_authentic hn x).1.trans ha,
      (witnessDescriptor_authentic hn x).2.trans hb, hab⟩
  · rintro ⟨i, j, a, b, ha, hb, hab⟩
    let : Nonempty (Fin (n / 2)) := ⟨⟨0, by omega⟩⟩
    let : Nonempty (Fin (n - n / 2)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨i', a', hi', haa'⟩ := exact_red_le (witnessLeft x) ha
    obtain ⟨j', b', hj', hbb'⟩ := le_exact_blue (witnessRight x) hb
    change witnessRecordsCross
      (extremumRecord (fun _ => redMinimumScore) (witnessLeft x)).2
      (extremumRecord (fun _ => blueMaximumScore) (witnessRight x)).2 = true
    simp only [hi', hj', witnessRecordsCross, decide_eq_true_eq]
    exact haa'.trans_lt (hab.trans_le hbb')

/-- A witness in the prefix has the same chronological order and records in the parent. -/
theorem witnessLeft_isWitness (x : CWord n V) (i j : Fin (n / 2)) :
    IsWitness (witnessLeft x) i j ↔ IsWitness x
      (childLeftIndex (n / 2) (Nat.div_le_self n 2) i)
      (childLeftIndex (n / 2) (Nat.div_le_self n 2) j) := by
  simp only [IsWitness, witnessLeft, childLeftWord, Function.comp_apply,
    Fin.lt_def, childLeftIndex]

/-- A witness in the suffix has its two coordinates shifted by the split point. -/
theorem witnessRight_isWitness (x : CWord n V) (i j : Fin (n - n / 2)) :
    IsWitness (witnessRight x) i j ↔ IsWitness x
      (childRightIndex (n / 2) i) (childRightIndex (n / 2) j) := by
  simp only [IsWitness, witnessRight, childRightWord, Function.comp_apply,
    Fin.lt_def, childRightIndex, Nat.add_lt_add_iff_left]

/-- A successful crossing descriptor certifies its own stored indices. -/
theorem witnessCross_sound (hn : 1 < n) (x : CWord n V)
    (h : witnessCross (witnessDescriptor hn x) = true) :
    IsWitness x
      (childLeftIndex (n / 2) (Nat.div_le_self n 2) (witnessDescriptor hn x).2.1.1)
      (childRightIndex (n / 2) (witnessDescriptor hn x).2.2.1) := by
  obtain ⟨a, b, ha, hb, hab⟩ := (witnessRecordsCross_eq_true _ _).mp h
  refine ⟨?_, a, b, (witnessDescriptor_authentic hn x).1.trans ha,
    (witnessDescriptor_authentic hn x).2.trans hb, hab⟩
  change (witnessDescriptor hn x).2.1.1.val <
    n / 2 + (witnessDescriptor hn x).2.2.1.val
  have := (witnessDescriptor hn x).2.1.1.isLt
  omega

/-- Every inversion lies in one child or crosses the balanced split. -/
theorem witness_split (hn : 1 < n) (x : CWord n V) :
    CIP n x = true ↔
      CIP (n / 2) (witnessLeft x) = true ∨
      witnessCross (witnessDescriptor hn x) = true ∨
      CIP (n - n / 2) (witnessRight x) = true := by
  constructor
  · intro h
    obtain ⟨i, j, hij, a, b, ha, hb, hab⟩ := (cip_eq_true x).mp h
    by_cases hj : j.val < n / 2
    · left
      have hi : i.val < n / 2 := lt_trans hij hj
      apply (cip_eq_true _).mpr
      exact ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, hij, a, b, ha, hb, hab⟩
    · by_cases hi : i.val < n / 2
      · right; left
        apply (witnessCross_iff hn x).mpr
        let j' : Fin (n - n / 2) := ⟨j.val - n / 2, by omega⟩
        have hej : childRightIndex (n / 2) j' = j := by
          apply Fin.ext
          dsimp [childRightIndex, j']
          omega
        refine ⟨⟨i.val, hi⟩, j', a, b, ha, ?_, hab⟩
        simpa only [witnessRight, childRightWord, Function.comp_apply, hej] using hb
      · right; right
        let i' : Fin (n - n / 2) := ⟨i.val - n / 2, by omega⟩
        let j' : Fin (n - n / 2) := ⟨j.val - n / 2, by omega⟩
        have hei : childRightIndex (n / 2) i' = i := by
          apply Fin.ext
          dsimp [childRightIndex, i']
          omega
        have hej : childRightIndex (n / 2) j' = j := by
          apply Fin.ext
          dsimp [childRightIndex, j']
          omega
        apply (cip_eq_true _).mpr
        refine ⟨i', j', (witnessRight_isWitness x i' j').mpr ?_⟩
        simpa only [hei, hej] using (show IsWitness x i j from ⟨hij, a, b, ha, hb, hab⟩)
  · rintro (h | h | h)
    · obtain ⟨i, j, hw⟩ := (cip_eq_true _).mp h
      exact (cip_eq_true x).mpr ⟨_, _, (witnessLeft_isWitness x i j).mp hw⟩
    · exact (cip_eq_true x).mpr ⟨_, _, witnessCross_sound hn x h⟩
    · obtain ⟨i, j, hw⟩ := (cip_eq_true _).mp h
      exact (cip_eq_true x).mpr ⟨_, _, (witnessRight_isWitness x i j).mp hw⟩

/-- Words of at most one position have no chronological inversion. -/
theorem witness_terminal_negative (hn : n ≤ 1) (x : CWord n V) : CIP n x = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i, j, hij, _⟩ := (cip_eq_true x).mp h
  have := i.isLt
  have := j.isLt
  change i.val < j.val at hij
  omega

/-- The output recursion uses only the retained descriptor and one selected child. -/
theorem witnessOutput_step (hn : 1 < n) (x : CWord n V) :
    witnessOutput n x =
      if (witnessDescriptor hn x).1 then witnessOutput (n / 2) (witnessLeft x)
      else if witnessCross (witnessDescriptor hn x) then
        some ((witnessDescriptor hn x).2.1.1.val,
          n / 2 + (witnessDescriptor hn x).2.2.1.val)
      else (witnessOutput (n - n / 2) (witnessRight x)).map
        fun p => (n / 2 + p.1, n / 2 + p.2) := by
  unfold witnessOutput
  rw [witnessTranscript_step hn]
  by_cases hl : (witnessDescriptor hn x).1 = true
  · simp only [witnessDecode, witnessNodeOf, hl, show ¬ n ≤ 1 by omega,
      ↓reduceIte]
  · by_cases hc : witnessCross (witnessDescriptor hn x) = true
    · have hc' := hc
      change witnessRecordsCross _ _ = true at hc'
      simp only [witnessDecode, witnessNodeOf, hl, hc, hc',
        show ¬ n ≤ 1 by omega, Bool.false_eq_true, ↓reduceIte]
    · have hc' := hc
      change ¬ witnessRecordsCross _ _ = true at hc'
      simp only [witnessDecode, witnessNodeOf, hl, hc, hc',
        show ¬ n ≤ 1 by omega, Bool.false_eq_true, ↓reduceIte]

/-- The canonical retained transcript always decodes to a correct answer or witness. -/
theorem witnessOutput_valid (n : ℕ) (x : CWord n V) :
    WitnessOutputValid x (witnessOutput n x) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · rw [witnessOutput, witnessTranscript]
      simp only [dite_eq_left hn, witnessDecode, WitnessOutputValid]
      exact witness_terminal_negative hn x
    · have hn' : 1 < n := by omega
      rw [witnessOutput_step hn']
      by_cases hl : (witnessDescriptor hn' x).1 = true
      · simp only [hl, ↓reduceIte]
        have hh := ih (n / 2) (by omega) (witnessLeft x)
        cases ho : witnessOutput (n / 2) (witnessLeft x) with
        | none =>
          rw [ho] at hh
          change CIP (n / 2) (witnessLeft x) = false at hh
          rw [witnessDescriptor_left, hh] at hl
          contradiction
        | some p =>
          rcases p with ⟨i, j⟩
          rw [ho] at hh
          obtain ⟨hi, hj, hw⟩ := hh
          exact ⟨lt_of_lt_of_le hi (Nat.div_le_self n 2),
            lt_of_lt_of_le hj (Nat.div_le_self n 2),
            (witnessLeft_isWitness x ⟨i, hi⟩ ⟨j, hj⟩).mp hw⟩
      · by_cases hc : witnessCross (witnessDescriptor hn' x) = true
        · simp only [hl, hc, Bool.false_eq_true, ↓reduceIte, WitnessOutputValid]
          have hi := (witnessDescriptor hn' x).2.1.1.isLt
          have hj := (witnessDescriptor hn' x).2.2.1.isLt
          refine ⟨by omega, by omega, ?_⟩
          exact witnessCross_sound hn' x hc
        · simp only [hl, hc, Bool.false_eq_true, ↓reduceIte]
          have hh := ih (n - n / 2) (by omega) (witnessRight x)
          cases ho : witnessOutput (n - n / 2) (witnessRight x) with
          | none =>
            rw [ho] at hh
            change CIP (n - n / 2) (witnessRight x) = false at hh
            simp only [Option.map_none, WitnessOutputValid]
            apply Bool.eq_false_iff.mpr
            intro hp
            rcases (witness_split hn' x).mp hp with h | h | h
            · exact hl h
            · exact hc h
            · rw [hh] at h
              contradiction
          | some p =>
            rcases p with ⟨i, j⟩
            rw [ho] at hh
            obtain ⟨hi, hj, hw⟩ := hh
            simp only [Option.map_some, WitnessOutputValid]
            refine ⟨by omega, by omega, ?_⟩
            exact (witnessRight_isWitness x ⟨i, hi⟩ ⟨j, hj⟩).mp hw

/-- Every reported pair is in range and is a genuine chronological inversion. -/
theorem witnessOutput_some_sound (x : CWord n V) {i j : ℕ}
    (h : witnessOutput n x = some (i, j)) :
    ∃ hi : i < n, ∃ hj : j < n, IsWitness x ⟨i, hi⟩ ⟨j, hj⟩ := by
  have hv := witnessOutput_valid n x
  rw [h] at hv
  exact hv

/-- The canonical decoder reports no pair exactly on negative inputs. -/
theorem witnessOutput_none_iff (x : CWord n V) :
    witnessOutput n x = none ↔ CIP n x = false := by
  constructor
  · intro h
    have hv := witnessOutput_valid n x
    rw [h] at hv
    exact hv
  · intro h
    cases ho : witnessOutput n x with
    | none => rfl
    | some p =>
      rcases p with ⟨i, j⟩
      obtain ⟨hi, hj, hw⟩ := witnessOutput_some_sound x ho
      have hp := (cip_eq_true x).mpr ⟨⟨i, hi⟩, ⟨j, hj⟩, hw⟩
      rw [h] at hp
      contradiction

end MonoidProduct.ColoredInversion
