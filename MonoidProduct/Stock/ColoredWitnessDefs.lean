import MonoidProduct.Stock.ColoredSummary
import MonoidProduct.Stock.ColoredChildren

/-!
# Canonical divide-and-conquer witness transcripts

A balanced split records the left decision and the exact red-minimum and
blue-maximum records across the split. The transcript retains every descriptor
on its chosen path, and a single deterministic decoder extracts a witness.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.ColoredInversion

/-- The finite descriptor at one balanced divide-and-conquer node. -/
abbrev WitnessDescriptor (n : ℕ) (V : Type) :=
  Bool × ((Fin (n / 2) × CRecord V) × (Fin (n - n / 2) × CRecord V))

/-- A length-independent transcript node retaining both full queried records. -/
abbrev WitnessNode (V : Type) := Bool × ((ℕ × CRecord V) × (ℕ × CRecord V))

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

/-- The balanced prefix word. -/
def witnessLeft (x : CWord n V) : CWord (n / 2) V :=
  childLeftWord (n / 2) (Nat.div_le_self n 2) x

/-- The balanced suffix word. -/
def witnessRight (x : CWord n V) : CWord (n - n / 2) V :=
  childRightWord (n / 2) x

/-- Exact decision and extremal records used to choose the canonical branch. -/
noncomputable def witnessDescriptor (hn : 1 < n) (x : CWord n V) : WitnessDescriptor n V := by
  letI : Nonempty (Fin (n / 2)) := ⟨⟨0, by omega⟩⟩
  letI : Nonempty (Fin (n - n / 2)) := ⟨⟨0, by omega⟩⟩
  exact (CIP (n / 2) (witnessLeft x),
    extremumRecord (fun _ => redMinimumScore) (witnessLeft x),
    extremumRecord (fun _ => blueMaximumScore) (witnessRight x))

/-- Compare the red and blue records, rejecting every wrong-color combination. -/
def witnessRecordsCross : CRecord V → CRecord V → Bool
  | .red a, .blue b => decide (a < b)
  | _, _ => false

/-- Whether the stored exact extrema give a crossing red-blue witness. -/
def witnessCross (d : WitnessDescriptor n V) : Bool :=
  witnessRecordsCross d.2.1.2 d.2.2.2

/-- Erase only the index bounds while retaining the complete descriptor. -/
def witnessNodeOf (d : WitnessDescriptor n V) : WitnessNode V :=
  (d.1, (d.2.1.1.val, d.2.1.2), (d.2.2.1.val, d.2.2.2))

/-- Encoding a fixed-length descriptor as a transcript node loses no information. -/
theorem witnessNodeOf_injective : Function.Injective (witnessNodeOf (n := n) (V := V)) := by
  rintro ⟨b, ⟨i, r⟩, ⟨j, s⟩⟩ ⟨b', ⟨i', r'⟩, ⟨j', s'⟩⟩ h
  simp only [witnessNodeOf, Prod.mk.injEq] at h ⊢
  exact ⟨h.1, ⟨Fin.ext h.2.1.1, h.2.1.2⟩, Fin.ext h.2.2.1, h.2.2.2⟩

/-- The complete canonical path transcript, retaining each balanced descriptor. -/
noncomputable def witnessTranscript (n : ℕ) (x : CWord n V) : List (WitnessNode V) :=
  if hn : n ≤ 1 then [] else
    let d := witnessDescriptor (by omega : 1 < n) x
    witnessNodeOf d ::
      if d.1 then witnessTranscript (n / 2) (witnessLeft x)
      else if witnessCross d then []
      else witnessTranscript (n - n / 2) (witnessRight x)
termination_by n
decreasing_by all_goals omega

/-- The exact one-step recursion equation at a nonterminal balanced split. -/
theorem witnessTranscript_step (hn : 1 < n) (x : CWord n V) :
    witnessTranscript n x =
      witnessNodeOf (witnessDescriptor hn x) ::
        if (witnessDescriptor hn x).1 then witnessTranscript (n / 2) (witnessLeft x)
        else if witnessCross (witnessDescriptor hn x) then []
        else witnessTranscript (n - n / 2) (witnessRight x) := by
  rw [witnessTranscript]
  simp only [dite_eq_right (by omega : ¬ n ≤ 1)]

/-- Decode a retained path, translating suffix coordinates back to the parent. -/
def witnessDecode (n : ℕ) : List (WitnessNode V) → Option (ℕ × ℕ)
  | [] => none
  | d :: ds =>
      if n ≤ 1 then none
      else if d.1 then witnessDecode (n / 2) ds
      else if witnessRecordsCross d.2.1.2 d.2.2.2 then
        some (d.2.1.1, n / 2 + d.2.2.1)
      else (witnessDecode (n - n / 2) ds).map fun p => (n / 2 + p.1, n / 2 + p.2)

/-- The canonical witness output is obtained by one final transcript projection. -/
noncomputable def witnessOutput (n : ℕ) (x : CWord n V) : Option (ℕ × ℕ) :=
  witnessDecode n (witnessTranscript n x)

/-- The decoded output either certifies absence or gives bounded authentic coordinates. -/
def WitnessOutputValid (x : CWord n V) : Option (ℕ × ℕ) → Prop
  | none => CIP n x = false
  | some (i, j) => ∃ hi : i < n, ∃ hj : j < n, IsWitness x ⟨i, hi⟩ ⟨j, hj⟩

end MonoidProduct.ColoredInversion
