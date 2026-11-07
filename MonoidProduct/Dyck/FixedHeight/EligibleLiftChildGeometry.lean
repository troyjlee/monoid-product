import MonoidProduct.Dyck.FixedHeight.EligibleLiftGeometry

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Finite retained-child geometry for the higher eligible-event lift

A split has two retained children, END has one, and terminal labels have none.
The finite child interface packages the exact physical conservation laws without
introducing a dependency on vector-family definitions.
-/

namespace MonoidProduct.FixedHeight
open CarrierBase

/-- Number of retained recursive children: two for a split, one for END,
and zero for every terminal label. -/
abbrev eligibleLiftArity {n : ℕ} : EligibleLiftOutput n → ℕ
  | .fail => 0
  | .empty => 0
  | .pair _ _ => 0
  | .split _ _ => 2
  | .endEvent _ => 1

/-- Physical host of each retained child. Split child zero is the inclusive
left prefix and child one is the right suffix; END keeps the inclusive prefix. -/
def liftChildWindow {n : ℕ} (J : M2.Window) :
    (p : EligibleLiftOutput n) → Fin (eligibleLiftArity p) → M2.Window
  | .fail, a => Fin.elim0 a
  | .empty, a => Fin.elim0 a
  | .pair _ _, a => Fin.elim0 a
  | .split e f, a => if a.val = 0 then eventPrefix J e.event else eventSuffix J f.event
  | .endEvent e, _ => eventPrefix J e.event

/-- Every child keeps the physical carrier. Only the inclusive prefix child
removes the first source start from public eligibility. -/
def liftChildMask {n : ℕ} (S : PublicMask) :
    (p : EligibleLiftOutput n) → Fin (eligibleLiftArity p) → PublicMask
  | .fail, a => Fin.elim0 a
  | .empty, a => Fin.elim0 a
  | .pair _ _, a => Fin.elim0 a
  | .split e _, a => if a.val = 0 then deleteSourceStart S e else S
  | .endEvent e, _ => deleteSourceStart S e

/-- Retained-child masks preserve the public carrier, independently of validity. -/
@[simp] theorem liftChildMask_carrier {n : ℕ} (S : PublicMask)
    (p : EligibleLiftOutput n) (a : Fin (eligibleLiftArity p)) :
    (liftChildMask S p a).carrier = S.carrier := by
  cases p with
  | fail => exact Fin.elim0 a
  | empty => exact Fin.elim0 a
  | pair e f => exact Fin.elim0 a
  | split e f =>
      dsimp [liftChildMask]
      split_ifs <;> rfl
  | endEvent e => rfl

/-- No retained child introduces new eligible starts, independently of validity. -/
theorem liftChildMask_starts_subset {n : ℕ} (S : PublicMask)
    (p : EligibleLiftOutput n) (a : Fin (eligibleLiftArity p)) :
    (liftChildMask S p a).starts ⊆ S.starts := by
  cases p with
  | fail => exact Fin.elim0 a
  | empty => exact Fin.elim0 a
  | pair e f => exact Fin.elim0 a
  | split e f =>
      dsimp [liftChildMask]
      split_ifs
      · exact Finset.erase_subset _ _
      · exact Finset.Subset.refl _
  | endEvent e => exact Finset.erase_subset _ _

/-- Every child of a valid output lies within the physical host, keeps its carrier,
shrinks eligibility, and strictly decreases both the public recursion measure and
the actual eligible source count. -/
theorem lift_child_geometry {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {p : EligibleLiftOutput n}
    (h : p.Valid q J S x) (a : Fin (eligibleLiftArity p)) :
    (liftChildWindow J p a).Within J ∧
    (liftChildMask S p a).carrier = S.carrier ∧
    (liftChildMask S p a).starts ⊆ S.starts ∧
    eligibleLiftMeasure (liftChildWindow J p a) (liftChildMask S p a) <
      eligibleLiftMeasure J S ∧
    eventCount (M2.extendWord x) (liftChildWindow J p a) (liftChildMask S p a).starts q <
      eventCount (M2.extendWord x) J S.starts q := by
  refine ⟨?_, liftChildMask_carrier S p a, liftChildMask_starts_subset S p a, ?_, ?_⟩
  all_goals
    cases p with
    | fail => exact Fin.elim0 a
    | empty => exact Fin.elim0 a
    | pair e f => exact Fin.elim0 a
    | split e f =>
        have hw := lift_split_windows h
        have hm := lift_split_measure h
        have hc := lift_split_source_lt h
        fin_cases a
        · first | exact hw.1 | exact hm.1 | exact hc.1
        · first | exact hw.2.1 | exact hm.2 | exact hc.2
    | endEvent e =>
        first | exact (lift_end_window h).1 | exact lift_end_measure h |
          exact lift_end_source_lt h

/-- Valid child hosts stay in the parent physical window. -/
theorem lift_child_within {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {p : EligibleLiftOutput n} (h : p.Valid q J S x)
    (a : Fin (eligibleLiftArity p)) : (liftChildWindow J p a).Within J :=
  (lift_child_geometry h a).1

/-- Valid children strictly decrease the public, input-independent recursion measure. -/
theorem lift_child_measure_lt {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {p : EligibleLiftOutput n} (h : p.Valid q J S x)
    (a : Fin (eligibleLiftArity p)) :
    eligibleLiftMeasure (liftChildWindow J p a) (liftChildMask S p a) <
      eligibleLiftMeasure J S := (lift_child_geometry h a).2.2.2.1

/-- Every valid retained child has fewer actual eligible source events. -/
theorem lift_child_source_lt {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {p : EligibleLiftOutput n} (h : p.Valid q J S x)
    (a : Fin (eligibleLiftArity p)) :
    eventCount (M2.extendWord x) (liftChildWindow J p a) (liftChildMask S p a).starts q <
      eventCount (M2.extendWord x) J S.starts q := (lift_child_geometry h a).2.2.2.2

/-- Any valid nonterminal label exactly conserves target count across its finite
children and contracts both public carrier size and the full lower-level volume. -/
theorem lift_children_geometry {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {p : EligibleLiftOutput n}
    (h : p.Valid q J S x) (ha : 0 < eligibleLiftArity p) :
    (∑ a, eventCount (M2.extendWord x) (liftChildWindow J p a)
        (liftChildMask S p a).starts (q + 1)) =
      eventCount (M2.extendWord x) J S.starts (q + 1) ∧
    (∑ a, carrierSize (liftChildWindow J p a) (liftChildMask S p a)) ≤ carrierSize J S ∧
    (∑ a, lowerEventVolume (M2.extendWord x) (liftChildWindow J p a)
        (liftChildMask S p a).starts (q + 1)) ≤
      lowerEventVolume (M2.extendWord x) J S.starts (q + 1) := by
  cases p with
  | fail => simp [eligibleLiftArity] at ha
  | empty => simp [eligibleLiftArity] at ha
  | pair e f => simp [eligibleLiftArity] at ha
  | split e f =>
      have hg := lift_split_geometry h
      dsimp only [eligibleLiftArity]
      simp_rw [Fin.sum_univ_two]
      simpa [eligibleLiftArity, liftChildWindow, liftChildMask]
        using And.intro hg.1 (And.intro hg.2.2.2 hg.2.2.1)
  | endEvent e =>
      have hg := lift_end_geometry h
      dsimp only [eligibleLiftArity]
      simp_rw [Fin.sum_univ_one]
      simpa [eligibleLiftArity, liftChildWindow, liftChildMask]
        using And.intro hg.1 (And.intro hg.2.2.2 hg.2.2.1)

/-- Finite retained children of a valid nonterminal conserve every target event. -/
theorem lift_children_target_sum {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {p : EligibleLiftOutput n}
    (h : p.Valid q J S x) (ha : 0 < eligibleLiftArity p) :
    (∑ a, eventCount (M2.extendWord x) (liftChildWindow J p a)
        (liftChildMask S p a).starts (q + 1)) =
      eventCount (M2.extendWord x) J S.starts (q + 1) :=
  (lift_children_geometry h ha).1

/-- The total retained-child public carrier scale never exceeds its parent scale. -/
theorem lift_children_carrier_le {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {p : EligibleLiftOutput n}
    (h : p.Valid q J S x) (ha : 0 < eligibleLiftArity p) :
    (∑ a, carrierSize (liftChildWindow J p a) (liftChildMask S p a)) ≤ carrierSize J S :=
  (lift_children_geometry h ha).2.1

/-- Full lower-event physical volumes are subadditive over retained children. -/
theorem lift_children_volume_le {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {p : EligibleLiftOutput n}
    (h : p.Valid q J S x) (ha : 0 < eligibleLiftArity p) :
    (∑ a, lowerEventVolume (M2.extendWord x) (liftChildWindow J p a)
        (liftChildMask S p a).starts (q + 1)) ≤
      lowerEventVolume (M2.extendWord x) J S.starts (q + 1) :=
  (lift_children_geometry h ha).2.2

/-- A valid nonterminal removes exactly one eligible source across all children. -/
theorem lift_children_source_sum {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x : M2.M2Word n} {p : EligibleLiftOutput n}
    (h : p.Valid q J S x) (ha : 0 < eligibleLiftArity p) :
    (∑ a, eventCount (M2.extendWord x) (liftChildWindow J p a)
        (liftChildMask S p a).starts q) + 1 =
      eventCount (M2.extendWord x) J S.starts q := by
  cases p with
  | fail => simp [eligibleLiftArity] at ha
  | empty => simp [eligibleLiftArity] at ha
  | pair e f => simp [eligibleLiftArity] at ha
  | split e f =>
      dsimp only [eligibleLiftArity]
      simp_rw [Fin.sum_univ_two]
      simpa [eligibleLiftArity, liftChildWindow, liftChildMask]
        using (lift_split_geometry h).2.1
  | endEvent e =>
      dsimp only [eligibleLiftArity]
      simp_rw [Fin.sum_univ_one]
      simpa [eligibleLiftArity, liftChildWindow, liftChildMask]
        using (lift_end_geometry h).2.1

/-- A common valid terminal label forces equal target predicates, so terminal
labels cannot contribute overlap between opposite-output inputs. -/
theorem lift_terminal_predicate_eq {n q : ℕ} {J : M2.Window} {S : PublicMask}
    {x y : M2.M2Word n} {p : EligibleLiftOutput n}
    (hx : p.Valid q J S x) (hy : p.Valid q J S y) (ha : eligibleLiftArity p = 0) :
    eventPredicate (q + 1) J S x = eventPredicate (q + 1) J S y := by
  cases p with
  | fail => exact False.elim hx
  | empty => exact (lift_empty_negative hx).trans (lift_empty_negative hy).symm
  | pair e f => exact (lift_pair_positive hx).trans (lift_pair_positive hy).symm
  | split e f => simp [eligibleLiftArity] at ha
  | endEvent e => simp [eligibleLiftArity] at ha

end MonoidProduct.FixedHeight
