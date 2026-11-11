import MonoidProduct.Tropical.ExactHistoryFiniteRange

set_option linter.style.header false

/-! Infinite ambient real payloads, independent auxiliary history, and exact
axiom audits for the finite-range adapter. -/
namespace MonoidProduct.Tropical.ExactHistory.FiniteRangeChecks
open FiniteRange

private def realPrimary (r x : Bool) : ℝ × ℝ :=
  (if r then 3 else 7, if x then 11 else 13)
private def realAuxiliary (r t x : Bool) : ℝ :=
  if r = t then (if x then 17 else 19) else 23

noncomputable example : Fintype (PrimaryLabel realPrimary) := inferInstance
noncomputable example : Fintype (AuxiliaryLabel realAuxiliary) := inferInstance

example (r x : Bool) : (primaryLabel realPrimary r x).val = realPrimary r x := rfl

example (r q t u x y : Bool) :
    (primaryLabel realPrimary r x, auxiliaryLabel realAuxiliary r t x) =
        (primaryLabel realPrimary q y, auxiliaryLabel realAuxiliary q u y) ↔
      (realPrimary r x, realAuxiliary r t x) =
        (realPrimary q y, realAuxiliary q u y) :=
  joint_eq_iff realPrimary realAuxiliary r q t u x y

example (p : PrimaryLabel realPrimary) (a b : AuxiliaryLabel realAuxiliary) :
    childBranch realPrimary realAuxiliary Prod.fst (p, a) =
      childBranch realPrimary realAuxiliary Prod.fst (p, b) :=
  childBranch_auxiliary_independent _ _ _ _ _ _

example (r : Bool) (p : PrimaryLabel realPrimary)
    (x : {x : Bool // primaryLabel realPrimary r x = p}) :
    (primaryFiberEquiv realPrimary r p x).val = x.val := rfl

example (read : Bool → Unit → Bool) (s : Bool → Set Unit) (c : Bool → ℝ)
    (r : Bool) :
    HasSupportedProfile read (fun x => primaryLabel realPrimary r x) s c ↔
      HasSupportedProfile read (realPrimary r) s c := by
  classical
  exact supportedProfile_iff (fun z : Bool × Bool => realPrimary z.1 z.2)
    (fun x => (r, x))

/-- info: 'MonoidProduct.Tropical.ExactHistory.FiniteRange.encode_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encode_eq_iff
/-- info: 'MonoidProduct.Tropical.ExactHistory.FiniteRange.profile_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms profile_iff
/-- info: 'MonoidProduct.Tropical.ExactHistory.FiniteRange.supportedProfile_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supportedProfile_iff
/-- info: 'MonoidProduct.Tropical.ExactHistory.FiniteRange.joint_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms joint_eq_iff
/-- info: 'MonoidProduct.Tropical.ExactHistory.FiniteRange.childBranch_auxiliary_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms childBranch_auxiliary_independent
/-- info: 'MonoidProduct.Tropical.ExactHistory.FiniteRange.primaryFiberEquiv_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primaryFiberEquiv_read
/-- info: 'MonoidProduct.Tropical.ExactHistory.FiniteRange.fiberEquiv_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiberEquiv_val

end MonoidProduct.Tropical.ExactHistory.FiniteRangeChecks
