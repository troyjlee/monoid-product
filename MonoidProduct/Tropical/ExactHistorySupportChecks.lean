import MonoidProduct.Tropical.ExactHistorySupport

set_option linter.style.header false

/-! Regression checks for adaptive per-input support and exact axiom audits. -/
namespace MonoidProduct.Tropical.ExactHistory.SupportChecks
open QuantumQueryComplexity
open scoped BigOperators

private def queryDual {I S X : Type} [Fintype I] [DecidableEq I]
    [DecidableEq S] [Fintype X] (read : X → I → S) (q : I) :
    DualPairOn read Unit (fun x => read x q) where
  u _ i _ := if i = q then 1 else 0
  v _ i _ := if i = q then 1 else 0
  constraint x y := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro i _ hi; simp [hi]
    · intro hq; exact False.elim (hq (Finset.mem_univ q))

private theorem queryProfile {I S X : Type} [Fintype I] [DecidableEq S]
    [Fintype X] (read : X → I → S) (q : I) :
    HasSupportedProfile read (fun x => read x q) (fun _ => {q}) (fun _ => 1) := by
  classical
  refine ⟨Unit, inferInstance, queryDual read q, ⟨?_, ?_⟩, ?_⟩
  · intro x; simp [queryDual, mul_ite]
  · intro x; simp [queryDual, mul_ite]
  · intro x i k hi
    simp only [Set.mem_singleton_iff] at hi
    simp [queryDual, hi]

private abbrev Bits := Fin 2 → Bool

-- A halted branch does not acquire the support or load of the active branch.
example : HasSupportedProfile (id : Bits → Fin 2 → Bool)
    (fun x => x 0 && x 1)
    (fun x => {0} ∪ if x 0 then {1} else ∅)
    (fun x => 2 * (1 + if x 0 then 1 else 0)) := by
  have hb (b : Bool) :
      HasSupportedProfile (fiberRead (id : Bits → Fin 2 → Bool) (fun x => x 0) b)
        (fun z => z.val 0 && z.val 1)
        (fun z => if z.val 0 then {1} else ∅)
        (fun z => if z.val 0 then 1 else 0) := by
    cases b
    · have hc := HasSupportedProfile.const
        (fiberRead (id : Bits → Fin 2 → Bool) (fun x => x 0) false)
        (fun z => z.val 0 && z.val 1) (fun x y => by simp [x.property, y.property])
        (fun z => if z.val 0 then {1} else ∅)
      exact hc.mono (fun x => by simp [x.property]) (fun _ => Set.Subset.refl _)
    · have hq := queryProfile
        (fiberRead (id : Bits → Fin 2 → Bool) (fun x => x 0) true) (1 : Fin 2)
      have hr := hq.ofKer (g := fun z => z.val 0 && z.val 1)
        (fun x y => by simp [fiberRead, x.property, y.property])
      exact hr.mono (fun x => by simp [x.property]) (fun x => by simp [x.property])
  exact ((queryProfile (id : Bits → Fin 2 → Bool) 0).descriptorCompose
    (g := fun x : Bits => x 0 && x 1)
    (t := fun x : Bits => if x 0 then {1} else ∅)
    (d := fun x : Bits => if x 0 then 1 else 0) hb).output _
    (fun x y h => congrArg Prod.snd h)

-- Empty histories yield empty support even for an infinite ambient output type.
example : HasSupportedProfile (id : Bits → Fin 2 → Bool) (fun _ => (5 : ℕ))
    (fun _ => ∅) (fun _ => 0) :=
  HasSupportedProfile.const _ _ (fun _ _ => rfl) _
end MonoidProduct.Tropical.ExactHistory.SupportChecks

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.descriptorCompose' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.descriptorCompose
/-- info: 'MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.output' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.output
/-- info: 'MonoidProduct.Tropical.ExactHistory.supported_preTrans' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.supported_preTrans
/-- info: 'MonoidProduct.Tropical.ExactHistory.supported_transcript' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.supported_transcript
