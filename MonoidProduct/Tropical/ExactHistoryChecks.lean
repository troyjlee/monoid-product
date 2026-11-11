import MonoidProduct.Tropical.ExactHistoryRandom

set_option linter.style.header false

/-! Focused constructive regression checks for exact-history composition. -/

namespace MonoidProduct.Tropical.ExactHistory.Checks

open QuantumQueryComplexity
open scoped BigOperators

/-- A physical query has an explicit one-dimensional factor of load one. -/
private def queryDual {I S X : Type} [Fintype I] [DecidableEq I]
    [DecidableEq S] [Fintype X] (read : X → I → S) (q : I) :
    DualPairOn read Unit (fun x => read x q) where
  u _ i _ := if i = q then 1 else 0
  v _ i _ := if i = q then 1 else 0
  constraint x y := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hq
      exact False.elim (hq (Finset.mem_univ q))

private theorem queryProfile {I S X : Type} [Fintype I]
    [DecidableEq S] [Fintype X]
    (read : X → I → S) (q : I) :
    HasProfile read (fun x => read x q) (fun _ => 1) := by
  classical
  refine ⟨Unit, inferInstance, queryDual read q, ?_, ?_⟩ <;>
    intro x <;> simp [queryDual, mul_ite]

abbrev Bits := Fin 2 → Bool

/-- A genuine adaptive branch: after reading bit zero, read bit one only on
the true fiber; the false fiber is a halted, constant call with zero profile. -/
private theorem adaptiveBranch (b : Bool) :
    HasProfile (fiberRead (id : Bits → Fin 2 → Bool) (fun x => x 0) b)
      (fun z => z.val 0 && z.val 1) (fun z => if z.val 0 then 1 else 0) := by
  cases b
  · have hc := HasProfile.const
      (fiberRead (id : Bits → Fin 2 → Bool) (fun x => x 0) false)
      (fun z => z.val 0 && z.val 1) (fun x y => by simp [x.property, y.property])
    exact hc.mono fun x => by simp [x.property]
  · have hq := queryProfile
      (fiberRead (id : Bits → Fin 2 → Bool) (fun x => x 0) true) (1 : Fin 2)
    have hr := hq.ofKer (g := fun z => z.val 0 && z.val 1)
      (fun x y => by simp [fiberRead, x.property, y.property])
    exact hr.mono fun x => by simp [x.property]

/-- Adaptive composition pays 1 or 2 on the actual input, not the sum of
both branches. The final projection costs a single factor two. -/
example : HasProfile (id : Bits → Fin 2 → Bool)
    (fun x => x 0 && x 1) (fun x => 2 * (1 + if x 0 then 1 else 0)) := by
  have h := (queryProfile (id : Bits → Fin 2 → Bool) (0 : Fin 2)).descriptorCompose
    (g := fun x : Bits => x 0 && x 1)
    (d := fun x : Bits => if x 0 then 1 else 0) (fun b => adaptiveBranch b)
  exact h.output _ fun x y hxy => congrArg Prod.snd hxy

/-- Full horizon composition of two raw calls, with an infinite ambient
output type. No output-type finiteness premise is needed. -/
example : HasProfile (id : Bits → Fin 2 → Bool)
    (fun x => if x 0 && x 1 then (7 : ℕ) else 11) (fun _ => 4) := by
  have h := profile_output (read := (id : Bits → Fin 2 → Bool))
    (fun j x => x j) false (fun _ _ => 1)
    (fun x => if x 0 && x 1 then (7 : ℕ) else 11) (fun _ => 2)
    (fun j t => queryProfile (fiberRead id (preTrans (fun j x => x j) false j.val) t) j)
    (fun x y hxy => by
      have hx : x = y := hxy
      rw [hx])
    (fun _ => by norm_num [Fin.sum_univ_two])
  convert h using 1; norm_num

/-- A zero-stage transcript is valid and costs zero, including the final mask. -/
example : HasProfile (id : Bits → Fin 2 → Bool) (fun _ => (5 : ℕ)) (fun _ => 0) := by
  have h := profile_output (read := (id : Bits → Fin 2 → Bool))
    (m := 0) (fun j => Fin.elim0 j) false (fun j => Fin.elim0 j)
    (fun _ => (5 : ℕ)) (fun _ => 0)
    (fun j => Fin.elim0 j) (fun _ _ _ => rfl) (fun _ => by simp)
  convert h using 1; norm_num

/-- A nonuniform public distribution with a zero-probability seed is allowed. -/
example : HasProfile (id : Bits → Fin 2 → Bool) (fun x => x 0) (fun _ => 1) := by
  have h := HasProfile.average (R := Bool) (fun b => if b then 1 else 0)
    (by intro b; cases b <;> norm_num)
    (by simp) (fun _ _ => 1)
    (fun _ => queryProfile (id : Bits → Fin 2 → Bool) (0 : Fin 2))
  exact h.mono fun _ => by simp

end MonoidProduct.Tropical.ExactHistory.Checks

#print axioms MonoidProduct.Tropical.ExactHistory.HasProfile.descriptorCompose
#print axioms MonoidProduct.Tropical.ExactHistory.maskOutput
#print axioms MonoidProduct.Tropical.ExactHistory.maskOutput_sum_u_sq
#print axioms MonoidProduct.Tropical.ExactHistory.maskOutput_sum_v_sq
#print axioms MonoidProduct.Tropical.ExactHistory.profile_preTrans
#print axioms MonoidProduct.Tropical.ExactHistory.profile_transcript
#print axioms MonoidProduct.Tropical.ExactHistory.profile_output
#print axioms MonoidProduct.Tropical.ExactHistory.averageDual
#print axioms MonoidProduct.Tropical.ExactHistory.averageDual_sum_u_sq
#print axioms MonoidProduct.Tropical.ExactHistory.averageDual_sum_v_sq
#print axioms MonoidProduct.Tropical.ExactHistory.HasProfile.average
#print axioms MonoidProduct.Tropical.ExactHistory.profile_publicSeed_output
