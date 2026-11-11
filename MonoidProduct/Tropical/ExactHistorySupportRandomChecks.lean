import MonoidProduct.Tropical.NodeProgramSupportRandom
import MonoidProduct.Tropical.LocalQueryRead

set_option linter.style.header false

/-!
# Supported public-seed regressions

The same promised bit may be read through two distinct physical addresses.
A zero-weight seed contributes no physical support, whereas a nonuniform
positive mixture retains both addresses without increasing the unit load.
-/

namespace MonoidProduct.Tropical.ExactHistory.SupportRandomChecks

open MonoidProduct.Tropical.LocalQuery
open scoped BigOperators

private def repeatedBit (x : Bool) (_ : Fin 2) : Bool := x
private def address (r : Bool) : Fin 2 := if r then 1 else 0
private noncomputable def pointWeight (r : Bool) : ℝ := if r then 0 else 1
private noncomputable def mixedWeight (r : Bool) : ℝ := if r then 2 / 3 else 1 / 3

private theorem readProfile (r : Bool) :
    HasSupportedProfile repeatedBit id (fun _ => {address r}) (fun _ => 1) :=
  (supported_read repeatedBit (address r)).supportedProfile

example : HasSupportedProfile repeatedBit id (fun _ => {0}) (fun _ => 1) := by
  have h := HasSupportedProfile.average pointWeight
    (fun r => by cases r <;> norm_num [pointWeight])
    (by simp [pointWeight]) (fun r _ => {address r}) (fun _ _ => 1) readProfile
  apply h.mono
  · intro x; simp [pointWeight]
  · intro x i hi
    obtain ⟨r, hr, hi⟩ := hi
    cases r
    · simpa [address] using hi
    · exact (hr (by rfl)).elim

example : HasSupportedProfile repeatedBit id (fun _ => {0, 1}) (fun _ => 1) := by
  have h := HasSupportedProfile.average mixedWeight
    (fun r => by cases r <;> norm_num [mixedWeight])
    (by norm_num [mixedWeight]) (fun r _ => {address r}) (fun _ _ => 1) readProfile
  apply h.mono
  · intro x; norm_num [mixedWeight]
  · intro x i hi
    obtain ⟨r, _, hi⟩ := hi
    cases r <;> simp only [address, Set.mem_singleton_iff] at hi
    · simp [hi]
    · simp [hi]

example (x : Bool) : activeSeedSupport pointWeight (fun r _ => {address r}) x = {0} := by
  ext i
  simp only [activeSeedSupport, Set.mem_ofPred_eq, Bool.exists_bool]
  simp [pointWeight, address]

example (x : Bool) :
    activeSeedSupport (fun _ : Bool => (0 : ℝ)) (fun _ _ => Set.univ) x =
      (∅ : Set (Fin 2)) := by
  ext i
  simp [activeSeedSupport]

#print axioms HasSupportedProfile.average
#print axioms supported_publicSeed_output
#print axioms MonoidProduct.DyadicNode.NodeProgram.supported_publicSeed_run

end MonoidProduct.Tropical.ExactHistory.SupportRandomChecks
