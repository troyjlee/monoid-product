import MonoidProduct.Tropical.NodeProgramProfiles

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Clean-profile costs for the explicit dyadic access programs

The existing geometric bounds are now bounds on the composed clean factors
of the actual programs, conditional only on their individual node factors.
The abstract physical `read` map is unchanged. These theorems do not assume
or supply a higher-width saturation oracle or the exponential-width recurrence.
-/

namespace MonoidProduct.DyadicNode

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory
open scoped BigOperators

variable {L : ℕ} {I S X : Type} [Fintype I] [DecidableEq I] [DecidableEq S]
  [Fintype X] [DecidableEq X]

/-- Crossing search has clean profile `20 C √R` from its actual trace and
node profiles `C √|u|`. Node factors are needed only on reaching histories. -/
theorem crossingProgram_profile {read : X → I → S}
    (test : X → DyadicNode L → Bool) (c R : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hnode : NodeProgram.LocalProfiles read (crossingProgram L c R) test
      (fun u _ => C * Real.sqrt ((2 : ℝ) ^ u.height))) :
    HasProfile read (fun x => scanCrossing (test x) c R)
      (fun _ => 20 * C * Real.sqrt R) := by
  have h := NodeProgram.profile_run_bound (crossingProgram L c R) test
    (fun u _ => C * Real.sqrt ((2 : ℝ) ^ u.height)) hnode
    (fun _ => C * (10 * Real.sqrt R)) (fun x => by
      rw [List.sum_map_mul_left]
      exact mul_le_mul_of_nonneg_left (crossingProgram_sqrt_bound (test x) c R) hC)
  have hr := h.ofKer (g := fun x => scanCrossing (test x) c R) (fun x y => by
    simp only [run_crossingProgram])
  exact hr.mono fun _ => le_of_eq (by ring)

/-- Left-first eager descent has clean profile `16 C √|u|`, paying for both
child tests at each visited level and a single final output mask. -/
theorem descendLeftProgram_profile {read : X → I → S}
    (test : X → DyadicNode L → Bool) (d : ℕ) (u : DyadicNode L)
    (C : ℝ) (hC : 0 ≤ C)
    (hnode : NodeProgram.LocalProfiles read (descendLeftProgram d u) test
      (fun v _ => C * Real.sqrt ((2 : ℝ) ^ v.height))) :
    HasProfile read (fun x => descendLeft (test x) d u)
      (fun _ => 16 * C * Real.sqrt ((2 : ℝ) ^ u.height)) := by
  have h := NodeProgram.profile_run_bound (descendLeftProgram d u) test
    (fun v _ => C * Real.sqrt ((2 : ℝ) ^ v.height)) hnode
    (fun _ => C * (8 * Real.sqrt ((2 : ℝ) ^ u.height))) (fun x => by
      rw [List.sum_map_mul_left]
      exact mul_le_mul_of_nonneg_left (descendLeftProgram_sqrt_bound (test x) d u) hC)
  have hr := h.ofKer (g := fun x => descendLeft (test x) d u) (fun x y => by
    simp only [run_descendLeftProgram])
  exact hr.mono fun _ => le_of_eq (by ring)

/-- Right-first eager descent has the same clean profile `16 C √|u|`. -/
theorem descendRightProgram_profile {read : X → I → S}
    (test : X → DyadicNode L → Bool) (d : ℕ) (u : DyadicNode L)
    (C : ℝ) (hC : 0 ≤ C)
    (hnode : NodeProgram.LocalProfiles read (descendRightProgram d u) test
      (fun v _ => C * Real.sqrt ((2 : ℝ) ^ v.height))) :
    HasProfile read (fun x => descendRight (test x) d u)
      (fun _ => 16 * C * Real.sqrt ((2 : ℝ) ^ u.height)) := by
  have h := NodeProgram.profile_run_bound (descendRightProgram d u) test
    (fun v _ => C * Real.sqrt ((2 : ℝ) ^ v.height)) hnode
    (fun _ => C * (8 * Real.sqrt ((2 : ℝ) ^ u.height))) (fun x => by
      rw [List.sum_map_mul_left]
      exact mul_le_mul_of_nonneg_left (descendRightProgram_sqrt_bound (test x) d u) hC)
  have hr := h.ofKer (g := fun x => descendRight (test x) d u) (fun x y => by
    simp only [run_descendRightProgram])
  exact hr.mono fun _ => le_of_eq (by ring)

namespace WindowHullSearch

/-- First public-cover hull search has clean profile `32 C √|W|`. Its cover
and eager descent form one transcript, hence incur only one final mask. -/
theorem firstCoverProgram_profile {read : X → I → S}
    (test : X → DyadicNode L → Bool) (a b : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hnode : NodeProgram.LocalProfiles read (firstCoverProgram L a b) test
      (fun u _ => C * Real.sqrt (u.positions.card : ℝ))) :
    HasProfile read (fun x => firstViaCover (test x) a b)
      (fun _ => 32 * C * Real.sqrt ((window L a b).card : ℝ)) := by
  have h := NodeProgram.profile_run_bound (firstCoverProgram L a b) test
    (fun u _ => C * Real.sqrt (u.positions.card : ℝ)) hnode
    (fun _ => C * (16 * Real.sqrt ((window L a b).card : ℝ))) (fun x => by
      rw [List.sum_map_mul_left]
      exact mul_le_mul_of_nonneg_left (firstCoverProgram_sqrt_bound (test x) a b) hC)
  have hr := h.ofKer (g := fun x => firstViaCover (test x) a b) (fun x y => by
    simp only [run_firstCoverProgram])
  exact hr.mono fun _ => le_of_eq (by ring)

/-- Last public-cover hull search has the symmetric `32 C √|W|` profile. -/
theorem lastCoverProgram_profile {read : X → I → S}
    (test : X → DyadicNode L → Bool) (a b : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hnode : NodeProgram.LocalProfiles read (lastCoverProgram L a b) test
      (fun u _ => C * Real.sqrt (u.positions.card : ℝ))) :
    HasProfile read (fun x => lastViaCover (test x) a b)
      (fun _ => 32 * C * Real.sqrt ((window L a b).card : ℝ)) := by
  have h := NodeProgram.profile_run_bound (lastCoverProgram L a b) test
    (fun u _ => C * Real.sqrt (u.positions.card : ℝ)) hnode
    (fun _ => C * (16 * Real.sqrt ((window L a b).card : ℝ))) (fun x => by
      rw [List.sum_map_mul_left]
      exact mul_le_mul_of_nonneg_left (lastCoverProgram_sqrt_bound (test x) a b) hC)
  have hr := h.ofKer (g := fun x => lastViaCover (test x) a b) (fun x y => by
    simp only [run_lastCoverProgram])
  exact hr.mono fun _ => le_of_eq (by ring)

end WindowHullSearch

end MonoidProduct.DyadicNode
