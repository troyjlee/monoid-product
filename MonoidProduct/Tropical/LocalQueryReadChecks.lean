import MonoidProduct.Tropical.LocalQueryRead
set_option linter.style.header false

/-! Regression checks for supported raw reads and exact descriptor-selected
witness reads, including the empty oracle and a zero-cost missing branch. -/

namespace MonoidProduct.Tropical.LocalQuery.ReadChecks
open QuantumQueryComplexity ExactHistory

-- A direct query is supported at the actual original address.
example : HasSupportedDual (id : (Fin 3 → Bool) → Fin 3 → Bool)
    (fun x => x 2) {(2 : Fin 3)} 1 := supported_read id 2

-- No query is required when an exact descriptor selects no address.
example : HasProfile (id : (Fin 0 → Bool) → Fin 0 → Bool)
    (fun x => selectedRead id (fun _ => ()) (fun _ => none) x) (fun _ => 0) := by
  have hc := HasProfile.const (id : (Fin 0 → Bool) → Fin 0 → Bool)
    (fun x => selectedRead id (fun _ => ()) (fun _ => none) x)
    (by intro x y; rfl)
  exact hc

-- The descriptor is kept: true inputs add a second raw query, false inputs do not.
example : HasProfile (id : (Fin 2 → Bool) → Fin 2 → Bool)
    (fun x => (x 0, selectedRead id (fun z => z 0)
      (fun b => if b then some 1 else none) x))
    (fun x => 1 + if x 0 then 1 else 0) := by
  have h := profile_append_selectedRead (supported_read
    (id : (Fin 2 → Bool) → Fin 2 → Bool) 0).hasProfile
    (fun b => if b then some 1 else none)
  exact h.mono fun x => by cases hx : x 0 <;> simp [selectedReadLoad, hx]

-- The coarse uniform envelope does not remove the retained descriptor.
example : HasDualOn (id : (Fin 2 → Bool) → Fin 2 → Bool)
    (fun x => (x 0, selectedRead id (fun z => z 0) (fun _ => some 1) x)) 2 := by
  have h := dual_append_selectedRead (supported_read
    (id : (Fin 2 → Bool) → Fin 2 → Bool) 0).hasDualOn (fun _ => some 1)
  convert h using 1 <;> norm_num

end MonoidProduct.Tropical.LocalQuery.ReadChecks
