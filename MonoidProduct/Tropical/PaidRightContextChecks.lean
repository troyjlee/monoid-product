import MonoidProduct.Tropical.PaidRightContextPayload

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Kernel-checked regressions and axiom audit for paid retained right contexts. -/
namespace MonoidProduct.DyadicNode.PaidRightContextChecks
open PaidRightContext Tropical.LocalQuery Tropical.ExactHistory
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]

example (letter : S → TMat 4) (τ : ℝ) (x : Fin 8 → S) :
    payload (L := 3) letter τ none x = none := rfl

example (letter : S → TMat 4) (τ : ℝ) (x : Fin 1 → S) :
    hull (L := 0) letter τ (root 0) x = none := by
  simp [hull, root]

example {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin 1 → S) : discover (L := 0) letter τ x = none := by
  apply (discover_none_iff (L := 0) hL τ x).mpr
  exact not_saturated_leaf (L := 0) hL x τ (root 0) rfl

example {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin 8 → S) (τ : ℝ) :
    HasSupportedProfile read (fun x => context (L := 3) letter τ (read x))
      (fun _ => Set.univ)
      (fun _ => 72 * widthFourSaturationConstant * Real.sqrt (8 : ℝ)) :=
  supported_context (L := 3) hL read τ

example {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin 8 → S) {u : DyadicNode 3}
    (hu : discover letter τ x = some u) :
    payload (L := 3) letter τ (discover (L := 3) letter τ x) x =
      some (Tropical.CappedProduct.cap τ
        (intervalProduct (L := 3) letter x u.lo 8 (u.lo_lt_hi.le.trans u.hi_le_length) le_rfl)) :=
  payload_interval (L := 3) hL τ x hu

#print axioms discover_sound
#print axioms tail_hullFree
#print axioms tail_exact
#print axioms supported_discover
#print axioms supported_descriptor
#print axioms discover_none_iff
#print axioms root_negative
#print axioms hull_exact
#print axioms payload_exact
#print axioms supported_hull
#print axioms supported_payload
#print axioms supported_context
#print axioms node_interval
#print axioms payload_interval
#print axioms widest_cap
#print axioms payload_saturated
#print axioms payload_positive_iff
end MonoidProduct.DyadicNode.PaidRightContextChecks
