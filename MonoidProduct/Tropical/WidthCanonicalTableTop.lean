import MonoidProduct.Tropical.WidthCanonicalTable
import MonoidProduct.Tropical.WidthCanonicalTableBoundary

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Tropical.CappedProduct
open PureTransitionCodes GenericCanonical

/-- Decode the widest vector solely from its canonical radix descriptor.
Missing descriptors receive a harmless default vector. -/
noncomputable def canonicalBoundary {k n : ℕ} (d : WithBot CandidateKey) :
    Fin (n + 1) → Fin (k + 1) :=
  match decode (radixCode (k := k) (n := n)) d with
  | none => fun _ => 0
  | some p => boundary p

/-- The genuine canonical descriptor reconstructs an attaining original path
at every finite widest entry, including all input lengths. -/
theorem canonicalBoundary_valid {k n : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    {letter : S → TMat (k + 1)} (hL : ∀ a, IsPure (letter a)) (x : Fin n → S)
    (hne : linProd letter n x 0 (Fin.last k) ≠ ⊥) :
    canonicalBoundary (GenericCanonicalPath.canonical letter x) ∈
      tpathMono n 0 (Fin.last k) ∧
    tpathWeight letter x (canonicalBoundary (GenericCanonicalPath.canonical letter x)) =
      linProd letter n x 0 (Fin.last k) := by
  have hc : GenericCanonicalPath.canonical letter x ≠ ⊥ :=
    fun h => hne ((GenericCanonicalPath.canonical_eq_bot_iff hL x).mp h)
  obtain ⟨p, v, hp, hv, _, hd, ho⟩ := GenericCanonicalPath.canonical_attaining letter x hc
  simp only [canonicalBoundary, hd]
  refine ⟨boundary_mem p, ?_⟩
  rw [boundary_weight hL x hp, linProd_pure_top_eq hL]
  apply le_antisymm (weight_le_value _ p hp)
  apply value_le
  intro q hq
  exact ((ho q hq).1).trans hv.symm.le

/-- A full current-width table, decoded only from previous full tables, the
actual matrix and canonical descriptor. Its decoder never reads a word. -/
noncomputable def canonicalFullTable {k n : ℕ} (A B : FullTable (k + 1) n)
    (M : TMat (k + 2)) (d : WithBot CandidateKey) : FullTable (k + 2) n where
  matrix := M
  path s t := if s = 0 ∧ t = Fin.last (k + 1) then canonicalBoundary d
    else principalBoundary A B s t

/-- Two valid smaller tables and the actual canonical widest descriptor
construct all attaining current-width paths without a current witness premise. -/
theorem canonicalFullTable_valid {k n : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    {letter : S → TMat (k + 2)} (hL : ∀ a, IsPure (letter a))
    {x : Fin n → S} {A B : FullTable (k + 1) n}
    (hA : A.Valid (fun a => leadingPrincipal (letter a)) x)
    (hB : B.Valid (fun a => trailingPrincipal (letter a)) x) :
    (canonicalFullTable A B (linProd letter n x)
      (GenericCanonicalPath.canonical letter x)).Valid letter x := by
  refine ⟨rfl, ?_⟩
  intro s t hn
  change linProd letter n x s t ≠ ⊥ at hn
  by_cases h : s = 0 ∧ t = Fin.last (k + 1)
  · obtain ⟨rfl, rfl⟩ := h
    simpa only [canonicalFullTable, ite_true, and_self, true_and, eq_self] using
      canonicalBoundary_valid hL x hn
  · simpa only [canonicalFullTable, ite_eq_right h] using
      principalBoundary_valid (fun a => (hL a).toIsUtri) hA hB s t h hn

end MonoidProduct.Tropical.CappedProduct
