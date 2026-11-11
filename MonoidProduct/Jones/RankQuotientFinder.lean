/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.RankZero
import MonoidProduct.Jones.QuotientExactValidity

/-!
# Concrete Jones rank quotients and conditional physical finders

The concrete stacked diagrams and their rank-collapse quotient instantiate the
generic physical finder and actual-product recovery. A nonzero quotient class
lifts uniquely to its actual diagram. The only algorithmic input is an explicit
full-product preparation family for this very quotient. This module does not
construct that family or assert an unconditional Jones root-query algorithm.
-/

namespace MonoidProduct.Jones

/-- Classical finite enumeration of the already proved finite diagram type. -/
noncomputable instance diagramFintype (w : ℕ) : Fintype (Diagram w) := Fintype.ofFinite _

/-- Equality of fixed-width diagrams is decidable on this finite type. -/
noncomputable instance diagramDecidableEq (w : ℕ) : DecidableEq (Diagram w) := Classical.decEq _

/-- Classical finite enumeration of the concrete rank-collapse quotient. -/
noncomputable instance rankQuotientFintype (w p : ℕ) :
    Fintype (Diagram.RankQuotient w p) := Fintype.ofFinite _

/-- Decidable equality for concrete rank-quotient outputs. -/
noncomputable instance rankQuotientDecidableEq (w p : ℕ) :
    DecidableEq (Diagram.RankQuotient w p) := Classical.decEq _

namespace RankFinder
open Diagram QuotientSearch
open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
attribute [local instance] Classical.propDecidable

variable {w p : ℕ} [Fact (w % 2 ≤ p)] [Fact (p < w)]

/-- Every nonzero concrete rank-quotient value has its unique actual diagram
as a lift. An arbitrary representative at zero keeps the map total. -/
noncomputable def rankLift : NonzeroLift (rankProjection (n := w) p) where
  lift q := (rankProjection_surjective p q).choose
  correct d hd := by
    have hgt : p < d.rank := by
      have hn : ¬d.rank ≤ p := fun h => hd ((rankProjection_eq_zero_iff d).mpr h)
      omega
    have he := (rankProjection_surjective p (rankProjection p d)).choose_spec
    exact ((rankProjection_eq_iff_of_rank_gt hgt).mp he.symm).symm

/-- The supplied algorithmic interface is for the actual rank quotient of the
concrete Jones monoid. This declaration supplies no such family by itself. -/
abbrev RankProductFamily {S : Type} [Fintype S] [DecidableEq S] (letter : S → Diagram w) :=
  WordFamily (rankProjection p ∘ letter)

variable {S : Type} [Fintype S] [DecidableEq S]

/-- Rank at most the threshold for an actual physical interval is exactly zero
in its concrete rank quotient. The physical letters are never compressed. -/
theorem product_zero_iff (letter : S → Diagram w) {n : ℕ} (x : Fin n → S) (a b : ℕ) :
    product (rankProjection p ∘ letter) x ⟨a, b⟩ = 0 ↔
      (winProd letter x a b).rank ≤ p := by
  rw [← map_winProd (rankProjection p) letter x]
  exact rankProjection_eq_zero_iff _

/-- A literal physical rank-minimal interval, specified only by actual stacked
diagram products and their through-string ranks. -/
def RankMinimal (p : ℕ) (letter : S → Diagram w) {n : ℕ}
    (x : Fin n → S) (a b : ℕ) : Prop :=
  a < b ∧ (winProd letter x a b).rank ≤ p ∧
    p < (winProd letter x (a + 1) b).rank ∧ p < (winProd letter x a (b - 1)).rank

/-- Generic quotient minimality is exactly concrete Jones rank minimality. -/
theorem minimal_iff_rankMinimal (letter : S → Diagram w) {n : ℕ}
    (x : Fin n → S) (a b : ℕ) :
    Minimal (rankProjection p ∘ letter) x a b ↔ RankMinimal p letter x a b := by
  rw [QuotientSearch.minimal_iff]
  simp only [RankMinimal, ne_eq, product_zero_iff, not_le]

/-- Every proper contained subinterval of a rank-minimal hull stays strictly
above the rank threshold, not just the two endpoint deletions. -/
theorem RankMinimal.proper_rank_gt (letter : S → Diagram w) {n : ℕ}
    {x : Fin n → S} {a b : ℕ} (h : RankMinimal p letter x a b)
    {c d : ℕ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hp : a < c ∨ d < b) : p < (winProd letter x c d).rank := by
  have hm := (minimal_iff_rankMinimal letter x a b).mpr h
  have hn := hm.proper_nonzero hac hcd hdb hp
  exact lt_of_not_ge (fun hr => hn ((product_zero_iff letter x c d).mpr hr))

/-- A rank drop exists in a physical host exactly when that host contains a
rank-minimal interval; this follows from actual Jones product ranks. -/
theorem rank_le_iff_contains (letter : S → Diagram w) {n : ℕ}
    (x : Fin n → S) (J : Window) :
    (winProd letter x J.lo J.hi).rank ≤ p ↔
      ∃ a b, RankMinimal p letter x a b ∧ J.lo ≤ a ∧ b ≤ J.hi := by
  rw [← product_zero_iff, zero_iff_contains_minimal]
  simp only [minimal_iff_rankMinimal]

/-- The canonical first output is a genuine concrete rank-minimal hull, and
its start precedes every other contained concrete rank-minimal hull. -/
theorem firstSpec_sound (letter : S → Diagram w) {n : ℕ}
    (J : Window) (hhi : J.hi ≤ n) (x : Fin n → S) (e : BoundaryPair n)
    (he : firstSpec (letter := rankProjection p ∘ letter) J hhi x = some e) :
    RankMinimal p letter x e.1.val e.2.val ∧ J.lo ≤ e.1.val ∧ e.2.val ≤ J.hi ∧
      ∀ a b, RankMinimal p letter x a b → J.lo ≤ a → b ≤ J.hi → e.1.val ≤ a := by
  have h := firstSpec_some J hhi x e he
  refine ⟨(minimal_iff_rankMinimal letter x _ _).mp h.minimal, h.lo_le, h.hi_le, ?_⟩
  intro a b hab ha _hb
  exact h.start_le ((minimal_iff_rankMinimal letter x a b).mpr hab) ha

/-- The canonical last output is genuinely rank-minimal and ends after every
other contained concrete rank-minimal hull, including overlapping ones. -/
theorem lastSpec_sound (letter : S → Diagram w) {n : ℕ}
    (J : Window) (hhi : J.hi ≤ n) (x : Fin n → S) (e : BoundaryPair n)
    (he : lastSpec (letter := rankProjection p ∘ letter) J hhi x = some e) :
    RankMinimal p letter x e.1.val e.2.val ∧ J.lo ≤ e.1.val ∧ e.2.val ≤ J.hi ∧
      ∀ a b, RankMinimal p letter x a b → J.lo ≤ a → b ≤ J.hi → b ≤ e.2.val := by
  have h := lastSpec_some J hhi x e he
  refine ⟨(minimal_iff_rankMinimal letter x _ _).mp h.minimal, h.lo_le, h.hi_le, ?_⟩
  intro a b hab _ha hb
  exact h.finish_ge ((minimal_iff_rankMinimal letter x a b).mpr hab) hb

/-- Given a verified full-product family for this concrete rank quotient,
the first physical finder returns its canonical rank-minimal hull or NONE. -/
theorem findFirst_correct (letter : S → Diagram w) (F : RankProductFamily (p := p) letter)
    {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (depth : ℕ) (x : Fin n → S) :
    1 - 5 * (1 / 8 : ℝ)^(depth + 3) ≤
      (QuotientSearch.findFirst F.toBlocks J hhi depth).prob x
        (firstSpec (letter := rankProjection p ∘ letter) J hhi x) :=
  QuotientSearch.findFirst_correct F.toBlocks J hhi depth x

/-- The symmetric physical last finder requires only the same lower quotient
family; it introduces no higher-rank product oracle. -/
theorem findLast_correct (letter : S → Diagram w) (F : RankProductFamily (p := p) letter)
    {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (depth : ℕ) (x : Fin n → S) :
    1 - 5 * (1 / 8 : ℝ)^(depth + 3) ≤
      (QuotientSearch.findLast F.toBlocks J hhi depth).prob x
        (lastSpec (letter := rankProjection p ∘ letter) J hhi x) :=
  QuotientSearch.findLast_correct F.toBlocks J hhi depth x

/-- Conditional exact-output dual for the first concrete Jones rank-minimal
hull, with a length-independent root-span coefficient from the supplied family. -/
theorem firstSpec_hasDual (letter : S → Diagram w) (F : RankProductFamily (p := p) letter)
    {n : ℕ} (J : Window) (hhi : J.hi ≤ n) :
    HasDual (firstSpec (letter := rankProjection p ∘ letter) J hhi)
      (21120 * F.coefficient * Real.sqrt (J.length : ℝ)) :=
  QuotientSearch.firstSpec_hasDual F.toBlocks J hhi

/-- Conditional exact-output dual for the last concrete Jones rank-minimal hull. -/
theorem lastSpec_hasDual (letter : S → Diagram w) (F : RankProductFamily (p := p) letter)
    {n : ℕ} (J : Window) (hhi : J.hi ≤ n) :
    HasDual (lastSpec (letter := rankProjection p ∘ letter) J hhi)
      (21120 * F.coefficient * Real.sqrt (J.length : ℝ)) :=
  QuotientSearch.lastSpec_hasDual F.toBlocks J hhi

/-- The local label validator checks a genuinely rank-minimal hull and its
actual stacked Jones diagram, not merely its collapsed quotient value. -/
theorem productLabelValid_eq (letter : S → Diagram w) {n : ℕ}
    (a b : Fin (n + 1)) (v : Diagram w) (x : Fin n → S) :
    productLabelValid (rankProjection p) letter a b v x =
      decide (RankMinimal p letter x a.val b.val ∧ winProd letter x a.val b.val = v) := by
  classical
  unfold productLabelValid
  apply Bool.decide_congr
  rw [minimal_iff_rankMinimal]

/-- Exact total physical validity dual for a proposed rank-minimal Jones hull
and original diagram label. The nonzero lift is proved by rank congruence. -/
theorem productLabelValid_hasDual (letter : S → Diagram w)
    (F : RankProductFamily (p := p) letter) {n : ℕ}
    (a b : Fin (n + 1)) (v : Diagram w) :
    HasDual (productLabelValid (rankProjection p) letter a b v)
      ((64 * F.coefficient + 8) * Real.sqrt ((b.val - a.val : ℕ) : ℝ)) :=
  QuotientSearch.productLabelValid_hasDual (rankProjection p) rankLift letter F.toBlocks a b v

/-- Actual product recovery on any concrete rank-minimal hull uses the same
lower quotient family and one original physical endpoint read. -/
theorem recoverProduct_correct (letter : S → Diagram w) (F : RankProductFamily (p := p) letter)
    {n : ℕ} (a b : Fin (n + 1)) (depth : ℕ) (x : Fin n → S)
    (h : RankMinimal p letter x a.val b.val) :
    1 - (1 / 8 : ℝ)^(depth + 1) ≤
      (recoverProduct (rankProjection p) rankLift letter F.toBlocks a b depth).prob x
        (winProd letter x a.val b.val) := by
  have hm := (minimal_iff_rankMinimal letter x a.val b.val).mpr h
  exact QuotientSearch.recoverProduct_correct (rankProjection p) rankLift letter F.toBlocks
    a b depth x hm.lt hm.deleteRight

end RankFinder
end MonoidProduct.Jones
