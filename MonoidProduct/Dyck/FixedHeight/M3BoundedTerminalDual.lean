import MonoidProduct.Dyck.FixedHeight.M3BoundedTerminal
import MonoidProduct.Dyck.FixedHeight.EventTwoSearchDual

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional root-cost fixed-count M₃ terminal duals

Each recursion level calls the actual lower-M₂ canonical event finder. Only
one suffix is retained, beginning at START+1. The public fixed cap controls
the number of adaptive levels, so the coefficient is independent of length.
-/
namespace MonoidProduct.FixedHeight
open QuantumQueryComplexity
attribute [local instance] Classical.propDecidable

/-- Multiply two non-overflow terminal outputs, propagating either overflow. -/
def boundedTerminalMul (p q : Option (DyckNF 3)) : Option (DyckNF 3) :=
  p.bind fun a => q.map (a*·)

/-- The public branch selected by one canonical event-finder output. -/
noncomputable def boundedTerminalBranch {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n)
    (o : Option (SourceHull n)) (x : Word n) : Option (DyckNF 3) :=
  match o with
  | none => some (liftTwo (physicalProduct 2 (M2.extendWord x) J))
  | some e => if boundedTerminalGuard J e then
      boundedTerminalMul (some (liftTwo (physicalProduct 2 (M2.extendWord x) ⟨J.lo,e.1.val+1⟩)))
        (boundedTerminalProduct M ⟨e.1.val+1,J.hi⟩ hhi x)
    else none

/-- Fixed-cap root coefficient; it is independent of every physical window length. -/
noncomputable def boundedTerminalConstant : ℕ → ℝ
  | 0 => 0
  | M+1 => 2*(eventTwoSearchDualConstant+2*(288*M2.lazySqrtConstant+boundedTerminalConstant M))

/-- The coefficient for each public cap is nonnegative. -/
theorem boundedTerminalConstant_nonneg (M : ℕ) : 0 ≤ boundedTerminalConstant M := by
  induction M with
  | zero => exact le_rfl
  | succ M ih =>
    simp only [boundedTerminalConstant]
    positivity [eventTwoSearchDualConstant_pos,M2.lazySqrtConstant_pos]

/-- Capped M₃ evaluation has an unconditional exact dual with physical root cost.
There is no assumption on event count, and no M₃ product oracle in the proof. -/
theorem boundedTerminalProduct_hasDual {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n) :
    HasDual (boundedTerminalProduct M J hhi)
      (boundedTerminalConstant M*Real.sqrt (J.length:ℝ)) := by
  induction M generalizing J with
  | zero => simpa [boundedTerminalProduct,boundedTerminalConstant] using
      (hasDual_const (f:=boundedTerminalProduct 0 J hhi) (fun _ _ => rfl))
  | succ M ih =>
    have hC := boundedTerminalConstant_nonneg M
    have hL := M2.lazySqrtConstant_pos.le
    have hbranch : ∀ o : Option (SourceHull n), HasDual (boundedTerminalBranch M J hhi o)
        (2*(288*M2.lazySqrtConstant+boundedTerminalConstant M)*Real.sqrt (J.length:ℝ)) := by
      intro o
      cases o with
      | none =>
        have h := physicalProduct_two_hasDual J hhi
        have hp := h.postcomp h.nonneg (fun p => some (liftTwo p))
        apply (hp.ofEq (g:=boundedTerminalBranch M J hhi none) (fun _ => rfl)).mono
        nlinarith [mul_nonneg hC (Real.sqrt_nonneg (J.length:ℝ)),
          mul_nonneg hL (Real.sqrt_nonneg (J.length:ℝ))]
      | some e =>
        by_cases hg : boundedTerminalGuard J e
        · have hpref : (M2.Window.mk J.lo (e.1.val+1)).length ≤ J.length := by
            dsimp [boundedTerminalGuard,M2.Window.length] at *; omega
          have hsuf : (M2.Window.mk (e.1.val+1) J.hi).length ≤ J.length := by
            dsimp [boundedTerminalGuard,M2.Window.length] at *; omega
          have hl := physicalProduct_two_hasDual (n:=n) ⟨J.lo,e.1.val+1⟩ (by have := e.1.isLt; dsimp; omega)
          have hlp := hl.postcomp hl.nonneg (fun p => some (liftTwo p))
          have hl' : HasDual (fun x : Word n => some (liftTwo (physicalProduct 2
              (M2.extendWord x) ⟨J.lo,e.1.val+1⟩))) (288*M2.lazySqrtConstant*Real.sqrt (J.length:ℝ)) := by
            apply hlp.mono
            have hs := Real.sqrt_le_sqrt (show ((M2.Window.mk J.lo (e.1.val+1)).length:ℝ) ≤
              (J.length:ℝ) by exact_mod_cast hpref)
            nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 288*M2.lazySqrtConstant by positivity)]
          have hr' : HasDual (boundedTerminalProduct M ⟨e.1.val+1,J.hi⟩ hhi)
              (boundedTerminalConstant M*Real.sqrt (J.length:ℝ)) :=
            (ih ⟨e.1.val+1,J.hi⟩ hhi).mono (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (by exact_mod_cast hsuf)) hC)
          have h := HasDual.combine₂ boundedTerminalMul hl'.nonneg hr'.nonneg hl' hr'
          have hh := h.ofEq (g:=boundedTerminalBranch M J hhi (some e))
            (fun _ => by simp only [boundedTerminalBranch,if_pos hg])
          convert hh using 1 <;> ring
        · have hz (x : Word n) : boundedTerminalBranch M J hhi (some e) x = none := by
            simp [boundedTerminalBranch,hg]
          exact (hasDual_const (fun x y => (hz x).trans (hz y).symm)).mono (by positivity)
    have hj := (eventTwoSearchSpec_hasDual J hhi).adaptiveCall hbranch
    have h := hj.postcomp hj.nonneg Prod.snd
    have hh := h.ofEq (g:=boundedTerminalProduct (M+1) J hhi) (fun x => by
      change boundedTerminalBranch M J hhi (eventTwoSearchSpec J hhi x) x = _
      rw [boundedTerminalProduct]
      cases eventTwoSearchSpec J hhi x <;> simp [boundedTerminalBranch,boundedTerminalMul])
    convert hh using 1
    simp only [boundedTerminalConstant]
    ring

/-- Total verification of “count below M and reported M₃ product correct” has
unconditional root cost, including arbitrary erroneous terminal reports. -/
theorem boundedTerminalValidity_hasDual {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n)
    (p : DyckNF 3) : HasDual (boundedTerminalValidity (n:=n) M J p)
      (2*boundedTerminalConstant M*Real.sqrt (J.length:ℝ)) := by
  have h := boundedTerminalProduct_hasDual M J hhi
  have hp := h.postcomp h.nonneg (fun o : Option (DyckNF 3) => o.any (fun v => decide (v=p)))
  convert hp.ofEq (g:=boundedTerminalValidity M J p)
    (fun x => (boundedTerminalValidity_product M J hhi p x).symm) using 1 <;> ring

end MonoidProduct.FixedHeight
