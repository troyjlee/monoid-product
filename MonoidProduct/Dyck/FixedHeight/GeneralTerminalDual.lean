import MonoidProduct.Dyck.FixedHeight.GeneralTerminalSemantics
import MonoidProduct.Dyck.FixedHeight.GeneralFinalValidityFinderDual

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Lower-height conditional root-cost fixed-count M_(q+1) terminal duals

Each recursion level calls the actual lower-M_q canonical event finder. Only
one suffix is retained, beginning at START+1. The public fixed cap controls
the number of adaptive levels, so the coefficient is independent of length.
-/
namespace MonoidProduct.FixedHeight.GeneralTerminal
variable {q : ℕ}
open QuantumQueryComplexity
attribute [local instance] Classical.propDecidable

/-- Multiply two non-overflow terminal outputs, propagating either overflow. -/
def boundedTerminalMul (p r : Option (DyckNF (q+1))) : Option (DyckNF (q+1)) :=
  p.bind fun a => r.map (a*·)

/-- The public branch selected by one canonical event-finder output. -/
noncomputable def boundedTerminalBranch (q : ℕ) {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n)
    (o : Option (SourceHull n)) (x : Word n) : Option (DyckNF (q+1)) :=
  match o with
  | none => some (generalLift (physicalProduct q (M2.extendWord x) J))
  | some e => if boundedTerminalGuard J e then
      boundedTerminalMul (some (generalLift (physicalProduct q (M2.extendWord x) ⟨J.lo,e.1.val+1⟩)))
        (boundedTerminalProduct q M ⟨e.1.val+1,J.hi⟩ hhi x)
    else none

/-- Fixed-cap root coefficient; it is independent of every physical window length. -/
noncomputable def boundedTerminalConstant (F : NativeBlockFamily q) (D : LowerProductDual q) : ℕ → ℝ
  | 0 => 0
  | M+1 => 2*(finderDualConstant F D+2*(2*D.coefficient+boundedTerminalConstant F D M))

/-- The coefficient for each public cap is nonnegative. -/
theorem boundedTerminalConstant_nonneg (F : NativeBlockFamily q) (D : LowerProductDual q) (M : ℕ) : 0 ≤ boundedTerminalConstant F D M := by
  induction M with
  | zero => exact le_rfl
  | succ M ih =>
    simp only [boundedTerminalConstant]
    positivity [finderDualConstant_pos F D,D.nonneg]

/-- Capped M_(q+1) evaluation has an lower-height conditional exact dual with physical root cost.
There is no assumption on event count, and no M_(q+1) product oracle in the proof. -/
theorem boundedTerminalProduct_hasDual (F : NativeBlockFamily q) (D : LowerProductDual q) {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n) :
    HasDual (boundedTerminalProduct q M J hhi)
      (boundedTerminalConstant F D M*Real.sqrt (J.length:ℝ)) := by
  induction M generalizing J with
  | zero => simpa [boundedTerminalProduct,boundedTerminalConstant] using
      (hasDual_const (f:=boundedTerminalProduct q 0 J hhi) (fun _ _ => rfl))
  | succ M ih =>
    have hC := boundedTerminalConstant_nonneg F D M
    have hL := D.nonneg
    have hbranch : ∀ o : Option (SourceHull n), HasDual (boundedTerminalBranch q M J hhi o)
        (2*(2*D.coefficient+boundedTerminalConstant F D M)*Real.sqrt (J.length:ℝ)) := by
      intro o
      cases o with
      | none =>
        have h := D.dual J hhi
        have hp := h.postcomp h.nonneg (fun p => some (generalLift p))
        apply (hp.ofEq (g:=boundedTerminalBranch q M J hhi none) (fun _ => rfl)).mono
        nlinarith [mul_nonneg hC (Real.sqrt_nonneg (J.length:ℝ)),
          mul_nonneg hL (Real.sqrt_nonneg (J.length:ℝ))]
      | some e =>
        by_cases hg : boundedTerminalGuard J e
        · have hpref : (M2.Window.mk J.lo (e.1.val+1)).length ≤ J.length := by
            dsimp [boundedTerminalGuard,M2.Window.length] at *; omega
          have hsuf : (M2.Window.mk (e.1.val+1) J.hi).length ≤ J.length := by
            dsimp [boundedTerminalGuard,M2.Window.length] at *; omega
          have hl := D.dual (n:=n) ⟨J.lo,e.1.val+1⟩ (by have := e.1.isLt; dsimp; omega)
          have hlp := hl.postcomp hl.nonneg (fun p => some (generalLift p))
          have hl' : HasDual (fun x : Word n => some (generalLift (physicalProduct q
              (M2.extendWord x) ⟨J.lo,e.1.val+1⟩))) (2*D.coefficient*Real.sqrt (J.length:ℝ)) := by
            apply hlp.mono
            have hs := Real.sqrt_le_sqrt (show ((M2.Window.mk J.lo (e.1.val+1)).length:ℝ) ≤
              (J.length:ℝ) by exact_mod_cast hpref)
            nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*D.coefficient by positivity)]
          have hr' : HasDual (boundedTerminalProduct q M ⟨e.1.val+1,J.hi⟩ hhi)
              (boundedTerminalConstant F D M*Real.sqrt (J.length:ℝ)) :=
            (ih ⟨e.1.val+1,J.hi⟩ hhi).mono (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (by exact_mod_cast hsuf)) hC)
          have h := HasDual.combine₂ boundedTerminalMul hl'.nonneg hr'.nonneg hl' hr'
          have hh := h.ofEq (g:=boundedTerminalBranch q M J hhi (some e))
            (fun _ => by simp only [boundedTerminalBranch,if_pos hg])
          convert hh using 1 <;> ring
        · have hz (x : Word n) : boundedTerminalBranch q M J hhi (some e) x = none := by
            simp [boundedTerminalBranch,hg]
          exact (hasDual_const (fun x y => (hz x).trans (hz y).symm)).mono (by positivity)
    have hj := (finderSpec_hasDual F D J hhi).adaptiveCall hbranch
    have h := hj.postcomp hj.nonneg Prod.snd
    have hh := h.ofEq (g:=boundedTerminalProduct q (M+1) J hhi) (fun x => by
      change boundedTerminalBranch q M J hhi (generalEventSearchSpec q J hhi x) x = _
      rw [boundedTerminalProduct]
      cases generalEventSearchSpec q J hhi x <;> simp [boundedTerminalBranch,boundedTerminalMul])
    convert hh using 1
    simp only [boundedTerminalConstant]
    ring

/-- Total verification of “count below M and reported M_(q+1) product correct” has
lower-height conditional root cost, including arbitrary erroneous terminal reports. -/
theorem boundedTerminalValidity_hasDual (hq : 0 < q) (F : NativeBlockFamily q) (D : LowerProductDual q) {n : ℕ} (M : ℕ) (J : M2.Window) (hhi : J.hi ≤ n)
    (p : DyckNF (q+1)) : HasDual (boundedTerminalValidity q (n:=n) M J p)
      (2*boundedTerminalConstant F D M*Real.sqrt (J.length:ℝ)) := by
  have h := boundedTerminalProduct_hasDual F D M J hhi
  have hp := h.postcomp h.nonneg (fun o : Option (DyckNF (q+1)) => o.any (fun v => decide (v=p)))
  convert hp.ofEq (g:=boundedTerminalValidity q M J p)
    (fun x => (boundedTerminalValidity_product hq M J hhi p x).symm) using 1 <;> ring

end MonoidProduct.FixedHeight.GeneralTerminal
