import MonoidProduct.Dyck.FixedHeight.M3FinalValidity
import MonoidProduct.Dyck.FixedHeight.EligibleTwoScalePreparation
import MonoidProduct.Dyck.FixedHeight.PreparationChargeTools

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Measured final M₃ sampler assembly

The actual scale preparation is bound to actual finite hull preparations. The
fixed-count terminal is invoked only for the first tested NO (index zero), not
for arbitrary missing hulls or schedule exhaustion. The stop index and all
measured branch histories are retained before the final classical readout.
No good-output probability or cost estimate for the supplied hull stages is
assumed by this assembly.
-/
namespace MonoidProduct.FixedHeight
attribute [local instance] Classical.decEq
open MonoidProduct.Infix.CappedQueryStopped
open EligibleTwoPhysicalStage

/-- The actual native bounded-count terminal, mapped to the common final alphabet. -/
noncomputable def m3FinalTerminal (M n : ℕ) :
    Preparation (Fin n) M2.LazyLetter (M3.HullOutput n) :=
  (boundedTerminalPreparation (n:=n) M (M2.hostWindow n) le_rfl).relabel m3FinalTerminalOutput

/-- A sampled signed level-two hull retains its original measured preparation. -/
noncomputable def m3FinalHulls {n : ℕ}
    (P : Preparation (Fin n) M2.LazyLetter (Option (SourceHull n))) :
    Preparation (Fin n) M2.LazyLetter (M3.HullOutput n) := P.relabel m3FinalHullOutput

/-- One measured stop continuation. Index zero alone invokes the terminal;
positive tested stops invoke their hull procedure; exhaustion returns failure. -/
noncomputable def m3FinalFinish {n t : ℕ} (M : ℕ)
    (hulls : Fin t → Preparation (Fin n) M2.LazyLetter (Option (SourceHull n)))
    (i : Fin (t+1)) : Preparation (Fin n) M2.LazyLetter (M3.HullOutput n) :=
  if i.val = 0 then m3FinalTerminal M n
  else if hi : i.val < t then m3FinalHulls (hulls ⟨i.val,hi⟩)
  else Preparation.pure none

/-- The final history contains the actual scale stop and actual measured output. -/
noncomputable def m3FinalSamplerHistory {n : ℕ} (M : ℕ) (F : EligibleTwoDetectorFamily)
    (p : Parameters n) (D : ℕ)
    (hulls : Fin (p.scaleDepth D) → Preparation (Fin n) M2.LazyLetter (Option (SourceHull n))) :
    Preparation (Fin n) M2.LazyLetter (Fin (p.scaleDepth D+1) × M3.HullOutput n) :=
  (boundedScalePreparation F p D).bind fun i =>
    (m3FinalFinish M hulls i).relabel (fun o => (i,o))

/-- Final M₃ readout of the real measured scale and continuation histories. -/
noncomputable def m3FinalSampler {n : ℕ} (M : ℕ) (F : EligibleTwoDetectorFamily)
    (p : Parameters n) (D : ℕ)
    (hulls : Fin (p.scaleDepth D) → Preparation (Fin n) M2.LazyLetter (Option (SourceHull n))) :
    Preparation (Fin n) M2.LazyLetter (M3.HullOutput n) :=
  (m3FinalSamplerHistory M F p D hulls).relabel Prod.snd

/-- The retained stop index has exactly the actual scale law and conditional branch law. -/
theorem m3FinalSamplerHistory_prob {n : ℕ} (M : ℕ) (F : EligibleTwoDetectorFamily)
    (p : Parameters n) (D : ℕ)
    (hulls : Fin (p.scaleDepth D) → Preparation (Fin n) M2.LazyLetter (Option (SourceHull n)))
    (x : Word n) (i : Fin (p.scaleDepth D+1)) (o : M3.HullOutput n) :
    (m3FinalSamplerHistory M F p D hulls).prob x (i,o) =
      (boundedScalePreparation F p D).prob x i*(m3FinalFinish M hulls i).prob x o := by
  classical
  simp only [m3FinalSamplerHistory,Preparation.bind_prob,Preparation.relabel_prob,Prod.mk.injEq]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Forgetting the stop label preserves the exact adaptive output law. -/
theorem m3FinalSampler_prob {n : ℕ} (M : ℕ) (F : EligibleTwoDetectorFamily)
    (p : Parameters n) (D : ℕ)
    (hulls : Fin (p.scaleDepth D) → Preparation (Fin n) M2.LazyLetter (Option (SourceHull n)))
    (x : Word n) (o : M3.HullOutput n) :
    (m3FinalSampler M F p D hulls).prob x o =
      ∑ i, (boundedScalePreparation F p D).prob x i*(m3FinalFinish M hulls i).prob x o := by
  classical
  rw [m3FinalSampler,Preparation.relabel_prob,Fintype.sum_prod_type]
  simp only [m3FinalSamplerHistory_prob]
  apply Finset.sum_congr rfl
  intro i _
  simpa using m3FinalSamplerHistory_prob M F p D hulls x i o

/-- The actual expected query cost is scale work plus measured continuation work. -/
theorem m3FinalSampler_cost {n : ℕ} (M : ℕ) (F : EligibleTwoDetectorFamily)
    (p : Parameters n) (D : ℕ)
    (hulls : Fin (p.scaleDepth D) → Preparation (Fin n) M2.LazyLetter (Option (SourceHull n)))
    (x : Word n) : (m3FinalSampler M F p D hulls).cost x =
      (boundedScalePreparation F p D).cost x +
        ∑ i, (boundedScalePreparation F p D).prob x i*(m3FinalFinish M hulls i).cost x := by
  exact Preparation.bind_cost (boundedScalePreparation F p D)
    (fun i => (m3FinalFinish M hulls i).relabel (fun o => (i,o))) x

end MonoidProduct.FixedHeight
