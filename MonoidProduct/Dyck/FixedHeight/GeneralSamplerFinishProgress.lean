import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinish

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual central source ranks imply generic recursive progress -/
namespace MonoidProduct.FixedHeight.GeneralFinish
open MonoidProduct.M2 CarrierBase CarrierThinning GeneralSamplerStage GeneralIsolation
open EligibleOneIsolation (centralStarts centralStarts_rank)
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- A central physical source contracts both opposite-split child counts by
three quarters at every level, retaining overlapping hulls in the prefix. -/
theorem central_split_counts {q n : ℕ} (J : Window) (S : PublicMask) (x : Word n)
    (e f : SourceHull n) (hv : (EligibleLiftOutput.split e f).Valid q J S x)
    (hc : e.event.start ∈ centralStarts (eligibleEventStarts (extendWord x) J S.starts q)) :
    4 * liftCount q (eventPrefix J e.event) (deleteSourceStart S e) x ≤
      3 * liftCount q J S x ∧
    4 * liftCount q (eventSuffix J f.event) S x ≤ 3 * liftCount q J S x := by
  have hr := centralStarts_rank hc
  have hleft := EligibleOneIsolation.prefix_source_count_rank hv.1.2.2.2.1 hv.1.2.1 hv.1.1
  have hsum := eventCount_split_source hv.1.2.2.2 hv.2 hv.1.2.1 hv.1.2.2.1 hv.1.1
  change _ = rank (eligibleEventStarts (extendWord x) J S.starts q) e.event.start at hleft
  change _ + _ + 1 = (eligibleEventStarts (extendWord x) J S.starts q).card at hsum
  change 4 * eventCount (extendWord x) (eventPrefix J e.event)
      (S.starts.erase e.event.start) q ≤ 3 * (eligibleEventStarts (extendWord x) J S.starts q).card ∧
    4 * eventCount (extendWord x) (eventSuffix J f.event) S.starts q ≤
      3 * (eligibleEventStarts (extendWord x) J S.starts q).card
  omega

/-- A central END source implies that the entire source family has fewer than four members. -/
theorem central_end_small {q n : ℕ} (J : Window) (S : PublicMask) (x : Word n)
    (e : SourceHull n) (hv : (EligibleLiftOutput.endEvent e).Valid q J S x)
    (hc : e.event.start ∈ centralStarts (eligibleEventStarts (extendWord x) J S.starts q)) :
    liftCount q J S x < 4 := by
  have hr := centralStarts_rank hc
  have hleft := EligibleOneIsolation.prefix_source_count_rank hv.2.1 hv.2.2.1 hv.1
  have hsum := eventCount_end_source hv.2 hv.1
  change _ = rank (eligibleEventStarts (extendWord x) J S.starts q) e.event.start at hleft
  change _ + 1 = (eligibleEventStarts (extendWord x) J S.starts q).card at hsum
  change (eligibleEventStarts (extendWord x) J S.starts q).card < 4
  omega

/-- Every actual central valid output satisfies the exact all-height recursive
progress predicate at every public terminal cutoff at least four. -/
theorem CentralLift.progress {q n : ℕ} (J : Window) (S : PublicMask) (x : Word n)
    (M : ℕ) (hM : 4 ≤ M) (o : EligibleLiftOutput n) (ho : CentralLift q J S x o) :
    EligibleLiftProgress q M J S x o := by
  intro a hm
  cases o with
  | fail => exact Fin.elim0 a
  | empty => exact Fin.elim0 a
  | pair e f => exact Fin.elim0 a
  | split e f =>
    have hc := central_split_counts J S x e f ho.1 ho.2
    fin_cases a
    · exact hc.1
    · exact hc.2
  | endEvent e =>
    have hc := central_end_small J S x e ho.1 ho.2
    omega

/-- The actual finished isolation preparation retains at least half of its
central pivot mass as valid-and-progress mass for the original eligible family. -/
theorem preparation_progress_mass {q G D n : ℕ}
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (D+2))
    (p : Parameters G D n) (hJ : p.J.lo ≤ p.J.hi) (t M : ℕ) (hM : 4 ≤ M) (x : Word n) :
    (1/2:ℝ) * prepEventMass (GeneralIsolation.preparation B F p hJ t) x
      (GoodPivot q p (centralStarts (sources q p x)) x) ≤
      prepEventMass (preparation B F p hJ t) x
        (fun o => o.Valid q p.J p.S x ∧ EligibleLiftProgress q M p.J p.S x o) := by
  apply (preparation_central_mass B F p hJ t x).trans
  apply prepEventMass_mono
  exact fun o ho => ⟨ho.1,ho.progress p.J p.S x M hM o⟩

end MonoidProduct.FixedHeight.GeneralFinish
