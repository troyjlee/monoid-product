import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerProbabilityLift
import MonoidProduct.Dyck.FixedHeight.EligibleLiftRecursion

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Central physical source ranks give the actual recursive progress predicate -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage

/-- Keeping the inclusive source prefix and deleting only its eligibility
retains exactly the earlier eligible source starts, even for overlapping hulls. -/
theorem prefix_source_starts {x : ℕ → LazyLetter} {J : Window} {E : Finset ℕ}
    {q : ℕ} {e : SignedEvent} (he : IsEvent x q e) (heJ : e.Within J) :
    eligibleEventStarts x (eventPrefix J e) (E.erase e.start) q =
      (eligibleEventStarts x J E q).filter (fun i => i < e.start) := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨hiE, g, hg, hgi, hgJ⟩ := mem_eligibleEventStarts.mp hi
    obtain ⟨hne, hiE⟩ := Finset.mem_erase.mp hiE
    have hfinish : g.finish ≤ e.finish := by have := hgJ.2; dsimp [eventPrefix] at this; omega
    have hstart : g.start ≤ e.start := by
      by_contra hn
      have h := event_finish_strictMono he hg (by omega)
      omega
    have hiLt : i < e.start := by omega
    exact Finset.mem_filter.mpr ⟨mem_eligibleEventStarts.mpr
      ⟨hiE, g, hg, hgi, hgJ.1, hfinish.trans_lt heJ.2⟩, hiLt⟩
  · intro hi
    obtain ⟨hiR, hiLt⟩ := Finset.mem_filter.mp hi
    obtain ⟨hiE, g, hg, hgi, hgJ⟩ := mem_eligibleEventStarts.mp hiR
    have hf := event_finish_strictMono hg he (by omega)
    exact mem_eligibleEventStarts.mpr ⟨Finset.mem_erase.mpr ⟨by omega, hiE⟩,
      g, hg, hgi, hgJ.1, by dsimp [eventPrefix]; omega⟩

/-- The retained prefix source count is precisely the pivot's original physical rank. -/
theorem prefix_source_count_rank {x : ℕ → LazyLetter} {J : Window} {E : Finset ℕ}
    {q : ℕ} {e : SignedEvent} (he : IsEvent x q e) (heJ : e.Within J) (heE : e.start ∈ E) :
    eventCount x (eventPrefix J e) (E.erase e.start) q =
      rank (eligibleEventStarts x J E q) e.start := by
  unfold eventCount
  rw [prefix_source_starts he heJ]
  exact cut_eq_rank (mem_eligibleEventStarts.mpr ⟨heE, e, he, rfl, heJ⟩)

/-- Central original source rank contracts both opposite-split child counts
by three quarters, with no hidden event-rank oracle in the preparation. -/
theorem central_split_counts {n : ℕ} (p : Parameters n) (x : M2Word n)
    (e f : SourceHull n) (hv : (EligibleLiftOutput.split e f).Valid 1 p.J p.S x)
    (hc : e.event.start ∈ centralStarts (sources p x)) :
    4 * liftCount 1 (eventPrefix p.J e.event) (deleteSourceStart p.S e) x ≤
      3 * liftCount 1 p.J p.S x ∧
    4 * liftCount 1 (eventSuffix p.J f.event) p.S x ≤ 3 * liftCount 1 p.J p.S x := by
  have hr := centralStarts_rank hc
  have hleft := prefix_source_count_rank hv.1.2.2.2.1 hv.1.2.1 hv.1.1
  have hsum := eventCount_split_source hv.1.2.2.2 hv.2 hv.1.2.1 hv.1.2.2.1 hv.1.1
  change _ = rank (sources p x) e.event.start at hleft
  change _ + _ + 1 = (sources p x).card at hsum
  change 4 * eventCount (extendWord x) (eventPrefix p.J e.event)
      (p.S.starts.erase e.event.start) 1 ≤ 3 * (sources p x).card ∧
    4 * eventCount (extendWord x) (eventSuffix p.J f.event) p.S.starts 1 ≤
      3 * (sources p x).card
  omega

/-- An END source cannot have middle-half rank once there are at least four sources. -/
theorem central_end_small {n : ℕ} (p : Parameters n) (x : M2Word n)
    (e : SourceHull n) (hv : (EligibleLiftOutput.endEvent e).Valid 1 p.J p.S x)
    (hc : e.event.start ∈ centralStarts (sources p x)) : liftCount 1 p.J p.S x < 4 := by
  have hr := centralStarts_rank hc
  have hleft := prefix_source_count_rank hv.2.1 hv.2.2.1 hv.1
  have hsum := eventCount_end_source hv.2 hv.1
  change _ = rank (sources p x) e.event.start at hleft
  change _ + 1 = (sources p x).card at hsum
  change (sources p x).card < 4
  omega

/-- Every measured central valid lift satisfies the exact recursive progress
predicate for any cutoff at least four, including END and terminal cases. -/
theorem CentralLift.progress {n : ℕ} (p : Parameters n) (x : M2Word n)
    (M : ℕ) (hM : 4 ≤ M) (o : EligibleLiftOutput n) (ho : CentralLift p x o) :
    EligibleLiftProgress 1 M p.J p.S x o := by
  intro a hm
  cases o with
  | fail => exact Fin.elim0 a
  | empty => exact Fin.elim0 a
  | pair e f => exact Fin.elim0 a
  | split e f =>
      have h := central_split_counts p x e f ho.1 ho.2
      fin_cases a
      · exact h.1
      · exact h.2
  | endEvent e =>
      have h := central_end_small p x e ho.1 ho.2
      omega

/-- The concrete raw sampler supplies the same valid-and-progress mass required
by the exact measured-to-purified eligible-lift interface. -/
theorem sampler_progress_probability {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hD : CarrierDensity p.b p.J p.S) {D : ℕ} (hcap : 1024 ≤ D)
    (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e) (M : ℕ) (hM : 4 ≤ M) (x : M2Word n)
    (hm : 0 < CarrierBase.localResetCount x p.J p.S)
    (hV : lowerEventVolume (extendWord x) p.J p.S.starts 2 ≤ p.W) :
    (1 / 10000000 : ℝ) ≤ prepEventMass (sampler p hJ D) x
      (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) := by
  apply (sampler_central_probability p hJ hD hcap ha hC he x hm hV).trans
  apply prepEventMass_mono
  exact fun o ho => ⟨ho.1, ho.progress p x M hM o⟩

end MonoidProduct.FixedHeight.EligibleOneIsolation
