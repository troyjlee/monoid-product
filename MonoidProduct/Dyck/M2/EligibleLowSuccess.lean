import MonoidProduct.Dyck.M2.EligibleLowProgress
import MonoidProduct.Dyck.M2.EligibleProbabilityTools

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual constant valid-output probability on low eligible-active counts -/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion
attribute [local instance] Classical.propDecidable

/-- Below the fixed enumeration cap, the concrete separator has valid output
probability at least nine tenths. Missing enumeration positions and successor
mistakes are charged separately, with no assumption of certified exhaustion. -/
theorem eligibleSeparator_success_small {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (he : Function.Injective e) (x : Fin n → LazyLetter) (hs : activeListCount e x < 128) :
    (9 / 10 : ℝ) ≤ prepEventMass (eligibleSeparator hk e) x
      (fun p => p.Valid (listMask e) 128 x) := by
  let P := eligibleCollect hk e 128
  let Q : Finset (Fin k) × Bool → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
    fun o => if o.2 then lowPairList (o.1.toList.map e) else eligibleHigh hk e
  let bad : Finset (Fin k) × Bool → Prop := fun o => o.1.card < activeListCount e x
  have hbad : prepEventMass P x bad ≤ (128 / 6561 : ℝ) := by
    have h := eligibleCollect_defect_le hk e 128 x
    have heq : min (activeListCount e x) 128 = activeListCount e x := min_eq_left hs.le
    simpa only [heq, prepEventMass, prepExpectation, enumerationDefect, mul_ite,
      mul_one, mul_zero, P, bad, Nat.cast_ofNat] using h
  have hQ : ∀ o, P.prob x o ≠ 0 → ¬bad o →
      1 - (128 / 6561 : ℝ) ≤ prepEventMass (Q o) x (fun p => p.Valid (listMask e) 128 x) := by
    intro o hp hb
    obtain ⟨hv, hcap, _⟩ := eligibleCollect_support hk e 128 x o.1 o.2 hp
    have hsub : o.1 ⊆ activeListSet e x := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv a ha⟩
    have hcard : o.1.card = activeListCount e x := by
      have hle := Finset.card_le_card hsub
      rw [activeListSet_card] at hle
      change ¬o.1.card < activeListCount e x at hb
      omega
    have hF := collected_eq_active e x o.1 hv hcard
    have hflag : o.2 = true := by
      cases hb : o.2 with
      | true => rfl
      | false =>
        have heo : o = (o.1, false) := Prod.ext rfl hb
        rw [heo] at hp
        exact (hp (eligibleCollect_no_full hk e 128 x hs o.1)).elim
    have hcorrect := lowPairList_correct (o.1.toList.map e) x
    have hvalid := canonicalLowLabel_complete_valid e he x o.1 hF hs
    have hlabel := prepEventMass_ge_label (lowPairList (o.1.toList.map e)) x
      (fun p => p.Valid (listMask e) 128 x) (canonicalLowLabel x (o.1.toList.map e)) hvalid
    simp only [List.length_map, Finset.length_toList] at hcorrect
    have hcapR : (o.1.card : ℝ) ≤ 128 := by exact_mod_cast hcap
    simp only [Q, hflag, ite_true]
    linarith
  have h := prepEventMass_bind_except P Q x (fun p => p.Valid (listMask e) 128 x)
    bad (by norm_num : (0 : ℝ) ≤ 128 / 6561) hbad hQ
  change 1 - 128 / 6561 - 128 / 6561 ≤
    prepEventMass (eligibleSeparator hk e) x (fun p => p.Valid (listMask e) 128 x) at h
  linarith

end MonoidProduct.M2
