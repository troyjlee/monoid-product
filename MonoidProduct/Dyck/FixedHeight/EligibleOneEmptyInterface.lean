import MonoidProduct.Dyck.FixedHeight.EligibleOneEmptyCharge

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Shared original-carrier EMPTY verifier interface for the actual sampler -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase CarrierDetectorStage
open Matrix QuantumQueryComplexity MonoidProduct.Infix.CappedQueryStopped

/-- One original-carrier inputwise EMPTY charge, shared across every mask and
both the sparse and dense branches of the preparation. -/
noncomputable def emptyOneValidityCost {n : ℕ} (K : ℝ) (b : ℕ)
    (J : Window) (S : PublicMask) (x : M2Word n) : ℝ :=
  if liftCount 1 J S x = 0 then
    K * Real.sqrt ((carrierSize J S : ℝ) + liftVolume 1 J S x)
  else K * Real.sqrt ((b : ℝ) * carrierSize J S) / Real.sqrt (liftCount 1 J S x : ℝ)

/-- Both source-count cases have nonnegative exact-validity charges. -/
theorem emptyOneValidityCost_nonneg {n : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (b : ℕ) (J : Window) (S : PublicMask) (x : M2Word n) :
    0 ≤ emptyOneValidityCost K b J S x := by
  unfold emptyOneValidityCost
  split_ifs <;> positivity

/-- The actual asymmetric EMPTY verifier exists on every original public carrier;
no guessed volume, selected mask or successful-history parameter enters it. -/
theorem exists_emptyOneVerifier :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n b : ℕ) (J : Window) (S : PublicMask),
      J.hi ≤ n → CarrierBase.EligibleDensity b J S →
      ∃ G : Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ,
        G.PosSemidef ∧
        (∀ x y, gramROn id G x y =
          if liftValidity 1 J S .empty x = liftValidity 1 J S .empty y then 0 else 1) ∧
        ∀ side x, gramCostOn G side x ≤ emptyOneValidityCost K b J S x := by
  obtain ⟨K, hK, h⟩ := exists_emptyOneValidityGram
  refine ⟨K, hK, ?_⟩
  intro n b J S hhi hD
  obtain ⟨G, hG, hR, hn, hp⟩ := h n b J S hhi hD
  refine ⟨G, hG, hR, ?_⟩
  intro side x
  unfold emptyOneValidityCost
  split_ifs with hx
  · exact hn side x hx
  · exact hp side x (Nat.pos_of_ne_zero hx)

/-- On positive source count, the real first-NO branch's probability-weighted
EMPTY charge obeys the same eighth-power profile as the scale estimator. -/
theorem firstNo_emptyOneValidityCost {n : ℕ} (F : DetectorFamily) (p : Parameters n)
    (D z : ℕ) (ha : 0 < p.a) (he : p.e = Nat.log 2 p.b + z)
    {K : ℝ} (hK : 0 ≤ K) (x : M2Word n)
    (hs : 0 < CarrierBase.localResetCount x p.J p.S) :
    (boundedScalePreparation F p D).prob x 0 * emptyOneValidityCost K p.b p.J p.S x ≤
      ((2 : ℝ) ^ (p.a + 1) * (1 / 2 : ℝ) ^ z) * K * Real.sqrt p.k *
        countEnvelope (1 / 8) (CarrierBase.localResetCount x p.J p.S) := by
  apply boundedScalePreparation_falseEmpty_charge F p D z ha he x hs hK
  have hs' : 0 < liftCount 1 p.J p.S x := by
    simpa only [liftCount, eventCount_one] using hs
  rw [emptyOneValidityCost, if_neg (ne_of_gt hs')]
  simp only [liftCount, eventCount_one]
  exact le_rfl

end MonoidProduct.FixedHeight
