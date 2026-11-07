import MonoidProduct.Dyck.FixedHeight.GeneralSamplerMixture

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Dense fallback with literally unchanged original eligible starts -/
namespace MonoidProduct.FixedHeight.GeneralDense
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped

/-- Enlarge only the public carrier. Even eligible starts outside the host are
retained literally, so the original EMPTY verifier is unchanged by definition. -/
def mask (J : Window) (S : PublicMask) : PublicMask :=
  ⟨S.carrier ∪ J.positions, S.starts,
    fun _ hi => Finset.mem_union_left _ (S.subset hi)⟩

/-- The eligible set is exactly original, not sampled or replaced by all positions. -/
@[simp] theorem mask_starts (J : Window) (S : PublicMask) : (mask J S).starts = S.starts := rfl

/-- The dense carrier has precisely physical length on every host subwindow. -/
theorem carrierSize_mask {H J : Window} (S : PublicMask) (hH : H.Within J) :
    carrierSize H (mask J S) = H.length := by
  have hs : H.positions ⊆ (mask J S).carrier := by
    intro i hi
    obtain ⟨hl, hr⟩ := mem_positions.mp hi
    exact Finset.mem_union_right _ (mem_positions.mpr ⟨hH.1.trans hl, hr.trans_le hH.2⟩)
  change ((mask J S).carrier ∩ H.positions).card = H.length
  rw [Finset.inter_eq_right.mpr hs]
  exact Nat.card_Ico _ _

/-- Dense replacement satisfies exact hereditary spacing at scale one. -/
theorem density (J : Window) (S : PublicMask) : GeneralCarrier 1 1 1 J (mask J S) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro H hH _
    rw [carrierSize_mask S hH]
    simp
  · intro H hH
    rw [carrierSize_mask S hH]
    simp

/-- All event counts, volumes and the source-EMPTY predicate are literally preserved. -/
theorem semantics (x : ℕ → LazyLetter) (J : Window) (S : PublicMask) (q : ℕ) :
    eventCount x J (mask J S).starts q = eventCount x J S.starts q ∧
    lowerEventVolume x J (mask J S).starts q = lowerEventVolume x J S.starts q :=
  ⟨rfl, rfl⟩

/-- A single publicly adequate dense branch; its actual per-W preparation remains explicit. -/
noncomputable def sampler {n : ℕ} (q : ℕ) (J : Window) (S : PublicMask)
    (P : PublicMask → ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n)) :
    Preparation (Fin n) LazyLetter (EligibleLiftOutput n) :=
  P (mask J S) (GeneralMixture.volumeFactor q*J.length)

/-- The dense allowance is adequate on every input with the unchanged original starts. -/
theorem allowance_adequate (q : ℕ) (x : ℕ → LazyLetter) (J : Window) (S : PublicMask) :
    lowerEventVolume x J (mask J S).starts (q+1) ≤ GeneralMixture.volumeFactor q*J.length :=
  GeneralMixture.volume_le_length q x J S.starts

/-- General sparse public probability c*b^(-alpha) of taking the dense branch. -/
noncomputable def probability (c α b : ℝ) : ℝ := c*b^(-α)

/-- The dense probability is positive and at most one half under public hypotheses. -/
theorem probability_bounds {c α b : ℝ} (hc : 0 < c) (hc1 : c ≤ 1/2)
    (hα : 0 ≤ α) (hb : 1 ≤ b) : 0 < probability c α b ∧ probability c α b ≤ 1/2 := by
  have hp := Real.rpow_pos_of_pos (show 0 < b by linarith) (-α)
  have hle := Real.rpow_le_one_of_one_le_of_nonpos hb (show -α ≤ 0 by linarith)
  unfold probability
  constructor <;> nlinarith

/-- The actual finite sparse/dense mixture uses one physical oracle and output alphabet. -/
noncomputable def augmented {n : ℕ} (c α b : ℝ) (hc : 0 < c) (hc1 : c ≤ 1/2)
    (hα : 0 ≤ α) (hb : 1 ≤ b)
    (sparse dense : Preparation (Fin n) LazyLetter (EligibleLiftOutput n)) :
    Preparation (Fin n) LazyLetter (EligibleLiftOutput n) :=
  let h := probability_bounds hc hc1 hα hb
  denseAugmented (probability c α b) h.1.le (by linarith [h.2]) sparse dense

/-- Sparse and dense good-mass estimates refer to the same actual preparation. -/
theorem augmented_good {n : ℕ} {c α b s d : ℝ} (hc : 0 < c) (hc1 : c ≤ 1/2)
    (hα : 0 ≤ α) (hb : 1 ≤ b)
    (sparse dense : Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (x : M2Word n) (E : EligibleLiftOutput n → Prop)
    (hs : s ≤ prepEventMass sparse x E) (hd : d ≤ prepEventMass dense x E) :
    s/2 ≤ prepEventMass (augmented c α b hc hc1 hα hb sparse dense) x E ∧
    c*d*b^(-α) ≤ prepEventMass (augmented c α b hc hc1 hα hb sparse dense) x E := by
  have h := probability_bounds hc hc1 hα hb
  constructor
  · have hh := denseAugmented_sparse_good (probability c α b) h.1.le
      (by linarith [h.2]) h.2 sparse dense x E
    dsimp [augmented]
    linarith
  · have hh := denseAugmented_dense_good (probability c α b) h.1.le
      (by linarith [h.2]) sparse dense x E
    have hm := mul_le_mul_of_nonneg_left hd h.1.le
    dsimp [augmented]
    unfold probability at hm hh ⊢
    nlinarith

/-- Exact raw charge averaging retains the same original EMPTY verifier. -/
theorem augmented_charge {n : ℕ} {c α b : ℝ} (hc : 0 < c) (hc1 : c ≤ 1/2)
    (hα : 0 ≤ α) (hb : 1 ≤ b)
    (sparse dense : Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (x : M2Word n) (V : EligibleLiftOutput n → ℝ) :
    preparationCharge (augmented c α b hc hc1 hα hb sparse dense) x V =
      (1-probability c α b)*preparationCharge sparse x V+
      probability c α b*preparationCharge dense x V :=
  by
    have h := probability_bounds hc hc1 hα hb
    exact denseAugmented_charge _ h.1.le (by linarith [h.2]) _ _ _ _

/-- Any two all-input profiles fund the actual mixture before purification. -/
theorem augmented_charge_le {n : ℕ} {c α b A B : ℝ} (hc : 0 < c) (hc1 : c ≤ 1/2)
    (hα : 0 ≤ α) (hb : 1 ≤ b)
    (sparse dense : Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (x : M2Word n) (V : EligibleLiftOutput n → ℝ) (hA : 0 ≤ A)
    (hs : preparationCharge sparse x V ≤ A)
    (hd : probability c α b*preparationCharge dense x V ≤ B) :
    preparationCharge (augmented c α b hc hc1 hα hb sparse dense) x V ≤ A+B :=
  by
    have h := probability_bounds hc hc1 hα hb
    exact denseAugmented_charge_le _ h.1.le (by linarith [h.2]) _ _ _ _ hA hs hd

/-- Weighted dense root work is paid at the original carrier scale with explicit G. -/
theorem weighted_sqrt_length {G b k L : ℕ} {c α : ℝ} (hc : 0 ≤ c)
    (hb : 0 < b) (hL : L ≤ G*b*k) :
    probability c α b*Real.sqrt L ≤
      c*Real.sqrt G*(b:ℝ)^(1/2-α)*Real.sqrt k := by
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hs : Real.sqrt L ≤ Real.sqrt G*Real.sqrt ((b:ℝ)*k) := by
    calc
      _ ≤ Real.sqrt ((G:ℝ)*((b:ℝ)*k)) := Real.sqrt_le_sqrt (by exact_mod_cast (show L ≤ G*(b*k) by simpa only [Nat.mul_assoc] using hL))
      _ = _ := Real.sqrt_mul (Nat.cast_nonneg G) _
  have hp : 0 ≤ probability c α b := by unfold probability; positivity
  apply (mul_le_mul_of_nonneg_left hs hp).trans
  apply le_of_eq
  have he := dense_probability_sqrt (α:=α) hbR (Nat.cast_nonneg k)
  unfold probability
  calc
    _ = c*Real.sqrt G*((b:ℝ)^(-α)*Real.sqrt ((b:ℝ)*k)) := by ring
    _ = _ := by rw [he]; ring

end MonoidProduct.FixedHeight.GeneralDense
