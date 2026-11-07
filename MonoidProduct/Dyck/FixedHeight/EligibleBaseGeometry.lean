import MonoidProduct.Dyck.M2.EligibleWindowPreparation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Finite eligible-existence families on the original physical query coordinates -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix
open scoped Matrix


/-- Public carrier and independently deletable eligible starts. All physical letters,
including letters outside `starts`, remain visible to successor queries. -/
structure PublicMask where
  carrier : Finset ℕ
  starts : Finset ℕ
  subset : starts ⊆ carrier

instance : Coe PublicMask (Finset ℕ) := ⟨PublicMask.starts⟩

/-- The public scale is the carrier count, never the remaining eligible count. -/
def carrierSize (J : Window) (S : PublicMask) : ℕ := eligibleSize J S.carrier

/-- Eligible public positions form a subset of the fixed carrier positions. -/
theorem startsSize_le (J : Window) (S : PublicMask) :
    eligibleSize J S.starts ≤ carrierSize J S := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_inter.mpr ⟨S.subset (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hi).2⟩

/-- Every eligible position is a carrier position, without changing the word. -/
theorem mem_carrier_of_mem_eligible {J : Window} {S : PublicMask} {i : ℕ}
    (hi : i ∈ eligible J S.starts) : i ∈ eligible J S.carrier := by
  exact Finset.mem_inter.mpr ⟨S.subset (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hi).2⟩

/-- Deleting eligible starts preserves the public carrier exactly. -/
def PublicMask.restrictStarts (S : PublicMask) (E : Finset ℕ) (hE : E ⊆ S.starts) : PublicMask :=
  ⟨S.carrier, E, hE.trans S.subset⟩

/-- All recursive carrier scales are unchanged by deletion of eligibility. -/
@[simp] theorem carrierSize_restrictStarts (J : Window) (S : PublicMask)
    (E : Finset ℕ) (hE : E ⊆ S.starts) :
    carrierSize J (S.restrictStarts E hE) = carrierSize J S := rfl

/-- Physical eligible-reset count in the public recursive window. -/
noncomputable abbrev localResetCount {n : ℕ} (x : M2Word n) (J : Window) (S : PublicMask) : ℕ :=
  eligibleResetCount (extendWord x) J S

/-- Physical active-eligible count in the public recursive window. -/
abbrev localActiveCount {n : ℕ} (x : M2Word n) (J : Window) (S : PublicMask) : ℕ :=
  activeEligibleCount (extendWord x) J S

/-- Local sentinel outgoing-gap volume in the original physical coordinates. -/
noncomputable abbrev localVolume {n : ℕ} (x : M2Word n) (J : Window) (S : PublicMask) : ℕ :=
  eligibleVolume (extendWord x) J S

/-- The local eligible-existence predicate is true exactly when an eligible reset exists. -/
noncomputable def eligiblePredicate {n : ℕ} (J : Window) (S : PublicMask) (x : M2Word n) : Bool :=
  decide (0 < localResetCount x J S)

/-- Positive eligible-existence is exactly positive reset count. -/
@[simp] theorem eligiblePredicate_true {n : ℕ} {J : Window} {S : PublicMask} {x : M2Word n} :
    eligiblePredicate J S x = true ↔ 0 < localResetCount x J S := by simp [eligiblePredicate]

/-- Negative eligible-existence is exactly zero reset count. -/
@[simp] theorem eligiblePredicate_false {n : ℕ} {J : Window} {S : PublicMask} {x : M2Word n} :
    eligiblePredicate J S x = false ↔ localResetCount x J S = 0 := by simp [eligiblePredicate]

/-- Exact physical validity of a retained-endpoint opposite-sign separator. -/
def EligibleSplitValid {n : ℕ} (x : M2Word n) (J : Window) (S : PublicMask)
    (i j : Fin n) : Prop :=
  i.val ∈ eligible J S ∧ j.val ∈ J.positions ∧
    ConsecutiveActive (extendWord x) i.val j.val ∧ x i ≠ x j

/-- Public density is required throughout the physical recursion, not just at its root. -/
def EligibleDensity (b : ℕ) (J : Window) (S : PublicMask) : Prop :=
  1 ≤ b ∧ ∀ H : Window, H.Within J → 0 < carrierSize H S → H.length ≤ 16 * b * carrierSize H S

/-- Public density automatically restricts to each recursive subwindow. -/
theorem EligibleDensity.restrict {b : ℕ} {J H : Window} {S : PublicMask}
    (hD : EligibleDensity b J S) (hH : H.Within J) : EligibleDensity b H S := by
  refine ⟨hD.1, fun K hK hk => hD.2 K ⟨hH.1.trans hK.1, hK.2.trans hH.2⟩ hk⟩

/-- A valid local split satisfies the exact physical `r,s,k,V` conservation rules. -/
theorem eligibleSplit_geometry {n : ℕ} {x : M2Word n} {J : Window} {S : PublicMask}
    {i j : Fin n} (h : EligibleSplitValid x J S i j) :
    localResetCount x (J.leftChild i.val) S + localResetCount x (J.rightChild j.val) S =
      localResetCount x J S ∧
    localActiveCount x (J.leftChild i.val) S + localActiveCount x (J.rightChild j.val) S =
      localActiveCount x J S ∧
    carrierSize (J.leftChild i.val) S + carrierSize (J.rightChild j.val) S ≤ carrierSize J S ∧
    localVolume x (J.leftChild i.val) S + localVolume x (J.rightChild j.val) S ≤
      localVolume x J S := by
  have hg := opposite_split_conservation (S := S.starts)
    (Finset.mem_inter.mp h.1).2 h.2.1 h.2.2.1 (by simpa using h.2.2.2)
  exact ⟨hg.1, hg.2.1,
    eligibleSize_split_le (S := S.carrier) (Finset.mem_inter.mp h.1).2 h.2.1 h.2.2.1.1,
    hg.2.2.2⟩

/-- Both retained-endpoint split children are genuine, strictly shorter physical subwindows. -/
theorem eligibleSplit_windows {n : ℕ} {x : M2Word n} {J : Window} {S : PublicMask}
    {i j : Fin n} (h : EligibleSplitValid x J S i j) :
    (J.leftChild i.val).Within J ∧ (J.rightChild j.val).Within J ∧
      (J.leftChild i.val).length < J.length ∧ (J.rightChild j.val).length < J.length := by
  have hi := (mem_eligible.mp h.1).2
  have hj := mem_positions.mp h.2.1
  have hij := h.2.2.1.1
  dsimp [Window.Within, Window.leftChild, Window.rightChild, Window.length]
  omega

/-- A common valid pair label is positive, so it has zero overlap on opposite outputs. -/
theorem eligible_pair_positive {n M : ℕ} {J : Window} {S : PublicMask} {x : M2Word n}
    {i j : Fin n} {b : Bool} (h : (EligibleLabel.pair i j b).LocalValid J S M x) :
    eligiblePredicate J S x = true := by
  apply eligiblePredicate_true.mpr
  apply Finset.card_pos.mpr
  refine ⟨i.val, mem_eligibleResets.mpr ⟨h.1, j.val, h.2.1, h.2.2.1, ?_⟩⟩
  simpa using h.2.2.2.1.trans h.2.2.2.2.symm

/-- The local predicate has one finite oriented vector family on the original coordinates. -/
structure EligibleFamily (n : ℕ) (J : Window) (S : PublicMask) where
  dim : Type
  fintypeDim : Fintype dim
  vec : M2Word n → Fin n → dim → ℝ

attribute [instance] EligibleFamily.fintypeDim

/-- Exact positive-to-negative filtered constraints for eligible existence. -/
def EligibleFamily.Feasible {n : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleFamily n J S) : Prop :=
  ∀ x y, eligiblePredicate J S x = true → eligiblePredicate J S y = false →
    filteredSum F.vec F.vec x y = 1

/-- Actual physical-query vector load on one source input. -/
def EligibleFamily.load {n : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleFamily n J S) (x : M2Word n) : ℝ := ∑ i, ∑ a, F.vec x i a * F.vec x i a

/-- Eligible family loads are nonnegative. -/
theorem EligibleFamily.load_nonneg {n : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleFamily n J S) (x : M2Word n) : 0 ≤ F.load x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The finite PSD query Gram of a one-family eligible witness. -/
noncomputable def EligibleFamily.gram {n : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleFamily n J S) :
    Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ :=
  let V := Matrix.of fun (z : GramIdxOn (M2Word n) (Fin n)) (a : F.dim) => F.vec z.1 z.2.1 a
  V * Vᴴ

/-- Every explicit eligible-family Gram is positive semidefinite. -/
theorem EligibleFamily.gram_posSemidef {n : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleFamily n J S) : F.gram.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _

/-- Gram entries are the finite workspace inner products. -/
theorem EligibleFamily.gram_apply {n : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleFamily n J S) (z w : GramIdxOn (M2Word n) (Fin n)) :
    F.gram z w = ∑ a, F.vec z.1 z.2.1 a * F.vec w.1 w.2.1 a := by
  simp [EligibleFamily.gram, Matrix.mul_apply]

/-- The filtered Gram is exactly the family constraint. -/
theorem EligibleFamily.gramROn {n : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleFamily n J S) (x y : M2Word n) :
    gramROn id F.gram x y = filteredSum F.vec F.vec x y := by
  simp only [gramROn_apply, EligibleFamily.gram_apply, filteredSum, id_eq]

/-- Either Gram side has exactly the actual input load. -/
theorem EligibleFamily.gramCostOn {n : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleFamily n J S) (b : Bool) (x : M2Word n) : gramCostOn F.gram b x = F.load x := by
  simp only [QuantumQueryComplexity.gramCostOn, EligibleFamily.gram_apply, EligibleFamily.load]

/-- Convert a finite oriented Gram to one family without losing its asymmetric input loads. -/
theorem exists_eligibleFamily_of_gram {n : ℕ} (J : Window) (S : PublicMask)
    {G : Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ}
    (hG : G.PosSemidef)
    (hfactor : ∀ x y, eligiblePredicate J S x = true →
      eligiblePredicate J S y = false → gramROn id G x y = 1) :
    ∃ F : EligibleFamily n J S, F.Feasible ∧ ∀ x,
      F.load x = if eligiblePredicate J S x then gramCostOn G false x else gramCostOn G true x := by
  obtain ⟨d, u, v, hf, hu, hv⟩ := Purification.exists_kernel_vectors
    (id : M2Word n → Fin n → LazyLetter) hG
  let F : EligibleFamily n J S :=
    ⟨Fin d, inferInstance, fun x i a => if eligiblePredicate J S x then u x i a else v x i a⟩
  refine ⟨F, ?_, ?_⟩
  · intro x y hx hy
    simpa only [F, filteredSum, hx, hy, ite_true, Bool.false_eq_true, ite_false, id_eq]
      using (hf x y).trans (hfactor x y hx hy)
  · intro x
    cases hx : eligiblePredicate J S x
    · simpa only [F, EligibleFamily.load, hx, Bool.false_eq_true, ite_false] using hv x
    · simpa only [F, EligibleFamily.load, hx, ite_true] using hu x

/-- An empty public eligible set has a zero family and needs no query. -/
noncomputable def emptyEligibleFamily (n : ℕ) (J : Window) (S : PublicMask) :
    EligibleFamily n J S :=
  ⟨Empty, inferInstance, fun _ _ a => nomatch a⟩

/-- The zero eligible family has no load. -/
theorem emptyEligibleFamily_load (n : ℕ) (J : Window) (S : PublicMask) (x : M2Word n) :
    (emptyEligibleFamily n J S).load x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro a _
  cases a

/-- Public size zero makes the eligible predicate constantly false. -/
theorem eligiblePredicate_of_size_zero {n : ℕ} (J : Window) (S : PublicMask)
    (hk : carrierSize J S = 0) (x : M2Word n) : eligiblePredicate J S x = false := by
  apply eligiblePredicate_false.mpr
  obtain ⟨hrs, hsk⟩ := reset_active_public_bounds (extendWord x) J S
  change localResetCount x J S ≤ localActiveCount x J S at hrs
  have hsk' : localActiveCount x J S ≤ carrierSize J S := hsk.trans (startsSize_le J S)
  omega

/-- Public size zero makes the zero family's feasibility vacuous. -/
theorem emptyEligibleFamily_feasible (n : ℕ) (J : Window) (S : PublicMask)
    (hk : carrierSize J S = 0) : (emptyEligibleFamily n J S).Feasible := by
  intro x y hx hy
  rw [eligiblePredicate_of_size_zero J S hk x] at hx
  contradiction

/-- Two-sided inherited carrier spacing, with fixed constant sixteen. The base
proof needs only the lower-density half; upper density is retained for thinning. -/
structure CarrierDensity (b : ℕ) (J : Window) (S : PublicMask) : Prop where
  lower : EligibleDensity b J S
  upper : ∀ H : Window, H.Within J → (carrierSize H S : ℝ) ≤ 16 * (1 + (H.length : ℝ) / b)

/-- Both carrier-density bounds restrict without modifying eligibility. -/
theorem CarrierDensity.restrict {b : ℕ} {J H : Window} {S : PublicMask}
    (hD : CarrierDensity b J S) (hH : H.Within J) : CarrierDensity b H S :=
  ⟨hD.lower.restrict hH,
    fun K hK => hD.upper K ⟨hH.1.trans hK.1, hK.2.trans hH.2⟩⟩

/-- The carrier controls preparation volume even if almost every start is ineligible. -/
theorem eligible_density_volume {n b : ℕ} {J : Window} {S : PublicMask}
    (hD : EligibleDensity b J S) (hk : 0 < carrierSize J S) (x : M2Word n) :
    carrierSize J S + localVolume x J S ≤ 17 * b * carrierSize J S := by
  have hV := eligibleVolume_le_length (extendWord x) J S.starts
  have hd := hD.2 J ⟨le_rfl, le_rfl⟩ hk
  have hb := Nat.mul_le_mul_right (carrierSize J S) hD.1
  change localVolume x J S ≤ J.length at hV
  nlinarith

/-- A fixed factor five converts carrier-plus-eligible-volume to the positive scale. -/
theorem eligible_density_sqrt {n b : ℕ} {J : Window} {S : PublicMask}
    (hD : EligibleDensity b J S) (hk : 0 < carrierSize J S) (x : M2Word n) :
    Real.sqrt ((carrierSize J S : ℝ) + localVolume x J S) ≤
      5 * Real.sqrt ((b : ℝ) * carrierSize J S) := by
  have hnat := eligible_density_volume hD hk x
  have h : (carrierSize J S : ℝ) + localVolume x J S ≤
      17 * (b : ℝ) * carrierSize J S := by exact_mod_cast hnat
  have he := Real.sq_sqrt (show 0 ≤ (carrierSize J S : ℝ) + localVolume x J S by positivity)
  have hf := Real.sq_sqrt (show 0 ≤ (b : ℝ) * carrierSize J S by positivity)
  nlinarith [Real.sqrt_nonneg ((b : ℝ) * carrierSize J S)]

/-- Empty eligibility, independently of carrier size, makes the predicate false. -/
theorem eligiblePredicate_of_starts_empty {n : ℕ} (J : Window) (S : PublicMask)
    (hk : eligibleSize J S.starts = 0) (x : M2Word n) :
    eligiblePredicate J S x = false :=
  M2.eligiblePredicate_of_size_zero J S.starts hk x

/-- Empty eligibility has a zero exact family, even when its carrier is nonempty. -/
theorem emptyEligibleFamily_feasible_of_starts_empty (n : ℕ) (J : Window) (S : PublicMask)
    (hk : eligibleSize J S.starts = 0) : (emptyEligibleFamily n J S).Feasible := by
  intro x y hx hy
  rw [eligiblePredicate_of_starts_empty J S hk x] at hx
  contradiction

/-- Forget only the public-carrier annotation, retaining every original physical
query vector, to reuse existing eligible-family interfaces. -/
def EligibleFamily.toPhysical {n : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleFamily n J S) : M2.EligibleFamily n J S.starts :=
  ⟨F.dim, F.fintypeDim, F.vec⟩

/-- Forgetting the carrier annotation preserves the exact filtered constraints. -/
theorem EligibleFamily.toPhysical_feasible {n : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleFamily n J S) (hF : F.Feasible) : F.toPhysical.Feasible := hF

/-- Forgetting the carrier annotation preserves every input's query load exactly. -/
@[simp] theorem EligibleFamily.toPhysical_load {n : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleFamily n J S) (x : M2Word n) : F.toPhysical.load x = F.load x := rfl

/-- Deleting eligibility leaves the inherited lower carrier-density guarantee intact. -/
theorem EligibleDensity.restrictStarts {b : ℕ} {J : Window} {S : PublicMask}
    (hD : EligibleDensity b J S) (E : Finset ℕ) (hE : E ⊆ S.starts) :
    EligibleDensity b J (S.restrictStarts E hE) := hD

/-- Both carrier-spacing guarantees survive arbitrary deletion of eligible starts. -/
theorem CarrierDensity.restrictStarts {b : ℕ} {J : Window} {S : PublicMask}
    (hD : CarrierDensity b J S) (E : Finset ℕ) (hE : E ⊆ S.starts) :
    CarrierDensity b J (S.restrictStarts E hE) := ⟨hD.lower, hD.upper⟩

end MonoidProduct.FixedHeight.CarrierBase
