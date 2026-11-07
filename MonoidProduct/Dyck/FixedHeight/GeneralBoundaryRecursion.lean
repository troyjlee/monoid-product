import MonoidProduct.Dyck.FixedHeight.GeneralBoundaryChildren
import MonoidProduct.Dyck.FixedHeight.PowerProfiles
import MonoidProduct.Infix.SeparatorRecursion

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact height-parametric boundary recursion from local purified separator data

Only local preparation and valid-label Gram data are assumed here. Concrete
physical child vectors, exact filtered constraints, and the bounded inputwise
profile are constructed by induction on the physical length.
-/
namespace MonoidProduct.FixedHeight.GeneralBoundary
variable {k : ℕ}
open Matrix QuantumQueryComplexity MonoidProduct.Infix Purification FixedHeight
open M2 (rootGoodChild rootGoodChild_lt rootGoodChild_contract)
open scoped Matrix

/-- An actual physical event count, supplied independently of the query construction. -/
abbrev EventCount := ∀ {n : ℕ}, Word n → ℕ

variable {count : EventCount} {ε : ℝ}

/-- Exact output validity: failure is never valid; a terminal label states the full product. -/
def hullOutputValid (count : EventCount) {n : ℕ} (M : ℕ) (x : Word n) : HullOutput k n → Prop
  | none => False
  | some (.inl p) => hullLabelValid x p ∧
      count (hullLeftWord x p.1) < count x ∧ count (hullRightWord x p.2.1) < count x
  | some (.inr q) => count x < M ∧ lazyProduct k n x = q

/-- A progress hull has both actual child event counts below the good-child bound.
Terminal labels have zero continuation and are always progress labels. -/
def HullProgress (count : EventCount) {n : ℕ} (M : ℕ) (x : Word n) : HullOutput k n → Prop
  | some (.inl p) =>
      count (hullLeftWord x p.1) ≤ rootGoodChild M (count x) ∧
        count (hullRightWord x p.2.1) ≤ rootGoodChild M (count x)
  | _ => True

noncomputable instance {n : ℕ} (M : ℕ) (x : Word n) (p : HullOutput k n) :
    Decidable (HullProgress count M x p) := Classical.propDecidable _

/-- Below the fixed cutoff, every valid output is already a progress output:
all hull children strictly decrease, and all other valid labels are terminal. -/
theorem hullProgress_small {n M : ℕ} (x : Word n) (p : HullOutput k n)
    (hx : count x < M) (hp : hullOutputValid count M x p) : HullProgress count M x p := by
  rcases p with _ | (p | q)
  · trivial
  · have hc := hp.2
    change count (hullLeftWord x p.1) < count x ∧
      count (hullRightWord x p.2.1) < count x at hc
    change count (hullLeftWord x p.1) ≤ rootGoodChild M (count x) ∧
      count (hullRightWord x p.2.1) ≤ rootGoodChild M (count x)
    simp only [rootGoodChild, ite_eq_left hx]
    omega
  · trivial

/-- Three-quarter child-count contraction gives a progress label above the cutoff. -/
theorem hullProgress_large {n M : ℕ} (x : Word n) (p : HullLabel k n)
    (hx : M ≤ count x)
    (hL : 4 * count (hullLeftWord x p.1) ≤ 3 * count x)
    (hR : 4 * count (hullRightWord x p.2.1) ≤ 3 * count x) :
    HullProgress count M x (some (.inl p)) := by
  change count (hullLeftWord x p.1) ≤ rootGoodChild M (count x) ∧
    count (hullRightWord x p.2.1) ≤ rootGoodChild M (count x)
  simp only [rootGoodChild, ite_eq_right (by omega : ¬count x < M)]
  omega

/-- Normalized valid labels have progress probability one below the cutoff;
no small-count algorithmic progress estimate is additionally required. -/
theorem hullProgress_small_mass {n M : ℕ} (x : Word n)
    (w : HullOutput k n → ℝ) (hsum : ∑ p, w p = 1)
    (hsupport : ∀ p, w p ≠ 0 → hullOutputValid count M x p) (hx : count x < M) :
    (∑ p, if HullProgress count M x p then w p else 0) = 1 := by
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hw : w p = 0
  · simp only [hw, ite_self]
  · rw [ite_eq_left (hullProgress_small x p hx (hsupport p hw))]

/-- Concrete local purified separator Grams. The constructor must supply
all matrices and local estimates; no global query bound or recursive family is assumed. -/
structure SeparatorGramData (count : EventCount) (n M : ℕ) (ε C₀ g : ℝ) where
  /-- PSD overlap of the normalized valid-label states. -/
  mass : HullOutput k n → Matrix (Word n) (Word n) ℝ
  /-- Exact physical-query Gram for preparing those states. -/
  prep : Matrix (GramIdxOn (Word n) (Fin n)) (GramIdxOn (Word n) (Fin n)) ℝ
  mass_psd : ∀ p, (mass p).PosSemidef
  prep_psd : prep.PosSemidef
  normalized : ∀ x, ∑ p, mass p x x = 1
  supported : ∀ p x y, mass p x y ≠ 0 → hullOutputValid count M x p ∧ hullOutputValid count M y p
  prep_factor : ∀ x y, gramROn id prep x y = 1 - ∑ p, mass p x y
  prep_load : ∀ b x, gramCostOn prep b x ≤
    C₀ * Real.sqrt (n : ℝ) * countEnvelope ε (count x)
  progress : ∀ x, 0 < count x →
    g ≤ ∑ p, if HullProgress count M x p then mass p x x else 0

/-- A valid hull produces two strictly shorter physical child words. -/
theorem hull_child_lengths_lt {n : ℕ} (p : HullLabel k n) :
    p.1.val < n ∧ n - (p.2.1.val + 1) < n := by
  have := p.1.isLt
  have := p.2.1.isLt
  omega

/-- Concrete child continuation Grams; all nonhull labels have zero continuation. -/
noncomputable def boundaryContinuationGram {n : ℕ} (A B : Boundary k)
    (child : ∀ l, l < n → ∀ A B : Boundary k, BoundaryFamily l A B) :
    HullOutput k n → Matrix (GramIdxOn (Word n) (Fin n))
      (GramIdxOn (Word n) (Fin n)) ℝ
  | some (.inl p) => (boundarySplitFamily A B p
      (child p.1.val p.1.isLt A (some p.2.2.1))
      (child (n - (p.2.1.val + 1)) (hull_child_lengths_lt p).2
        (some p.2.2.2) B)).gram
  | _ => 0

/-- The explicitly constructed continuation Grams are positive semidefinite. -/
theorem boundaryContinuationGram_posSemidef {n : ℕ} (A B : Boundary k)
    (child : ∀ l, l < n → ∀ A B : Boundary k, BoundaryFamily l A B)
    (p : HullOutput k n) : (boundaryContinuationGram A B child p).PosSemidef := by
  rcases p with _ | (p | q)
  · exact Matrix.PosSemidef.zero
  · exact BoundaryFamily.gram_posSemidef _
  · exact Matrix.PosSemidef.zero

/-- Common valid terminal labels cannot occur on opposite boundary outputs;
common hulls are factored by the actual physical child vectors. -/
theorem boundaryContinuationGram_factor {n M : ℕ} {C₀ g : ℝ}
    (D : SeparatorGramData count n M ε C₀ g) (A B : Boundary k)
    (child : ∀ l, l < n → ∀ A B : Boundary k, BoundaryFamily l A B)
    (hchild : ∀ l hl A B, (child l hl A B).Feasible) (p : HullOutput k n)
    (x y : Word n) (hx : boundaryWordPredicate A B x = true)
    (hy : boundaryWordPredicate A B y = false) (hxy : D.mass p x y ≠ 0) :
    gramROn id (boundaryContinuationGram A B child p) x y = 1 := by
  obtain ⟨hxv, hyv⟩ := D.supported p x y hxy
  rcases p with _ | (p | q)
  · exact False.elim hxv
  · rw [boundaryContinuationGram, BoundaryFamily.gramROn]
    exact boundarySplitFamily_constraint A B p (hchild _ _ _ _) (hchild _ _ _ _)
      hxv.1 hyv.1 hx hy
  · have he : boundaryWordPredicate A B x = boundaryWordPredicate A B y := by
      simp only [boundaryWordPredicate, hxv.2, hyv.2]
    rw [hx, hy] at he
    contradiction

/-- An arbitrary common count bound controls the actual label-weighted child load. -/
theorem boundaryContinuationGram_weighted_bound {n M : ℕ} {C₀ g : ℝ}
    (D : SeparatorGramData count n M ε C₀ g) (A B : Boundary k)
    (child : ∀ l, l < n → ∀ A B : Boundary k, BoundaryFamily l A B)
    (α β : ℝ) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hαβ : β ≤ α)
    (hload : ∀ l hl A B x, (child l hl A B).load x ≤
      Real.sqrt (l : ℝ) * countProfile ε α β (count x))
    (p : HullOutput k n) (b : Bool) (x : Word n) (r : ℕ)
    (hcount : ∀ q, p = some (.inl q) → hullOutputValid count M x (some (.inl q)) →
      count (hullLeftWord x q.1) ≤ r ∧ count (hullRightWord x q.2.1) ≤ r) :
    D.mass p x x * gramCostOn (boundaryContinuationGram A B child p) b x ≤
      D.mass p x x * (Real.sqrt (n : ℝ) * countProfile ε α β r) := by
  have hw : 0 ≤ D.mass p x x := (D.mass_psd p).diag_nonneg
  have hK (m : ℕ) : 0 ≤ countProfile ε α β m := by
    have := (countProfile_bounds hε α β hβ m).1
    linarith
  by_cases hp : D.mass p x x = 0
  · simp only [hp, zero_mul, le_refl]
  · have hxv := (D.supported p x x hp).1
    rcases p with _ | (p | q)
    · exact False.elim hxv
    · obtain ⟨hcL, hcR⟩ := hcount p rfl hxv
      rw [boundaryContinuationGram, BoundaryFamily.gramCostOn]
      apply mul_le_mul_of_nonneg_left _ hw
      apply (boundarySplitFamily_load_le A B p _ _ x hxv.1.1
        (hK _) (hK _) (hload _ _ _ _ _) (hload _ _ _ _ _)).trans
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact max_le (countProfile_mono hε α β hβ hcL) (countProfile_mono hε α β hβ hcR)
    · simp only [boundaryContinuationGram, gramCostOn, Matrix.zero_apply,
        Finset.sum_const_zero, mul_zero]
      exact mul_nonneg hw (mul_nonneg (Real.sqrt_nonneg _) (hK _))

/-- Every supported continuation is bounded by the parent event count. -/
theorem boundaryContinuationGram_parent_bound {n M : ℕ} {C₀ g : ℝ}
    (D : SeparatorGramData count n M ε C₀ g) (A B : Boundary k)
    (child : ∀ l, l < n → ∀ A B : Boundary k, BoundaryFamily l A B)
    (α β : ℝ) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hαβ : β ≤ α)
    (hload : ∀ l hl A B x, (child l hl A B).load x ≤
      Real.sqrt (l : ℝ) * countProfile ε α β (count x))
    (p : HullOutput k n) (b : Bool) (x : Word n) :
    D.mass p x x * gramCostOn (boundaryContinuationGram A B child p) b x ≤
      D.mass p x x * (Real.sqrt (n : ℝ) * countProfile ε α β (count x)) := by
  apply boundaryContinuationGram_weighted_bound D A B child α β hε hβ hαβ hload
  intro q _ hq
  have h := hq.2
  exact ⟨h.1.le, h.2.le⟩

/-- Progress labels have at most the good-child continuation profile. -/
theorem boundaryContinuationGram_progress_bound {n M : ℕ} {C₀ g : ℝ}
    (D : SeparatorGramData count n M ε C₀ g) (A B : Boundary k)
    (child : ∀ l, l < n → ∀ A B : Boundary k, BoundaryFamily l A B)
    (α β : ℝ) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hαβ : β ≤ α)
    (hload : ∀ l hl A B x, (child l hl A B).load x ≤
      Real.sqrt (l : ℝ) * countProfile ε α β (count x))
    (p : HullOutput k n) (b : Bool) (x : Word n) (hp : HullProgress count M x p) :
    D.mass p x x * gramCostOn (boundaryContinuationGram A B child p) b x ≤
      D.mass p x x * (Real.sqrt (n : ℝ) *
        countProfile ε α β (rootGoodChild M (count x))) := by
  apply boundaryContinuationGram_weighted_bound D A B child α β hε hβ hαβ hload
  intro q hq _
  subst p
  exact hp

/-- The exact assembled parent Gram, using only the supplied local preparation. -/
noncomputable def boundaryStepGram {n M : ℕ} {C₀ g : ℝ}
    (D : SeparatorGramData count n M ε C₀ g) (A B : Boundary k)
    (child : ∀ l, l < n → ∀ A B : Boundary k, BoundaryFamily l A B) :=
  correctedGram D.prep D.mass (boundaryContinuationGram A B child)

/-- Zero-event inputs have no valid hull continuation, so all continuation load vanishes. -/
theorem boundaryStepGram_zero {n M : ℕ} {C₀ g : ℝ}
    (D : SeparatorGramData count n M ε C₀ g) (A B : Boundary k)
    (child : ∀ l, l < n → ∀ A B : Boundary k, BoundaryFamily l A B)
    (b : Bool) (x : Word n) (hx : count x = 0) :
    gramCostOn (boundaryStepGram D A B child) b x ≤
      C₀ * Real.sqrt (n : ℝ) * countEnvelope ε (count x) := by
  rw [boundaryStepGram, separator_assembly_load]
  have hz : (∑ p, D.mass p x x * gramCostOn (boundaryContinuationGram A B child p) b x) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    rcases p with _ | (p | q)
    · simp [boundaryContinuationGram, gramCostOn]
    · have hm : D.mass (some (.inl p)) x x = 0 := by
        by_contra h
        have hpos := Nat.zero_lt_of_lt (D.supported _ x x h).1.2.1
        change 0 < count x at hpos
        omega
      rw [hm, zero_mul]
    · simp [boundaryContinuationGram, gramCostOn]
  rw [hz, add_zero]
  exact D.prep_load b x

/-- The constructed parent has the improved expected profile at every positive event count. -/
theorem boundaryStepGram_positive {n M : ℕ} {C₀ g : ℝ}
    (D : SeparatorGramData count n M ε C₀ g) (A B : Boundary k)
    (child : ∀ l, l < n → ∀ A B : Boundary k, BoundaryFamily l A B)
    (α β : ℝ) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hαβ : β ≤ α)
    (hload : ∀ l hl A B x, (child l hl A B).load x ≤
      Real.sqrt (l : ℝ) * countProfile ε α β (count x))
    (b : Bool) (x : Word n) (hx : 0 < count x) :
    gramCostOn (boundaryStepGram D A B child) b x ≤
      C₀ * Real.sqrt (n : ℝ) * countEnvelope ε (count x) +
        Real.sqrt (n : ℝ) * ((1 - g) * countProfile ε α β (count x) +
          g * countProfile ε α β (rootGoodChild M (count x))) := by
  rw [boundaryStepGram, separator_assembly_load]
  apply add_le_add (D.prep_load b x)
  have hc := (rootGoodChild_lt M (count x) hx).le
  have horder := mul_le_mul_of_nonneg_left (countProfile_mono hε α β hβ hc)
    (Real.sqrt_nonneg (n : ℝ))
  have h := weighted_progress_bound
    (fun p => D.mass p x x)
    (fun p => D.mass p x x * gramCostOn (boundaryContinuationGram A B child p) b x)
    (HullProgress count M x) (D.normalized x) horder
    (fun p => boundaryContinuationGram_parent_bound D A B child α β hε hβ hαβ hload p b x)
    (fun p hp => boundaryContinuationGram_progress_bound D A B child α β hε hβ hαβ hload p b x hp)
    (D.progress x hx)
  convert h using 1; ring

/-- The exact parent construction preserves the bounded positive-power count profile. -/
theorem boundaryStepGram_profile {n M : ℕ} {C₀ g : ℝ}
    (D : SeparatorGramData count n M ε C₀ g) (A B : Boundary k)
    (child : ∀ l, l < n → ∀ A B : Boundary k, BoundaryFamily l A B)
    (α β : ℝ) (hε : 0 ≤ ε) (hM : 4 ≤ M) (hβ : 0 ≤ β) (hC : 0 ≤ C₀)
    (hg : 0 ≤ g) (hα : β + C₀ ≤ α) (hpay : C₀ ≤ g * β * countEnvelopeGain ε M)
    (hload : ∀ l hl A B x, (child l hl A B).load x ≤
      Real.sqrt (l : ℝ) * countProfile ε α β (count x))
    (b : Bool) (x : Word n) :
    gramCostOn (boundaryStepGram D A B child) b x ≤
      Real.sqrt (n : ℝ) * countProfile ε α β (count x) := by
  rcases Nat.eq_zero_or_pos (count x) with hx | hx
  · have he := countEnvelope_le_one hε (count x)
    have hb := (countProfile_bounds hε α β hβ (count x)).1
    have hs := Real.sqrt_nonneg (n : ℝ)
    apply (boundaryStepGram_zero D A B child b x hx).trans
    have hh : C₀ * countEnvelope ε (count x) ≤ countProfile ε α β (count x) := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh hs]
  · have hh := countProfile_close hε α β C₀ g M (count x)
      (rootGoodChild M (count x)) hβ hg hM hpay (rootGoodChild_lt M _ hx)
      (fun h => rootGoodChild_contract M _ h)
    have hs := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (n : ℝ))
    apply (boundaryStepGram_positive D A B child α β hε hβ (by linarith)
      hload b x hx).trans
    nlinarith

/-- Strong physical-length induction constructs all all boundary families.
Only local preparation Grams, exact hull validity, and local count decrease are assumed. -/
theorem exists_boundaryProfileFamily_of_separatorData (M : ℕ) (C₀ g α β : ℝ)
    (hε : 0 ≤ ε) (hM : 4 ≤ M) (hβ : 0 ≤ β) (hC : 0 ≤ C₀) (hg : 0 ≤ g)
    (hα : β + C₀ ≤ α) (hpay : C₀ ≤ g * β * countEnvelopeGain ε M)
    (hsep : ∀ n, 0 < n → Nonempty (SeparatorGramData (k := k) count n M ε C₀ g)) :
    ∀ n (A B : Boundary k), ∃ F : BoundaryFamily n A B, F.Feasible ∧
      ∀ x, F.load x ≤ Real.sqrt (n : ℝ) * countProfile ε α β (count x) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro A B
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine ⟨emptyBoundaryFamily A B, emptyBoundaryFamily_feasible A B, ?_⟩
        intro x
        simp [BoundaryFamily.load]
      · let D := Classical.choice (hsep n hn)
        let child : ∀ l, l < n → ∀ A B : Boundary k, BoundaryFamily l A B :=
          fun l hl A B => (ih l hl A B).choose
        have hchild (l : ℕ) (hl : l < n) (A B : Boundary k) : (child l hl A B).Feasible :=
          (ih l hl A B).choose_spec.1
        have hload (l : ℕ) (hl : l < n) (A B : Boundary k) (x : Word l) :
            (child l hl A B).load x ≤ Real.sqrt (l : ℝ) * countProfile ε α β (count x) :=
          (ih l hl A B).choose_spec.2 x
        have hpsd : (boundaryStepGram D A B child).PosSemidef :=
          correctedGram_posSemidef D.prep_psd D.mass_psd
            (boundaryContinuationGram_posSemidef A B child)
        have hfactor : ∀ x y, boundaryWordPredicate A B x = true →
            boundaryWordPredicate A B y = false →
              gramROn id (boundaryStepGram D A B child) x y = 1 :=
          separator_assembly_factor _ D.prep_factor
            (boundaryContinuationGram_factor D A B child hchild)
        obtain ⟨F, hF, hFl⟩ := exists_boundaryFamily_of_gram A B hpsd hfactor
        refine ⟨F, hF, ?_⟩
        intro x
        rw [hFl]
        split_ifs
        · exact boundaryStepGram_profile D A B child α β hε hM hβ hC hg hα hpay hload false x
        · exact boundaryStepGram_profile D A B child α β hε hM hβ hC hg hα hpay hload true x

/-- Every positive envelope exponent gives a root dual from concrete local separator data.
No operational preparation or event-to-singleton bridge is asserted to exist here. -/
theorem hasDual_boundary_sqrt_of_separatorData (M : ℕ) (C₀ g : ℝ)
    (hε : 0 < ε) (hM : 4 ≤ M) (hC : 0 ≤ C₀) (hg : 0 < g)
    (hsep : ∀ n, 0 < n → Nonempty (SeparatorGramData (k := k) count n M ε C₀ g)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (A B : Boundary k),
      HasDual (boundaryWordPredicate A B : Word n → Bool) (C * Real.sqrt (n : ℝ)) := by
  let β := C₀ / (g * countEnvelopeGain ε M) + 1
  let α := β + C₀ + 1
  have hgain := countEnvelopeGain_pos hε M (by omega)
  have hden : 0 < g * countEnvelopeGain ε M := mul_pos hg hgain
  have hβ : 0 < β := by dsimp [β]; positivity
  have hα : 0 < α := by dsimp [α]; linarith
  have hpay : C₀ ≤ g * β * countEnvelopeGain ε M := by
    have he := div_mul_cancel₀ C₀ hden.ne'
    dsimp [β]
    nlinarith
  refine ⟨α, hα, ?_⟩
  intro n A B
  obtain ⟨F, hF, hload⟩ := exists_boundaryProfileFamily_of_separatorData M C₀ g α β
    hε.le hM hβ.le hC hg.le (by dsimp [α]; linarith) hpay hsep n A B
  apply F.hasDual hF (mul_nonneg hα.le (Real.sqrt_nonneg _))
  intro x
  apply (hload x).trans
  have hh := (countProfile_bounds hε.le α β hβ.le (count x)).2
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (n : ℝ))

/-- Unrestricted boundaries give the lazy-zero root dual, conditionally on local data. -/
theorem hasDual_lazyZero_sqrt_of_separatorData (M : ℕ) (C₀ g : ℝ)
    (hε : 0 < ε) (hM : 4 ≤ M) (hC : 0 ≤ C₀) (hg : 0 < g)
    (hsep : ∀ n, 0 < n → Nonempty (SeparatorGramData (k := k) count n M ε C₀ g)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, HasDual (lazyZero k n) (C * Real.sqrt (n : ℝ)) := by
  obtain ⟨C, hC, h⟩ := hasDual_boundary_sqrt_of_separatorData M C₀ g hε hM hC hg hsep
  refine ⟨C, hC, fun n => ?_⟩
  have he : (boundaryWordPredicate (k := k) none none : Word n → Bool) = lazyZero k n := by
    funext x
    exact boundaryPredicate_full (lazyProduct k n x)
  simpa only [he] using h n none none

/-- Quantitative recursion closure with the profile constant exposed, so height
induction can track its growth rather than discard it in an existential bound. -/
theorem hasDual_boundary_sqrt_of_profileData (M : ℕ) (C₀ g α β : ℝ)
    (hε : 0 ≤ ε) (hM : 4 ≤ M) (hβ : 0 ≤ β) (hC : 0 ≤ C₀) (hg : 0 ≤ g)
    (hα : β + C₀ ≤ α) (hpay : C₀ ≤ g * β * countEnvelopeGain ε M)
    (hsep : ∀ n, 0 < n → Nonempty (SeparatorGramData (k := k) count n M ε C₀ g)) :
    ∀ n (A B : Boundary k),
      HasDual (boundaryWordPredicate A B : Word n → Bool) (α * Real.sqrt (n : ℝ)) := by
  intro n A B
  obtain ⟨F, hF, hload⟩ := exists_boundaryProfileFamily_of_separatorData
    M C₀ g α β hε hM hβ hC hg hα hpay hsep n A B
  have hα0 : 0 ≤ α := by linarith
  apply F.hasDual hF (mul_nonneg hα0 (Real.sqrt_nonneg _))
  intro x
  apply (hload x).trans
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left
    (countProfile_bounds hε α β hβ (count x)).2 (Real.sqrt_nonneg (n : ℝ))

/-- Unrestricted boundaries retain the explicit recursion constant. -/
theorem hasDual_lazyZero_sqrt_of_profileData (M : ℕ) (C₀ g α β : ℝ)
    (hε : 0 ≤ ε) (hM : 4 ≤ M) (hβ : 0 ≤ β) (hC : 0 ≤ C₀) (hg : 0 ≤ g)
    (hα : β + C₀ ≤ α) (hpay : C₀ ≤ g * β * countEnvelopeGain ε M)
    (hsep : ∀ n, 0 < n → Nonempty (SeparatorGramData (k := k) count n M ε C₀ g)) :
    ∀ n, HasDual (lazyZero k n) (α * Real.sqrt (n : ℝ)) := by
  intro n
  have h := hasDual_boundary_sqrt_of_profileData M C₀ g α β
    hε hM hβ hC hg hα hpay hsep n none none
  have he : (boundaryWordPredicate (k := k) none none : Word n → Bool) = lazyZero k n := by
    funext x
    exact boundaryPredicate_full (lazyProduct k n x)
  simpa only [he] using h

end MonoidProduct.FixedHeight.GeneralBoundary
