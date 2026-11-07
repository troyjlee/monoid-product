import MonoidProduct.Dyck.M2.BoundaryFamilyChildren
import MonoidProduct.Dyck.M2.ResetGeometryReindex
import MonoidProduct.Dyck.M2.ProfileEnvelope
import MonoidProduct.Infix.SeparatorRecursion

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact M₂ boundary recursion from local purified separator data

Only local preparation and valid-label Gram data are assumed here. Concrete
physical child vectors, exact filtered constraints, and the bounded inputwise
profile are constructed by induction on the physical length.
-/
namespace MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix Purification
open scoped Matrix

/-- Exact output validity: failure is never valid; a terminal label states the full product. -/
def resetOutputValid {n : ℕ} (M : ℕ) (x : M2Word n) : ResetOutput n → Prop
  | none => False
  | some (.inl p) => resetLabelValid x p
  | some (.inr q) => resetCount x < M ∧ lazyProduct n x = q

/-- A progress reset has both actual child reset counts below the good-child bound.
Terminal labels have zero continuation and are always progress labels. -/
def ResetProgress {n : ℕ} (M : ℕ) (x : M2Word n) : ResetOutput n → Prop
  | some (.inl p) =>
      resetCount (resetLeftWord x p.1) ≤ rootGoodChild M (resetCount x) ∧
        resetCount (resetRightWord x p.2.1) ≤ rootGoodChild M (resetCount x)
  | _ => True

noncomputable instance {n : ℕ} (M : ℕ) (x : M2Word n) (p : ResetOutput n) :
    Decidable (ResetProgress M x p) := Classical.propDecidable _

/-- Below the fixed cutoff, every valid output is already a progress output:
all reset children strictly decrease, and all other valid labels are terminal. -/
theorem resetProgress_small {n M : ℕ} (x : M2Word n) (p : ResetOutput n)
    (hx : resetCount x < M) (hp : resetOutputValid M x p) : ResetProgress M x p := by
  rcases p with _ | (p | q)
  · trivial
  · have hc := resetCount_children_lt x p hp
    change resetCount (resetLeftWord x p.1) ≤ rootGoodChild M (resetCount x) ∧
      resetCount (resetRightWord x p.2.1) ≤ rootGoodChild M (resetCount x)
    simp only [rootGoodChild, ite_eq_left hx]
    omega
  · trivial

/-- Three-quarter child-count contraction gives a progress label above the cutoff. -/
theorem resetProgress_large {n M : ℕ} (x : M2Word n) (p : ResetLabel n)
    (hx : M ≤ resetCount x)
    (hL : 4 * resetCount (resetLeftWord x p.1) ≤ 3 * resetCount x)
    (hR : 4 * resetCount (resetRightWord x p.2.1) ≤ 3 * resetCount x) :
    ResetProgress M x (some (.inl p)) := by
  change resetCount (resetLeftWord x p.1) ≤ rootGoodChild M (resetCount x) ∧
    resetCount (resetRightWord x p.2.1) ≤ rootGoodChild M (resetCount x)
  simp only [rootGoodChild, ite_eq_right (by omega : ¬resetCount x < M)]
  omega

/-- Normalized valid labels have progress probability one below the cutoff;
no small-count algorithmic progress estimate is additionally required. -/
theorem resetProgress_small_mass {n M : ℕ} (x : M2Word n)
    (w : ResetOutput n → ℝ) (hsum : ∑ p, w p = 1)
    (hsupport : ∀ p, w p ≠ 0 → resetOutputValid M x p) (hx : resetCount x < M) :
    (∑ p, if ResetProgress M x p then w p else 0) = 1 := by
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hw : w p = 0
  · simp only [hw, ite_self]
  · rw [ite_eq_left (resetProgress_small x p hx (hsupport p hw))]

/-- Concrete local purified separator Grams. The constructor must supply
all matrices and local estimates; no global query bound or recursive family is assumed. -/
structure M2SeparatorGramData (n M : ℕ) (C₀ g : ℝ) where
  /-- PSD overlap of the normalized valid-label states. -/
  mass : ResetOutput n → Matrix (M2Word n) (M2Word n) ℝ
  /-- Exact physical-query Gram for preparing those states. -/
  prep : Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ
  mass_psd : ∀ p, (mass p).PosSemidef
  prep_psd : prep.PosSemidef
  normalized : ∀ x, ∑ p, mass p x x = 1
  supported : ∀ p x y, mass p x y ≠ 0 → resetOutputValid M x p ∧ resetOutputValid M y p
  prep_factor : ∀ x y, gramROn id prep x y = 1 - ∑ p, mass p x y
  prep_load : ∀ b x, gramCostOn prep b x ≤
    C₀ * Real.sqrt (n : ℝ) * rootEnvelope (resetCount x)
  progress : ∀ x, 0 < resetCount x →
    g ≤ ∑ p, if ResetProgress M x p then mass p x x else 0

/-- A valid reset produces two strictly shorter physical child words. -/
theorem reset_child_lengths_lt {n : ℕ} (p : ResetLabel n) :
    p.1.val < n ∧ n - (p.2.1.val + 1) < n := by
  have := p.1.isLt
  have := p.2.1.isLt
  omega

/-- Concrete child continuation Grams; all nonreset labels have zero continuation. -/
noncomputable def boundaryContinuationGram {n : ℕ} (A B : Boundary)
    (child : ∀ l, l < n → ∀ A B : Boundary, M2BoundaryFamily l A B) :
    ResetOutput n → Matrix (GramIdxOn (M2Word n) (Fin n))
      (GramIdxOn (M2Word n) (Fin n)) ℝ
  | some (.inl p) => (boundarySplitFamily A B p
      (child p.1.val p.1.isLt A (some (resetInput p.2.2)))
      (child (n - (p.2.1.val + 1)) (reset_child_lengths_lt p).2
        (some (resetOutput p.2.2)) B)).gram
  | _ => 0

/-- The explicitly constructed continuation Grams are positive semidefinite. -/
theorem boundaryContinuationGram_posSemidef {n : ℕ} (A B : Boundary)
    (child : ∀ l, l < n → ∀ A B : Boundary, M2BoundaryFamily l A B)
    (p : ResetOutput n) : (boundaryContinuationGram A B child p).PosSemidef := by
  rcases p with _ | (p | q)
  · exact Matrix.PosSemidef.zero
  · exact M2BoundaryFamily.gram_posSemidef _
  · exact Matrix.PosSemidef.zero

/-- Common valid terminal labels cannot occur on opposite boundary outputs;
common resets are factored by the actual physical child vectors. -/
theorem boundaryContinuationGram_factor {n M : ℕ} {C₀ g : ℝ}
    (D : M2SeparatorGramData n M C₀ g) (A B : Boundary)
    (child : ∀ l, l < n → ∀ A B : Boundary, M2BoundaryFamily l A B)
    (hchild : ∀ l hl A B, (child l hl A B).Feasible) (p : ResetOutput n)
    (x y : M2Word n) (hx : boundaryWordPredicate A B x = true)
    (hy : boundaryWordPredicate A B y = false) (hxy : D.mass p x y ≠ 0) :
    gramROn id (boundaryContinuationGram A B child p) x y = 1 := by
  obtain ⟨hxv, hyv⟩ := D.supported p x y hxy
  rcases p with _ | (p | q)
  · exact False.elim hxv
  · rw [boundaryContinuationGram, M2BoundaryFamily.gramROn]
    exact boundarySplitFamily_constraint A B p (hchild _ _ _ _) (hchild _ _ _ _)
      hxv hyv hx hy
  · have he : boundaryWordPredicate A B x = boundaryWordPredicate A B y := by
      simp only [boundaryWordPredicate, hxv.2, hyv.2]
    rw [hx, hy] at he
    contradiction

/-- An arbitrary common count bound controls the actual label-weighted child load. -/
theorem boundaryContinuationGram_weighted_bound {n M : ℕ} {C₀ g : ℝ}
    (D : M2SeparatorGramData n M C₀ g) (A B : Boundary)
    (child : ∀ l, l < n → ∀ A B : Boundary, M2BoundaryFamily l A B)
    (α β : ℝ) (hβ : 0 ≤ β) (hαβ : β ≤ α)
    (hload : ∀ l hl A B x, (child l hl A B).load x ≤
      Real.sqrt (l : ℝ) * rootProfile α β (resetCount x))
    (p : ResetOutput n) (b : Bool) (x : M2Word n) (r : ℕ)
    (hcount : ∀ q, p = some (.inl q) → resetLabelValid x q →
      resetCount (resetLeftWord x q.1) ≤ r ∧ resetCount (resetRightWord x q.2.1) ≤ r) :
    D.mass p x x * gramCostOn (boundaryContinuationGram A B child p) b x ≤
      D.mass p x x * (Real.sqrt (n : ℝ) * rootProfile α β r) := by
  have hw : 0 ≤ D.mass p x x := (D.mass_psd p).diag_nonneg
  have hK (m : ℕ) : 0 ≤ rootProfile α β m := by
    have := (rootProfile_bounds α β hβ m).1
    linarith
  by_cases hp : D.mass p x x = 0
  · simp only [hp, zero_mul, le_refl]
  · have hxv := (D.supported p x x hp).1
    rcases p with _ | (p | q)
    · exact False.elim hxv
    · obtain ⟨hcL, hcR⟩ := hcount p rfl hxv
      rw [boundaryContinuationGram, M2BoundaryFamily.gramCostOn]
      apply mul_le_mul_of_nonneg_left _ hw
      apply (boundarySplitFamily_load_le A B p _ _ x hxv.1.1
        (hK _) (hK _) (hload _ _ _ _ _) (hload _ _ _ _ _)).trans
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact max_le (rootProfile_mono α β hβ hcL) (rootProfile_mono α β hβ hcR)
    · simp only [boundaryContinuationGram, gramCostOn, Matrix.zero_apply,
        Finset.sum_const_zero, mul_zero]
      exact mul_nonneg hw (mul_nonneg (Real.sqrt_nonneg _) (hK _))

/-- Every supported continuation is bounded by the parent reset count. -/
theorem boundaryContinuationGram_parent_bound {n M : ℕ} {C₀ g : ℝ}
    (D : M2SeparatorGramData n M C₀ g) (A B : Boundary)
    (child : ∀ l, l < n → ∀ A B : Boundary, M2BoundaryFamily l A B)
    (α β : ℝ) (hβ : 0 ≤ β) (hαβ : β ≤ α)
    (hload : ∀ l hl A B x, (child l hl A B).load x ≤
      Real.sqrt (l : ℝ) * rootProfile α β (resetCount x))
    (p : ResetOutput n) (b : Bool) (x : M2Word n) :
    D.mass p x x * gramCostOn (boundaryContinuationGram A B child p) b x ≤
      D.mass p x x * (Real.sqrt (n : ℝ) * rootProfile α β (resetCount x)) := by
  apply boundaryContinuationGram_weighted_bound D A B child α β hβ hαβ hload
  intro q _ hq
  have h := resetCount_children_lt x q hq
  exact ⟨h.1.le, h.2.le⟩

/-- Progress labels have at most the good-child continuation profile. -/
theorem boundaryContinuationGram_progress_bound {n M : ℕ} {C₀ g : ℝ}
    (D : M2SeparatorGramData n M C₀ g) (A B : Boundary)
    (child : ∀ l, l < n → ∀ A B : Boundary, M2BoundaryFamily l A B)
    (α β : ℝ) (hβ : 0 ≤ β) (hαβ : β ≤ α)
    (hload : ∀ l hl A B x, (child l hl A B).load x ≤
      Real.sqrt (l : ℝ) * rootProfile α β (resetCount x))
    (p : ResetOutput n) (b : Bool) (x : M2Word n) (hp : ResetProgress M x p) :
    D.mass p x x * gramCostOn (boundaryContinuationGram A B child p) b x ≤
      D.mass p x x * (Real.sqrt (n : ℝ) *
        rootProfile α β (rootGoodChild M (resetCount x))) := by
  apply boundaryContinuationGram_weighted_bound D A B child α β hβ hαβ hload
  intro q hq _
  subst p
  exact hp

/-- The exact assembled parent Gram, using only the supplied local preparation. -/
noncomputable def boundaryStepGram {n M : ℕ} {C₀ g : ℝ}
    (D : M2SeparatorGramData n M C₀ g) (A B : Boundary)
    (child : ∀ l, l < n → ∀ A B : Boundary, M2BoundaryFamily l A B) :=
  correctedGram D.prep D.mass (boundaryContinuationGram A B child)

/-- Zero-reset inputs have no valid reset continuation, so all continuation load vanishes. -/
theorem boundaryStepGram_zero {n M : ℕ} {C₀ g : ℝ}
    (D : M2SeparatorGramData n M C₀ g) (A B : Boundary)
    (child : ∀ l, l < n → ∀ A B : Boundary, M2BoundaryFamily l A B)
    (b : Bool) (x : M2Word n) (hx : resetCount x = 0) :
    gramCostOn (boundaryStepGram D A B child) b x ≤
      C₀ * Real.sqrt (n : ℝ) * rootEnvelope (resetCount x) := by
  rw [boundaryStepGram, separator_assembly_load]
  have hz : (∑ p, D.mass p x x * gramCostOn (boundaryContinuationGram A B child p) b x) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    rcases p with _ | (p | q)
    · simp [boundaryContinuationGram, gramCostOn]
    · have hm : D.mass (some (.inl p)) x x = 0 := by
        by_contra h
        have hpos := resetCount_pos_of_valid x p (D.supported _ x x h).1
        omega
      rw [hm, zero_mul]
    · simp [boundaryContinuationGram, gramCostOn]
  rw [hz, add_zero]
  exact D.prep_load b x

/-- The constructed parent has the improved expected profile at every positive reset count. -/
theorem boundaryStepGram_positive {n M : ℕ} {C₀ g : ℝ}
    (D : M2SeparatorGramData n M C₀ g) (A B : Boundary)
    (child : ∀ l, l < n → ∀ A B : Boundary, M2BoundaryFamily l A B)
    (α β : ℝ) (hβ : 0 ≤ β) (hαβ : β ≤ α)
    (hload : ∀ l hl A B x, (child l hl A B).load x ≤
      Real.sqrt (l : ℝ) * rootProfile α β (resetCount x))
    (b : Bool) (x : M2Word n) (hx : 0 < resetCount x) :
    gramCostOn (boundaryStepGram D A B child) b x ≤
      C₀ * Real.sqrt (n : ℝ) * rootEnvelope (resetCount x) +
        Real.sqrt (n : ℝ) * ((1 - g) * rootProfile α β (resetCount x) +
          g * rootProfile α β (rootGoodChild M (resetCount x))) := by
  rw [boundaryStepGram, separator_assembly_load]
  apply add_le_add (D.prep_load b x)
  have hc := (rootGoodChild_lt M (resetCount x) hx).le
  have horder := mul_le_mul_of_nonneg_left (rootProfile_mono α β hβ hc)
    (Real.sqrt_nonneg (n : ℝ))
  have h := weighted_progress_bound
    (fun p => D.mass p x x)
    (fun p => D.mass p x x * gramCostOn (boundaryContinuationGram A B child p) b x)
    (ResetProgress M x) (D.normalized x) horder
    (fun p => boundaryContinuationGram_parent_bound D A B child α β hβ hαβ hload p b x)
    (fun p hp => boundaryContinuationGram_progress_bound D A B child α β hβ hαβ hload p b x hp)
    (D.progress x hx)
  convert h using 1; ring

/-- The exact parent construction preserves the bounded square-root reset profile. -/
theorem boundaryStepGram_profile {n M : ℕ} {C₀ g : ℝ}
    (D : M2SeparatorGramData n M C₀ g) (A B : Boundary)
    (child : ∀ l, l < n → ∀ A B : Boundary, M2BoundaryFamily l A B)
    (α β : ℝ) (hM : 4 ≤ M) (hβ : 0 ≤ β) (hC : 0 ≤ C₀) (hg : 0 ≤ g)
    (hα : β + 1089 * C₀ ≤ α) (hpay : 1089 * C₀ ≤ g * β * rootEnvelopeGain M)
    (hload : ∀ l hl A B x, (child l hl A B).load x ≤
      Real.sqrt (l : ℝ) * rootProfile α β (resetCount x))
    (b : Bool) (x : M2Word n) :
    gramCostOn (boundaryStepGram D A B child) b x ≤
      Real.sqrt (n : ℝ) * rootProfile α β (resetCount x) := by
  rcases Nat.eq_zero_or_pos (resetCount x) with hx | hx
  · have h := mul_le_mul_of_nonneg_left
      (rootProfile_terminal_envelope α β C₀ (resetCount x) hβ hC hα) (Real.sqrt_nonneg (n : ℝ))
    exact (boundaryStepGram_zero D A B child b x hx).trans (by nlinarith)
  · apply rootProfile_close_length_envelope α β C₀ g _ n M (resetCount x)
      (rootGoodChild M (resetCount x)) hβ hC hg hM hpay
      (rootGoodChild_lt M _ hx) (fun h => rootGoodChild_contract M _ h)
    exact boundaryStepGram_positive D A B child α β hβ (by linarith) hload b x hx

/-- Strong physical-length induction constructs all sixteen exact boundary families.
The only preparation premise is concrete local separator Gram data. -/
theorem exists_boundaryProfileFamily_of_separatorData (M : ℕ) (C₀ g α β : ℝ)
    (hM : 4 ≤ M) (hβ : 0 ≤ β) (hC : 0 ≤ C₀) (hg : 0 ≤ g)
    (hα : β + 1089 * C₀ ≤ α) (hpay : 1089 * C₀ ≤ g * β * rootEnvelopeGain M)
    (hsep : ∀ n, 0 < n → Nonempty (M2SeparatorGramData n M C₀ g)) :
    ∀ n (A B : Boundary), ∃ F : M2BoundaryFamily n A B, F.Feasible ∧
      ∀ x, F.load x ≤ Real.sqrt (n : ℝ) * rootProfile α β (resetCount x) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro A B
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine ⟨emptyBoundaryFamily A B, emptyBoundaryFamily_feasible A B, ?_⟩
        intro x
        simp [M2BoundaryFamily.load]
      · let D := Classical.choice (hsep n hn)
        let child : ∀ l, l < n → ∀ A B : Boundary, M2BoundaryFamily l A B :=
          fun l hl A B => (ih l hl A B).choose
        have hchild (l : ℕ) (hl : l < n) (A B : Boundary) : (child l hl A B).Feasible :=
          (ih l hl A B).choose_spec.1
        have hload (l : ℕ) (hl : l < n) (A B : Boundary) (x : M2Word l) :
            (child l hl A B).load x ≤ Real.sqrt (l : ℝ) * rootProfile α β (resetCount x) :=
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
        · exact boundaryStepGram_profile D A B child α β hM hβ hC hg hα hpay hload false x
        · exact boundaryStepGram_profile D A B child α β hM hβ hC hg hα hpay hload true x

/-- Conditional root bound for all boundary predicates from concrete local separators.
This theorem does not assert that the required operational separator data exist. -/
theorem hasDual_boundary_sqrt_of_separatorData (M : ℕ) (C₀ g : ℝ)
    (hM : 4 ≤ M) (hC : 0 ≤ C₀) (hg : 0 < g)
    (hsep : ∀ n, 0 < n → Nonempty (M2SeparatorGramData n M C₀ g)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (A B : Boundary),
      HasDual (boundaryWordPredicate A B : M2Word n → Bool) (C * Real.sqrt (n : ℝ)) := by
  let β := 1089 * C₀ / (g * rootEnvelopeGain M) + 1
  let α := β + 1089 * C₀ + 1
  have hc := rootProfile_constants C₀ g M hC hg hM
  change 0 < β ∧ β < α ∧ β + 1089 * C₀ ≤ α ∧
    1089 * C₀ ≤ g * β * rootEnvelopeGain M at hc
  have hαpos : 0 < α := by linarith [hc.1, hc.2.1]
  refine ⟨α, hαpos, ?_⟩
  intro n A B
  obtain ⟨F, hF, hload⟩ := exists_boundaryProfileFamily_of_separatorData M C₀ g α β
    hM hc.1.le hC hg.le hc.2.2.1 hc.2.2.2 hsep n A B
  exact F.hasDual hF (mul_nonneg hαpos.le (Real.sqrt_nonneg _))
    (fun x => rootProfile_uniform α β (F.load x) n (resetCount x) hc.1.le (hload x))

/-- The unrestricted boundary predicate transfers the conditional root dual to lazy zero. -/
theorem hasDual_lazyZero_sqrt_of_separatorData (M : ℕ) (C₀ g : ℝ)
    (hM : 4 ≤ M) (hC : 0 ≤ C₀) (hg : 0 < g)
    (hsep : ∀ n, 0 < n → Nonempty (M2SeparatorGramData n M C₀ g)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, HasDual (lazyZero n) (C * Real.sqrt (n : ℝ)) := by
  obtain ⟨C, hC, h⟩ := hasDual_boundary_sqrt_of_separatorData M C₀ g hM hC hg hsep
  refine ⟨C, hC, fun n => ?_⟩
  have he : (boundaryWordPredicate none none : M2Word n → Bool) = lazyZero n := by
    funext x
    exact boundaryPredicate_full (lazyProduct n x)
  simpa only [he] using h n none none

end MonoidProduct.M2
