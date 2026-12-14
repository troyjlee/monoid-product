import MonoidProduct.Tropical.LongProduct.GraphFamily
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.openClassical false

/-!
# The weighted graph hypothesis in field-size parameters

It suffices to consider q = 2^e. A Boolean graph on q² vertices per
side need not be given any additional structure in the reduction.
The construction in WeightedGraph.Main indexes each side by two field
coordinates and proves WeightedCollision for this family.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Real Matrix
open scoped Classical Matrix.Norms.L2Operator

/-- The required graph statement, with q = 2^e, m = 2 q², point price 1,
line price q^(-1/24) and norm at least c √m √(log₂ q). -/
def WeightedCollision : Prop :=
  ∃ (c : ℝ) (e₀ : ℕ), 0 < c ∧ ∀ e : ℕ, e₀ ≤ e →
    ∃ (E : Fin ((2 ^ e) ^ 2) → Fin ((2 ^ e) ^ 2) → Prop) (Γ : Matrix
        (Vertex ((2 ^ e) ^ 2) → Bool) (Vertex ((2 ^ e) ^ 2) → Bool) ℝ),
      IsAdvMatrix (collision E) Γ ∧
      √(2 * ((2 : ℝ) ^ e) ^ 2) * (c * √(e : ℝ)) ≤ ‖Γ‖ ∧
      (∀ i : Fin ((2 ^ e) ^ 2), ‖Γ ⊙ advD (Sum.inl i)‖ ≤ 1) ∧
      (∀ i : Fin ((2 ^ e) ^ 2), ‖Γ ⊙ advD (Sum.inr i)‖ ≤
        ((2 : ℝ) ^ e) ^ ((-1 : ℝ) / 24))

private lemma match_price (j : ℕ) :
    ((2 : ℝ) ^ (12 * j * 2 ^ j)) ^ ((-1 : ℝ) / 24) =
      1 / bonus j ^ (2 ^ j) := by
  rw [bonus, ← rpow_natCast_mul (by norm_num), ← rpow_mul_natCast (by norm_num),
    one_div, ← rpow_neg (by norm_num)]
  push_cast
  congr 1
  ring

private lemma match_width (j : ℕ) :
    (((2 ^ (12 * j * 2 ^ j)) ^ 2 : ℕ) : ℝ) = side j := by
  push_cast
  rw [← pow_mul, ← rpow_natCast, side]
  push_cast
  unfold skip
  congr 1
  ring

private lemma match_gain (j : ℕ) {c : ℝ} (hc : 0 < c) (hj : 1 / c ^ 2 ≤ j) :
    bonus j ≤ c * √((12 * j * 2 ^ j : ℕ) : ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), bonus, ← rpow_mul_natCast (by norm_num)]
  push_cast
  rw [show (j : ℝ) / 2 * 2 = j by ring, rpow_natCast]
  have he := (div_le_iff₀ (by positivity : 0 < c ^ 2)).mp hj
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ c ^ 2 * (12 * j) by linarith)
    (show 0 ≤ (2 : ℝ) ^ j by positivity)]

/-- The query-price exponent in the field-size hypothesis pays for
all the skipped levels without a loss in the asymptotic gain. -/
theorem WeightedCollision.family (H : WeightedCollision) : ∃ j₀, GraphFamily j₀ := by
  obtain ⟨c,e₀,hc,h⟩ := H
  refine ⟨max e₀ ⌈1 / c ^ 2⌉₊, ?_⟩
  intro j hj
  have he : e₀ ≤ 12 * j * 2 ^ j := by
    have hp : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
    exact le_trans (by omega : e₀ ≤ 12 * j) (Nat.le_mul_of_pos_right _ hp)
  have hc' : 1 / c ^ 2 ≤ (j : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hj))
  obtain ⟨E,Γ,hΓ,hv,hp,hl⟩ := h _ he
  refine ⟨_,E,by change 0 < _; positivity,(match_width j).le,Γ,hΓ,?_,hp,?_⟩
  · push_cast
    exact le_trans (mul_le_mul_of_nonneg_left (match_gain j hc hc') (sqrt_nonneg _)) hv
  · intro i
    exact (hl i).trans_eq (match_price j)

/-- For both output tasks the only remaining assumption is the graph
adversary bound at powers of two. -/
theorem WeightedCollision.bounds (H : WeightedCollision) :
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
      (∀ k n : ℕ, k₀ ≤ k → k ^ 3 ≤ n →
        ∃ F : Finset (UTrop k), F.card ≤ 3 * k ∧ (∀ M ∈ F, Integral M) ∧
          c / 20000 * √((n : ℝ) * k ^ 3) * (2 : ℝ) ^ (c / 4 * gain 3 k n) ≤
            (qQuery (product F n) (1 / 3) : ℝ)) ∧
      (∀ (k n : ℕ) [NeZero k], k₀ ≤ k → k ^ 2 ≤ n →
        ∃ F : Finset (UTrop k), F.card ≤ 3 * k ∧ (∀ M ∈ F, Integral M) ∧
          c / 20000 * √((n : ℝ) * k ^ 2) * (2 : ℝ) ^ (c / 4 * gain 2 k n) ≤
            (qQuery (fun x => (product F n x).val 0) (1 / 3) : ℝ)) := by
  obtain ⟨_,G⟩ := H.family
  exact G.bounds

end MonoidProduct.Tropical.LongProduct
