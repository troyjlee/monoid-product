import MonoidProduct.Aperiodic.Sharp.Strata

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# One dimension scale of the cube-root recurrence

At threshold `t`, each ideal extraction of size `k` costs a polynomial in
`1 + k / (t+1)^2`. The factor for recovering small matrices occurs only in
the additive term. This file solves the recurrence within a scale in terms
of this local statement, using integer powers of two for all budgets.
-/

namespace MonoidProduct.Sharp

open BlockTriangular ReesQuot QuantumQueryComplexity

/-- One uniform coefficient for all matrix monoids of the given size and dimension. -/
def MatBound (N t : ℕ) (A : ℝ) : Prop :=
  ∀ (T : Type) [Monoid T] [Fintype T] [DecidableEq T] [IsAperiodicMonoid T],
    Fintype.card T ≤ N → ∀ (p : ℕ), p ≤ t → ∀ ρ : T →* Matrix (Fin p) (Fin p) ℚ,
      Function.Injective ρ → DiagonalRootFamily T A

/-- The local ideal estimate needed by the recurrence. For the whole ideal
the quotient cost is vacuous. An empty ideal is skipped by the recurrence. -/
def IdealEstimate (K : ℕ) : Prop :=
  ∀ (N t : ℕ) (A B : ℝ), 0 < t → 1 ≤ A → 1 ≤ B → MatBound N t A →
  ∀ (M : Type) [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M],
    Fintype.card M ≤ N → (freeIdeal t M).Nonempty →
    (∀ I : ReesIdeal M, I.carrier = freeIdeal t M → DiagonalRootFamily (ReesQuot I) B) →
    DiagonalRootFamily M
      ((2 * (1 + (((freeIdeal t M).card / (t + 1)^2 : ℕ) : ℝ)))^K *
        (B + (2 * (N : ℝ))^K * A))

/-- At scale `i`, one unit of the size budget accounts for
`2^i (t+1)^2` removed elements. -/
def units (t i k : ℕ) : ℕ := k / (t+1)^2 / 2^i

/-- The exponent set aside for `d` further simultaneous removals. -/
def budget (K t i d n : ℕ) : ℕ := (K + 80) * ((i + 3) * d + units t i n)

private theorem units_add {t i k n m : ℕ} (h : m + k ≤ n + 1) :
    units t i m + units t i k ≤ units t i n + 1 := by
  simp only [units, Nat.div_div_eq_div_mul]
  let q := (t+1)^2 * 2^i
  have hq : 0 < q := by unfold q; positivity
  change m / q + k / q ≤ n / q + 1
  have hh : (m / q + k / q) * q ≤ n + 1 := by
    rw [Nat.add_mul]
    exact (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)).trans h
  have h' := Nat.mod_add_div n q
  have hl := Nat.mod_lt n hq
  by_contra! he
  have he' := Nat.mul_le_mul_right q (show n / q + 2 ≤ m / q + k / q by omega)
  rw [Nat.add_mul, Nat.mul_comm (n/q) q, Nat.two_mul] at he'
  omega

private theorem budget_add {K t i d k n m : ℕ} (h : m + k ≤ n + 1) :
    60 + (K * (i + 1 + units t i k) + (budget K t i d m + 1)) ≤
      budget K t i (d+1) n := by
  have ha := units_add (i := i) (t := t) h
  have hb := Nat.mul_le_mul_left K ha
  unfold budget
  nlinarith

private theorem units_bound (t i k : ℕ) :
    2 * (1 + ((k / (t+1)^2 : ℕ) : ℝ)) ≤ (2:ℝ)^(i + 1 + units t i k) := by
  set u := k / (t+1)^2
  have hu : 1 + u ≤ 2^i * 2^(u / 2^i) := by
    have h0 := Nat.mod_lt u (show 0 < 2^i by positivity)
    have h1 := Nat.mod_add_div u (2^i)
    have h2 := Nat.mul_le_mul_left (2^i) (Nat.lt_two_pow_self (n := u / 2^i))
    rw [Nat.mul_succ] at h2
    omega
  rw [show i + 1 + units t i k = 1 + (i + u / 2^i) by
      unfold units
      rw [← show u = k / (t+1)^2 from rfl]
      omega,
    pow_add, pow_one, pow_add]
  gcongr
  exact_mod_cast hu

variable {K t i d m n k N : ℕ} {A : ℝ}

private theorem charge (h : m + k ≤ n + 1) {F : ℝ} (hF : 1 ≤ F) :
    (2:ℝ)^60 * ((2 * (1 + ((k / (t + 1)^2 : ℕ) : ℝ)))^K *
      ((2:ℝ)^(budget K t i d m) * F + F)) ≤ (2:ℝ)^(budget K t i (d+1) n) * F := by
  have hf : 0 ≤ F := by linarith
  have hp : (1:ℝ) ≤ 2^(budget K t i d m) := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (2:ℝ)^60 * (((2:ℝ)^(i+1+units t i k))^K *
        ((2:ℝ)^(budget K t i d m + 1) * F)) := by
          gcongr
          · exact units_bound t i k
          · rw [pow_succ]
            linarith [mul_le_mul_of_nonneg_right hp hf]
    _ = 2^(60 + (K * (i + 1 + units t i k) + (budget K t i d m + 1))) * F := by
          rw [← pow_mul, Nat.mul_comm (i + 1 + _), pow_add 2 60, pow_add 2 (K * _)]
          ring
    _ ≤ _ := by
          gcongr
          · norm_num
          · exact budget_add h

private theorem one_cost (hA : 1 ≤ A) (hN : 1 ≤ N) : 1 ≤ (2 * (N:ℝ))^K * A :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by
    have : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith)) hA

/-- Cost after removing the ideal and before the minimal layer. -/
private def ScaleBound (K N t i d : ℕ) (A : ℝ) (M : Type) [Monoid M] [DecidableEq M]
    [Fintype M] : Prop :=
  DiagonalRootFamily M (2^(budget K t i d (Fintype.card M)) * ((2 * (N:ℝ))^K * A))

private theorem uncover (H : IdealEstimate K) (ht : 0 < t) (hA : 1 ≤ A)
    (hm : MatBound N t A)
    (ih : ∀ (U : Type) [Monoid U] [Fintype U] [DecidableEq U] [IsAperiodicMonoid U],
      Fintype.card U ≤ N → Ranked (Large t : U → Prop) d → Covered t U →
      ScaleBound K N t i d A U)
    {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M]
    (hn : Fintype.card M ≤ N) (hr : Ranked (Large t : M → Prop) d) :
    ∃ C, 1 ≤ C ∧ DiagonalRootFamily M C ∧
      (2:ℝ)^60 * C ≤ 2^(budget K t i (d+1) (Fintype.card M)) * ((2 * (N:ℝ))^K * A) := by
  let k := (freeIdeal t M).card
  let n := Fintype.card M
  let m := n - k + 1
  let F := (2 * (N:ℝ))^K * A
  let B := (2:ℝ)^(budget K t i d m) * F
  have hF : 1 ≤ F := one_cost hA (le_trans (Fintype.card_pos_iff.mpr inferInstance) hn)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hF
  have hk : k ≤ n := Finset.card_le_univ _
  have hmk : m + k ≤ n + 1 := by unfold m; omega
  by_cases he : (freeIdeal t M).Nonempty
  · have hQ : ∀ I : ReesIdeal M, I.carrier = freeIdeal t M → DiagonalRootFamily (ReesQuot I) B := by
      intro I hI
      have hcard : Fintype.card (ReesQuot I) = m := by rw [card_reesQuot, hI]
      have hle : m ≤ n := by have : 0 < k := Finset.card_pos.mpr he; omega
      have hR : Ranked (Large t : ReesQuot I → Prop) d :=
        rank_quot hr (fun _ ha => (proj_large_iff ha).mp) (k := 0) le_rfl (fun _ _ _ => .inl rfl)
      have hc := ih (ReesQuot I) (hcard.le.trans (hle.trans hn)) hR (covered_quot hI)
      unfold ScaleBound at hc
      rw [hcard] at hc
      exact hc
    refine ⟨_, ?_, H N t A B ht hA hB hm M hn he hQ, charge hmk hF⟩
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by
      have := Nat.cast_nonneg (α := ℝ) ((freeIdeal t M).card / (t+1)^2)
      linarith)) (by change 1 ≤ B + F; linarith)
  · have hc : Covered t M := by
      intro a _
      have hh : a ∉ freeIdeal t M := fun h => he ⟨a,h⟩
      rw [mem_free] at hh
      push Not at hh
      exact hh
    have hf := ih M hn hr hc
    unfold ScaleBound at hf
    refine ⟨_, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hF, hf, ?_⟩
    rw [← mul_assoc, ← pow_add]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) (by linarith : 0 ≤ F)
    unfold budget
    nlinarith

private theorem covered_scale (H : IdealEstimate K) (ht : 0 < t) (hA : 1 ≤ A)
    (hm : MatBound N t A) (i d : ℕ)
    (M : Type) [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M]
    (hn : Fintype.card M ≤ N) (hr : Ranked (Large t : M → Prop) d) (hc : Covered t M) :
    ScaleBound K N t i d A M := by
  induction d generalizing M with
  | zero =>
    obtain ⟨f, hf⟩ := hr
    have hs (a : M) : Sink a := by
      by_contra ha
      obtain ⟨b, _, hb⟩ := hc a ha
      exact Nat.not_lt_zero _ (hf b hb (large_not_sink ht hb)).1
    intro S _ _ l len
    have := hA.trans' (show (0:ℝ) ≤ 1 by norm_num)
    exact (hasDual_const fun x y => (hs _).unique (hs _)).mono (by positivity)
  | succ d ih =>
    by_cases h : Bottom (1 : M)
    · have hs : Sink (1 : M) := by
        by_contra hns
        exact one_small M ht (hc.bottom ht 1 h hns)
      have ht' (x : M) : x = 1 := by simpa using (hs x).1
      intro S _ _ l len
      have : 0 ≤ A := by linarith
      exact (hasDual_const fun _ _ => (ht' _).trans (ht' _).symm).mono (by positivity)
    · let J := bottomIdeal h
      have hcard : Fintype.card (ReesQuot J) ≤ Fintype.card M :=
        Fintype.card_le_of_surjective _ (proj_surjective J)
      have hR : Ranked (Large t : ReesQuot J → Prop) d :=
        rank_bottom hr (hc.bottom ht) (fun _ ha => (proj_large_iff ha).mp)
      obtain ⟨C,hC,hQ,hL⟩ := uncover H ht hA hm ih (hcard.trans hn) hR
      have hmin : MinimalLayer (· ∈ J.carrier) := fun _ ha => mem_bottom.mp ha
      unfold ScaleBound
      refine (layer hmin hQ hC).mono (le_trans
        (mul_le_mul_of_nonneg_right (by norm_num : (10:ℝ)^16 ≤ 2^60) hQ.nonneg)
        (hL.trans ?_))
      have hF := one_cost (K := K) hA (le_trans (Fintype.card_pos_iff.mpr inferInstance) hn)
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) (by linarith)
      unfold budget units
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.div_le_div_right
        (Nat.div_le_div_right hcard)) _)

/-- **Single-scale estimate.** The entire recursion into matrix monoids has one
polynomial multiplier, independent of the number of classes removed. -/
theorem scale (H : IdealEstimate K) (ht : 0 < t) (hA : 1 ≤ A) (hm : MatBound N t A)
    (i : ℕ) {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M]
    (hn : Fintype.card M ≤ N) (hr : Ranked (Large t : M → Prop) d) :
    DiagonalRootFamily M
      (2^(budget K t i (d+1) (Fintype.card M)) * ((2 * (N:ℝ))^K * A)) := by
  obtain ⟨C,hC,hQ,hL⟩ := uncover H ht hA hm (covered_scale H ht hA hm i d) hn hr
  exact hQ.mono ((le_mul_of_one_le_left hQ.nonneg (one_le_pow₀ (by norm_num))).trans hL)

end MonoidProduct.Sharp
