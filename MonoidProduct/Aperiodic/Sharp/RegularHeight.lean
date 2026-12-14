import MonoidProduct.Aperiodic.Sharp.Applications
import MonoidProduct.Aperiodic.Sharp.Estimate

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Polynomial dependence at bounded regular height

Start the matrix recurrence at a power of two between `b` and `2b`.
Rounding `2 + |M| / b³` up to a power of two supplies the initial scale.
Thus a bound on the regular classes in each chain suffices, regardless of
the number of nonregular classes.
-/

namespace MonoidProduct.Sharp
open BlockTriangular QuantumQueryComplexity

variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M]
  {b n : ℕ}

private theorem scale_cost {i r : ℕ} {x : ℝ} (hx : 2 ≤ x)
    (hi : (2 : ℝ) ^ i ≤ 2 * x) (hr : r ≤ 2 * b) :
    (2 : ℝ) ^ (20 * (16 + 80) * (i + 1) * r + 40 * (16 + 80) * (i + 2) * r) ≤
      x ^ (80000 * b) := by
  have h : (2 : ℝ) ^ (i + 2) ≤ x ^ 4 := by
    rw [pow_add, show x ^ 4 = x ^ 3 * x by ring]
    nlinarith [pow_le_pow_left₀ (by norm_num) hx 3,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx 3) (by linarith : 0 ≤ x)]
  calc
    _ ≤ (2 : ℝ) ^ ((i + 2) * (20000 * b)) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.mul_le_mul_left i hr])
    _ ≤ (x ^ 4) ^ (20000 * b) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) h _
    _ = _ := by rw [← pow_mul, ← Nat.mul_assoc]

/-- Square-root cost with a polynomial coefficient for bounded regular height.
The disjunction allows taking the minimum with the rounded-up cube root of the size. -/
theorem regularHeight_root (hb : 1 ≤ b)
    (h : Ranked (IsRegularClass : M → Prop) b ∨ Fintype.card M ≤ b ^ 3) :
    DiagonalRootFamily M ((2 + (Fintype.card M : ℝ) / (b : ℝ) ^ 3) ^ (80000 * b)) := by
  let x := 2 + (Fintype.card M : ℝ) / (b : ℝ) ^ 3
  have hx : 2 ≤ x := le_add_of_nonneg_right (by positivity)
  obtain ⟨e, he, he'⟩ := round_up (by exact_mod_cast hb : (1 : ℝ) ≤ b)
  have hr : b ≤ 2 ^ e := by exact_mod_cast he
  obtain ⟨i, hi, hi'⟩ := round_up ((by norm_num : (1 : ℝ) ≤ 2).trans hx)
  have hn : Fintype.card M ≤ (2 ^ i * 2 ^ e) ^ 3 := by
    have hdiv : (Fintype.card M : ℝ) / (b : ℝ) ^ 3 ≤ (2 : ℝ) ^ i :=
      (le_add_of_nonneg_left (by norm_num)).trans hi
    have hmul : Fintype.card M ≤ 2 ^ i * b ^ 3 := by
      exact_mod_cast (div_le_iff₀ (by positivity)).mp hdiv
    rw [mul_pow]
    exact hmul.trans (Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.pow_le_pow_left hr _))
  have hg : Ranked (Large (2 ^ e) : M → Prop) b := by
    rcases h with ⟨f, hf⟩ | hN
    · exact ⟨f, fun a ha hn => ⟨(hf a ha.1 hn).1, fun c hc => (hf a ha.1 hn).2 c hc.1⟩⟩
    · exact rank_size (hN.trans (by rw [pow_succ']; gcongr; omega))
  refine (step ideal_estimate hn (by positivity) (by omega) (by positivity)
    (matrix_scales ideal_estimate e i hn) le_rfl (by omega) hg).mono ?_
  exact scale_cost hx hi' (by exact_mod_cast he')

private theorem pow_absorb {x : ℝ} {p r q : ℕ} (hx : 2 ≤ x) (hcost : p + 15 ≤ r)
    (hcap : q ≤ n) (hq : (q : ℝ) ≤ 2 * (uniformExtractionConstant *
      (1 + x ^ p * Real.sqrt n))) :
    (q : ℝ) ≤ min (n : ℝ) (x ^ r * Real.sqrt n) := by
  refine le_min (by exact_mod_cast hcap) ?_
  by_cases hn : n = 0
  · simp [hn, show q = 0 by omega]
  have hx' : 1 ≤ x := by linarith
  have h1 : 1 ≤ x ^ p * Real.sqrt n :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx')
      (Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega)))
  calc
    _ ≤ (2 : ℝ) ^ 15 * (x ^ p * Real.sqrt n) := by
      norm_num [uniformExtractionConstant] at hq ⊢
      linarith
    _ ≤ x ^ 15 * (x ^ p * Real.sqrt n) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx _) (by linarith)
    _ ≤ _ := by
      rw [← mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx' (by omega)) (Real.sqrt_nonneg _)

private theorem extract_pow {x : ℝ} {p r : ℕ} (hx : 2 ≤ x) (hcost : p + 15 ≤ r)
    (h : DiagonalRootFamily M (x ^ p)) :
    (qQuery (fun w : Fin n → M => wordProd id w) (1 / 3) : ℝ) ≤
      min (n : ℝ) (x ^ r * Real.sqrt n) ∧
    (oneHotQQuery (fun w : Fin n → M => wordProd id w) (1 / 3) : ℝ) ≤
      min (n : ℝ) (x ^ r * Real.sqrt n) := by
  have hd := h M id n
  have hq := qQueryOn_third_le_of_hasDualOn_uniform hd.hasDualOn (by positivity)
  have he : (0 : ℝ) ≤ 1 / 3 := by norm_num
  let f := fun w : Fin n → M => wordProd id w
  constructor
  · refine pow_absorb hx hcost ?_ (hq.trans (le_mul_of_one_le_left ?_ (by norm_num)))
    · simpa only [Fintype.card_fin] using qQueryOn_le_card (id_det f) he
    · unfold uniformExtractionConstant
      positivity
  · refine pow_absorb hx hcost ?_ (oneHotQQueryOn_le_two_mul_of_qQueryOn_le (id_det f) he hq)
    simpa only [Fintype.card_fin] using oneHotQQuery_le_card f he

/-- Native oracle bound with the exact read-all cap. -/
theorem regularHeight_qQuery (hb : 1 ≤ b)
    (h : Ranked (IsRegularClass : M → Prop) b ∨ Fintype.card M ≤ b ^ 3) :
    (qQuery (fun w : Fin n → M => wordProd id w) (1 / 3) : ℝ) ≤
      min (n : ℝ) ((2 + (Fintype.card M : ℝ) / (b : ℝ) ^ 3) ^ (80015 * b) * Real.sqrt n) :=
  (extract_pow (r := 80015 * b) (le_add_of_nonneg_right (by positivity))
    (by omega) (regularHeight_root hb h)).1

/-- One-hot XOR oracle bound with the exact read-all cap. -/
theorem regularHeight_oneHotQQuery (hb : 1 ≤ b)
    (h : Ranked (IsRegularClass : M → Prop) b ∨ Fintype.card M ≤ b ^ 3) :
    (oneHotQQuery (fun w : Fin n → M => wordProd id w) (1 / 3) : ℝ) ≤
      min (n : ℝ) ((2 + (Fintype.card M : ℝ) / (b : ℝ) ^ 3) ^ (80015 * b) * Real.sqrt n) :=
  (extract_pow (r := 80015 * b) (le_add_of_nonneg_right (by positivity))
    (by omega) (regularHeight_root hb h)).2

private theorem height_native (h : Ranked (fun _ : M => True) b) :
    (qQuery (orderedProd : (Fin n → M) → M) (1 / 3) : ℝ) ≤
      min (n : ℝ) ((10 : ℝ) ^ (31 * b) * Real.sqrt n) := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · have hs (a : M) : Sink a := by
      by_contra hn
      obtain ⟨f, hf⟩ := h
      have := (hf a trivial hn).1
      omega
    have hq : qQuery (orderedProd : (Fin n → M) → M) (1 / 3) = 0 :=
      qQueryOn_const_eq_zero id (c := 1) (fun _ => (hs _).unique (hs 1)) (by norm_num)
    rw [hq, Nat.cast_zero]
    positivity
  have hd := height h
  rw [← pow_mul] at hd
  exact (extract_pow (n := n) (r := 31 * b) (by norm_num) (by omega) hd).1

/-- The number of strict steps in a chain of principal ideals plus one
bounds the exponent, independently of the number of incomparable classes. -/
theorem jDepth_qQuery :
    (qQuery (orderedProd : (Fin n → M) → M) (1 / 3) : ℝ) ≤
      min (n : ℝ) ((10 : ℝ) ^ (31 * (jDepth M + 1)) * Real.sqrt n) :=
  height_native ⟨jLevel, fun a _ _ =>
    ⟨Nat.lt_succ_of_le (jLevel_le_jDepth a), fun _ _ h => jLevel_lt_of_ssubset h⟩⟩

section Zero
variable {T : Type} [MonoidWithZero T] [Fintype T] [DecidableEq T] [IsAperiodicMonoid T]

private theorem zero_lt_ideal {a : T} (ha : ¬Sink a) : twoIdeal (0 : T) ⊂ twoIdeal a := by
  have hz : Sink (0 : T) := fun x => ⟨zero_mul x, mul_zero x⟩
  exact ⟨mem_twoIdeal_iff_subset.mp (mem_twoIdeal.mpr ⟨0, 1, by simp⟩),
    fun he => ha (by rw [hz.eq_of_le he]; exact hz)⟩

/-- With a zero the bottom class costs no queries, saving one factor. -/
theorem jDepth_zero_qQuery :
    (qQuery (orderedProd : (Fin n → T) → T) (1 / 3) : ℝ) ≤
      min (n : ℝ) ((10 : ℝ) ^ (31 * jDepth T) * Real.sqrt n) :=
  height_native ⟨jLevel, fun _ _ ha =>
    ⟨(jLevel_lt_of_ssubset (zero_lt_ideal ha)).trans_le (jLevel_le_jDepth _),
      fun _ _ h => jLevel_lt_of_ssubset h⟩⟩

/-- Choose the smaller of the regular height above zero and the ceiling of ∛|T|. -/
theorem regularHeight_min_qQuery [Nontrivial T] :
    let b := min (regHeight (0 : T)) ⌈(Fintype.card T : ℝ) ^ (1 / 3 : ℝ)⌉₊
    (qQuery (orderedProd : (Fin n → T) → T) (1 / 3) : ℝ) ≤
      min (n : ℝ) ((2 + (Fintype.card T : ℝ) / (b : ℝ) ^ 3) ^ (80015 * b) * Real.sqrt n) := by
  let x := (Fintype.card T : ℝ) ^ (1 / 3 : ℝ)
  have h1 : ¬Sink (1 : T) := by
    intro h
    exact (zero_ne_one : (0 : T) ≠ 1) (by simpa using (h 0).1)
  have hr : 1 ≤ regHeight (0 : T) :=
    lt_of_le_of_lt (Nat.zero_le _)
      (regHeight_lt_of_ssubset (zero_lt_ideal h1) isRegularClass_one)
  have hn : 0 < Fintype.card T := Fintype.card_pos
  have hb := le_min hr (Nat.ceil_pos.mpr (show 0 < x by unfold x; positivity))
  apply regularHeight_qQuery hb
  rcases le_total (regHeight (0 : T)) ⌈x⌉₊ with h | h
  · rw [min_eq_left h]
    exact Or.inl ⟨regHeight, fun _ ha hs =>
      ⟨regHeight_lt_of_ssubset (zero_lt_ideal hs) ha, fun _ hc hl =>
        regHeight_lt_of_ssubset hl hc⟩⟩
  · rw [min_eq_right h]
    right
    have he := pow_le_pow_left₀ (show 0 ≤ x by positivity) (Nat.le_ceil x) 3
    conv_lhs at he =>
      unfold x
      rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
        Real.rpow_inv_natCast_pow (by positivity) (by norm_num)]
    exact_mod_cast he

end Zero
end MonoidProduct.Sharp
