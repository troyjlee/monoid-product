import MonoidProduct.Tropical.LongProduct.Quarter
import MonoidProduct.Tropical.LongProduct.Upper
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# The tradeoff theorem from one width step with a middle block

The one-step estimate with a middle block and the height-zero estimate
are hypotheses here. From them we define the cost of every width by
recursion on the width, taking the cheapest admissible split, show that
it is a simultaneous scalar and row budget at every time height, and
that it satisfies the width recurrence. The entropy-interpolated query
bound for the full product follows.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

/-- One width step with a middle block, as delivered by the block construction. -/
def StepHyp (I σ : Type) [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
    (H : ℕ) (B₀ : ℝ) : Prop :=
  ∀ (w a g : ℕ) (Fa Fb Fw : ℝ), 2 ≤ w → 1 ≤ a → 2 * a ≤ w → g < H →
    0 ≤ Fa → 0 ≤ Fb → 0 ≤ Fw →
    Both I σ H a (√(a : ℝ)) Fa → Both I σ H (w - a) (√((w - a : ℕ) : ℝ)) Fb →
    Both I σ g w (√(w : ℝ)) Fw →
    Both I σ (g + 1) w (√(w : ℝ))
      (max Fw ((2 : ℝ) ^ (B₀ * (1 + logWidth w)) +
        (2 + logWidth w) ^ B₀ * (√(w : ℝ) * H * Fa + √(w : ℝ) * √(H : ℝ) * Fb) + Fw / 4))

/-- Height zero: one letter. -/
def BaseHyp (I σ : Type) [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ] : Prop :=
  ∀ w : ℕ, 1 ≤ w → Both I σ 0 w (√(w : ℝ)) 3

variable {I σ : Type} [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
  {k n H w a : ℕ} {B₀ t R C C' : ℝ}

/-- The normalized cost of width w for time height H. Width one is free.
For larger widths the cost is four thirds of a startup term plus the
cheapest admissible split into an outer block and its complement. -/
def tradeCost (H : ℕ) (B₀ : ℝ) (w : ℕ) : ℝ :=
  if h : 2 ≤ w then
    4 / 3 * ((2 : ℝ) ^ ((B₀ + 2) * (1 + logWidth w)) + (2 + logWidth w) ^ B₀ *
      (Icc 1 (w / 2)).attach.inf' ⟨⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩, mem_attach _ _⟩
        fun a => √(w : ℝ) * H * tradeCost H B₀ a.1 +
          √(w : ℝ) * √(H : ℝ) * tradeCost H B₀ (w - a.1))
  else 0
termination_by w
decreasing_by
  all_goals have := mem_Icc.mp a.2; omega

/-- Width one costs nothing. -/
lemma tradeCost_one : tradeCost H B₀ 1 = 0 := by
  rw [tradeCost, dite_eq_right (by omega)]

private lemma logPower_nonneg (hw : 2 ≤ w) (B : ℝ) : 0 ≤ (2 + logWidth w) ^ B :=
  rpow_nonneg (by linarith [logWidth_nonneg hw]) _

/-- The cost of a width is attained by some admissible split. -/
lemma tradeCost_eq (hw : 2 ≤ w) : ∃ a, 1 ≤ a ∧ 2 * a ≤ w ∧ tradeCost H B₀ w =
    4 / 3 * ((2 : ℝ) ^ ((B₀ + 2) * (1 + logWidth w)) + (2 + logWidth w) ^ B₀ *
      (√(w : ℝ) * H * tradeCost H B₀ a + √(w : ℝ) * √(H : ℝ) * tradeCost H B₀ (w - a))) := by
  obtain ⟨a, -, ha⟩ := exists_mem_eq_inf' (s := (Icc 1 (w / 2)).attach)
    ⟨⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩, mem_attach _ _⟩
    fun a => √(w : ℝ) * H * tradeCost H B₀ a.1 + √(w : ℝ) * √(H : ℝ) * tradeCost H B₀ (w - a.1)
  have hm := mem_Icc.mp a.2
  refine ⟨a.1, hm.1, by omega, ?_⟩
  rw [tradeCost, dite_eq_left hw, ha]

/-- The cost of a width is at most the cost of any admissible split. -/
lemma tradeCost_le (hw : 2 ≤ w) (ha : 1 ≤ a) (haw : 2 * a ≤ w) : tradeCost H B₀ w ≤
    4 / 3 * ((2 : ℝ) ^ ((B₀ + 2) * (1 + logWidth w)) + (2 + logWidth w) ^ B₀ *
      (√(w : ℝ) * H * tradeCost H B₀ a + √(w : ℝ) * √(H : ℝ) * tradeCost H B₀ (w - a))) := by
  have hm : a ∈ Icc 1 (w / 2) := mem_Icc.mpr ⟨ha, by omega⟩
  have hi := inf'_le (s := (Icc 1 (w / 2)).attach)
    (fun a => √(w : ℝ) * H * tradeCost H B₀ a.1 + √(w : ℝ) * √(H : ℝ) * tradeCost H B₀ (w - a.1))
    (mem_attach _ ⟨a, hm⟩)
  have hp := logPower_nonneg hw B₀
  conv_lhs => rw [tradeCost, dite_eq_left hw]
  linarith [mul_le_mul_of_nonneg_left hi hp]

/-- Costs are nonnegative. -/
lemma tradeCost_nonneg (H : ℕ) (B₀ : ℝ) (w : ℕ) : 0 ≤ tradeCost H B₀ w := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases hw : 2 ≤ w
    · obtain ⟨a, ha, haw, he⟩ := tradeCost_eq (H := H) (B₀ := B₀) hw
      have h₁ := ih a (by omega)
      have h₂ := ih (w - a) (by omega)
      have hp := logPower_nonneg hw B₀
      rw [he]
      positivity
    · rw [tradeCost, dite_eq_right hw]

/-- From width two on the cost exceeds the height-zero budget. -/
lemma tradeCost_ge (hB₀ : 0 ≤ B₀) (hw : 2 ≤ w) : 4 ≤ tradeCost H B₀ w := by
  obtain ⟨a, ha, haw, he⟩ := tradeCost_eq (H := H) (B₀ := B₀) hw
  have h₁ := tradeCost_nonneg H B₀ a
  have h₂ := tradeCost_nonneg H B₀ (w - a)
  have hp := logPower_nonneg hw B₀
  have hx := logWidth_nonneg hw
  have hb : (4 : ℝ) ≤ (2 : ℝ) ^ ((B₀ + 2) * (1 + logWidth w)) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hm : 0 ≤ (2 + logWidth w) ^ B₀ * (√(w : ℝ) * H * tradeCost H B₀ a +
      √(w : ℝ) * √(H : ℝ) * tradeCost H B₀ (w - a)) := by positivity
  rw [he]
  linarith

/-- A singleton block is public, so it costs nothing. -/
lemma both_one (I σ : Type) [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
    (H : ℕ) (R : ℝ) : Both I σ H 1 R 0 := by
  have eq (M N : UTrop 1) : M = N := by
    ext i j
    have h : i = j := Subsingleton.elim _ _
    rw [h, M.isUtri.diag, N.isUtri.diag]
  constructor
  · intro X inst dec read hi h hh W hw u v
    apply HasDualOn.mono (c := 0)
    · exact hasDualOn_of_const _ fun x y => by rw [eq (node h (W x)) (node h (W y))]
    · simp
  · intro X inst dec read h hi hh W hw u
    apply HasDualOn.mono (c := 0)
    · exact hasDualOn_of_const _ fun x y => by rw [eq (node h (W x)) (node h (W y))]
    · simp

/-- A simultaneous budget may be enlarged. -/
lemma Both.mono_cost (h : Both I σ H k R C) (hR : 0 ≤ R) (hc : C ≤ C') :
    Both I σ H k R C' := by
  constructor
  · intro X inst dec read hi t ht W hw u v
    exact (h.single hi ht W hw u v).mono
      (mul_le_mul_of_nonneg_left hc (duration_pos t).le)
  · intro X inst dec read t hi ht W hw u
    exact (h.row hi ht W hw u).mono (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc hR) (duration_pos t).le)

/-- The recursively defined cost is a scalar budget, and the square root
of the width times it is a row budget, at every width and every time
height up to H. -/
theorem tradeCost_both (step : StepHyp I σ H B₀) (base : BaseHyp I σ) (hB₀ : 0 ≤ B₀)
    (w : ℕ) (hw : 1 ≤ w) (g : ℕ) (hg : g ≤ H) :
    Both I σ g w (√(w : ℝ)) (tradeCost H B₀ w) := by
  induction w using Nat.strong_induction_on generalizing g with
  | h w ih =>
    by_cases hw1 : w = 1
    · subst w
      rw [tradeCost_one]
      exact both_one I σ g _
    have hw2 : 2 ≤ w := by omega
    obtain ⟨a, ha, haw, he⟩ := tradeCost_eq (H := H) (B₀ := B₀) hw2
    have hA := ih a (by omega) ha H le_rfl
    have hB := ih (w - a) (by omega) (by omega) H le_rfl
    induction g with
    | zero =>
      exact (base w hw).mono_cost (sqrt_nonneg _) (by linarith [tradeCost_ge (H := H) hB₀ hw2])
    | succ g ihg =>
      have hs := step w a g _ _ _ hw2 ha haw (by omega) (tradeCost_nonneg H B₀ a)
        (tradeCost_nonneg H B₀ (w - a)) (tradeCost_nonneg H B₀ w) hA hB (ihg (by omega))
      have hx := logWidth_nonneg hw2
      have hb : (2 : ℝ) ^ (B₀ * (1 + logWidth w)) ≤
          (2 : ℝ) ^ ((B₀ + 2) * (1 + logWidth w)) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      rwa [max_eq_left (by linarith)] at hs

private lemma logWidth_two : logWidth 2 = 0 := by
  unfold logWidth
  norm_num

/-- Twice the recursively defined cost satisfies the width recurrence
with constant B₀ + 4. The factor two pays for padding the length to a
power of two. -/
theorem tradeCost_recurrence (B₀ : ℝ) (hH : 1 ≤ H) :
    WidthRecurrence (fun w => 2 * tradeCost H B₀ w) (B₀ + 4) (lg H) := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have e₁ : (2 : ℝ) ^ lg (H : ℝ) = H := rpow_logb (by norm_num) (by norm_num) (by linarith)
  have e₂ : (2 : ℝ) ^ (lg (H : ℝ) / 2) = √(H : ℝ) := by
    rw [div_eq_mul_one_div, rpow_mul (by norm_num), e₁, ← sqrt_eq_rpow]
  refine ⟨?_, ?_, ?_⟩
  · rw [tradeCost_one, mul_zero]
  · have h := tradeCost_le (H := H) (B₀ := B₀) (w := 2) (a := 1) le_rfl le_rfl le_rfl
    rw [tradeCost_one, logWidth_two] at h
    have e : (2 : ℝ) ^ (B₀ + 4) = 4 * 2 ^ (B₀ + 2) := by
      rw [show B₀ + 4 = B₀ + 2 + 2 by ring, rpow_add (by norm_num), rpow_two]
      ring
    have hp : (0 : ℝ) < 2 ^ (B₀ + 2) := by positivity
    rw [e]
    simp only [add_zero, mul_one, mul_zero] at h
    linarith
  · intro w a hw ha _ haw
    have hw2 : 2 ≤ w := by omega
    have h := tradeCost_le (H := H) (B₀ := B₀) hw2 ha haw
    have hx := logWidth_nonneg hw2
    have h₁ := tradeCost_nonneg H B₀ a
    have h₂ := tradeCost_nonneg H B₀ (w - a)
    have hT : 0 ≤ √(w : ℝ) * H * tradeCost H B₀ a +
        √(w : ℝ) * √(H : ℝ) * tradeCost H B₀ (w - a) := by positivity
    have hp : (2 + logWidth w) ^ B₀ ≤ (2 + logWidth w) ^ (B₀ + 4) :=
      rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hpT := mul_le_mul_of_nonneg_right hp hT
    have hb : 2 * (2 : ℝ) ^ ((B₀ + 2) * (1 + logWidth w)) ≤
        (2 : ℝ) ^ ((B₀ + 4) * (1 + logWidth w)) := by
      calc 2 * (2 : ℝ) ^ ((B₀ + 2) * (1 + logWidth w))
          = (2 : ℝ) ^ ((B₀ + 2) * (1 + logWidth w) + 1) := by
            rw [rpow_add (by norm_num), rpow_one]; ring
        _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    rw [e₁, e₂]
    linarith

/-- The tradeoff bound with the exponent of the solved recurrence,
given the one-step estimate at every time height and the estimate at
height zero. -/
theorem tradeoff_exponent (hB₀ : 0 ≤ B₀) (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (F : Finset (UTrop k))
    (step : ∀ H, 1 ≤ H → StepHyp (Fin n) ↥F H B₀) (base : BaseHyp (Fin n) ↥F) :
    (qQuery (product F n) (1 / 3) : ℝ) ≤
      min (n : ℝ) (√(n : ℝ) * (2 : ℝ) ^
        (exponent (B₀ + 4) t (timeLog n) (lg k) + 14 + 2 * lg k)) := by
  have hc : ⌈lg (n : ℝ)⌉₊ = Nat.clog 2 n := by
    simpa using Real.natCeil_logb_natCast 2 n
  have hH : 1 ≤ ⌈lg (n : ℝ)⌉₊ := by
    rw [hc]
    exact Nat.clog_pos (by norm_num) hn
  have hrec : WidthRecurrence (fun w => 2 * tradeCost ⌈lg (n : ℝ)⌉₊ B₀ w) (B₀ + 4)
      (timeLog n) := tradeCost_recurrence B₀ hH
  refine hrec.product_upper (by linarith) ht ht' hk hn F ?_
  intro i
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let w : Program (Fin n → ↥F) k := List.ofFn fun i x => (x i).val
  have hl : w.length ≤ 2 ^ Nat.clog 2 n := by
    simpa [w] using Nat.le_pow_clog (by decide : 1 < 2) n
  have hw : ∀ l ∈ w, ∃ i, ∀ x y : Fin n → ↥F, x i = y i → l x = l y := by
    intro l h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact ⟨i, fun _ _ he => congrArg Subtype.val he⟩
  obtain ⟨W, hW, he⟩ := tree_of_program id _ w hl hw
  have hp (x : Fin n → ↥F) : node (Nat.clog 2 n) (W x) = product F n x := by
    rw [he]
    simp [run, w, product, List.map_ofFn, Function.comp_def]
  have hb := tradeCost_both (step _ hH) base hB₀ k (by omega) (Nat.clog 2 n) hc.ge
  have hd := (hb.row Function.injective_id le_rfl W hW (point i)).ofEq
    (g := fun x => (product F n x).val i) (by
      intro x
      funext j
      rw [hp]
      exact point_point _ _ _)
  refine hd.mono ?_
  have hpad := padding_bound (n := n) (by omega)
  have hC := tradeCost_nonneg ⌈lg (n : ℝ)⌉₊ B₀ k
  have hm := mul_le_mul_of_nonneg_right hpad
    (show 0 ≤ √(k : ℝ) * tradeCost ⌈lg (n : ℝ)⌉₊ B₀ k by positivity)
  linarith

/-- The lower-order terms of the solved exponent are absorbed by a
multiple of K lg (2 + K). -/
lemma exponent_explicit {B J K : ℝ} (hB : 0 ≤ B) (hK : 1 ≤ K) (t : ℝ) :
    exponent B t J K + 14 + 2 * K ≤
      (K ^ 2 + 2 * (1 + t) * K * J) / (4 * entropy t) + (5 * B + 72) * K * lg (2 + K) := by
  have hl : 1 ≤ lg (2 + K) := lg_ge_one (by linarith)
  have hKl : 1 ≤ K * lg (2 + K) := one_le_mul_of_one_le_of_one_le hK hl
  have hKl' : K ≤ K * lg (2 + K) := le_mul_of_one_le_right (by linarith) hl
  unfold exponent mainTerm
  rw [show 2 * (1 + t) * K * J = 2 * (1 + t) * J * K by ring]
  nlinarith

/-- The tradeoff theorem in explicit form: for every entropy parameter
t between a quarter and a half, with K = lg k and J = lg ⌈lg n⌉, the
exponent above the square root of n is (K² + 2(1+t)KJ) / (4 ent t)
plus A K lg (2 + K), where A = 5 B₀ + 92. The one-step estimate at
every time height and the estimate at height zero are hypotheses. -/
theorem tradeoff (hB₀ : 0 ≤ B₀) (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (F : Finset (UTrop k))
    (step : ∀ H, 1 ≤ H → StepHyp (Fin n) ↥F H B₀) (base : BaseHyp (Fin n) ↥F) :
    (qQuery (product F n) (1 / 3) : ℝ) ≤
      min (n : ℝ) (√(n : ℝ) * (2 : ℝ) ^
        ((lg k ^ 2 + 2 * (1 + t) * lg k * lg (⌈lg (n : ℝ)⌉₊ : ℝ)) / (4 * entropy t) +
          (5 * B₀ + 92) * lg k * lg (2 + lg k))) := by
  refine (tradeoff_exponent hB₀ ht ht' hk hn F step base).trans
    (min_le_min le_rfl (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (by norm_num) ?_) (sqrt_nonneg _)))
  have hK : 1 ≤ lg (k : ℝ) := lg_ge_one (by exact_mod_cast hk)
  have h := exponent_explicit (B := B₀ + 4) (J := timeLog n) (by linarith) hK t
  unfold timeLog at h ⊢
  linarith

end MonoidProduct.Tropical.LongProduct
