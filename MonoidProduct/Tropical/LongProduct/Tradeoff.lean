import MonoidProduct.Tropical.LongProduct.BlockStep
import MonoidProduct.Tropical.LongProduct.TradeoffSolve
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# The tradeoff theorem for wide products

The one-step estimate with a middle block and the estimate at height zero
are proved here, with the absolute constant 48. Together with the solution
of the width recurrence this gives the entropy-interpolated query bound for
products of unitriangular tropical matrices.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {I σ : Type} [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
  {H a m : ℕ}

private lemma poly_le {T s L b : ℝ} (hT : 2 ≤ T) (hs0 : 0 ≤ s) (hs : s ≤ 37 * T)
    (hL0 : 0 ≤ L) (hL : L ≤ 35 * T) (hb0 : 0 ≤ b) (hb : b ≤ 34 * T) :
    6 + 3 * (polyFactor s L b + 486 * s ^ 2) ≤ T ^ 48 := by
  have hT0 : 0 ≤ T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have h1 : polyFactor s L b ≤ 54 * (37 * T) * (64 * (37 * T * (35 * T) + 1) ^ 2 +
      3 * (34 * T) * (37 * T) + 9 * (37 * T)) := by
    unfold polyFactor; gcongr
  have h2 : s ^ 2 ≤ (37 * T) ^ 2 := by gcongr
  have e5 : (2 : ℝ) ^ 43 * T ^ 5 ≤ T ^ 48 := by
    rw [show T ^ 48 = T ^ 43 * T ^ 5 by ring]; gcongr
  have e3 : T ^ 3 ≤ T ^ 5 := pow_le_pow_right₀ hT1 (by norm_num)
  have e2 : T ^ 2 ≤ T ^ 5 := pow_le_pow_right₀ hT1 (by norm_num)
  have e1 : T ≤ T ^ 5 := le_self_pow₀ hT1 (by norm_num)
  have e0 : 1 ≤ T ^ 5 := one_le_pow₀ hT1
  norm_num at e5
  linarith

private lemma final_le {D X ρ A T48 Fw C Vb : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hVb : Vb ≤ ρ * A)
    (hC : (1 + A) * T48 + Fw / 4 ≤ C)
    (hX : 3 * X ≤ ρ * D * ((1 + A) * (T48 - 6) + Fw / 4)) :
    3 * (D * Vb + D * Vb + X) ≤ D * (ρ * C) := by
  have g1 := mul_le_mul_of_nonneg_left hVb hD
  have g2 := mul_le_mul_of_nonneg_left hC (mul_nonneg hD hρ)
  have g3 := mul_nonneg hρ hD
  linarith

private lemma lam_le {w : ℕ} (hw : 2 ≤ w) : (lam w : ℝ) ≤ 1 + logWidth w := by
  have h : 2 ^ (lam w - 1) < w := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hl : 1 ≤ lam w := Nat.clog_pos (by norm_num) hw
  have h' : (2 : ℝ) ^ (lam w - 1) ≤ (w : ℝ) - 1 := by
    have h2 : ((2 ^ (lam w - 1) + 1 : ℕ) : ℝ) ≤ w := by exact_mod_cast h
    push_cast at h2; linarith
  have h3 : ((lam w - 1 : ℕ) : ℝ) ≤ logWidth w := by
    unfold logWidth lg
    rw [Real.le_logb_iff_rpow_le (by norm_num)
      (lt_of_lt_of_le (by positivity) h'), Real.rpow_natCast]
    exact h'
  rw [Nat.cast_sub hl] at h3
  push_cast at h3
  linarith

private lemma lam_pos {w : ℕ} (hw : 2 ≤ w) : 1 ≤ lam w := Nat.clog_pos (by norm_num) hw

/-- The constant of the step dominates the polylogarithmic factors. -/
private lemma const_le {w : ℕ} (hw : 2 ≤ w) :
    ((lam w : ℝ) + 1) ^ 48 ≤ (2 : ℝ) ^ ((48 : ℝ) * (1 + logWidth w)) ∧
    ((lam w : ℝ) + 1) ^ 48 ≤ (2 + logWidth w) ^ (48 : ℝ) := by
  have h := lam_le hw
  have hl : (0 : ℝ) ≤ lam w := Nat.cast_nonneg _
  constructor
  · have h1 : ((lam w : ℝ) + 1) ≤ (2 : ℝ) ^ (1 + logWidth w) := by
      have : lam w + 1 ≤ 2 ^ lam w := Nat.lt_two_pow_self
      have h2 : ((lam w : ℝ) + 1) ≤ (2 : ℝ) ^ (lam w : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast this
      exact h2.trans (rpow_le_rpow_of_exponent_le (by norm_num) h)
    rw [mul_comm, rpow_mul (by norm_num)]
    have := pow_le_pow_left₀ (by positivity) h1 48
    rw [show ((48 : ℝ)) = ((48 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact this
  · rw [show ((48 : ℝ)) = ((48 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 48

private lemma total_bound {w c gb e : ℕ} {Fa Fb Fw ρ κ : ℝ} (hw : 2 ≤ w) (ha : a ≤ w)
    (hm : m ≤ w) (hh : gb + e ≤ H) (hH : 1 ≤ H) (hFa : 0 ≤ Fa) (hFb : 0 ≤ Fb)
    (hρ : 0 ≤ ρ) (h1 : √(c : ℝ) ≤ ρ) (h2 : (c : ℝ) ≤ ρ * √(w : ℝ))
    (h3 : √(c : ℝ) * √(a : ℝ) ≤ ρ * √(w : ℝ)) (he : e ≤ expo w)
    (hK : 162 * (roundsOf w : ℝ) * (min ((c * roundsOf w : ℕ) : ℝ) (2 ^ e) * κ) ≤
      ρ * duration (gb + e) * (486 * (roundsOf w : ℝ) ^ 2 + Fw / 12)) :
    3 * crossCost m gb e (roundsOf w) (itemBits w) c (√(a : ℝ) * Fa) Fa Fb κ
        (1 / (√(w : ℝ) * √(H : ℝ))) ≤
      ρ * duration (gb + e) * ((1 + (√(w : ℝ) * H * Fa + √(w : ℝ) * √(H : ℝ) * Fb)) *
        (((lam w : ℝ) + 1) ^ 48 - 6) + Fw / 4) := by
  have hs : 1 ≤ roundsOf w := by unfold roundsOf; omega
  have cb := cross_bound (m := m) (L := itemBits w) (κ := κ) ha hm (by omega) hh hH hs hFa hFb
    hρ h1 h2 h3
  have hl : (1 : ℝ) ≤ lam w := by exact_mod_cast lam_pos hw
  have her : (e : ℝ) ≤ expo w := by exact_mod_cast he
  have hmono : polyFactor (roundsOf w) (itemBits w) e ≤
      polyFactor (roundsOf w) (itemBits w) (expo w) := by
    unfold polyFactor; gcongr
  have hp := poly_le (T := (lam w : ℝ) + 1) (s := roundsOf w) (L := itemBits w) (b := expo w)
    (by linarith) (by positivity) (by unfold roundsOf; push_cast; linarith) (by positivity)
    (by unfold itemBits; push_cast; linarith) (by positivity)
    (by unfold expo; push_cast; linarith)
  set D := duration (gb + e)
  set A := √(w : ℝ) * H * Fa + √(w : ℝ) * √(H : ℝ) * Fb
  set P := polyFactor (roundsOf w) (itemBits w) e
  set S2 := 486 * (roundsOf w : ℝ) ^ 2
  set T48 := ((lam w : ℝ) + 1) ^ 48
  have hD : 0 < D := duration_pos _
  have hA0 : 0 ≤ A := by positivity
  have hS2 : 0 ≤ S2 := by positivity
  have hX : 0 ≤ ρ * D := by positivity
  have hp' : 3 * (P + S2) ≤ T48 - 6 := by linarith
  have f1 := mul_le_mul_of_nonneg_left hp' (show 0 ≤ ρ * D * (1 + A) by positivity)
  have f2 : 0 ≤ ρ * D * S2 * A := by positivity
  have f3 := mul_le_mul_of_nonneg_left hK (show (0 : ℝ) ≤ 3 by norm_num)
  linarith

set_option maxHeartbeats 1600000 in
-- one long proof: four instances of the step, each with its arithmetic side conditions
/-- One width step with a middle block, with the absolute constant 48. -/
theorem step_hyp (H : ℕ) : StepHyp I σ H 48 := by
  intro w a g Fa Fb Fw hw ha haw hg hFa hFb hFw hA hB hWb
  obtain ⟨m, rfl⟩ : ∃ m, w = a + m + a := ⟨w - 2 * a, by omega⟩
  rw [Nat.add_sub_cancel] at hB
  have hB' : Both I σ H (m + a) (√((a + m : ℕ) : ℝ)) Fb := by
    rw [Nat.add_comm m a]; exact hB
  have hH : 1 ≤ H := by omega
  have hwr : (1 : ℝ) ≤ ((a + m + a : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a + m + a)
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hsw : 1 ≤ √((a + m + a : ℕ) : ℝ) := one_le_sqrt.mpr hwr
  have hsH : 1 ≤ √(H : ℝ) := one_le_sqrt.mpr hHr
  have hsa : √(a : ℝ) ≤ √((a + m + a : ℕ) : ℝ) :=
    sqrt_le_sqrt (by exact_mod_cast (by omega : a ≤ a + m + a))
  have hsb : √((a + m : ℕ) : ℝ) ≤ √((a + m + a : ℕ) : ℝ) :=
    sqrt_le_sqrt (by exact_mod_cast (by omega : a + m ≤ a + m + a))
  have hδ : 0 < 1 / (√((a + m + a : ℕ) : ℝ) * √(H : ℝ)) :=
    one_div_pos.mpr (mul_pos (by linarith) (by linarith))
  have hs : 0 < roundsOf (a + m + a) := by unfold roundsOf; omega
  have hβ : 1 ≤ expo (a + m + a) := by unfold expo; omega
  obtain ⟨c1, c2⟩ := const_le hw
  have hlw := logWidth_nonneg hw
  -- the two kinds of blocks
  have hsplit (h : ℕ) (hh : h ≤ g + 1) : ∃ gb e, h = gb + e ∧
      ((gb = 0 ∧ e ≤ expo (a + m + a)) ∨ (e = expo (a + m + a) ∧ gb ≤ g)) := by
    by_cases hc : h ≤ expo (a + m + a)
    · exact ⟨0, h, by omega, Or.inl ⟨rfl, hc⟩⟩
    · exact ⟨h - expo (a + m + a), expo (a + m + a), by omega, Or.inr ⟨rfl, by omega⟩⟩
  set A := √((a + m + a : ℕ) : ℝ) * H * Fa + √((a + m + a : ℕ) : ℝ) * √(H : ℝ) * Fb with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hFbA : Fb ≤ A := by
    have : 0 ≤ √((a + m + a : ℕ) : ℝ) * H * Fa := by positivity
    have : Fb ≤ √((a + m + a : ℕ) : ℝ) * √(H : ℝ) * Fb := by
      have := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hsw hsH) hFb
      linarith
    rw [hAdef]; linarith
  have hC : (1 + A) * ((lam (a + m + a) : ℝ) + 1) ^ 48 + Fw / 4 ≤
      max Fw ((2 : ℝ) ^ ((48 : ℝ) * (1 + logWidth (a + m + a))) +
        (2 + logWidth (a + m + a)) ^ (48 : ℝ) * A + Fw / 4) := by
    refine le_trans ?_ (le_max_right _ _)
    have := mul_le_mul_of_nonneg_right c2 hA0
    have e : (1 + A) * ((lam (a + m + a) : ℝ) + 1) ^ 48 =
      ((lam (a + m + a) : ℝ) + 1) ^ 48 + ((lam (a + m + a) : ℝ) + 1) ^ 48 * A := by ring
    rw [e]; linarith
  have hρ : 0 ≤ √((a + m + a : ℕ) : ℝ) := sqrt_nonneg _
  have hc2 : (a : ℝ) ≤ √((a + m + a : ℕ) : ℝ) * √((a + m + a : ℕ) : ℝ) := by
    rw [mul_self_sqrt (by positivity)]
    exact_mod_cast (by omega : a ≤ a + m + a)
  have hc3 : √(a : ℝ) * √(a : ℝ) ≤ √((a + m + a : ℕ) : ℝ) * √((a + m + a : ℕ) : ℝ) :=
    mul_le_mul hsa hsa (sqrt_nonneg _) hρ
  have hVb : √((a + m : ℕ) : ℝ) * Fb ≤ √((a + m + a : ℕ) : ℝ) * A :=
    mul_le_mul hsb hFbA hFb hρ
  have hs2 : (0 : ℝ) ≤ 486 * (roundsOf (a + m + a) : ℝ) ^ 2 := by positivity
  have hm1 : m + 1 ≤ a + m + a := by omega
  have ha1 : a ≤ a + m + a := by omega
  have hm2 : m ≤ a + m + a := by omega
  -- the crossing cost with letters as blocks
  have hlet (c : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (h1 : √(c : ℝ) ≤ ρ)
      (h2 : (c : ℝ) ≤ ρ * √((a + m + a : ℕ) : ℝ))
      (h3 : √(c : ℝ) * √(a : ℝ) ≤ ρ * √((a + m + a : ℕ) : ℝ)) (e : ℕ)
      (he : e ≤ expo (a + m + a)) (hh : 0 + e ≤ H) :=
    total_bound (m := m) (c := c) (ρ := ρ) (κ := 3) (Fw := Fw) hw ha1 hm2 hh hH hFa hFb hρ
      h1 h2 h3 he ((letters_bound (e := e) (c := c) hs hρ h1).trans
        (mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg hρ (duration_pos (0 + e)).le)))
  -- the crossing cost with blocks of lower height
  have hent (c : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (h1 : √(c : ℝ) ≤ ρ)
      (h2 : (c : ℝ) ≤ ρ * √((a + m + a : ℕ) : ℝ))
      (h3 : √(c : ℝ) * √(a : ℝ) ≤ ρ * √((a + m + a : ℕ) : ℝ)) (gb : ℕ)
      (hh : gb + expo (a + m + a) ≤ H) :=
    total_bound (m := m) (c := c) (ρ := ρ) (Fw := Fw) hw ha1 hm2 hh hH hFa hFb hρ
      h1 h2 h3 le_rfl ((entries_bound (g := gb) (a := a) (c := c) (Fw := Fw) ha1 hρ hFw
        h2).trans (mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg hρ (duration_pos (gb + expo (a + m + a))).le)))
  have h11 : √((1 : ℕ) : ℝ) ≤ 1 := by simp
  have h12 : ((1 : ℕ) : ℝ) ≤ 1 * √((a + m + a : ℕ) : ℝ) := by simpa using hsw
  have h13 : √((1 : ℕ) : ℝ) * √(a : ℝ) ≤ 1 * √((a + m + a : ℕ) : ℝ) := by simpa using hsa
  have hFbA' : Fb ≤ 1 * A := by linarith
  constructor
  · intro X _ _ read hi h hh W hwl u v
    obtain ⟨gb, e, rfl, hcase⟩ := hsplit h hh
    rcases hcase with ⟨rfl, he⟩ | ⟨rfl, hgb⟩
    · refine (scalar_step3 hA.row hA.single hB.single hB'.single (by positivity) hFa hFb
        (by norm_num : (0 : ℝ) ≤ 3) hδ hi (by omega) hwl (block_letter hi hwl)
        (items_fit hm1 he) hs (rounds_fit hm1 he (by omega)) u v).mono ?_
      have := final_le (duration_pos (0 + e)).le zero_le_one hFbA' hC
        (hlet 1 1 zero_le_one h11 h12 h13 e he (by omega))
      rw [one_mul] at this
      exact this
    · refine (scalar_step3 hA.row hA.single hB.single hB'.single (by positivity) hFa hFb
        (by have := duration_pos gb; positivity) hδ hi (by omega) hwl
        (fun i => block_entries hWb.single ha hi hgb hwl i)
        (items_fit hm1 le_rfl) hs (rounds_fit hm1 le_rfl (by omega)) u v).mono ?_
      have := final_le (duration_pos (gb + expo (a + m + a))).le zero_le_one hFbA' hC
        (hent 1 1 zero_le_one h11 h12 h13 gb (by omega))
      rw [one_mul] at this
      exact this
  · intro X _ _ read h hi hh W hwl u
    obtain ⟨gb, e, rfl, hcase⟩ := hsplit h hh
    rcases hcase with ⟨rfl, he⟩ | ⟨rfl, hgb⟩
    · refine (row_step3 ha hA.row hA.single hB.single hB'.single hB.row hB'.row
        (by positivity) (by positivity) hFa hFb
        (by norm_num : (0 : ℝ) ≤ 3) hδ hi (by omega) hwl (block_letter hi hwl)
        (items_fit hm1 he) hs (rounds_fit hm1 he ha1) u).mono ?_
      exact final_le (duration_pos (0 + e)).le hρ hVb hC
        (hlet a _ hρ hsa hc2 hc3 e he (by omega))
    · refine (row_step3 ha hA.row hA.single hB.single hB'.single hB.row hB'.row
        (by positivity) (by positivity) hFa hFb
        (by have := duration_pos gb; positivity) hδ hi (by omega) hwl
        (fun i => block_entries hWb.single ha hi hgb hwl i)
        (items_fit hm1 le_rfl) hs (rounds_fit hm1 le_rfl ha1) u).mono ?_
      exact final_le (duration_pos (gb + expo (a + m + a))).le hρ hVb hC
        (hent a _ hρ hsa hc2 hc3 gb (by omega))

/-- Height zero: one query reads the letter. -/
theorem base_hyp : BaseHyp I σ := by
  intro w hw
  have hsw : 1 ≤ √(w : ℝ) := one_le_sqrt.mpr (by exact_mod_cast hw)
  have hd0 : duration 0 = 1 := by simp [duration]
  constructor
  · intro X _ _ read hi h hh W hwl u v
    obtain rfl : h = 0 := by omega
    obtain ⟨j, he⟩ := hwl ()
    rw [hd0, one_mul, show (3 : ℝ) = 3 * 1 by ring]
    refine output_dual hi zero_le_one (query_letter read j) fun x y e => ?_
    change scalar u (W x ()).val v = scalar u (W y ()).val v
    rw [he x y e]
  · intro Y _ _ r h hi hh W hwl u
    obtain rfl : h = 0 := by omega
    obtain ⟨j, he⟩ := hwl ()
    have h := output_dual hi zero_le_one (query_letter r j)
      (f := fun y => advance u (node 0 (W y))) (fun x y e => by
        change advance u (W x ()) = advance u (W y ())
        rw [he x y e])
    apply h.mono
    rw [hd0]; nlinarith

/-- **Wide products, tradeoff.** For every t in [1/4, 1/2], the product of n
unitriangular tropical matrices of width k from a finite alphabet has
bounded-error quantum query complexity at most the minimum of n and
√n · 2^((K² + 2(1+t)KJ)/(4 ent t) + 332 K lg(2+K)), where K = lg k,
J = lg ⌈lg n⌉ and ent is the binary entropy. -/
theorem tradeoff_upper {k n : ℕ} {t : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (F : Finset (UTrop k)) :
    (qQuery (product F n) (1 / 3) : ℝ) ≤
      min (n : ℝ) (√(n : ℝ) * (2 : ℝ) ^
        ((lg k ^ 2 + 2 * (1 + t) * lg k * lg (⌈lg (n : ℝ)⌉₊ : ℝ)) / (4 * entropy t) +
          332 * lg k * lg (2 + lg k))) := by
  have h := tradeoff (B₀ := 48) (by norm_num) ht ht' hk hn F
    (fun H _ => step_hyp H) base_hyp
  norm_num at h ⊢
  exact h

end MonoidProduct.Tropical.LongProduct
