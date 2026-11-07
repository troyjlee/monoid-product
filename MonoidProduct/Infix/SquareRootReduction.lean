import MonoidProduct.Infix.Monoids


/-!
# Conditional square-root reduction to Rees products

The clean-infix hypothesis is explicit: this module transports a dual bound,
not an unproved separator algorithm. The two-letter code costs exactly `√3`,
and the explicit-zero, first-letter and last-letter scans cost `8√n` each.
-/
set_option synthInstance.maxSize 2048
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Infix
open Finset QuantumQueryComplexity
variable {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ]
variable {P : Λ → I → Bool}

/-- A clean-infix dual pulls back through the two-letter code with factor `√3`. -/
theorem hasDual_zeTest_of_infix (n : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hinf : HasDual (inf (2 * n)) c) (p : ZE P) :
    HasDual (zeTest n p) (Real.sqrt 3 * c) := by
  have h1 := hinf.pullback (flatEmb_injective n)
  have h2 := hasDual_letterCode (σ := Rees1 P) (κ := Fin 2) (σ' := Fin 3)
    (fun a => codeA (psi P p.1.1 p.1.2 a)) hc h1
  refine (h2.ofEq fun w => rfl).mono ?_
  rw [Fintype.card_fin]
  push_cast
  exact le_rfl

/-- Combine all zero-entry tests using the supplied clean-infix dual. -/
theorem hasDual_zeFamily_of_infix (n : ℕ) (c : ℝ) (hc : 0 ≤ c) (hinf : HasDual (inf (2 * n)) c) :
    HasDual (fun w : Fin n → Rees1 P => fun p : ZE P => zeTest n p w)
      ((numZero P : ℝ) * (Real.sqrt 3 * c)) := by
  classical
  let e := Fintype.equivFin (ZE P)
  have h := hasDualOn_family (X := Fin n → Rees1 P) (read := id)
    (fun k w => zeTest n (e.symm k) w) false (g := (Real.sqrt 3 * c))
    (fun k => (hasDual_zeTest_of_infix n c hc hinf (e.symm k)).hasDualOn)
  have h2 := HasDual.of_hasDualOn_id h
  refine (h2.ofKer fun w w' => ?_).mono (le_of_eq ?_)
  · constructor
    · intro hf
      funext p
      have := congrFun hf (e p)
      simpa using this
    · intro hf
      funext k
      exact congrFun hf (e.symm k)
  · unfold numZero; rfl

/-- The zero-entry family and three scans, conditional on a clean-infix dual. -/
theorem hasDual_joint_of_infix (n : ℕ) (c : ℝ) (hc : 0 ≤ c) (hinf : HasDual (inf (2 * n)) c) :
    HasDual (fun w : Fin n → Rees1 P =>
        (((fun p : ZE P => zeTest n p w, zeroTest n w), firstNonId w), lastNonId w))
      ((numZero P : ℝ) * (Real.sqrt 3 * c) + 8 * Real.sqrt n + 8 * Real.sqrt n + 8 * Real.sqrt n) :=
  (((hasDual_zeFamily_of_infix n c hc hinf).adaptiveCall_const
    (hasDual_zeroTest n)).adaptiveCall_const
    (hasDual_firstNonId n)).adaptiveCall_const (hasDual_lastNonId n)

/-- Rees multiplication from a clean-infix dual; the hypothesis is not discharged here. -/
theorem hasDual_wordProd_rees_of_infix (n : ℕ) (c : ℝ) (hc₀ : 0 ≤ c)
    (hinf : HasDual (inf (2 * n)) c) :
    HasDual (fun w : Fin n → Rees1 P => wordProd (id : Rees1 P → Rees1 P) w)
      (2 * ((numZero P : ℝ) * (Real.sqrt 3 * c) + 24 * Real.sqrt n)) := by
  have hc : (0 : ℝ) ≤ (numZero P : ℝ) * (Real.sqrt 3 * c) + 8 * Real.sqrt n + 8 * Real.sqrt n
      + 8 * Real.sqrt n := by
    have := mul_nonneg (Real.sqrt_nonneg 3) hc₀
    have : (0 : ℝ) ≤ (numZero P : ℝ) * (Real.sqrt 3 * c) := mul_nonneg (by positivity) this
    positivity
  have h := (hasDual_joint_of_infix (P := P) n c hc₀ hinf).postcomp_of_determined hc
      fun w w' hww' => by
    simp only [Prod.mk.injEq] at hww'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hww'
    refine wordProd_eq_of_data ?_ h3 h4
    rw [bad_iff_tests, bad_iff_tests, h2]
    constructor
    · rintro (h | ⟨p, hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, by rw [← congrFun h1 p]; exact hp⟩
    · rintro (h | ⟨p, hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, by rw [congrFun h1 p]; exact hp⟩
  refine h.mono (le_of_eq ?_)
  ring

/-- Uniform query extraction from a clean-infix dual of arbitrary nonnegative cost. -/
theorem rees_qQuery_upper_of_infix (n : ℕ) (c : ℝ) (hc₀ : 0 ≤ c)
    (hinf : HasDual (inf (2 * n)) c) :
    (qQuery (fun w : Fin n → Rees1 P => wordProd (id : Rees1 P → Rees1 P) w) (1 / 3) : ℝ)
      ≤ uniformExtractionConstant *
        (1 + 2 * ((numZero P : ℝ) * (Real.sqrt 3 * c) + 24 * Real.sqrt n)) := by
  have : Nonempty (Rees1 P) := ⟨1⟩
  refine qQueryOn_third_le_of_hasDualOn_uniform
    (hasDual_wordProd_rees_of_infix n c hc₀ hinf).hasDualOn ?_
  have := mul_nonneg (Real.sqrt_nonneg 3) hc₀
  have : (0 : ℝ) ≤ (numZero P : ℝ) * (Real.sqrt 3 * c) := mul_nonneg (by positivity) this
  positivity


private lemma coded_sqrt_cost_le (A : ℝ) (hA : 0 ≤ A) (n : ℕ) :
    Real.sqrt 3 * (A * Real.sqrt ((2 * n : ℕ) : ℝ)) ≤
      4 * A * Real.sqrt (n : ℝ) := by
  have h3 : Real.sqrt 3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have h2 : Real.sqrt ((2 * n : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    have hn2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (2 * n))
    push_cast at hn2 ⊢
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg ((2 * n : ℕ) : ℝ)]
  calc
    _ ≤ 2 * (A * Real.sqrt ((2 * n : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    _ ≤ 2 * (A * (2 * Real.sqrt (n : ℝ))) := by gcongr
    _ = _ := by ring

/-- A square-root clean-infix dual yields a square-root Rees product dual.
The reusable clean-infix premise is discharged in `SquareRootUpperBound`. -/
theorem hasDual_wordProd_rees_sqrt_of_infix (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hinf : HasDual (inf (2 * n)) (A * Real.sqrt ((2 * n : ℕ) : ℝ))) :
    HasDual (fun w : Fin n → Rees1 P => wordProd (id : Rees1 P → Rees1 P) w)
      ((8 * (numZero P : ℝ) * A + 48) * Real.sqrt (n : ℝ)) := by
  apply (hasDual_wordProd_rees_of_infix n _ (by positivity) hinf).mono
  have h := mul_le_mul_of_nonneg_left (coded_sqrt_cost_le A hA n)
    (Nat.cast_nonneg (α := ℝ) (numZero P))
  nlinarith

/-- Conditional Rees query upper bound, valid also for the empty word.
The explicit coefficient is `8192(49+8ZA)` with `Z` zero entries and
clean-infix dual coefficient `A`. -/
theorem rees_qQuery_sqrt_of_infix (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hinf : HasDual (inf (2 * n)) (A * Real.sqrt ((2 * n : ℕ) : ℝ))) :
    (qQuery (fun w : Fin n → Rees1 P => wordProd (id : Rees1 P → Rees1 P) w)
      (1 / 3) : ℝ) ≤
      (8192 * (49 + 8 * (numZero P : ℝ) * A)) * Real.sqrt (n : ℝ) := by
  have : Nonempty (Rees1 P) := ⟨1⟩
  by_cases hn : n = 0
  · subst n
    have hz : qQuery (fun w : Fin 0 → Rees1 P => wordProd (id : Rees1 P → Rees1 P) w)
        (1 / 3) = 0 :=
      qQueryOn_const_eq_zero id
        (c := wordProd (id : Rees1 P → Rees1 P) (fun i : Fin 0 => Fin.elim0 i))
        (fun x => congrArg _ (Subsingleton.elim _ _)) (by norm_num)
    rw [hz]
    simp
  · have hs : 1 ≤ Real.sqrt (n : ℝ) :=
      Real.one_le_sqrt.2 (by exact_mod_cast (show 1 ≤ n by omega))
    have h := qQueryOn_third_le_of_hasDualOn_uniform
      (hasDual_wordProd_rees_sqrt_of_infix (P := P) n A hA hinf).hasDualOn
      (by positivity)
    change (qQuery _ _ : ℝ) ≤ _ at h
    norm_num [uniformExtractionConstant] at h
    nlinarith

/-- Conditional `A₂¹` upper bound, with coefficient `8192(49+8A)`. -/
theorem A2_qQuery_sqrt_of_infix (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hinf : HasDual (inf (2 * n)) (A * Real.sqrt ((2 * n : ℕ) : ℝ))) :
    (qQuery (fun w : Fin n → A2 => wordProd (id : A2 → A2) w) (1 / 3) : ℝ) ≤
      (8192 * (49 + 8 * A)) * Real.sqrt (n : ℝ) := by
  simpa [numZero_PA] using rees_qQuery_sqrt_of_infix (P := PA) n A hA hinf

/-- Conditional `B₂¹` upper bound, with coefficient `8192(49+16A)`. -/
theorem B2_qQuery_sqrt_of_infix (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hinf : HasDual (inf (2 * n)) (A * Real.sqrt ((2 * n : ℕ) : ℝ))) :
    (qQuery (fun w : Fin n → B2 => wordProd (id : B2 → B2) w) (1 / 3) : ℝ) ≤
      (8192 * (49 + 16 * A)) * Real.sqrt (n : ℝ) := by
  simpa [numZero_PB, show (8 : ℝ) * 2 = 16 by norm_num] using
    rees_qQuery_sqrt_of_infix (P := PB) n A hA hinf

/-- The existing unconditional lower bound and the clean-infix-conditional upper
bound give an explicit square-root sandwich for `A₂¹`, including length zero. -/
theorem A2_qQuery_sqrt_sandwich_of_infix (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hinf : HasDual (inf (2 * n)) (A * Real.sqrt ((2 * n : ℕ) : ℝ))) :
    (7 / 1376 : ℝ) * Real.sqrt n ≤
        (qQuery (fun w : Fin n → A2 => wordProd (id : A2 → A2) w) (1 / 3) : ℝ) ∧
      (qQuery (fun w : Fin n → A2 => wordProd (id : A2 → A2) w) (1 / 3) : ℝ) ≤
        (8192 * (49 + 8 * A)) * Real.sqrt n :=
  ⟨A2_qQuery_lower n, A2_qQuery_sqrt_of_infix n A hA hinf⟩

/-- The existing unconditional lower bound and the clean-infix-conditional upper
bound give an explicit square-root sandwich for `B₂¹`, including length zero. -/
theorem B2_qQuery_sqrt_sandwich_of_infix (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hinf : HasDual (inf (2 * n)) (A * Real.sqrt ((2 * n : ℕ) : ℝ))) :
    (7 / 1376 : ℝ) * Real.sqrt n ≤
        (qQuery (fun w : Fin n → B2 => wordProd (id : B2 → B2) w) (1 / 3) : ℝ) ∧
      (qQuery (fun w : Fin n → B2 => wordProd (id : B2 → B2) w) (1 / 3) : ℝ) ≤
        (8192 * (49 + 16 * A)) * Real.sqrt n :=
  ⟨B2_qQuery_lower n, B2_qQuery_sqrt_of_infix n A hA hinf⟩

end MonoidProduct.Infix
