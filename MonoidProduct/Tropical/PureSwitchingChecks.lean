import MonoidProduct.Tropical.PureSwitching
set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-! Regression checks for missing entries, finite switching without a full
path, singleton and empty words, diagonal switches, and extension endpoints. -/

namespace MonoidProduct.PureSwitchingChecks

-- Missing denominators are not canceled as if they were real numbers.
example : switchingValue (2 : Trop) (3 : Trop) ⊥ = ⊥ := rfl
example : switchingValue ⊥ (3 : Trop) (1 : Trop) = ⊥ := rfl
example : switchingValue ((-4 : ℝ) : Trop) (3 : Trop) ((-2 : ℝ) : Trop) =
    (1 : Trop) := by norm_num [switchingValue]

private def flatStep : TMat 4 := fun s t =>
  if s ≤ t ∧ (t : ℕ) ≤ (s : ℕ) + 1 then 0 else ⊥

private theorem flatStep_pure : IsPure flatStep where
  diag s := by simp [flatStep]
  below s t h := by simp [flatStep, not_le.mpr h]
  skip s t h := by simp [flatStep, not_le.mpr h]

private theorem univ_four : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide

-- The empty word and a singleton have a missing widest switching bound.
example : switchingBound (linProd (fun _ : Unit => flatStep) 0 (fun i => i.elim0))
    0 3 1 2 = ⊥ := by
  simp [linProd_zero, switchingBound, tone, switchingValue]

example : switchingBound (linProd (fun _ : Unit => flatStep) 1 (fun _ => ()))
    0 3 1 2 = ⊥ := by
  simpa only [linProd_succ, linProd_zero, tone_tmul] using
    flatStep_pure.switchingBound_eq_bot 0 3 1 2 (by norm_num)

-- Finiteness of a switching bound does NOT assert that the full path exists.
-- Two nearest-neighbor letters can traverse two, but not three, state gaps.
example : linProd (fun _ : Unit => flatStep) 2 (fun _ => ()) 0 3 = ⊥ := by
  norm_num [linProd_succ, linProd_zero, tone_tmul, tmul, univ_four, flatStep, tone]

example : switchingBound (linProd (fun _ : Unit => flatStep) 2 (fun _ => ()))
    0 3 1 2 = 0 := by
  norm_num [switchingBound, linProd_succ, linProd_zero, tone_tmul,
    tmul, univ_four, flatStep, tone, switchingValue]

-- After a third letter the full entry is finite and attains the same bound.
example : linProd (fun _ : Unit => flatStep) 3 (fun _ => ()) 0 3 = 0 := by
  norm_num [linProd_succ, linProd_zero, tone_tmul, tmul, univ_four, flatStep, tone]

-- Equal inner endpoints are valid and include missing numerator entries.
example {k : ℕ} {M : TMat k} (hM : IsUtri M) (p q t : Fin k) :
    switchingBound M p q t t = M p t + M t q := switchingBound_diag hM p q t

-- An empty middle interval is allowed in the two-sided extension theorem.
example {σ : Type} [Fintype σ] {k l r : ℕ} {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) (left : Fin l → σ) (right : Fin r → σ)
    {p i j q : Fin k} (hpi : p ≤ i) (hjq : j ≤ q) :
    switchingBound (linProd letter 0 (fun s => s.elim0)) p q i j ≤
      switchingBound (linProd letter ((l + 0) + r)
        (Fin.append (Fin.append left (fun s : Fin 0 => s.elim0)) right)) p q i j :=
  pure_linProd_switchingBound_extend hL left (fun s => s.elim0) right hpi hjq

-- The equality case of the threshold is sufficient for deletion domination.
example {M : TMat 4} {τ : ℝ} (h : switchingBound M 0 3 1 2 = (τ : Trop)) :
    M 1 2 + (τ : Trop) ≤ M 0 2 + M 1 3 :=
  switchingBound_threshold (le_of_eq h.symm)

end MonoidProduct.PureSwitchingChecks
