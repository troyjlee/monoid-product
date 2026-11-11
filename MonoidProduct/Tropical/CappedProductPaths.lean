import MonoidProduct.Tropical.CappedProduct
import MonoidProduct.Tropical.Path
set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Original path witnesses for retained capped products

Capped multiplication retains a genuine path of the original word whenever its
full top is nonbottom. The path has at most `k + 1` strict transitions in
`k + 2` states, and retaining those original positions preserves the exact top.
This combines the capped-product algebra with the existing optimal-path theorem;
it makes no query-algorithm assumption.
-/

namespace MonoidProduct.Tropical.CappedProduct

variable {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **A genuine original witness for every retained top.** If the repeatedly
capped full top is nonbottom, a nondecreasing path through the original letters
attains exactly that value and exceeds the threshold. Its at most `k + 1`
strict-transition positions also preserve this value as a subword certificate. -/
theorem cappedLinProd_exists_original_path {letter : σ → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) (τ : ℝ) (n : ℕ) (x : Fin n → σ)
    (hret : cappedLinProd τ letter n x 0 (Fin.last (k + 1)) ≠ ⊥) :
    ∃ h ∈ tpathMono n (0 : Fin (k + 2)) (Fin.last (k + 1)),
      cappedLinProd τ letter n x 0 (Fin.last (k + 1)) = tpathWeight letter x h ∧
      (τ : Trop) < tpathWeight letter x h ∧
      (tpathStrict h).card ≤ k + 1 ∧
      linProd (optLetter letter) n (mask (tpathStrict h) x) 0 (Fin.last (k + 1)) =
        cappedLinProd τ letter n x 0 (Fin.last (k + 1)) := by
  have hpos := (cappedLinProd_top_ne_bot_iff hL τ n x).mp hret
  have heq := cappedLinProd_top_of_gt hL τ n x hpos
  have hne : linProd letter n x 0 (Fin.last (k + 1)) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hpos
    exact not_lt_bot hpos
  obtain ⟨h, hh, hw, hcard, hmask⟩ := exists_optimal_tpath hL n x hne
  exact ⟨h, hh, heq.trans hw, hw ▸ hpos, by simpa using hcard, hmask.trans heq.symm⟩

end MonoidProduct.Tropical.CappedProduct
