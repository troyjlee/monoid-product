import MonoidProduct.Infix.CappedQueryRestriction
import MonoidProduct.Infix.Purification

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact physical-coordinate transport of arbitrary PSD query Gram factors

Logical coordinates are retained as orthogonal workspace blocks. This
preserves every inputwise load and filtered constraint, even when the public
coordinate map is not injective.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open scoped Matrix

/-- A PSD query Gram on a logical word transports to actual source coordinates
with exactly the same filtered entries and both inputwise squared loads. -/
theorem exists_queryGram_pullback {I J S : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S] (e : J → I)
    {G : Matrix (GramIdxOn (J → S) J) (GramIdxOn (J → S) J) ℝ}
    (hG : G.PosSemidef) :
    ∃ H : Matrix (GramIdxOn (I → S) I) (GramIdxOn (I → S) I) ℝ,
      H.PosSemidef ∧
      (∀ x y, gramROn id H x y = gramROn id G (x ∘ e) (y ∘ e)) ∧
      ∀ b x, gramCostOn H b x = gramCostOn G b (x ∘ e) := by
  classical
  obtain ⟨d, r, hr⟩ := Purification.exists_gram_vectors hG
  let u (b : Bool) (x : J → S) (j : J) (a : Fin d) := r (x, j, b) a
  let w (z : GramIdxOn (I → S) I) := pullFactor e (u z.2.2) z.1 z.2.1
  refine ⟨kernel w, kernel_posSemidef w, ?_, ?_⟩
  · intro x y
    have hp := pullFactor_constraint e (u false) (u true) x y
    have hleft : gramROn id (kernel w) x y =
        filteredSum (pullFactor e (u false)) (pullFactor e (u true)) x y := by
      simp only [gramROn_apply, kernel, QueryGram.dot, w, filteredSum, id_eq]
    rw [hleft, hp]
    simp only [filteredSum, u, hr, gramROn_apply, id_eq]
  · intro b x
    have hp := pullFactor_load e (u b) x
    have hleft : gramCostOn (kernel w) b x =
        ∑ i, QueryGram.dot (pullFactor e (u b) x i) (pullFactor e (u b) x i) := by
      simp only [gramCostOn, kernel, w]
    rw [hleft, hp]
    simp only [QueryGram.dot, u, hr, gramCostOn]

end MonoidProduct.M2
