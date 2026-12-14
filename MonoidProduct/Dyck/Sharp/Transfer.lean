import MonoidProduct.Dyck.Sharp.TransferEnergy
import MonoidProduct.Dyck.Sharp.TransferPairs

set_option linter.style.header false

/-!
# From weighted sign changes to Dyck query bounds

The same weighted witness gives lower bounds for the language and for
the monoid product obtained by grouping the signs in pairs.
-/

namespace MonoidProduct.DyckSharp

open QuantumQueryComplexity

/-- A weighted sign-change witness for bounded-height recognition. -/
theorem transfer_language {n h : ℕ} {a b : Vec n}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hna : normSq a = 1) (hnb : normSq b = 1)
    (hpa : ∀ x, a x ≠ 0 → IsDyck h x) (hpb : ∀ x, b x ≠ 0 → ¬ IsDyck h x) :
    7 / 2752 * energy a b ≤ (qQuery (dyck h n) (1 / 3) : ℝ) := by
  refine energy_le_query (id : Word n → Word n) (dyck h n)
    (fun i => ⟨i, i, fun _ _ he _ => he⟩) ha hb hna hnb ?_
  intro x y hx hy he
  apply hpb y hy
  exact dyck_eq_true.mp (he ▸ (dyck_eq_true.mpr (hpa x hx)))

/-- A weighted sign-change witness at odd height gives a lower bound on
the ordered product with half as many symbols. -/
theorem transfer_product {n h : ℕ} {a b : Vec (2 * n)}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hna : normSq a = 1) (hnb : normSq b = 1)
    (hpa : ∀ x, a x ≠ 0 → IsDyck (2 * h + 1) x)
    (hpb : ∀ x, b x ≠ 0 → ¬ IsDyck (2 * h + 1) x) :
    7 / 2752 * energy a b ≤
      (qQuery (orderedProd : (Fin n → DyckNF h) → DyckNF h) (1 / 3) : ℝ) := by
  have : Nonempty (DyckNF h) := ⟨1⟩
  refine energy_le_query (pairRead h) orderedProd ?_ ha hb hna hnb ?_
  · intro j
    refine ⟨⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩, ?_⟩
    intro x y hp hq
    exact congrArg₂ (pairLetter h) hp hq
  · intro x y hx hy he
    apply hpb y hy
    rw [← dyck_eq_true, dyck_eq_paired, ← he, ← dyck_eq_paired]
    exact dyck_eq_true.mpr (hpa x hx)

end MonoidProduct.DyckSharp
