import MonoidProduct.Tropical.PurePaths
set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Weighted uncrossing for pure tropical products

At a common state-time vertex, two paths can exchange their tails without
changing their total weight. For pure letters, reversed-endpoint finite
paths meet, giving the anti-Monge inequality for the actual matrix product.
Missing entries, empty words, and equality of endpoint indices are included.
-/

namespace MonoidProduct

variable {k n : ℕ}

/-- Follow `f` through layer `j`, then follow `g`. When the paths agree at
`j`, this exchanges their tails at a common state-time vertex. -/
def tpathSwap (f g : Fin (n + 1) → Fin k) (j : Fin (n + 1)) :
    Fin (n + 1) → Fin k := fun i => if i ≤ j then f i else g i

/-- Tail exchange preserves the starting state of the first path. -/
theorem tpathSwap_zero (f g : Fin (n + 1) → Fin k) (j : Fin (n + 1)) :
    tpathSwap f g j 0 = f 0 := by
  simp [tpathSwap]

/-- When the paths meet at the splice, the exchanged path ends at the
endpoint of the second path, including a splice at the final layer. -/
theorem tpathSwap_last (f g : Fin (n + 1) → Fin k) (j : Fin (n + 1))
    (hmeet : f j = g j) : tpathSwap f g j (Fin.last n) = g (Fin.last n) := by
  by_cases hj : Fin.last n ≤ j
  · have heq : Fin.last n = j := le_antisymm hj (Fin.le_last j)
    simpa [tpathSwap, hj, heq] using hmeet
  · simp [tpathSwap, hj]

variable {σ : Type}

/-- Exchanging both tails at a common vertex preserves the sum of path
weights. This identity holds for arbitrary tropical matrices, even with
missing edges; no finiteness or optimality of either weight is assumed. -/
theorem tpathWeight_swap_add (letter : σ → TMat k) (x : Fin n → σ)
    (f g : Fin (n + 1) → Fin k) (j : Fin (n + 1)) (hmeet : f j = g j) :
    tpathWeight letter x (tpathSwap f g j) +
        tpathWeight letter x (tpathSwap g f j) =
      tpathWeight letter x f + tpathWeight letter x g := by
  unfold tpathWeight
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : i.succ ≤ j
  · have hc : i.castSucc ≤ j := le_trans (by exact_mod_cast Nat.le_succ i.val) hs
    simp [tpathSwap, hs, hc]
  · by_cases hc : i.castSucc ≤ j
    · have heq : i.castSucc = j := by
        apply Fin.ext
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hs hc ⊢
        omega
      have hmeet' : f i.castSucc = g i.castSucc := heq ▸ hmeet
      simp [tpathSwap, hs, hc, hmeet', add_comm]
    · simp [tpathSwap, hs, hc, add_comm]

variable [Fintype σ]

/-- **Pure anti-Monge inequality** (`lem:ut-antimonge`). For ordered sources
`p ≤ q` and ordered targets `r ≤ s`, the uncrossed sum dominates the crossed
sum in an actual product of pure letters. No entries are assumed finite, and
no strict endpoint inequalities are required. -/
theorem pure_linProd_antiMonge {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) (x : Fin n → σ)
    {p q r s : Fin k} (hpq : p ≤ q) (hrs : r ≤ s) :
    linProd letter n x p s + linProd letter n x q r ≤
      linProd letter n x p r + linProd letter n x q s := by
  classical
  by_cases hps : linProd letter n x p s = ⊥
  · simp [hps]
  by_cases hqr : linProd letter n x q r = ⊥
  · simp [hqr]
  obtain ⟨f, hf, hfval, _⟩ := exists_optimal_pure_tpath hL n x hps
  obtain ⟨g, hg, hgval, _⟩ := exists_optimal_pure_tpath hL n x hqr
  obtain ⟨hf0, hfn, _⟩ := mem_tpathMono.mp hf
  obtain ⟨hg0, hgn, _⟩ := mem_tpathMono.mp hg
  obtain ⟨j, hj⟩ := pure_tpaths_intersect hL x (hfval ▸ hps) (hgval ▸ hqr)
    (by simpa [hf0, hg0] using hpq) (by simpa [hfn, hgn] using hrs)
  have hf' : tpathSwap f g j ∈ tpathAll n p r :=
    mem_tpathAll.mpr ⟨(tpathSwap_zero f g j).trans hf0,
      (tpathSwap_last f g j hj).trans hgn⟩
  have hg' : tpathSwap g f j ∈ tpathAll n q s :=
    mem_tpathAll.mpr ⟨(tpathSwap_zero g f j).trans hg0,
      (tpathSwap_last g f j hj.symm).trans hfn⟩
  rw [hfval, hgval, ← tpathWeight_swap_add letter x f g j hj]
  apply add_le_add
  · rw [linProd_eq_sup_tpathAll]
    exact Finset.le_sup hf'
  · rw [linProd_eq_sup_tpathAll]
    exact Finset.le_sup hg'

/-- If both crossed product entries are finite, both uncrossed entries are
finite as well. Thus the weighted uncrossing inequality does not introduce
any cancellation of a missing entry. -/
theorem pure_linProd_uncrossed_ne_bot {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) (x : Fin n → σ)
    {p q r s : Fin k} (hpq : p ≤ q) (hrs : r ≤ s)
    (hps : linProd letter n x p s ≠ ⊥) (hqr : linProd letter n x q r ≠ ⊥) :
    linProd letter n x p r ≠ ⊥ ∧ linProd letter n x q s ≠ ⊥ := by
  classical
  apply WithBot.add_ne_bot.mp
  intro hbot
  have h := pure_linProd_antiMonge hL x hpq hrs
  rw [hbot] at h
  exact (WithBot.add_ne_bot.mpr ⟨hps, hqr⟩) (le_bot_iff.mp h)

end MonoidProduct
