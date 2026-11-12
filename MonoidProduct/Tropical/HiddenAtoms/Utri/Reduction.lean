import MonoidProduct.Tropical.HiddenAtoms.Utri.Defs
import MonoidProduct.Tropical.UtriChain

set_option linter.style.header false

/-!
# Arbitrary unitriangular letters from pure state paths

The last paragraph of `hid:completion` of `square-root-products-and-optimization.tex`.
For a set `B` of states, `chainLetter L B` is the pure letter of width `|B|` that
keeps, at each atom, only the fields `(X_i)_{s_{t-1}, s_t}` between consecutive states
of `B` (`UtriChain.letter`).  It is a fixed extraction from one original payload, so
the hidden partition, its interface and its physical source are unchanged.

* `product_eq_sup_chain`: every entry of the product of unitriangular letters is the
  maximum, over the `2^k` sets of states, of the matching entries of the pure chain
  products (`UtriChain.product_eq_sup`).
* `utriBound_of_pureBound`: the `2^k` pure chain products, each of width at most `k`,
  are computed jointly (`hasProfile_mapList`) and determine the product
  (`HasProfile.output`, a factor two); the coefficient is `2^(k+1) C`.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.ExactHistory

variable {k : ℕ} {X P : Type}

/-- The pure letter of a chain of states `B`: the fields between consecutive states of
`B`, zero on the diagonal. -/
def chainLetter (L : ℕ × ℕ × P → TMat k) (B : Finset (Fin k)) (w : ℕ × ℕ × P) :
    TMat B.card :=
  fun i j => if i = j then 0 else if i.val + 1 = j.val then
    L w (UtriChain.state B i) (UtriChain.state B j) else ⊥

theorem isPure_chainLetter (L : ℕ × ℕ × P → TMat k) (B : Finset (Fin k)) (w : ℕ × ℕ × P) :
    IsPure (chainLetter L B w) := by
  constructor
  · constructor
    · intro i; simp [chainLetter]
    · intro i j h
      have hne : i ≠ j := ne_of_gt h
      have hn : ¬ i.val + 1 = j.val := by change j.val < i.val at h; omega
      simp [chainLetter, hne, hn]
  · intro i j h
    have hne : i ≠ j := by intro he; subst j; omega
    have hn : ¬ i.val + 1 = j.val := by omega
    simp [chainLetter, hne, hn]

/-- **The state-path expansion** of the hidden product. -/
theorem product_eq_sup_chain {A : Partition X P} {L : ℕ × ℕ × P → TMat k}
    (hL : ∀ w, IsUtri (L w)) (x : X) (s t : Fin k) :
    product A L x s t = Finset.univ.sup fun B : Finset (Fin k) =>
      Finset.univ.sup fun i : Fin B.card => Finset.univ.sup fun j : Fin B.card =>
        if UtriChain.state B i = s ∧ UtriChain.state B j = t then
          product A (chainLetter L B) x i j else ⊥ := by
  simp only [product, hprod_eq_linProd]
  rw [UtriChain.product_eq_sup (fun _ => hL _)]
  rfl

/-- **Hidden unitriangular products from pure ones**: pure bounds at every width up to `k`
give the unitriangular bound at width `k`, with coefficient `2^(k+1) C`. -/
theorem utriBound_of_pureBound {C : ℝ} (hC : 0 ≤ C) (h : ∀ r ≤ k, PureBound r C) :
    UtriBound k (2 ^ (k + 1) * C) := by
  intro X P I S _ _ _ _ A read c K hc hK hS L hL
  classical
  set D : ℝ := C * (1 + K) * c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ) with hD
  let l : List (Finset (Fin k)) := (Finset.univ : Finset (Finset (Fin k))).toList
  let G : Finset (Fin k) → X → Σ r, TMat r := fun B x => ⟨B.card, product A (chainLetter L B) x⟩
  have hG : ∀ B ∈ l, HasProfile read (G B) (fun _ => D) := by
    intro B _
    have hB : B.card ≤ k := by simpa using Finset.card_le_univ B
    refine (h B.card hB X P I S A read c K hc hK hS (chainLetter L B)
      (isPure_chainLetter L B)).ofKer fun x y => ?_
    simp only [G, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  have hmap := hasProfile_mapList l G (fun _ _ => D) hG
  have hlen : l.length = 2 ^ k := by simp [l]
  have hout := hmap.output (product A L) fun x y hxy => by
    have hB : ∀ B : Finset (Fin k), product A (chainLetter L B) x =
        product A (chainLetter L B) y := by
      intro B
      have hmem : B ∈ l := by simp [l]
      have hGB := (List.map_inj_left.1 hxy) B hmem
      simp only [G, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hGB
      exact hGB
    funext s t
    rw [product_eq_sup_chain hL, product_eq_sup_chain hL]
    simp only [hB]
  -- at most `2^k` calls, each of profile `D ≥ 0`
  have hD0 : 0 ≤ D :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (by linarith)) hc) (Real.sqrt_nonneg _)
  have hsum : (l.map fun _ => D).sum ≤ 2 ^ k * D := by
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen.le) hD0
  refine hout.mono fun _ => ?_
  calc 2 * (l.map fun _ => D).sum ≤ 2 * (2 ^ k * D) := by linarith
    _ = _ := by rw [hD, pow_succ]; ring

end MonoidProduct.HiddenAtoms.Unitriangular
