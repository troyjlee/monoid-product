/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.KrohnRhodes.Main
import MonoidProduct.Tropical.Block.RootBlocks

/-!
# Regressions for the aperiodic Krohn–Rhodes theorem

The empty cascade, aperiodicity of a cascade at an explicit exponent, the right-zero base case
on two elements, and the theorem applied to the Boolean unitriangular matrices `UT_3(𝔹)`.
-/

namespace MonoidProduct.KrohnRhodes.Checks

open MonoidProduct.BlockTriangular

/-- The cascade on zero bits is trivial. -/
theorem resetCascade_zero_subsingleton : Subsingleton (resetCascade 0) :=
  ⟨fun _ _ => Subtype.ext (funext fun _ => funext fun i => i.elim0)⟩

/-- A cascade on `n` bits stabilises after `n + 1` steps. -/
theorem cascade_pow_stable (n : ℕ) (f : resetCascade n) : f ^ (n + 1) = f ^ (n + 2) := by
  obtain ⟨g, hg⟩ := f
  choose c hdep hc using (mem_cascade g).1 hg
  have hpow : ∀ k x, (g ^ (k + 1)) x = g ((g ^ k) x) := fun k x => by rw [pow_succ']; rfl
  -- bits below `m` are stable from step `m` on
  have key : ∀ m : ℕ, ∀ i : Fin n, i.val < m → ∀ k, m ≤ k → ∀ x,
      (g ^ (k + 1)) x i = (g ^ k) x i := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi k hk x
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
      · exact ih i hlt k (by omega) x
      · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hbelow : c i ((g ^ (k + 1)) x) = c i ((g ^ k) x) :=
          hdep i _ _ fun j hj => ih j (by rw [Fin.lt_def] at hj; omega) k (by omega) x
        rw [hpow (k + 1), hc, hbelow, hpow k, hc]
        cases c i ((g ^ k) x) <;> rfl
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]
  funext x i
  exact (key n i i.isLt (n + 1) (by omega) x).symm

/-- A two-element right-zero semigroup: `Bool` with `x * y = y`. -/
def RZ2 : Type := Bool

instance : Semigroup RZ2 where
  mul _ y := y
  mul_assoc _ _ _ := rfl

instance : Finite RZ2 := inferInstanceAs (Finite Bool)

theorem cascadeCovered_rz2 :
    CascadeCovered (actionMonoid RZ2 : Set (Function.End (WithOne RZ2))) :=
  cascadeCovered_rightZero fun _ _ => rfl

/-- **Krohn–Rhodes for `UT_3(𝔹)`.** -/
theorem krohnRhodes_utri : ∃ n : ℕ, Divides (utriSubmonoid 3) (resetCascade n) :=
  haveI := isAperiodic_utriSubmonoid 3
  krohnRhodes_aperiodic _

end MonoidProduct.KrohnRhodes.Checks
