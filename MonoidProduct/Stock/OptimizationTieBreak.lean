import MonoidProduct.Stock.OptimizationWitness
import Mathlib

/-!
# Canonical exact stock witnesses by lexicographic perturbation

Replace price `z_i` by `(z_i,2^i)` in a lexicographically ordered additive group.
The first coordinate preserves the original gain order, and distinct strict
pairs have distinct second-coordinate gains. Thus an exact perturbed optimum
uniquely determines an attaining original pair without numerical-range search.
-/

namespace MonoidProduct.Stock.Optimization

open QuantumQueryComplexity

set_option linter.unusedSectionVars false

/-- The integer tie-break gain assigned to a strict buy/sell pair. -/
def pairCode (i j : ℕ) : ℤ := 2 ^ j - 2 ^ i

/-- Two powers whose exponents are strictly below `k` sum to at most `2^k`. -/
theorem sum_powers_le_of_lt {i j k : ℕ} (hi : i < k) (hj : j < k) :
    (2 : ℤ) ^ i + 2 ^ j ≤ 2 ^ k := by
  have h1 := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (Nat.succ_le_of_lt hi)
  have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (Nat.succ_le_of_lt hj)
  rw [pow_succ] at h1 h2
  linarith

/-- Distinct strict intervals have distinct power differences. The proof uses
only the leading power and positivity, not an unproved valuation calculation. -/
theorem pairCode_injective {i j k l : ℕ} (hij : i < j) (hkl : k < l)
    (h : pairCode i j = pairCode k l) : i = k ∧ j = l := by
  have he : (2 : ℤ) ^ j + 2 ^ k = 2 ^ l + 2 ^ i := by
    unfold pairCode at h
    linarith
  have hjl : j = l := by
    rcases lt_trichotomy j l with hjl | hjl | hlj
    · have hs := sum_powers_le_of_lt hjl hkl
      have hp : (0 : ℤ) < 2 ^ i := by positivity
      omega
    · exact hjl
    · have hs := sum_powers_le_of_lt hlj hij
      have hp : (0 : ℤ) < 2 ^ k := by positivity
      omega
  have hik : (2 : ℤ) ^ i = 2 ^ k := by rw [hjl] at he; linarith
  exact ⟨pow_right_injective₀ (by norm_num : (0 : ℤ) < 2) (by norm_num) hik, hjl⟩

/-- Strict chronological buy/sell pairs, excluding equal dates. -/
abbrev Trade (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Every price array of length at least two admits a strict trade. -/
theorem trade_nonempty {n : ℕ} (hn : 2 ≤ n) : Nonempty (Trade n) :=
  ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩⟩

variable {P : Type} [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P] {n : ℕ}

/-- Position-dependent perturbed price; evaluating it after a full-value query
requires only free arithmetic and the known physical position. -/
def perturbedPrice (z : Fin n → P) (i : Fin n) : Lex (P × ℤ) :=
  toLex (z i, 2 ^ i.val)

/-- Gain and deterministic tie-break of a strict trade. -/
def tradeScore (z : Fin n → P) (p : Trade n) : Lex (P × ℤ) :=
  toLex (z p.val.2 - z p.val.1, pairCode p.val.1.val p.val.2.val)

/-- The ordered candidate score is exactly an ordinary stock gain on the
lexicographically perturbed prices. -/
theorem tradeScore_eq_perturbedGain (z : Fin n → P) (p : Trade n) :
    tradeScore z p = perturbedPrice z p.val.2 - perturbedPrice z p.val.1 := rfl

/-- An exact perturbed gain uniquely identifies its original strict trade. -/
theorem tradeScore_injective (z : Fin n → P) : Function.Injective (tradeScore z) := by
  intro p q h
  have hc : pairCode p.val.1.val p.val.2.val = pairCode q.val.1.val q.val.2.val :=
    congrArg (fun a => (ofLex a).2) h
  obtain ⟨hi, hj⟩ := pairCode_injective p.property q.property hc
  apply Subtype.ext
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

variable [Nonempty (Trade n)]

/-- Exact maximum in the perturbed ordered numerical domain. -/
noncomputable def optimumScore (z : Fin n → P) : Lex (P × ℤ) := maxFun (tradeScore z)

/-- The unique strict pair attaining the perturbed optimum. This mathematical
function is determined by the exact output score, as proved below. -/
noncomputable def canonicalTrade (z : Fin n → P) : Trade n :=
  Classical.choose (exists_eq_maxFun (tradeScore z))

/-- The canonical pair really attains the maximum perturbed gain. -/
theorem canonicalTrade_score (z : Fin n → P) :
    tradeScore z (canonicalTrade z) = optimumScore z :=
  Classical.choose_spec (exists_eq_maxFun (tradeScore z))

/-- Any pair attaining the perturbed optimum is the unique canonical pair. -/
theorem canonicalTrade_unique (z : Fin n → P) {p : Trade n}
    (hp : tradeScore z p = optimumScore z) : p = canonicalTrade z :=
  tradeScore_injective z (hp.trans (canonicalTrade_score z).symm)

/-- Every original gain is below the original gain of the canonical pair. -/
theorem gain_le_canonicalTrade (z : Fin n → P) (p : Trade n) :
    z p.val.2 - z p.val.1 ≤ z (canonicalTrade z).val.2 - z (canonicalTrade z).val.1 := by
  have h : tradeScore z p ≤ optimumScore z := le_maxFun (tradeScore z) p
  rw [← canonicalTrade_score z] at h
  exact Prod.Lex.monotone_fst _ _ h

/-- Projecting the perturbed optimum gives the exact original optimum. -/
theorem optimumScore_first (z : Fin n → P) :
    (ofLex (optimumScore z)).1 = maxFun (fun p : Trade n => z p.val.2 - z p.val.1) := by
  rw [← canonicalTrade_score z]
  apply le_antisymm
  · exact le_maxFun (fun p : Trade n => z p.val.2 - z p.val.1) (canonicalTrade z)
  · exact maxFun_le (gain_le_canonicalTrade z)

/-- The tie-break coordinate alone determines the canonical trade, even across
two different input arrays. -/
theorem canonicalTrade_eq_of_code_eq (x y : Fin n → P)
    (h : (ofLex (optimumScore x)).2 = (ofLex (optimumScore y)).2) :
    canonicalTrade x = canonicalTrade y := by
  rw [← canonicalTrade_score x, ← canonicalTrade_score y] at h
  obtain ⟨hi, hj⟩ := pairCode_injective (canonicalTrade x).property
    (canonicalTrade y).property h
  apply Subtype.ext
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

/-- Complete deterministic output requested by strict stock optimization:
the exact original optimum and one specified attaining chronological pair. -/
noncomputable def canonicalOutput (z : Fin n → P) : P × Trade n :=
  ((ofLex (optimumScore z)).1, canonicalTrade z)

/-- Equal perturbed optima imply equal exact value-plus-pair outputs. Therefore
the final function-valued purification bridge can retain a genuine witness. -/
theorem canonicalOutput_eq_of_score_eq (x y : Fin n → P)
    (h : optimumScore x = optimumScore y) : canonicalOutput x = canonicalOutput y := by
  apply Prod.ext
  · exact congrArg (fun a => (ofLex a).1) h
  · exact canonicalTrade_eq_of_code_eq x y (congrArg (fun a => (ofLex a).2) h)

/-- The returned canonical output's pair attains its exact original value. -/
theorem canonicalOutput_attained (z : Fin n → P) :
    (canonicalOutput z).1 =
      z (canonicalOutput z).2.val.2 - z (canonicalOutput z).2.val.1 := by
  change (ofLex (optimumScore z)).1 = _
  rw [← canonicalTrade_score z]
  rfl

end MonoidProduct.Stock.Optimization
