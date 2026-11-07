import MonoidProduct.Stock.OptimizationBlocks

/-!
# Exact stock semantics, adjacent preprocessing, and finite padding

These are algebraic equalities for the concrete optimizer, not hypotheses about
an oracle optimizer. Padding copies the last entire ordered price, so the
lexicographic perturbation still decodes to an original physical pair.
-/

namespace MonoidProduct.Stock.Optimization
open QuantumQueryComplexity
set_option linter.unusedSectionVars false

variable {P : Type} [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]
  {n N b m : ℕ}

/-- Stock profit with the optional no-trade value zero, including empty words. -/
noncomputable def optionalProfit (z : Fin n → P) : P :=
  maxFun fun p : Option (Trade n) => p.elim 0 fun t => z t.val.2 - z t.val.1

/-- Optional stock profit is nonnegative. -/
theorem optionalProfit_nonneg (z : Fin n → P) : 0 ≤ optionalProfit z :=
  le_maxFun (fun p : Option (Trade n) => p.elim 0 fun t => z t.val.2 - z t.val.1) none

/-- Every strict gain is at most the optional optimum. -/
theorem gain_le_optionalProfit (z : Fin n → P) (i j : Fin n) (hij : i < j) :
    z j - z i ≤ optionalProfit z :=
  le_maxFun (fun p : Option (Trade n) => p.elim 0 fun t => z t.val.2 - z t.val.1)
    (some ⟨(i,j),hij⟩)

/-- The optional optimum is zero or an authentic strict gain. -/
theorem optionalProfit_attained (z : Fin n → P) :
    optionalProfit z = 0 ∨ ∃ i j : Fin n, i < j ∧ optionalProfit z = z j - z i := by
  obtain ⟨p,hp⟩ := exists_eq_maxFun
    (fun p : Option (Trade n) => p.elim 0 fun t => z t.val.2 - z t.val.1)
  cases p with
  | none => exact Or.inl hp.symm
  | some t => exact Or.inr ⟨t.val.1,t.val.2,t.property,hp.symm⟩

/-- Characterization of upper bounds on optional profit. -/
theorem optionalProfit_le (z : Fin n → P) {v : P} (hv : 0 ≤ v)
    (hgain : ∀ i j, i < j → z j - z i ≤ v) : optionalProfit z ≤ v := by
  apply maxFun_le
  intro p
  cases p with
  | none => exact hv
  | some t => exact hgain t.val.1 t.val.2 t.property

/-- The native threshold predicate is precisely comparison with optional profit,
for every nonnegative incumbent. -/
theorem lt_optionalProfit_iff (z : Fin n → P) {v : P} (hv : 0 ≤ v) :
    v < optionalProfit z ↔ ∃ i j, i < j ∧ v < z j - z i := by
  constructor
  · intro h
    rcases optionalProfit_attained z with hz | ⟨i,j,hij,hz⟩
    · exact (not_lt_of_ge hv (h.trans_eq hz)).elim
    · exact ⟨i,j,hij,by simpa [hz] using h⟩
  · rintro ⟨i,j,hij,h⟩
    exact h.trans_le (gain_le_optionalProfit z i j hij)

/-- Maximum strict adjacent gain, for a word containing at least two prices. -/
noncomputable def adjacentMaximum (z : Fin (n+2) → P) : P :=
  maxFun fun i : Fin (n+1) => z i.succ - z i.castSucc

/-- Every adjacent gain lies below the adjacent maximum. -/
theorem adjacentGain_le (z : Fin (n+2) → P) (i : Fin (n+1)) :
    z i.succ - z i.castSucc ≤ adjacentMaximum z :=
  le_maxFun (fun i : Fin (n+1) => z i.succ - z i.castSucc) i

/-- A nonpositive adjacent maximum certifies that the entire word decreases. -/
theorem antitone_of_adjacentMaximum_nonpos (z : Fin (n+2) → P)
    (h : adjacentMaximum z ≤ 0) : Antitone z := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  exact sub_nonpos.mp ((adjacentGain_le z i).trans h)

/-- In the nonpositive case, an adjacent maximizing pair also maximizes all
strict gains; the proof does not replace the answer by optional no trade. -/
theorem gain_le_adjacentMaximum_of_nonpos (z : Fin (n+2) → P)
    (h : adjacentMaximum z ≤ 0) (i j : Fin (n+2)) (hij : i < j) :
    z j - z i ≤ adjacentMaximum z := by
  let k : Fin (n+1) := ⟨i.val, by have := j.isLt; exact Nat.lt_of_lt_of_le hij (by omega)⟩
  have hki : k.castSucc = i := Fin.ext rfl
  have hkj : k.succ ≤ j := by change i.val + 1 ≤ j.val; exact hij
  calc
    z j - z i ≤ z k.succ - z k.castSucc := by
      rw [hki]
      exact sub_le_sub_right (antitone_of_adjacentMaximum_nonpos z h hkj) _
    _ ≤ _ := adjacentGain_le z k

/-- The nonpositive adjacent maximum is attained by an actual strict pair. -/
theorem adjacentMaximum_attained (z : Fin (n+2) → P) :
    ∃ i : Fin (n+1), adjacentMaximum z = z i.succ - z i.castSucc := by
  obtain ⟨i,hi⟩ := exists_eq_maxFun (fun i : Fin (n+1) => z i.succ - z i.castSucc)
  exact ⟨i,hi.symm⟩

/-- Last-price clamping used by right padding. -/
def clampIndex (hn : 0 < n) (i : Fin N) : Fin n :=
  ⟨min i.val (n-1), lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)⟩

/-- Padding is a known coordinate map and uses no extra input values. -/
def padPrices (hn : 0 < n) (z : Fin n → P) : Fin N → P := fun i => z (clampIndex hn i)

/-- Clamping preserves chronological weak order. -/
theorem clampIndex_monotone (hn : 0 < n) : Monotone (clampIndex (N:=N) hn) := by
  intro i j hij
  change min i.val (n-1) ≤ min j.val (n-1)
  exact min_le_min_right _ hij

/-- An original position embeds unchanged into every longer padded word. -/
theorem clampIndex_castLE (hn : 0 < n) (hN : n ≤ N) (i : Fin n) :
    clampIndex hn (i.castLE hN) = i := by
  apply Fin.ext
  change min i.val (n-1) = i.val
  exact Nat.min_eq_left (by have := i.isLt; omega)

/-- Right padding with the final price leaves the optional stock optimum exact. -/
theorem optionalProfit_padPrices (hn : 0 < n) (hN : n ≤ N) (z : Fin n → P) :
    optionalProfit (padPrices (N:=N) hn z) = optionalProfit z := by
  apply le_antisymm
  · apply optionalProfit_le _ (optionalProfit_nonneg z)
    intro i j hij
    have hc : clampIndex hn i ≤ clampIndex hn j := clampIndex_monotone hn hij.le
    rcases lt_or_eq_of_le hc with hlt | heq
    · exact gain_le_optionalProfit z _ _ hlt
    · simpa [padPrices,heq] using optionalProfit_nonneg z
  · apply optionalProfit_le _ (optionalProfit_nonneg _)
    intro i j hij
    have hg := gain_le_optionalProfit (padPrices hn z) (i.castLE hN) (j.castLE hN) hij
    simpa [padPrices,clampIndex_castLE] using hg

/-- A positive padded gain decodes to a strict original pair with exactly the
same value. This includes copying the entire lexicographically perturbed price. -/
theorem positive_padded_gain (hn : 0 < n) (z : Fin n → P) (i j : Fin N)
    (hij : i < j) (hpos : 0 < padPrices hn z j - padPrices hn z i) :
    clampIndex hn i < clampIndex hn j := by
  apply lt_of_le_of_ne (clampIndex_monotone hn hij.le)
  intro heq
  simpa [padPrices,heq] using hpos

/-- A power-of-256 padded length, chosen uniformly from the original length. -/
def paddingDepth (n : ℕ) : ℕ := Nat.log 256 (n-1) + 1

/-- The padded power is at least the original nonempty length. -/
theorem le_paddingLength (hn : 0 < n) : n ≤ 256 ^ paddingDepth n := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 256) (n-1)
  unfold paddingDepth
  omega

/-- Padding increases length by less than the fixed block factor, for `n≥2`. -/
theorem paddingLength_lt (hn : 2 ≤ n) : 256 ^ paddingDepth n < 256*n := by
  have h : 256 ^ Nat.log 256 (n-1) ≤ n-1 := Nat.pow_log_le_self 256 (by omega)
  unfold paddingDepth
  rw [pow_succ]
  have hn1 : n-1 < n := by omega
  nlinarith

end MonoidProduct.Stock.Optimization
