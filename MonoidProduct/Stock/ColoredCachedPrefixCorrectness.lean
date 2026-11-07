import MonoidProduct.Stock.ColoredCachedPrefix

/-!
# Exact success probability of cached prefix search

Depth-dependent amplification gives a summable allowance. Every successful
half summary updates the exact cache, while the adaptive probability law
accounts for all other branches without assuming their lower endpoint valid.
-/
namespace MonoidProduct.ColoredInversion

open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

variable {n : ℕ} {V : Type} [Fintype V] [LinearOrder V]

/-- With an exact initial cache and a bracket around the first incompatible
prefix, the concrete cached search returns that exact prefix with high probability. -/
theorem cachedPrefixCore_correct (fuel depth a b : ℕ) (hab : a < b) (hb : b ≤ n)
    (cache : PSSummary n V) (x : CWord n V) (base : Finset (Fin n))
    (hc : PSExact x (base ∪ interval n 0 a) cache) (first : Fin (n + 1))
    (hf : FirstBadPrefix x base first.val) (ha : a < first.val) (hfb : first.val ≤ b)
    (hwidth : b - a ≤ fuel + 1) :
    1 - 3 * (1 / 8 : ℝ) ^ (depth + 3) ≤
      (cachedPrefixCore fuel depth a b hab hb cache).prob x first := by
  induction fuel generalizing depth a b cache with
  | zero =>
      have he : (⟨b, by omega⟩ : Fin (n + 1)) = first := Fin.ext (by change b = first.val; omega)
      rw [cachedPrefixCore, pure_prob, if_pos he]
      have hp := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (depth + 3)
      linarith
  | succ fuel ih =>
      rw [cachedPrefixCore]
      split_ifs with ht
      · have he : (⟨b, by omega⟩ : Fin (n + 1)) = first := Fin.ext (by change b = first.val; omega)
        rw [pure_prob, if_pos he]
        have hp := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (depth + 3)
        linarith
      · let m := (a + b) / 2
        have hm : a < m ∧ m < b := prefix_midpoint_bounds (by omega)
        let s := psExactSummary x (interval n a m)
        let Q : PSSummary n V → Preparation (Fin n) (CRecord V) (Fin (n + 1)) := fun half =>
          if psIncompatible (psMerge cache half) then
            cachedPrefixCore fuel (depth + 1) a m hm.1 (hm.2.le.trans hb) cache
          else cachedPrefixCore fuel (depth + 1) m b hm.2 hb (psMerge cache half)
        have hexact := psExactSummary_exact x (interval n a m)
        have hmerge : PSExact x (base ∪ interval n 0 m) (psMerge cache s) := by
          have hh := psMerge_exact hc hexact
          simpa only [prefix_base_union base hm.1.le] using hh
        have hcont : 1 - 3 * (1 / 8 : ℝ) ^ (depth + 4) ≤ (Q s).prob x first := by
          by_cases hyes : psIncompatible (psMerge cache s) = true
          · have hbad : ¬ PrefixCompatible x base m :=
              (psIncompatible_iff_not_compatible hmerge).mp hyes
            have hh := ih (depth + 1) a m hm.1 (hm.2.le.trans hb) cache hc ha
              (hf.le_of_bad hbad) (by omega)
            simpa [Q, hyes, Nat.add_assoc] using hh
          · have hcompat : PrefixCompatible x base m := by
              by_contra hn
              exact hyes ((psIncompatible_iff_not_compatible hmerge).mpr hn)
            have hh := ih (depth + 1) m b hm.2 hb (psMerge cache s) hmerge
              (hf.compatible_iff.mp hcompat) hfb (by omega)
            simpa [Q, hyes, Nat.add_assoc] using hh
        have hgood := psSummaryOnSet_success (interval n a m) (depth + 2) x
        have hstep := bind_correct_of_label (psSummaryOnSet (interval n a m) (depth + 2))
          Q x s first (by positivity) hgood hcont
        have hp := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (depth + 3)
        have he : (1 / 8 : ℝ) ^ (depth + 4) = (1 / 8 : ℝ) ^ (depth + 3) * (1 / 8) :=
          pow_succ _ _
        simp only [Nat.add_assoc] at hstep
        rw [he] at hstep
        change 1 - 3 * (1 / 8 : ℝ) ^ (depth + 3) ≤
          ((psSummaryOnSet (interval n a m) (depth + 2)).bind Q).prob x first
        linarith

/-- The sufficient-fuel cached search has a summable, depth-dependent failure bound. -/
theorem cachedPrefix_correct (depth a b : ℕ) (hab : a < b) (hb : b ≤ n)
    (cache : PSSummary n V) (x : CWord n V) (base : Finset (Fin n))
    (hc : PSExact x (base ∪ interval n 0 a) cache) (first : Fin (n + 1))
    (hf : FirstBadPrefix x base first.val) (ha : a < first.val) (hfb : first.val ≤ b) :
    1 - 3 * (1 / 8 : ℝ) ^ (depth + 3) ≤
      (cachedPrefix depth a b hab hb cache).prob x first :=
  cachedPrefixCore_correct (b - a) depth a b hab hb cache x base hc first hf ha hfb (by omega)

/-- Starting at depth zero, the exact first incompatible prefix is returned with
probability at least `509/512`, independently of the interval length. -/
theorem cachedPrefix_correct_constant (a b : ℕ) (hab : a < b) (hb : b ≤ n)
    (cache : PSSummary n V) (x : CWord n V) (base : Finset (Fin n))
    (hc : PSExact x (base ∪ interval n 0 a) cache) (first : Fin (n + 1))
    (hf : FirstBadPrefix x base first.val) (ha : a < first.val) (hfb : first.val ≤ b) :
    (509 / 512 : ℝ) ≤ (cachedPrefix 0 a b hab hb cache).prob x first := by
  have h := cachedPrefix_correct 0 a b hab hb cache x base hc first hf ha hfb
  norm_num at h
  exact h

end MonoidProduct.ColoredInversion
