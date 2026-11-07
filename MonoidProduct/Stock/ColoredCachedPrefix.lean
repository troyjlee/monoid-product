import MonoidProduct.Stock.ColoredPartialSummary
import MonoidProduct.Stock.ColoredPrefixGeometry
import MonoidProduct.Stock.ColoredPreparationTools

/-!
# Operational cached compatible-prefix search

Only the new left half is queried at each binary-search level. Its authentic
summary is combined with the cache. YES moves the certified upper endpoint;
NO absorbs the new half into the cache. On erroneous paths the lower endpoint
is not treated as certified compatible. Structural fuel is redundant after the
interval becomes a singleton and never forces extra queries.
-/
namespace MonoidProduct.ColoredInversion

open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {n : ℕ} {V : Type} [Fintype V] [LinearOrder V]

/-- Finite retained-history implementation of cached binary prefix search.
The depth allowance is shifted by two to make the total failure probability small. -/
noncomputable def cachedPrefixCore : (fuel depth a b : ℕ) → (a < b) → (b ≤ n) →
    PSSummary n V → Preparation (Fin n) (CRecord V) (Fin (n + 1))
  | 0, _, _, b, _, hb, _ => Preparation.pure ⟨b, by omega⟩
  | fuel + 1, depth, a, b, hab, hb, cache =>
      if hterm : b ≤ a + 1 then Preparation.pure ⟨b, by omega⟩
      else
        let m := (a + b) / 2
        have hm : a < m ∧ m < b := prefix_midpoint_bounds (by omega)
        (psSummaryOnSet (interval n a m) (depth + 2)).bind fun half =>
          if psIncompatible (psMerge cache half) then
            cachedPrefixCore fuel (depth + 1) a m hm.1 (hm.2.le.trans hb) cache
          else
            cachedPrefixCore fuel (depth + 1) m b hm.2 hb (psMerge cache half)

/-- Cached prefix search with enough finite fuel for every possible branch. -/
noncomputable def cachedPrefix (depth a b : ℕ) (hab : a < b) (hb : b ≤ n)
    (cache : PSSummary n V) : Preparation (Fin n) (CRecord V) (Fin (n + 1)) :=
  cachedPrefixCore (b - a) depth a b hab hb cache

/-- Every returned upper boundary remains certified incompatible, even after
arbitrarily many missed incompatibility tests. -/
theorem cachedPrefixCore_verified (fuel depth a b : ℕ) (hab : a < b) (hb : b ≤ n)
    (cache : PSSummary n V) (x : CWord n V) (base : Finset (Fin n))
    (hc : PSHonest x (base ∪ interval n 0 a) cache)
    (hbad : ¬ PrefixCompatible x base b) (out : Fin (n + 1))
    (ho : 0 < (cachedPrefixCore fuel depth a b hab hb cache).prob x out) :
    a < out.val ∧ out.val ≤ b ∧ ¬ PrefixCompatible x base out.val := by
  induction fuel generalizing depth a b cache with
  | zero =>
      have he := pure_support (⟨b, by omega⟩ : Fin (n + 1)) out x ho
      have hv := congrArg Fin.val he
      simp only at hv
      simpa only [← hv] using (show a < b ∧ b ≤ b ∧ ¬ PrefixCompatible x base b from
        ⟨hab, le_rfl, hbad⟩)
  | succ fuel ih =>
      rw [cachedPrefixCore] at ho
      split_ifs at ho with ht
      · have he := pure_support (⟨b, by omega⟩ : Fin (n + 1)) out x ho
        have hv := congrArg Fin.val he
        simp only at hv
        simpa only [← hv] using (show a < b ∧ b ≤ b ∧ ¬ PrefixCompatible x base b from
          ⟨hab, le_rfl, hbad⟩)
      · let m := (a + b) / 2
        have hm : a < m ∧ m < b := prefix_midpoint_bounds (by omega)
        obtain ⟨half, hhalf, hcont⟩ := bind_support
          (psSummaryOnSet (interval n a m) (depth + 2)) _ x out ho
        have hh := psSummaryOnSet_honest (interval n a m) (depth + 2) x half hhalf
        have hmerge := psMerge_honest hc hh
        rw [prefix_base_union base hm.1.le] at hmerge
        split_ifs at hcont with hyes
        · have hnew : ¬ PrefixCompatible x base m := psIncompatible_sound hmerge hyes
          obtain ⟨hlo, hhi, hcert⟩ := ih (depth + 1) a m hm.1 (hm.2.le.trans hb)
            cache hc hnew hcont
          exact ⟨hlo, hhi.trans hm.2.le, hcert⟩
        · obtain ⟨hlo, hhi, hcert⟩ := ih (depth + 1) m b hm.2 hb
            (psMerge cache half) hmerge hbad hcont
          exact ⟨hm.1.trans hlo, hhi, hcert⟩

/-- The cached routine's physical upper boundary cannot undershoot the true
first incompatible prefix, including on erroneous runs. -/
theorem cachedPrefix_no_undershoot (depth a b : ℕ) (hab : a < b) (hb : b ≤ n)
    (cache : PSSummary n V) (x : CWord n V) (base : Finset (Fin n))
    (hc : PSHonest x (base ∪ interval n 0 a) cache)
    (hbad : ¬ PrefixCompatible x base b) {first : ℕ}
    (hf : FirstBadPrefix x base first) (out : Fin (n + 1))
    (ho : 0 < (cachedPrefix depth a b hab hb cache).prob x out) :
    first ≤ out.val ∧ out.val ≤ b := by
  have hv := cachedPrefixCore_verified (b - a) depth a b hab hb cache x base hc hbad out ho
  exact ⟨hf.le_of_bad hv.2.2, hv.2.1⟩

end MonoidProduct.ColoredInversion
