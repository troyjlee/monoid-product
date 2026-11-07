import MonoidProduct.Dyck.FixedHeight.EventTwoSearchCached

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Success of the cached first-prefix and last-suffix physical searches -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- The left-to-right cached search returns the exact first zero prefix whenever
its input bracket surrounds that boundary and its initial cache is exact. -/
theorem eventTwoCachedCore_prefix_correct {n : ℕ} (fuel depth a b : ℕ)
    (hab : a < b) (hb : b ≤ n) (cache : DyckNF 2) (x : Word n)
    (base : ℕ) (hbase : base ≤ a)
    (hc : cache = physicalProduct 2 (M2.extendWord x) ⟨base,a⟩)
    (first : Fin (n+1))
    (hf : ∀ t, physicalProduct 2 (M2.extendWord x) ⟨base,t⟩ = DyckNF.zero ↔ first.val ≤ t)
    (ha : a < first.val) (hfb : first.val ≤ b) (hw : b-a ≤ fuel+1) :
    1 - 2*(1/8:ℝ)^(depth+3) ≤
      (eventTwoCachedCore false fuel depth a b hab hb cache).prob x first := by
  induction fuel generalizing depth a b cache with
  | zero =>
    have he : (⟨b,by omega⟩ : Fin (n+1)) = first := Fin.ext (by change b=first.val; omega)
    simp only [eventTwoCachedCore, Bool.false_eq_true, ite_false, ite_true, pure_prob, he, if_pos rfl]
    have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth+3)
    linarith
  | succ fuel ih =>
    rw [eventTwoCachedCore]
    split
    next ht =>
      have he : (⟨b,by omega⟩ : Fin (n+1)) = first := Fin.ext (by change b=first.val; omega)
      simp only [Bool.false_eq_true, ite_false, ite_true, pure_prob, he, if_pos rfl]
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth+3)
      linarith
    next ht =>
      let m := (a+b)/2
      have hm : a < m ∧ m < b := prefix_midpoint_bounds (by omega)
      let half := physicalProduct 2 (M2.extendWord x) ⟨a,m⟩
      have hmerge : cache * half = physicalProduct 2 (M2.extendWord x) ⟨base,m⟩ := by
        exact (physicalProduct_cut 2 _ ⟨base,m⟩ a hbase hm.1.le).symm ▸ (congrArg (fun p => p * half) hc)
      let Q : DyckNF 2 → Preparation (Fin n) M2.LazyLetter (Fin (n+1)) := fun p =>
        if cache*p = DyckNF.zero then
          eventTwoCachedCore false fuel (depth+1) a m hm.1 (hm.2.le.trans hb) cache
        else eventTwoCachedCore false fuel (depth+1) m b hm.2 hb (cache*p)
      have hcont : 1 - 2*(1/8:ℝ)^(depth+4) ≤ (Q half).prob x first := by
        by_cases hz : cache*half = DyckNF.zero
        · have hfm : first.val ≤ m := (hf m).mp (hmerge ▸ hz)
          simpa only [Q,if_pos hz,Nat.add_assoc] using
            ih (depth+1) a m hm.1 (hm.2.le.trans hb) cache hbase hc ha hfm (by omega)
        · have hmf : m < first.val := by
            have hn : ¬ first.val ≤ m := fun h => hz (hmerge.trans ((hf m).mpr h))
            omega
          simpa only [Q,if_neg hz,Nat.add_assoc] using
            ih (depth+1) m b hm.2 hb (cache*half) (hbase.trans hm.1.le) hmerge hmf hfb (by omega)
      have hstep := bind_correct_of_label (eventTwoBlock ⟨a,m⟩ (hm.2.le.trans hb) (depth+2))
        Q x half first (by positivity) (eventTwoBlock_correct _ _ _ x) hcont
      simp only [eventTwoHalf, eventTwoGoLeft, eventTwoMerge, Bool.false_eq_true,
        ite_false, ite_true, decide_eq_true_eq]
      change 1 - 2*(1/8:ℝ)^(depth+3) ≤
        ((eventTwoBlock ⟨a,m⟩ (hm.2.le.trans hb) (depth+2)).bind Q).prob x first
      have he : (1/8:ℝ)^(depth+4) = (1/8:ℝ)^(depth+3)*(1/8) := pow_succ _ _
      simp only [Nat.add_assoc] at hstep
      rw [he] at hstep
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth+3)
      linarith

/-- The right-to-left cached search returns the exact last zero suffix, preserving
multiplication order and charging only the newly exposed right half-block. -/
theorem eventTwoCachedCore_suffix_correct {n : ℕ} (fuel depth a b : ℕ)
    (hab : a < b) (hb : b ≤ n) (cache : DyckNF 2) (x : Word n)
    (finish : ℕ) (hfinish : b ≤ finish)
    (hc : cache = physicalProduct 2 (M2.extendWord x) ⟨b,finish⟩)
    (last : Fin (n+1))
    (hf : ∀ t, physicalProduct 2 (M2.extendWord x) ⟨t,finish⟩ = DyckNF.zero ↔ t ≤ last.val)
    (ha : a ≤ last.val) (hfb : last.val < b) (hw : b-a ≤ fuel+1) :
    1 - 2*(1/8:ℝ)^(depth+3) ≤
      (eventTwoCachedCore true fuel depth a b hab hb cache).prob x last := by
  induction fuel generalizing depth a b cache with
  | zero =>
    have he : (⟨a,by omega⟩ : Fin (n+1)) = last := Fin.ext (by change a=last.val; omega)
    simp only [eventTwoCachedCore, ite_true, pure_prob, he, if_pos rfl]
    have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth+3)
    linarith
  | succ fuel ih =>
    rw [eventTwoCachedCore]
    split
    next ht =>
      have he : (⟨a,by omega⟩ : Fin (n+1)) = last := Fin.ext (by change a=last.val; omega)
      simp only [ite_true, pure_prob, he, if_pos rfl]
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth+3)
      linarith
    next ht =>
      let m := (a+b)/2
      have hm : a < m ∧ m < b := prefix_midpoint_bounds (by omega)
      let half := physicalProduct 2 (M2.extendWord x) ⟨m,b⟩
      have hmerge : half * cache = physicalProduct 2 (M2.extendWord x) ⟨m,finish⟩ := by
        exact (congrArg (fun p => half * p) hc).trans
          (physicalProduct_cut 2 _ ⟨m,finish⟩ b hm.2.le hfinish).symm
      let Q : DyckNF 2 → Preparation (Fin n) M2.LazyLetter (Fin (n+1)) := fun p =>
        if p*cache ≠ DyckNF.zero then
          eventTwoCachedCore true fuel (depth+1) a m hm.1 (hm.2.le.trans hb) (p*cache)
        else eventTwoCachedCore true fuel (depth+1) m b hm.2 hb cache
      have hcont : 1 - 2*(1/8:ℝ)^(depth+4) ≤ (Q half).prob x last := by
        by_cases hn : half*cache ≠ DyckNF.zero
        · have hfm : last.val < m := by
            have hh : ¬ m ≤ last.val := fun h => hn (hmerge.trans ((hf m).mpr h))
            omega
          simpa only [Q,if_pos hn,Nat.add_assoc] using ih (depth+1) a m hm.1 (hm.2.le.trans hb)
            (half*cache) (hm.2.le.trans hfinish) hmerge ha hfm (by omega)
        · have hmf : m ≤ last.val := (hf m).mp (hmerge ▸ not_not.mp hn)
          simpa only [Q,if_neg hn,Nat.add_assoc] using ih (depth+1) m b hm.2 hb cache hfinish hc hmf hfb (by omega)
      have hstep := bind_correct_of_label (eventTwoBlock ⟨m,b⟩ hb (depth+2))
        Q x half last (by positivity) (eventTwoBlock_correct _ _ _ x) hcont
      simp only [eventTwoHalf, eventTwoGoLeft, eventTwoMerge, Bool.false_eq_true,
        ite_false, ite_true, decide_eq_true_eq]
      change 1 - 2*(1/8:ℝ)^(depth+3) ≤
        ((eventTwoBlock ⟨m,b⟩ hb (depth+2)).bind Q).prob x last
      have he : (1/8:ℝ)^(depth+4) = (1/8:ℝ)^(depth+3)*(1/8) := pow_succ _ _
      simp only [Nat.add_assoc] at hstep
      rw [he] at hstep
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth+3)
      linarith

end MonoidProduct.FixedHeight
