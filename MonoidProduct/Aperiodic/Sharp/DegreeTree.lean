import MonoidProduct.Aperiodic.Sharp.DegreeMarkov

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A bounded set that is sensitive at every input

Taking a nonzero single-coordinate difference lowers the degree by one.
Iterating until the difference is constant produces a set of at most `d`
coordinates on which a change is possible at every input. Fixing those
coordinates decreases the uniform block-sensitivity bound by one.
-/

namespace MonoidProduct.Sharp.Degree

variable {ι V Y : Type} [DecidableEq ι] {d k : ℕ}

/-- A single-coordinate difference lowers the degree. -/
private theorem difference {f : (ι → V) → ℚ} (hf : Degree (d + 1) f)
    (i : ι) (a b : V) :
    Degree d (fun x => f (Function.update x i a) - f (Function.update x i b)) := by
  induction hf with
  | localize f s hs h =>
    by_cases hi : i ∈ s
    · refine .localize _ (s.erase i) (by have := Finset.card_erase_add_one hi; omega) ?_
      intro x y hxy
      have he (v : V) : f (Function.update x i v) = f (Function.update y i v) := by
        refine h _ _ (fun j hj => ?_)
        by_cases he : j = i
        · simp [he]
        · simp [he, hxy j (Finset.mem_erase.mpr ⟨he,hj⟩)]
      rw [he a, he b]
    · have he (x : ι → V) : f (Function.update x i a) = f (Function.update x i b) := by
        refine h _ _ (fun j hj => ?_)
        have hne : j ≠ i := fun he => hi (he ▸ hj)
        simp [hne]
      simp only [he, sub_self]
      exact .const 0
  | @add f g _ _ ih ig =>
    convert ih.add ig using 1
    funext x
    ring

/-- A degree-zero function is constant. -/
private theorem constant {f : (ι → V) → ℚ} (hf : Degree 0 f) (x y : ι → V) :
    f x = f y := by
  induction hf with
  | localize f s hs h =>
    have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
    exact h _ _ fun i hi => (by simp [he] at hi)
  | add _ _ ih ig => exact congrArg₂ (· + ·) ih ig

/-- A function that is not constant has a nonzero coordinate difference. -/
private theorem has_difference [Fintype ι] (f : (ι → V) → Y) (x y : ι → V)
    (hne : f x ≠ f y) :
    ∃ (i : ι) (a b : V) (z : ι → V), f (Function.update z i a) ≠ f (Function.update z i b) := by
  by_contra! hc
  have he (s : Finset ι) : f (overwrite (s,y) x) = f x := by
    induction s using Finset.induction_on with
    | empty => exact congrArg f (by funext i; simp [overwrite])
    | @insert i s hi ih =>
      have hu : overwrite (insert i s,y) x = Function.update (overwrite (s,y) x) i (y i) := by
        funext j
        by_cases hj : j = i
        · simp [overwrite, hj]
        · simp [overwrite, hj]
      rw [hu, hc i (y i) ((overwrite (s,y) x) i), Function.update_eq_self, ih]
  have hy : overwrite (Finset.univ,y) x = y := by funext i; simp [overwrite]
  exact hne (by rw [← he Finset.univ, hy])

/-- At every point the function can be changed by modifying a subset of `s`. -/
def Witness (f : (ι → V) → Y) (s : Finset ι) : Prop :=
  ∀ x, ∃ y, f (overwrite (s, y) x) ≠ f x

private theorem witness_of_degree [Fintype ι] {f : (ι → V) → ℚ} (hf : Degree d f)
    (hne : ∃ x y, f x ≠ f y) :
    ∃ s, s.card ≤ d ∧ Witness f s := by
  induction d generalizing f with
  | zero =>
    obtain ⟨x,y,hne⟩ := hne
    exact (hne (constant hf x y)).elim
  | succ d ih =>
    obtain ⟨x,y,hne⟩ := hne
    obtain ⟨i,a,b,z,hz⟩ := has_difference f x y hne
    let g := fun t => f (Function.update t i a) - f (Function.update t i b)
    have hg : Degree d g := difference hf i a b
    by_cases h : ∃ u v, g u ≠ g v
    · obtain ⟨s, hs, hw⟩ := ih hg h
      refine ⟨insert i s, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs), ?_⟩
      intro w
      obtain ⟨v,hv⟩ := hw w
      by_contra! hc
      have he (u : ι → V) (r : V) :
          f (Function.update (overwrite (s,u) w) i r) = f w := by
        rw [← hc (Function.update u i r)]
        apply congrArg f
        funext j
        by_cases hji : j = i
        · simp [overwrite, hji]
        · simp [overwrite, hji]
      have he' (r : V) : f (Function.update w i r) = f w := by
        have hw : overwrite (s,w) w = w := by funext j; simp [overwrite]
        simpa only [hw] using he w r
      exact hv (by unfold g; rw [he, he, he' a, he' b])
    · refine ⟨{i}, by simp, ?_⟩
      intro w
      by_contra! hc
      have he (r : V) : f (Function.update w i r) = f w := by
        rw [← hc (Function.update w i r)]
        apply congrArg f
        funext j
        by_cases hji : j = i
        · simp [overwrite, hji]
        · simp [overwrite, hji]
      push Not at h
      have : g z = 0 := by rw [h z w]; unfold g; rw [he,he,sub_self]
      exact hz (sub_eq_zero.mp this)

/-- One universal sensitive set, obtained from a nonconstant output indicator. -/
theorem witness [Fintype ι] [DecidableEq Y] {f : (ι → V) → Y}
    (hf : ∀ y, Degree d (fun x => if f x = y then 1 else 0))
    {x y} (hxy : f x ≠ f y) :
    ∃ s, s.card ≤ d ∧ Witness f s := by
  obtain ⟨s, hs, hw⟩ := witness_of_degree (hf (f y)) ⟨x,y,by simp [hxy]⟩
  refine ⟨s, hs, fun w => ?_⟩
  obtain ⟨u,hu⟩ := hw w
  exact ⟨u, fun h => hu (by simp only [h])⟩

/-- Fixing a set of coordinates preserves every degree bound. -/
theorem restrict {f : (ι → V) → ℚ} (hf : Degree d f) (b : Change ι V) :
    Degree d (fun x => f (overwrite b x)) := by
  induction hf with
  | localize f s hs h =>
    refine .localize _ s hs (fun x y hxy => h _ _ fun i hi => ?_)
    simp [overwrite, hxy i hi]
  | add _ _ ih ig => exact ih.add ig

/-- On a restriction fixing a universal sensitive set the block-sensitivity
bound decreases, since the removed set contributes one more disjoint change. -/
theorem SensBound.restrict {f : (ι → V) → Y} (hf : SensBound f (k + 1))
    {s : Finset ι} (hw : Witness f s) (w : ι → V) :
    SensBound (fun x => f (overwrite (s,w) x)) k := by
  intro x L hL hs
  let trim (b : Change ι V) : Change ι V := (b.1 \ s, b.2)
  let x' := overwrite (s,w) x
  obtain ⟨y, hy⟩ := hw x'
  have hsep : Separate ((s,y) :: L.map trim) := by
    rw [Separate, List.pairwise_cons, List.pairwise_map]
    constructor
    · intro c hc
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
      exact Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi)
    · exact hL.imp fun {_ _} h => h.mono Finset.sdiff_subset Finset.sdiff_subset
  have he (b : Change ι V) :
      overwrite (trim b) x' = overwrite (s,w) (overwrite b x) := by
    funext i
    by_cases hi : i ∈ s <;> simp [overwrite, x', trim, hi]
  have hh := hf x' _ hsep (by
    intro c hc
    rcases List.mem_cons.mp hc with h | h
    · subst c; exact hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    rw [he]
    exact hs b hb)
  simpa using hh

end MonoidProduct.Sharp.Degree
