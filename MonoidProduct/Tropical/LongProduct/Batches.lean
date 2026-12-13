import MonoidProduct.Tropical.LongProduct.BatchStep
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Batched recovery of all numerical maxima

The random order is shared among columns. Each step takes the previous
numerical maxima from the transcript and freezes them while finding and
evaluating the new improvements. The transcript has finite range even
for real-valued outputs. The final certificate holds on the whole input
domain and has no additive cost depending on the bit length of a score.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {I σ X α J : Type} [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
  [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Nonempty J]
  [Fintype α] [DecidableEq α] {read : X → I → σ}
  {H L : ℕ} {a b : ℝ} {Z : X → α → J → Trop}

private def goodInputs (Z : X → α → J → Trop) (ω : Seed α H) :=
  univ.filter fun x => GoodOrder (Z x) ω

private lemma nested (ω : Seed α H) (t : ℕ) : pool ω (t + 1) ⊆ pool ω t := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, fun i hi =>
    (mem_filter.mp hx).2 i (by omega)⟩

private lemma seeded_maxima (hr : Function.Injective read) (hL : Fintype.card α ≤ 2 ^ L)
    (hH : 0 < H) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : MaskBudget read Z a) (hv : ValueBudget read Z H b) (ω : Seed α H) :
    HasDualOn (fun x : ↥(goodInputs Z ω) => read x.val)
      (fun x => masked Z univ x.val) (3 * (H * (3 * (maskCost L H a + b)))) := by
  let Y := ↥(goodInputs Z ω)
  let R := fun x : Y => read x.val
  have hR : Function.Injective R := fun _ _ he => Subtype.ext (hr he)
  let zero : J → Trop := fun _ => ⊥
  let A := insert zero (univ.image (fun p : Finset α × X => masked Z p.1 p.2))
  let d₀ : ↥A := ⟨zero, mem_insert_self _ _⟩
  let ix (j : Fin H) : Fin H := ⟨H - 1 - j.val, by omega⟩
  let F (j : Fin H) (x : Y) : ↥A :=
    ⟨masked Z (pool ω (ix j).val) x.val, mem_insert_of_mem
      (mem_image.mpr ⟨(pool ω (ix j).val, x.val), mem_univ _, rfl⟩)⟩
  have step (j : Fin H) (t : Fin H → ↥A) :
      HasDualOn (fiberRead R (preTrans F d₀ j.val) t) (fun x => F j x.val)
        (3 * (maskCost L H a + b)) := by
    let D := preTrans F d₀ j.val
    let W := Fiber D t
    let incl (x : W) : X := x.val.val
    have hinj : Function.Injective incl :=
      fun _ _ h => Subtype.ext (Subtype.ext h)
    have hg (x : W) : GoodOrder (Z (incl x)) ω := (mem_filter.mp x.val.property).2
    have prev : ∃ c : J → Trop, ∀ x : W, c = masked Z (pool ω ((ix j).val + 1)) (incl x) := by
      by_cases h : j.val = 0
      · refine ⟨zero, fun x => ?_⟩
        rw [show (ix j).val + 1 = H by unfold ix; simp; omega, (hg x).1]
        funext l
        simp [zero, masked]
      · let i : Fin H := ⟨j.val - 1, by omega⟩
        refine ⟨(t i).val, fun x => ?_⟩
        have he := congrFun x.property i
        have hi : i.val < j.val := by unfold i; simp; omega
        change (if i.val < j.val then F i x.val else d₀) = t i at he
        rw [ite_eq_left hi] at he
        rw [← he, show (ix j).val + 1 = (ix i).val by unfold ix i; simp; omega]
    obtain ⟨c, hc⟩ := prev
    have hc' (x : W) (l : J) : c l ≤ masked Z (pool ω (ix j).val) (incl x) l := by
      rw [hc x]
      exact Finset.sup_mono (nested _ _)
    have hs (x : W) (l : J) :
        (listAt Z (pool ω (ix j).val) c (incl x) l).card ≤ H := by
      rw [hc x]
      exact ((hg x).2 (ix j) l).le
    apply (batch_step hr hL ha hb hm hv incl hinj _ c hc' hs).ofKer
    intro x y
    exact (Subtype.ext_iff (a1 := F j x.val) (a2 := F j y.val)).symm
  have hh := hasDualOn_transcript F d₀ step
  apply output_dual hR (by unfold maskCost; positivity) hh
  intro x y he
  let j : Fin H := ⟨H - 1, by omega⟩
  have hx : pool ω (ix j).val = univ := by simp [pool, ix, j]
  have h := congrArg Subtype.val (congrFun he j)
  change masked Z (pool ω (ix j).val) x.val = masked Z (pool ω (ix j).val) y.val at h
  rwa [hx] at h

/-- The cost of all numerical maxima, including list recovery, sparse
score calls, adaptive updates and elimination of the random seed. -/
theorem batched_maxima (hr : Function.Injective read) (hL : Fintype.card α ≤ 2 ^ L)
    (hH : 0 < H) (hsize : 16 * (Fintype.card α + H * Fintype.card J) ≤ 2 ^ H)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : MaskBudget read Z a) (hv : ValueBudget read Z H b) :
    HasDualOn read (masked Z univ) (54 * H * (maskCost L H a + b)) := by
  have hs (x : X) :
      16 * (univ.filter fun i : Seed α H => x ∉ goodInputs Z i).card ≤
        Fintype.card (Seed α H) := by
    simpa [goodInputs] using order_failure (Z x) hsize
  refine (public_promises (fun _ _ h => congrArg (masked Z univ) (hr h)) _
    hs (by unfold maskCost; positivity) (seeded_maxima hr hL hH ha hb hm hv)).mono ?_
  exact le_of_eq (by ring)

/-- Specialization in terms of scalar test trees. The masks range
over arbitrary subsets of the items and only require scalar tests. -/
theorem batched_tropical {w h : ℕ} {V S : ℝ}
    (hr : Function.Injective read) (hL : Fintype.card α ≤ 2 ^ L)
    (hH : 0 < H) (hsize : 16 * (Fintype.card α + H * Fintype.card J) ≤ 2 ^ H)
    (hV : 0 ≤ V) (hS : 0 < S) (hb : 0 ≤ b)
    (ht : ∀ (M : Finset α) (v : J → Trop) (t : Trop),
      TestTree w V S h read (fun x => decide (t < score (masked Z M x) v)))
    (hv : ValueBudget read Z H b) :
    HasDualOn read (masked Z univ)
      (54 * H * (maskCost L H (8 * √(Fintype.card J : ℝ) * testCost w h V S) + b)) :=
  batched_maxima hr hL hH hsize (by unfold testCost; positivity) hb
    (fun M c => tree_improvements _ c hV hS (ht M)) hv

end MonoidProduct.Tropical.LongProduct
