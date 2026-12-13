import MonoidProduct.Tropical.LongProduct.PrefixRows
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Numerical values for a sparse set of time-column pairs

The record consists of shared prefix rows and the letters at the
requested slots. Given this record, each remaining value is one scalar
on a narrower suffix. The algorithm need not learn a suffix column
for every pair.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {X I σ J : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype σ] [DecidableEq σ] [Fintype J] [DecidableEq J] {read : X → I → σ}
  {h H p q s : ℕ} {D C : ℝ}

/-- Numerical costs for m specified pairs. -/
def listCost (h m : ℕ) (D C : ℝ) :=
  3 * ((prefixCost h m D + m * 3) + m * (duration h * C))

/-- Item scores for an arbitrary family of terminal columns. -/
def scores (W : X → Slot h → UTrop (p + q)) (u : Fin p → Trop)
    (v : J → Fin q → Trop) (x : X) (i : Slot h) (j : J) := candidate h u (v j) (W x) i

private lemma cardinalities (U : J → Finset (Slot h)) (hu : ∀ j, (U j).card ≤ s) :
    (univ.biUnion U).card ≤ Fintype.card J * s ∧
      Fintype.card (Σ j, ↥(U j)) ≤ Fintype.card J * s := by
  have hs : ∑ j, (U j).card ≤ Fintype.card J * s := by
    simpa using (sum_le_sum (s := univ) (fun j _ => hu j))
  exact ⟨card_biUnion_le.trans hs, by simpa [Fintype.card_sigma] using hs⟩

private lemma raw_slots (hi : Function.Injective read) {W : X → Slot h → UTrop (p + q)}
    (hw : LocalTree read W) (M : Finset (Slot h)) :
    HasDualOn read (fun x (i : ↥M) => W x i.val) (M.card * (3 : ℝ)) := by
  rw [← Fintype.card_coe M]
  apply collect
  intro i
  obtain ⟨j, he⟩ := hw i.val
  rw [show (3 : ℝ) = 3 * 1 by ring]
  exact output_dual hi zero_le_one (query_letter read j) he

private def prefixData (u : Fin p → Trop) (M : Finset (Slot h))
    (W : X → Slot h → UTrop (p + q)) (x : X) :=
  (prefixRows h M u (W x), fun i : ↥M => W x i.val)

private lemma data_det {u : Fin p → Trop} {M : Finset (Slot h)}
    {W : X → Slot h → UTrop (p + q)} {x y : X} (he : prefixData u M W x = prefixData u M W y)
    {i : Slot h} (hi : i ∈ M) : afterRow u (W x) i = afterRow u (W y) i := by
  have ha := prefixRows_det h u (congrArg Prod.fst he) hi
  have hb : W x i = W y i := congrFun (congrArg Prod.snd he) ⟨i, hi⟩
  funext j
  unfold afterRow
  rw [ha, hb]

private lemma output_after {O P V : Type} [Fintype O] [DecidableEq O]
    [DecidableEq P] [DecidableEq V] {d : X → O} {g : X → P} {f : X → V} {a b : ℝ}
    (hi : Function.Injective read) (hc : 0 ≤ a + b) (hd : HasDualOn read d a)
    (ht : ∀ v, HasDualOn (fiberRead read d v) (fun x => g x.val) b)
    (he : ∀ x y, g x = g y → f x = f y) :
    HasDualOn read f (3 * (a + b)) :=
  output_dual hi hc (hd.descriptorCompose (T := g) ht)
    (fun x y h => he x y (congrArg Prod.snd h))

/-- The short-list evaluation bound on an actual product tree. -/
theorem lists_of_rows (hl : RowBudget I σ H p D) (hr : ScalarBudget I σ H q C)
    (hd : 0 ≤ D) (hc : 0 ≤ C) (hi : Function.Injective read) (hh : h ≤ H)
    {W : X → Slot h → UTrop (p + q)} (hw : LocalTree read W)
    (u : Fin p → Trop) (v : J → Fin q → Trop) (s : ℕ) :
    ValueBudget read (scores W u v) s (listCost h (Fintype.card J * s) D C) := by
  intro U hu
  let M := univ.biUnion U
  let m := Fintype.card J * s
  let K := Σ j, ↥(U j)
  have hM : M.card ≤ m := (cardinalities U hu).1
  have hK : Fintype.card K ≤ m := (cardinalities U hu).2
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Slot h) by
    rw [card_slot]; positivity)
  obtain ⟨a, _⟩ := hw i
  have : Nonempty I := ⟨a⟩
  let z := prefixData u M W
  let g (x : X) (j : K) := scores W u v x j.2.val j.1
  have ht := duration_pos h
  have hz₀ : HasDualOn read z (prefixCost h m D + m * 3) := by
    apply (joint_dual (prefix_budget hl hd hi hh hw u M) (raw_slots hi hw M)).mono
    unfold prefixCost
    gcongr
  have hz : HasDualOn read (finiteLabel z) (prefixCost h m D + m * 3) :=
    hz₀.ofKer (fun x y =>
      (Subtype.ext_iff (a1 := finiteLabel z x) (a2 := finiteLabel z y)).symm)
  have hg (d : ↥(univ.image z)) :
      HasDualOn (fiberRead read (finiteLabel z) d) (fun x => g x.val)
        (m * (duration h * C)) := by
    let Y := Fiber (finiteLabel z) d
    cases isEmpty_or_nonempty Y with
    | inl e =>
      exact (hasDualOn_of_const _ (fun x _ => (e.false x).elim)).mono (by positivity)
    | inr e =>
      obtain ⟨x₀⟩ := e
      refine (collect (fun x : Y => g x.val) ?_).mono
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity))
      intro j
      have hj : j.2.val ∈ M := mem_biUnion.mpr ⟨j.1, mem_univ _, j.2.property⟩
      have hz' (x : Y) : z x.val = z x₀.val :=
        congrArg Subtype.val (x.property.trans x₀.property.symm)
      have hf := hr hi hh _ (suffix_local hw j.2.val)
        (afterRow u (W x₀.val) j.2.val) (v j.1)
      apply (hf.comap (fun x : Y => x.val)).ofEq
      intro x
      unfold g scores
      rw [candidate_factor, data_det (hz' x) hj]
  unfold listCost
  refine output_after (g := g) hi (by unfold prefixCost; positivity) hz hg ?_
  intro x y he'
  funext j i
  unfold requested
  split_ifs with h
  · exact congrFun he' ⟨j, ⟨i, h⟩⟩
  · rfl

end MonoidProduct.Tropical.LongProduct
