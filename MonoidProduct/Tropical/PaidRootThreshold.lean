import MonoidProduct.Tropical.PaidTermination
import MonoidProduct.Tropical.NeighborBlocks

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Original source blocks for the paid root threshold

These algebraic lemmas retain the complete final tail and derive saturation
from intrinsic original hulls. They assert no query bound.
-/
namespace MonoidProduct.DyadicNode.PaidRootThreshold
open Tropical Tropical.LocalQuery PaidBlockLocator PaidPhysicalPayload
variable {L k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Original word cut decoded from each retained physical boundary. -/
noncomputable def sourceCut (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    (i : ℕ) : ℕ := source (physicalBoundary S h i)

/-- Every source cut is within the original padded word. -/
theorem sourceCut_le (S : DyadicNode L → Prop) (h : 0 < hullCount S) (i : ℕ) :
    sourceCut S h i ≤ 2 ^ L := by
  unfold sourceCut
  cases physicalBoundary S h i with
  | left => exact Nat.zero_le _
  | right => exact le_rfl
  | hull u => exact u.hi_le_length

/-- A represented block contains the complete end of its own intrinsic hull,
including the final block whose right endpoint is the original word end. -/
theorem hull_hi_le_sourceCut (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    (i : ℕ) : (physicalHull S h i).hi ≤ sourceCut S h (i + 1) := by
  simp only [sourceCut, physicalBoundary]
  split
  · exact le_rfl
  · exact (physicalHull S h i).hi_le_length

/-- Consecutive source cuts are ordered; all cuts beyond the last are the
original right sentinel. -/
theorem sourceCut_step (S : DyadicNode L → Prop) (h : 0 < hullCount S) (i : ℕ) :
    sourceCut S h i ≤ sourceCut S h (i + 1) := by
  by_cases hi : i < hullCount S
  · exact (source_le_hull S h hi).trans
      ((physicalHull S h i).lo_lt_hi.le.trans (hull_hi_le_sourceCut S h i))
  · have hn : ¬ i < hullCount S - 1 := by omega
    simpa [sourceCut, physicalBoundary, hn, source] using sourceCut_le S h i

/-- Actual original source-block matrix; neither gaps nor the final tail are
dropped or replaced by identities. -/
noncomputable def block (letter : σ → TMat (k + 4)) (x : Fin (2 ^ L) → σ)
    (S : DyadicNode L → Prop) (h : 0 < hullCount S) (i : ℕ) : TMat (k + 4) :=
  intervalProduct letter x (sourceCut S h i) (sourceCut S h (i + 1))
    (sourceCut_step S h i) (sourceCut_le S h (i + 1))

/-- Multiplying the first source blocks reconstructs exactly their original
contiguous prefix, in order. This requires no purity or saturation assumption. -/
theorem blocks_prefix (letter : σ → TMat (k + 4)) (x : Fin (2 ^ L) → σ)
    (S : DyadicNode L → Prop) (h : 0 < hullCount S) (r : ℕ) :
    linProd (block letter x S h) r (fun i => i.val) =
      intervalProduct letter x 0 (sourceCut S h r) (Nat.zero_le _) (sourceCut_le S h r) := by
  induction r with
  | zero => simp [sourceCut, physicalBoundary, source, intervalProduct]
  | succ r ih =>
    simp only [linProd]
    change tmul (linProd (block letter x S h) r (fun i => i.val))
      (block letter x S h r) = _
    rw [ih, intervalProduct_split letter x 0 (sourceCut S h r)
      (sourceCut S h (r + 1)) (Nat.zero_le _) (sourceCut_step S h r)]
    rfl

/-- The complete ordered family of source blocks reconstructs the whole
original word, including the suffix after the last saturated hull. -/
theorem blocks_whole (letter : σ → TMat (k + 4)) (x : Fin (2 ^ L) → σ)
    (S : DyadicNode L → Prop) (h : 0 < hullCount S) :
    linProd (block letter x S h) (hullCount S) (fun i => i.val) =
      linProd letter (2 ^ L) x := by
  rw [blocks_prefix]
  have hc : sourceCut S h (hullCount S) = 2 ^ L := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    simp [hr, sourceCut, physicalBoundary, source]
  simp only [intervalProduct]
  generalize_proofs hp
  have hh : sourceCut S h (hullCount S) - 0 = 2 ^ L := by omega
  rw [linProd_intervalWord_congr letter x (b := 0) (n := 2 ^ L) (h' := by omega) rfl hh]
  congr 1
  funext i
  simp [intervalWord]

/-- Switching saturation persists when an original interval is enlarged on
both sides by actual pure letters. -/
theorem interval_switching_mono {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ L) → σ)
    {a b c d : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 2 ^ L) :
    switchingBound (intervalProduct letter x b c hbc (hcd.trans hd))
      0 (Fin.last (k + 3)) 1 ⟨k + 2, by omega⟩ ≤
    switchingBound (intervalProduct letter x a d (hab.trans (hbc.trans hcd)) hd)
      0 (Fin.last (k + 3)) 1 ⟨k + 2, by omega⟩ := by
  have hu (e f : ℕ) (hef : e ≤ f) (hf : f ≤ 2 ^ L) :
      IsUtri (intervalProduct letter x e f hef hf) :=
    isUtri_linProd (fun a => (hL a).toIsUtri) _ _
  calc
    _ ≤ switchingBound (intervalProduct letter x a c (hab.trans hbc) (hcd.trans hd))
        0 (Fin.last (k + 3)) 1 ⟨k + 2, by omega⟩ := by
      rw [intervalProduct_split letter x a b c hab hbc]
      exact pure_linProd_switchingBound_tmul_left hL _ (hu a b hab (hbc.trans (hcd.trans hd)))
        (Fin.le_last _)
    _ ≤ _ := by
      rw [intervalProduct_split letter x a c d (hab.trans hbc) hcd]
      exact pure_linProd_switchingBound_tmul_right hL _ (hu c d hcd hd) (Fin.zero_le _)

/-- Each actual represented source block is strictly saturated because it
contains its intrinsic minimal saturated hull, including the final tail block. -/
theorem block_saturated {letter : σ → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → σ) (h : 0 < hullCount (Saturated letter x τ))
    {i : ℕ} (hi : i < hullCount (Saturated letter x τ)) :
    (τ : Trop) < switchingBound (block letter x (Saturated letter x τ) h i)
      0 (Fin.last (k + 3)) 1 ⟨k + 2, by omega⟩ := by
  let S := Saturated letter x τ
  let u := physicalHull S h i
  have hs := (physicalHull_minimal S h i).1
  change (τ : Trop) < switchingBound (u.product letter x) _ _ _ _ at hs
  have he : u.product letter x = intervalProduct letter x u.lo u.hi
      u.lo_lt_hi.le u.hi_le_length := by
    rw [product_eq_linProd_localAddress]
    unfold intervalProduct
    have hlen : u.hi - u.lo = 2 ^ u.height := by
      simp only [DyadicNode.hi, DyadicNode.lo, Nat.add_mul, one_mul]
      exact Nat.add_sub_cancel_left _ _
    change linProd letter (2 ^ u.height) (intervalWord x u.lo (2 ^ u.height)
      (by have := u.hi_le_length; have := u.lo_lt_hi; omega)) = _
    exact linProd_intervalWord_congr letter x rfl hlen.symm
  rw [he] at hs
  exact hs.trans_le (interval_switching_mono hL x (source_le_hull S h hi)
    u.lo_lt_hi.le (hull_hi_le_sourceCut S h i) (sourceCut_le S h (i + 1)))

/-- Relabelling a word before multiplication is identical to composing its
letter map; this is an exact ordered-product identity. -/
theorem linProd_comp {A B : Type} (M : A → TMat k) (f : B → A)
    (n : ℕ) (y : Fin n → B) :
    linProd (M ∘ f) n y = linProd M n (f ∘ y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [linProd, Function.comp_apply]
    rw [ih]
    rfl

/-- The strict whole-word top threshold is exactly the vertex/neighbor OR of
the complete original source-block family. All source blocks and their strict
saturation are derived from the original intrinsic hulls. -/
theorem whole_gt_iff_neighbor {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (x : Fin (2 ^ L) → σ)
    (h : 0 < hullCount (Saturated letter x τ)) :
    (τ : Trop) < linProd letter (2 ^ L) x 0 (Fin.last (k + 3)) ↔
    (∃ a : Fin (hullCount (Saturated letter x τ)),
      (τ : Trop) < block letter x (Saturated letter x τ) h a 0 (Fin.last (k + 3))) ∨
    (∃ a b : Fin (hullCount (Saturated letter x τ)), ∃ t,
      a.val + 1 = b.val ∧ 0 < t ∧ t < Fin.last (k + 3) ∧
      (τ : Trop) < block letter x (Saturated letter x τ) h a 0 t +
        block letter x (Saturated letter x τ) h b t (Fin.last (k + 3))) := by
  let S := Saturated letter x τ
  let len : Fin (hullCount S) → ℕ := fun a => sourceCut S h (a + 1) - sourceCut S h a
  let word (a : Fin (hullCount S)) : Fin (len a) → σ :=
    intervalWord x (sourceCut S h a) (len a) (by
      have := sourceCut_step S h a
      have := sourceCut_le S h (a + 1)
      dsimp [len]
      omega)
  have hh := Deletion.pure_blocks_gt_iff_neighbor hL len word τ
    (fun a => block_saturated hL τ x h a.isLt)
  change (τ : Trop) < linProd ((block letter x S h) ∘ Fin.val)
    (hullCount S) id 0 (Fin.last (k + 3)) ↔ _ at hh
  rw [linProd_comp] at hh
  change (τ : Trop) < linProd (block letter x S h) (hullCount S)
    (fun i => i.val) 0 (Fin.last (k + 3)) ↔ _ at hh
  rw [blocks_whole] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
/-- Every genuine paid descriptor decodes to the capped matrix of its actual
source block. The final descriptor uses the retained true last hull. -/
theorem output_matrix {letter : σ → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → σ) (h : 0 < hullCount (Saturated letter x τ))
    (q : DyadicNode L) (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q)
    {i : ℕ} (hi : i < hullCount (Saturated letter x τ)) :
    PaidTermination.matrix (PaidAllDescriptorPayload.output letter τ q
      (PaidPrimaryHistory.descriptor (Saturated letter x τ) h i) x) =
      some (CappedProduct.cap τ (block letter x (Saturated letter x τ) h i)) := by
  let S := Saturated letter x τ
  have ha : sourceCut S h i = PaidBlockValidation.cut (PaidValidationMass.predecessor S h i) :=
    (PaidValidationMass.predecessor_cut S h hi).symm
  by_cases hn : i < hullCount S - 1
  · have hb : sourceCut S h (i + 1) = (physicalHull S h i).hi := by
      simp [sourceCut, physicalBoundary, hn, source]
    have hz := PaidTermination.nonfinal_correct hL τ q x h hn
    dsimp only at hz
    rw [CappedProduct.cappedLinProd_eq_cap (fun a => (hL a).toIsUtri)] at hz
    dsimp [S] at ha hb
    rw [hz]
    apply congrArg some
    apply congrArg (CappedProduct.cap τ)
    apply linProd_intervalWord_congr letter x ha.symm
    simp only [ha, hb]
  · have he : i = hullCount S - 1 := by change i < hullCount S at hi; omega
    subst i
    have hb : sourceCut S h (hullCount S - 1 + 1) = 2 ^ L := by
      simp [sourceCut, physicalBoundary, source]
    have hz := PaidTermination.final_correct hL τ x h q hq
    dsimp only at hz
    rw [CappedProduct.cappedLinProd_eq_cap (fun a => (hL a).toIsUtri)] at hz
    dsimp [S] at ha hb
    rw [hz]
    apply congrArg some
    apply congrArg (CappedProduct.cap τ)
    apply linProd_intervalWord_congr letter x ha.symm
    dsimp [S] at *
    omega

/-- The complete original path of actual paid descriptor outputs detects
exactly the whole-word strict threshold. Retaining the true last hull is the
only additional context hypothesis; block products and saturation are proved. -/
theorem whole_gt_iff_paid_path {letter : σ → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → σ) (h : 0 < hullCount (Saturated letter x τ))
    (q : DyadicNode L) (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q) :
    let out := fun i => PaidAllDescriptorPayload.output letter τ q
      (PaidPrimaryHistory.descriptor (Saturated letter x τ) h i) x
    (τ : Trop) < linProd letter (2 ^ L) x 0 3 ↔
      NeighborPotential.pathFlag 0 (hullCount (Saturated letter x τ))
        (fun i => PaidTermination.vertex τ (out i))
        (fun i => PaidTermination.edge τ (out i) (out (i + 1))) := by
  dsimp only
  let S := Saturated letter x τ
  let out := fun i => PaidAllDescriptorPayload.output letter τ q
    (PaidPrimaryHistory.descriptor S h i) x
  let len := fun i => sourceCut S h (i + 1) - sourceCut S h i
  let word (i : ℕ) : Fin (len i) → σ :=
    intervalWord x (sourceCut S h i) (len i) (by
      have := sourceCut_step S h i
      have := sourceCut_le S h (i + 1)
      dsimp [len]
      omega)
  have hz (i : ℕ) (hi : i < hullCount S) :
      PaidTermination.matrix (out i) =
        some (CappedProduct.cappedLinProd τ letter (len i) (word i)) := by
    rw [CappedProduct.cappedLinProd_eq_cap (fun a => (hL a).toIsUtri)]
    exact output_matrix hL τ x h q hq hi
  have hv (i : ℕ) (hi : i < hullCount S) :
      PaidTermination.vertex τ (out i) ↔ (τ : Trop) < block letter x S h i 0 3 :=
    PaidTermination.vertex_correct (fun a => (hL a).toIsUtri) (hz i hi)
  have he (i j : ℕ) (hi : i < hullCount S) (hj : j < hullCount S) :
      PaidTermination.edge τ (out i) (out j) ↔ ∃ t : Fin 4, 0 < t ∧ t < 3 ∧
        (τ : Trop) < block letter x S h i 0 t + block letter x S h j t 3 :=
    PaidTermination.edge_correct (fun a => (hL a).toIsUtri) (hz i hi) (hz j hj)
  have hh := whole_gt_iff_neighbor hL τ x h
  change (τ : Trop) < linProd letter (2 ^ L) x 0 3 ↔ _ at hh
  rw [hh]
  dsimp [S] at *
  constructor
  · rintro (⟨a, ha⟩ | ⟨a, b, t, hab, ht0, ht3, ht⟩)
    · exact Or.inl ⟨a, Nat.zero_le _, a.isLt, (hv a a.isLt).mpr ha⟩
    · have hb : (b : ℕ) = a.val + 1 := hab.symm
      have hnext : a.val + 1 < hullCount S := by dsimp [S]; omega
      exact Or.inr ⟨a, Nat.zero_le _, hnext,
        (he a (a + 1) a.isLt hnext).mpr ⟨t, ht0, ht3, by
          change (τ : Trop) < block letter x (Saturated letter x τ) h a 0 t +
            block letter x (Saturated letter x τ) h b t 3 at ht
          simpa only [hb] using ht⟩⟩
  · rintro (⟨i, _, hi, hv'⟩ | ⟨i, _, hi, he'⟩)
    · exact Or.inl ⟨⟨i, hi⟩, (hv i hi).mp hv'⟩
    · obtain ⟨t, ht0, ht3, ht⟩ := (he i (i + 1) (by omega) hi).mp he'
      exact Or.inr ⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, t, rfl, ht0, ht3, ht⟩

/-- The paid vertex/neighbor OR on the full original physical host is exactly
the strict whole-word top threshold. Physical endpoints use the unchanged
intrinsic hull family and the original padded length. -/
theorem whole_gt_iff_paid_physicalPath {letter : σ → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (x : Fin (2 ^ L) → σ)
    (h : 0 < hullCount (Saturated letter x τ)) (q : DyadicNode L)
    (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q) :
    let out := fun i => PaidAllDescriptorPayload.output letter τ q
      (PaidPrimaryHistory.descriptor (Saturated letter x τ) h i) x
    (τ : Trop) < linProd letter (2 ^ L) x 0 3 ↔
      NeighborLocalAlgorithm.physicalPath
        (physicalIntegralCuts h (not_saturated_leaf hL x τ)) (0, 2 ^ L)
        (fun i => PaidTermination.vertex τ (out i))
        (fun i => PaidTermination.edge τ (out i) (out (i + 1))) := by
  dsimp only
  have hp := whole_gt_iff_paid_path hL τ x h q hq
  dsimp only at hp
  rw [hp]
  have hh := NeighborLocalAlgorithm.physicalPath_cuts
    (physicalIntegralCuts h (not_saturated_leaf hL x τ))
    (a := 0) (b := hullCount (Saturated letter x τ)) (by omega) (by omega)
    (fun i => PaidTermination.vertex τ (PaidAllDescriptorPayload.output letter τ q
      (PaidPrimaryHistory.descriptor (Saturated letter x τ) h i) x))
    (fun i => PaidTermination.edge τ (PaidAllDescriptorPayload.output letter τ q
      (PaidPrimaryHistory.descriptor (Saturated letter x τ) h i) x)
      (PaidAllDescriptorPayload.output letter τ q
      (PaidPrimaryHistory.descriptor (Saturated letter x τ) h (i + 1)) x))
  simpa only [physicalIntegralCuts, naturalLogicalCut_zero, naturalLogicalCut_last] using hh.symm

end MonoidProduct.DyadicNode.PaidRootThreshold
