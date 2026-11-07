import MonoidProduct.Dyck.FixedHeight.GeneralEventSearch
import MonoidProduct.Dyck.FixedHeight.GeneralEventSearchSpec

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional correctness of the actual first height-q hull finder -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- Authentication returns the true signed hull with certainty for its exact endpoints. -/
theorem generalEventReadHull_correct {n : ℕ} (e : SourceHull n) (x : Word n)
    (horder : e.1.val ≤ e.2.1.val) (hletter : x e.1 = some e.2.2) :
    (generalEventReadHull ⟨e.1.val,by omega⟩ ⟨e.2.1.val+1,by have := e.2.1.isLt; omega⟩).prob
      x (some e) = 1 := by
  classical
  have hh : e.1.val < e.2.1.val+1 := by omega
  simp only [generalEventReadHull, dif_pos hh]
  simp only [relabel_prob, M2.readPhysical_prob]
  have hi : (⟨e.1.val,by omega⟩ : Fin n) = e.1 := rfl
  have hj : (⟨e.2.1.val+1-1,by have := e.2.1.isLt; omega⟩ : Fin n) = e.2.1 := by
    apply Fin.ext; simp
  simp only [hi,hj,hletter]
  rw [Finset.sum_eq_single (some e.2.2)]
  · simp
  · intro a _ ha
    have hn : some e.2.2 ≠ a := Ne.symm ha
    simp [hn]
  · simp

/-- The suffix search followed by authentication has only the summable suffix error. -/
theorem generalEventFinish_correct {q : ℕ} (F : NativeBlockFamily q)
    {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ)
    (x : Word n) (e : SourceHull n) (he : FirstEventIn (M2.extendWord x) J q e.event) :
    1-2*(1/8:ℝ)^(depth+3) ≤
      (generalEventFinish F J hhi depth ⟨e.2.1.val+1,by have := e.2.1.isLt; omega⟩).prob x (some e) := by
  have ho := event_start_le_finish he.1
  have hlo := he.2.1.1
  have hhi' := he.2.1.2
  change e.1.val ≤ e.2.1.val at ho
  change J.lo ≤ e.1.val at hlo
  change e.2.1.val < J.hi at hhi'
  have hg : J.lo < e.2.1.val+1 ∧ e.2.1.val+1 ≤ J.hi := by omega
  rw [generalEventFinish,dif_pos hg]
  let a : Fin (n+1) := ⟨e.1.val,by have := e.1.isLt; omega⟩
  let b : Fin (n+1) := ⟨e.2.1.val+1,by have := e.2.1.isLt; omega⟩
  have hc : (1:DyckNF q) = physicalProduct q (M2.extendWord x) ⟨b.val,b.val⟩ :=
    (physicalProduct_empty _ _ _ le_rfl).symm
  have hs := generalEventCachedCore_suffix_correct F (b.val-J.lo) depth J.lo b.val hg.1
    (hg.2.trans hhi) 1 x b.val le_rfl hc a
    (fun t => he.general_suffix_threshold t) hlo (by dsimp [a,b]; omega) (by omega)
  have hr : 1-(0:ℝ) ≤ (generalEventReadHull a b).prob x (some e) := by
    rw [generalEventReadHull_correct e x ho (by simpa only [SourceHull.event,M2.extendWord_fin] using (event_endpoint_signs he.1).1)]
    norm_num
  have h := bind_correct_of_label (generalEventCached F true depth J.lo b.val hg.1
    (hg.2.trans hhi) 1) (fun a => generalEventReadHull a b) x a (some e) (by norm_num) hs hr
  simpa only [sub_zero] using h

/-- With a genuine event in the host, both cached searches return its canonical
first signed hull with length-independent geometric error. -/
theorem generalEventSearch_correct_some {q : ℕ} (F : NativeBlockFamily q)
    {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ)
    (x : Word n) (e : SourceHull n) (he : FirstEventIn (M2.extendWord x) J q e.event) :
    1-5*(1/8:ℝ)^(depth+3) ≤ (generalEventSearch F J hhi depth).prob x (some e) := by
  have ho := event_start_le_finish he.1
  have hlo := he.2.1.1
  have hhi' := he.2.1.2
  change e.1.val ≤ e.2.1.val at ho
  change J.lo ≤ e.1.val at hlo
  change e.2.1.val < J.hi at hhi'
  have hJ : J.lo < J.hi := by omega
  let b : Fin (n+1) := ⟨e.2.1.val+1,by have := e.2.1.isLt; omega⟩
  have hc : (1:DyckNF q) = physicalProduct q (M2.extendWord x) ⟨J.lo,J.lo⟩ :=
    (physicalProduct_empty _ _ _ le_rfl).symm
  have hp := generalEventCachedCore_prefix_correct F (J.hi-J.lo) depth J.lo J.hi hJ hhi
    1 x J.lo le_rfl hc b (fun t => he.general_prefix_threshold t) (by dsimp [b]; omega)
    (by dsimp [b]; omega) (by omega)
  have hs := generalEventFinish_correct F J hhi depth x e he
  have hboth := bind_correct_of_label (generalEventCached F false depth J.lo J.hi hJ hhi 1)
    (generalEventFinish F J hhi depth) x b (some e) (by positivity) hp hs
  have hz : physicalProduct q (M2.extendWord x) J = DyckNF.zero :=
    (physicalProduct_q_zero_iff_event q _ _).mpr ⟨e.event,he.1,he.2.1⟩
  let Q := fun p : DyckNF q => if p = DyckNF.zero then
    (generalEventCached F false depth J.lo J.hi hJ hhi 1).bind (generalEventFinish F J hhi depth)
    else Preparation.pure none
  have hcont : 1-4*(1/8:ℝ)^(depth+3) ≤ (Q DyckNF.zero).prob x (some e) := by
    simp only [Q,if_pos rfl]
    linarith
  have hraw := F.correct J hhi (depth+2) x
  rw [hz] at hraw
  have h := bind_correct_of_label (F.block J hhi (depth+2)) Q x DyckNF.zero
    (some e) (by positivity) hraw hcont
  rw [generalEventSearch,dif_pos hJ]
  change 1-5*(1/8:ℝ)^(depth+3) ≤ ((F.block J hhi (depth+2)).bind Q).prob x (some e)
  simp only [Nat.add_assoc] at h
  linarith

/-- The total specification, including NONE, is returned with uniform success on
all inputs. This is an unconditional native-block-based physical procedure. -/
theorem generalEventSearch_correct {q : ℕ} (F : NativeBlockFamily q)
    {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ)
    (x : Word n) : 1-5*(1/8:ℝ)^(depth+3) ≤
      (generalEventSearch F J hhi depth).prob x (generalEventSearchSpec q J hhi x) := by
  classical
  cases hs : generalEventSearchSpec q J hhi x with
  | some e => exact generalEventSearch_correct_some F J hhi depth x e (generalEventSearchSpec_some q J hhi x e hs)
  | none =>
    have hn := (generalEventSearchSpec_none q J hhi x).mp hs
    have hz : physicalProduct q (M2.extendWord x) J ≠ DyckNF.zero := by
      exact fun hz => hn ((physicalProduct_q_zero_iff_event q _ _).mp hz)
    rw [generalEventSearch]
    split
    next hJ =>
      let p := physicalProduct q (M2.extendWord x) J
      let Q := fun v : DyckNF q => if v = DyckNF.zero then
        (generalEventCached F false depth J.lo J.hi hJ hhi 1).bind (generalEventFinish F J hhi depth)
        else Preparation.pure none
      have hcont : 1-(0:ℝ) ≤ (Q p).prob x none := by simp [Q,p,hz,pure_prob]
      have h := bind_correct_of_label (F.block J hhi (depth+2)) Q x p none
        (by norm_num) (F.correct J hhi (depth+2) x) hcont
      change 1-5*(1/8:ℝ)^(depth+3) ≤ ((F.block J hhi (depth+2)).bind Q).prob x none
      simp only [Nat.add_assoc,sub_zero] at h
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth+3)
      linarith
    next hJ =>
      rw [pure_prob,if_pos rfl]
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth+3)
      linarith

end MonoidProduct.FixedHeight
