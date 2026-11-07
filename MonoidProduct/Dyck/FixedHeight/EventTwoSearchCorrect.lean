import MonoidProduct.Dyck.FixedHeight.EventTwoSearch

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional correctness of the actual first level-two hull finder -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- Authentication returns the true signed hull with certainty for its exact endpoints. -/
theorem eventTwoReadHull_correct {n : ℕ} (e : SourceHull n) (x : Word n)
    (horder : e.1.val ≤ e.2.1.val) (hletter : x e.1 = some e.2.2) :
    (eventTwoReadHull ⟨e.1.val,by omega⟩ ⟨e.2.1.val+1,by have := e.2.1.isLt; omega⟩).prob
      x (some e) = 1 := by
  classical
  have hh : e.1.val < e.2.1.val+1 := by omega
  simp only [eventTwoReadHull, dif_pos hh]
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
theorem eventTwoFinish_correct {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ)
    (x : Word n) (e : SourceHull n) (he : FirstEventIn (M2.extendWord x) J 2 e.event) :
    1-2*(1/8:ℝ)^(depth+3) ≤
      (eventTwoFinish J hhi depth ⟨e.2.1.val+1,by have := e.2.1.isLt; omega⟩).prob x (some e) := by
  have ho := event_start_le_finish he.1
  have hlo := he.2.1.1
  have hhi' := he.2.1.2
  change e.1.val ≤ e.2.1.val at ho
  change J.lo ≤ e.1.val at hlo
  change e.2.1.val < J.hi at hhi'
  have hg : J.lo < e.2.1.val+1 ∧ e.2.1.val+1 ≤ J.hi := by omega
  rw [eventTwoFinish,dif_pos hg]
  let a : Fin (n+1) := ⟨e.1.val,by have := e.1.isLt; omega⟩
  let b : Fin (n+1) := ⟨e.2.1.val+1,by have := e.2.1.isLt; omega⟩
  have hc : (1:DyckNF 2) = physicalProduct 2 (M2.extendWord x) ⟨b.val,b.val⟩ :=
    (physicalProduct_empty _ _ _ le_rfl).symm
  have hs := eventTwoCachedCore_suffix_correct (b.val-J.lo) depth J.lo b.val hg.1
    (hg.2.trans hhi) 1 x b.val le_rfl hc a
    (fun t => he.two_suffix_threshold t) hlo (by dsimp [a,b]; omega) (by omega)
  have hr : 1-(0:ℝ) ≤ (eventTwoReadHull a b).prob x (some e) := by
    rw [eventTwoReadHull_correct e x ho (by simpa only [SourceHull.event,M2.extendWord_fin] using (event_endpoint_signs he.1).1)]
    norm_num
  have h := bind_correct_of_label (eventTwoCached true depth J.lo b.val hg.1
    (hg.2.trans hhi) 1) (fun a => eventTwoReadHull a b) x a (some e) (by norm_num) hs hr
  simpa only [sub_zero] using h

/-- With a genuine event in the host, both cached searches return its canonical
first signed hull with length-independent geometric error. -/
theorem eventTwoSearch_correct_some {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ)
    (x : Word n) (e : SourceHull n) (he : FirstEventIn (M2.extendWord x) J 2 e.event) :
    1-5*(1/8:ℝ)^(depth+3) ≤ (eventTwoSearch J hhi depth).prob x (some e) := by
  have ho := event_start_le_finish he.1
  have hlo := he.2.1.1
  have hhi' := he.2.1.2
  change e.1.val ≤ e.2.1.val at ho
  change J.lo ≤ e.1.val at hlo
  change e.2.1.val < J.hi at hhi'
  have hJ : J.lo < J.hi := by omega
  let b : Fin (n+1) := ⟨e.2.1.val+1,by have := e.2.1.isLt; omega⟩
  have hc : (1:DyckNF 2) = physicalProduct 2 (M2.extendWord x) ⟨J.lo,J.lo⟩ :=
    (physicalProduct_empty _ _ _ le_rfl).symm
  have hp := eventTwoCachedCore_prefix_correct (J.hi-J.lo) depth J.lo J.hi hJ hhi
    1 x J.lo le_rfl hc b (fun t => he.two_prefix_threshold t) (by dsimp [b]; omega)
    (by dsimp [b]; omega) (by omega)
  have hs := eventTwoFinish_correct J hhi depth x e he
  have hboth := bind_correct_of_label (eventTwoCached false depth J.lo J.hi hJ hhi 1)
    (eventTwoFinish J hhi depth) x b (some e) (by positivity) hp hs
  have hz : physicalProduct 2 (M2.extendWord x) J = DyckNF.zero :=
    (physicalProduct_two_zero_iff_event _ _).mpr ⟨e.event,he.1,he.2.1⟩
  let Q := fun p : DyckNF 2 => if p = DyckNF.zero then
    (eventTwoCached false depth J.lo J.hi hJ hhi 1).bind (eventTwoFinish J hhi depth)
    else Preparation.pure none
  have hcont : 1-4*(1/8:ℝ)^(depth+3) ≤ (Q DyckNF.zero).prob x (some e) := by
    simp only [Q,if_pos rfl]
    linarith
  have hraw := eventTwoBlock_correct J hhi (depth+2) x
  rw [hz] at hraw
  have h := bind_correct_of_label (eventTwoBlock J hhi (depth+2)) Q x DyckNF.zero
    (some e) (by positivity) hraw hcont
  rw [eventTwoSearch,dif_pos hJ]
  change 1-5*(1/8:ℝ)^(depth+3) ≤ ((eventTwoBlock J hhi (depth+2)).bind Q).prob x (some e)
  simp only [Nat.add_assoc] at h
  linarith

/-- The total specification, including NONE, is returned with uniform success on
all inputs. This is an unconditional lower-M₂-based physical procedure. -/
theorem eventTwoSearch_correct {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ)
    (x : Word n) : 1-5*(1/8:ℝ)^(depth+3) ≤
      (eventTwoSearch J hhi depth).prob x (eventTwoSearchSpec J hhi x) := by
  classical
  cases hs : eventTwoSearchSpec J hhi x with
  | some e => exact eventTwoSearch_correct_some J hhi depth x e (eventTwoSearchSpec_some J hhi x e hs)
  | none =>
    have hn := (eventTwoSearchSpec_none J hhi x).mp hs
    have hz : physicalProduct 2 (M2.extendWord x) J ≠ DyckNF.zero := by
      exact fun hz => hn ((physicalProduct_two_zero_iff_event _ _).mp hz)
    rw [eventTwoSearch]
    split
    next hJ =>
      let p := physicalProduct 2 (M2.extendWord x) J
      let Q := fun v : DyckNF 2 => if v = DyckNF.zero then
        (eventTwoCached false depth J.lo J.hi hJ hhi 1).bind (eventTwoFinish J hhi depth)
        else Preparation.pure none
      have hcont : 1-(0:ℝ) ≤ (Q p).prob x none := by simp [Q,p,hz,pure_prob]
      have h := bind_correct_of_label (eventTwoBlock J hhi (depth+2)) Q x p none
        (by norm_num) (eventTwoBlock_correct J hhi (depth+2) x) hcont
      change 1-5*(1/8:ℝ)^(depth+3) ≤ ((eventTwoBlock J hhi (depth+2)).bind Q).prob x none
      simp only [Nat.add_assoc,sub_zero] at h
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth+3)
      linarith
    next hJ =>
      rw [pure_prob,if_pos rfl]
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (depth+3)
      linarith

end MonoidProduct.FixedHeight
