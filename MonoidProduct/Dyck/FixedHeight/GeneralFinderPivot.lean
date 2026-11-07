import MonoidProduct.Dyck.FixedHeight.GeneralFinderSuccessor
import MonoidProduct.Dyck.FixedHeight.GeneralEligibleNative
import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderProcedure

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Authenticating a public start by a capped native physical search -/
namespace MonoidProduct.FixedHeight.GeneralFinder
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.ColoredInversion
attribute [local instance] Classical.propDecidable

/-- The actual physical window searched by an anchored event check. -/
def pivotWindow (J : Window) (W : ℕ) {n : ℕ} (i : Fin n) : Window :=
  ⟨i.val, min J.hi (i.val+W)⟩

/-- Public filtering rejects every measured hull that does not start at the
requested coordinate or extend within the public capped host. -/
noncomputable def authenticate {n : ℕ} (J : Window) (S : PublicMask) (W : ℕ) (i : Fin n) :
    Option (SourceHull n) → Option (SourceHull n)
  | none => none
  | some e => if e.1 = i ∧ e.event.Within (pivotWindow J W i) ∧
      e.event.start ≤ e.event.finish ∧ i.val ∈ eligible J S.starts then some e else none

/-- An actual native pivot searches physical coordinates rather than event ranks. -/
noncomputable def pivot {q n : ℕ} (F : NativeBlockFamily q) (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (i : Fin n) :
    Preparation (Fin n) LazyLetter (Option (SourceHull n)) :=
  if i.val ∈ eligible J S.starts then
    (generalEventSearch F (pivotWindow J W i) ((Nat.min_le_left _ _).trans hhi) t).relabel
      (authenticate J S W i)
  else Preparation.pure none

/-- The canonical output of the same capped physical pivot. -/
noncomputable def pivotSpec (q : ℕ) {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (i : Fin n) (x : Word n) : Option (SourceHull n) :=
  if i.val ∈ eligible J S.starts then
    authenticate J S W i
      (generalEventSearchSpec q (pivotWindow J W i) ((Nat.min_le_left _ _).trans hhi) x)
  else none

/-- Every pivot, even off its promise, has its canonical measured output. -/
theorem pivot_correct {q n : ℕ} (F : NativeBlockFamily q) (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (i : Fin n) (x : Word n) :
    1-5*(1/8:ℝ)^(t+3) ≤ (pivot F J S hhi W t i).prob x (pivotSpec q J S hhi W i x) := by
  unfold pivot pivotSpec
  split_ifs
  · exact (generalEventSearch_correct F _ _ t x).trans (relabel_prob_ge _ _ x _)
  · simp only [Preparation.pure_prob, ite_true]
    have : 0 ≤ (1/8:ℝ)^(t+3) := by positivity
    linarith

/-- Anchored search length is bounded by both public physical caps. -/
theorem pivotWindow_length {n : ℕ} {J : Window} {S : PublicMask} {W : ℕ} {i : Fin n}
    (hi : i.val ∈ eligible J S.starts) : (pivotWindow J W i).length ≤ min J.length W := by
  have hiJ := (mem_eligible.mp hi).2
  dsimp [pivotWindow, Window.length]
  omega

/-- The public all-input native-query bound is linear in the lower product coefficient. -/
theorem pivot_cost {q n : ℕ} (F : NativeBlockFamily q) (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (i : Fin n) (x : Word n) :
    (pivot F J S hhi W t i).cost x ≤
      generalEventSearchConstant F*(t+16)*Real.sqrt ((min J.length W : ℕ):ℝ) := by
  unfold pivot
  split_ifs with hi
  · change (generalEventSearch F _ _ t).cost x ≤ _
    apply (generalEventSearch_cost F _ _ t x).trans
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast pivotWindow_length hi))
    positivity [generalEventSearchConstant_pos F]
  · change (0:ℝ) ≤ _
    positivity [generalEventSearchConstant_pos F]

/-- Keep either the least or greatest physical start among the present hulls. -/
def chooseHull {n : ℕ} (right : Bool) :
    Option (SourceHull n) → Option (SourceHull n) → Option (SourceHull n)
  | none, b => b
  | a, none => a
  | some a, some b => if (if right then b.1.val ≤ a.1.val else a.1.val ≤ b.1.val)
      then some a else some b

/-- A finite measured candidate list, always checking all present candidates. -/
noncomputable def scan {q n : ℕ} (F : NativeBlockFamily q) (right : Bool)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ) :
    List (Fin n) → Preparation (Fin n) LazyLetter (Option (SourceHull n))
  | [] => Preparation.pure none
  | i::xs => (pivot F J S hhi W t i).bind fun a =>
      (scan F right J S hhi W t xs).relabel (chooseHull right a)

/-- Canonical scan in the same publicly enumerated address order. -/
noncomputable def scanSpec (q : ℕ) {n : ℕ} (right : Bool)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W : ℕ) (x : Word n) :
    List (Fin n) → Option (SourceHull n)
  | [] => none
  | i::xs => chooseHull right (pivotSpec q J S hhi W i x)
      (scanSpec q right J S hhi W x xs)

/-- The candidate scan sums only the public number of geometric pivot errors. -/
theorem scan_correct {q n : ℕ} (F : NativeBlockFamily q) (right : Bool)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ)
    (xs : List (Fin n)) (x : Word n) :
    1-xs.length*(5*(1/8:ℝ)^(t+3)) ≤ (scan F right J S hhi W t xs).prob x
      (scanSpec q right J S hhi W x xs) := by
  induction xs with
  | nil => simp [scan, scanSpec, Preparation.pure_prob]
  | cons i xs ih =>
    have h := bind_correct_of_label (pivot F J S hhi W t i)
      (fun a => (scan F right J S hhi W t xs).relabel (chooseHull right a))
      x (pivotSpec q J S hhi W i x) _ (by positivity)
      (pivot_correct F J S hhi W t i x) (ih.trans (relabel_prob_ge _ _ x _))
    change _ ≤ ((pivot F J S hhi W t i).bind _).prob x _
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    dsimp only [scanSpec]
    linarith

/-- Finite all-input scan cost, independent of any correctness promise. -/
theorem scan_cost {q n : ℕ} (F : NativeBlockFamily q) (right : Bool)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ)
    (xs : List (Fin n)) (x : Word n) :
    (scan F right J S hhi W t xs).cost x ≤
      xs.length*(generalEventSearchConstant F*(t+16)*Real.sqrt ((min J.length W:ℕ):ℝ)) := by
  induction xs with
  | nil => simp [scan, Preparation.pure]
  | cons i xs ih =>
    have h := bind_cost_le (pivot F J S hhi W t i)
      (fun a => (scan F right J S hhi W t xs).relabel (chooseHull right a))
      x (pivot_cost F J S hhi W t i x) (fun _ => ih)
    change _ ≤ _ at h
    change ((pivot F J S hhi W t i).bind _).cost x ≤ _
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end MonoidProduct.FixedHeight.GeneralFinder
