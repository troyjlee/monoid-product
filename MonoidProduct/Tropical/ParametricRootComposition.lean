import MonoidProduct.Tropical.ParametricRootCases
import MonoidProduct.Tropical.ParametricRootThreshold
import MonoidProduct.Tropical.ParametricShortBase
import MonoidProduct.Tropical.ExactHistoryFiniteRange

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Exact paid-root fibers and conditional composition of their physical-path recursion. -/
namespace MonoidProduct.Tropical.LocalQuery.ParametricRootComposition
open QuantumQueryComplexity DyadicNode CappedProduct ExactHistory ParametricRootCases
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L k : ℕ} {H : WidthParametricPayload.SmallerOutput S k}
  (D : WidthParametricPayload.PathReadout H) {letter : S → TMat (k + 4)}

/-- The whole original word's strict arbitrary-width threshold. -/
noncomputable def threshold (letter : S → TMat (k + 4)) (τ : ℝ)
    (x : Fin (2 ^ L) → S) : Bool := by
  classical
  exact decide ((τ : Trop) < linProd letter (2 ^ L) x 0 (Fin.last (k + 3)))

/-- Finite-image root labels retain discovery, payload and terminal table exactly. -/
abbrev Label (read : X → Fin (2 ^ L) → S) (τ : ℝ) :=
  FiniteRange.Label (fun x => prepareWithSolution D letter τ (read x))

/-- Exact reaching fiber of a literal paid root label. -/
abbrev Fiber (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (a : Label D (letter := letter) read τ) :=
  {x : X // FiniteRange.encode (fun x => prepareWithSolution D letter τ (read x)) x = a}

/-- Decoding a fiber never changes the original input or its query positions. -/
theorem fiber_eq (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (a : Label D (letter := letter) read τ) (x : Fiber D read τ a) :
    prepareWithSolution D letter τ (read x.val) = a.val :=
  congrArg Subtype.val x.property

/-- An unsolved root fiber has a genuinely positive intrinsic hull count. -/
theorem positive (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (a : Label D (letter := letter) read τ) (hn : a.val.2 = none)
    (x : Fiber D read τ a) : 0 < hullCount (Saturated letter (read x.val) τ) := by
  have he := (congrArg Prod.snd (fiber_eq D read τ a x)).trans hn
  obtain ⟨u, v, _, hu, _, _⟩ := unsolved_multiple D hL τ (read x.val) he
  exact hullCount_pos_of_marked hu.1

/-- Unsolved labels contain a last hull; the absent-label branch is impossible. -/
theorem label_some (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (a : Label D (letter := letter) read τ) (hn : a.val.2 = none) :
    ∃ q, a.val.1.1 = some q := by
  obtain ⟨x, hx⟩ := a.property
  have he := (congrArg Prod.snd hx).trans hn
  obtain ⟨u, v, hu, _, _, _⟩ := unsolved_multiple D hL τ (read x) he
  exact ⟨u, (congrArg (fun p => p.1.1) hx).symm.trans hu⟩

/-- Every input reaching a nonempty root label has that same true last hull. -/
theorem last (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (a : Label D (letter := letter) read τ) (q : DyadicNode L)
    (hq : a.val.1.1 = some q) (x : Fiber D read τ a) :
    WindowHullSearch.Last (Saturated letter (read x.val) τ) 0 (2 ^ L) q := by
  apply PaidRightContext.discover_sound hL τ (read x.val)
  exact (congrArg (fun p => p.1.1) (fiber_eq D read τ a x)).trans hq

/-- A retained solved table determines the threshold without another query. -/
theorem solved_threshold (hL : ∀ s, IsPure (letter s)) (τ : ℝ)
    (x : Fin (2 ^ L) → S) (R : RetainedTable (k + 2) (2 ^ L - 0))
    (hR : solved (H := H) (prepare D letter τ x).2 = some R) :
    threshold letter τ x = decide ((τ : Trop) < R.matrix 0 (Fin.last (k + 3))) := by
  classical
  have hv := (solved_valid D hL τ x R hR).1
  apply Bool.eq_iff_iff.mpr
  simp only [threshold, decide_eq_true_eq, hv]
  have ht := cappedLinProd_top_gt_iff (fun s => (hL s).toIsUtri) τ
    (2 ^ L - 0) (intervalWord x 0 (2 ^ L - 0) (by simp))
  change (τ : Trop) < cappedLinProd τ letter _ _ 0 (Fin.last (k + 3)) ↔ _ at ht
  rw [ht]
  simp only [Nat.sub_zero]
  have hw : intervalWord x 0 (2 ^ L) (by simp) = x := by
    funext i
    simp [MonoidProduct.intervalWord]
  rw [hw]

open Classical in
/-- Solved exact fibers have constant threshold, including zero and single hulls. -/
theorem solved_profile (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (a : Label D (letter := letter) read τ) (hn : a.val.2 ≠ none) :
    HasProfile (fun x : Fiber D read τ a => read x.val)
      (fun x => threshold letter τ (read x.val)) (fun _ => 0) := by
  classical
  obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.mp hn
  apply HasProfile.const
  intro x y
  have hx := (congrArg Prod.snd (fiber_eq D read τ a x)).trans hR
  have hy := (congrArg Prod.snd (fiber_eq D read τ a y)).trans hR
  exact (solved_threshold D hL τ (read x.val) R hx).trans
    (solved_threshold D hL τ (read y.val) R hy).symm

/-- On an unsolved exact fiber the physical-path root target equals the original
threshold. Positivity and the last-hull promise come from the paid label itself. -/
theorem target_eq (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (a : Label D (letter := letter) read τ) (hn : a.val.2 = none)
    (q : DyadicNode L) (hq : a.val.1.1 = some q) (x : Fiber D read τ a) :
    ParametricShortBase.target H hL (fun x : Fiber D read τ a => read x.val) τ
      (positive D hL read τ a hn) q (0, 2 ^ L) x = threshold letter τ (read x.val) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [ParametricShortBase.target, threshold, decide_eq_true_eq]
  exact (ParametricRootThreshold.whole_gt_iff_paid_physicalPath H hL τ (read x.val)
    (positive D hL read τ a hn x) q (last D hL read τ a q hq x)).symm

open Classical in
/-- Compose the actual paid root with recursive profiles only on its unsolved
exact fibers. Solved fibers cost zero. The full root transcript remains until
one final output mask, so the resulting load is twice preparation plus recursion.
This theorem is conditional on the smaller promised physical-path instances,
not an unconditional arbitrary-width bound. -/
theorem threshold_profile (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (d : X → ℝ) (hd : ∀ x, 0 ≤ d x)
    (rec : ∀ (a : Label D (letter := letter) read τ) (hn : a.val.2 = none)
      (q : DyadicNode L) (_hq : a.val.1.1 = some q),
      HasProfile (fun x : Fiber D read τ a => read x.val)
        (ParametricShortBase.target H hL (fun x : Fiber D read τ a => read x.val) τ
          (positive D hL read τ a hn) q (0, 2 ^ L)) (fun x => d x.val)) :
    HasProfile read (fun x => threshold letter τ (read x))
      (fun x => 2 * (164 * H.coefficient *
        Real.sqrt ((2 ^ L : ℕ) : ℝ) + d x)) := by
  classical
  let f := fun x => prepareWithSolution D letter τ (read x)
  have hp := (supported_prepareWithSolution D hL read τ).hasProfile
  have he : HasProfile read (FiniteRange.encode f)
      (fun _ => 164 * H.coefficient * Real.sqrt ((2 ^ L : ℕ) : ℝ)) :=
    hp.ofKer (fun x y => (FiniteRange.encode_eq_iff f x y).symm)
  have hh := he.descriptorCompose (g := fun x => threshold letter τ (read x))
    (d := d) (fun a => by
      by_cases hn : a.val.2 = none
      · obtain ⟨q, hq⟩ := label_some D hL read τ a hn
        exact (rec a hn q hq).ofKer (fun x y => by
          rw [target_eq D hL read τ a hn q hq x, target_eq D hL read τ a hn q hq y])
      · exact (solved_profile D hL read τ a hn).mono (fun x => hd x.val))
  exact hh.output _ (fun _ _ heq => congrArg Prod.snd heq)

open Classical in
/-- A uniform square-root envelope on the exact unsolved root fibers yields a
bounded-error native-query bound. The extraction constant is cardinality-free;
this corollary retains the recursive-fiber hypothesis explicitly. -/
theorem threshold_qQueryOn (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (C : ℝ) (hC : 0 ≤ C)
    (rec : ∀ (a : Label D (letter := letter) read τ) (hn : a.val.2 = none)
      (q : DyadicNode L) (_hq : a.val.1.1 = some q),
      HasProfile (fun x : Fiber D read τ a => read x.val)
        (ParametricShortBase.target H hL (fun x : Fiber D read τ a => read x.val) τ
          (positive D hL read τ a hn) q (0, 2 ^ L))
        (fun _ => C * Real.sqrt ((2 ^ L : ℕ) : ℝ))) :
    (qQueryOn read (fun x => threshold letter τ (read x)) (1 / 3) : ℝ) ≤
      uniformExtractionConstant * (1 +
        2 * (164 * H.coefficient + C) * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  have hp := threshold_profile D hL read τ
    (fun _ => C * Real.sqrt ((2 ^ L : ℕ) : ℝ)) (fun _ => by positivity) rec
  apply qQueryOn_third_le_of_hasDualOn_uniform
    (hp.hasDualOn (fun _ => le_of_eq (by ring)))
  have hK := H.nonneg
  positivity

end MonoidProduct.Tropical.LocalQuery.ParametricRootComposition
