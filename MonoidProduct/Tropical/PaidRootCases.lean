import MonoidProduct.Tropical.PaidContextTables

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Paid root preparation and exact zero/single/multiple-hull terminal cases. -/
namespace MonoidProduct.Tropical.LocalQuery.PaidRootCases
open QuantumQueryComplexity DyadicNode PaidCanonical PaidCanonical.Context
open CappedProduct Tropical.ExactHistory
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L : ℕ}

/-- A full-word candidate includes its paid prefix and context transcripts. -/
abbrev SingleRecord (L : ℕ) :=
  (PaidCanonical.Context.Record L ×
    Option ((PaidCanonical.Context.Record L × PaidCanonical.Context.Record L) × Option (TMat 4))) ×
    RetainedTable 2 (2 ^ L - 0)

/-- The no-hull record or the last-hull candidate, with literal paid records. -/
abbrev RootRecord (L : ℕ) :=
  (PaidCanonical.Context.Record L × RetainedTable 2 (2 ^ L - 0)) ⊕ Option (SingleRecord L)

/-- A fixed retained label selects either a full original gap table or the
whole-word last-hull candidate; no label validity is assumed by this function. -/
noncomputable def payload (letter : S → TMat 4) (τ : ℝ)
    (q : Option (DyadicNode L)) (x : Fin (2 ^ L) → S) : RootRecord L :=
  match q with
  | none => Sum.inl (gapWithTable letter τ 0 (2 ^ L) (Nat.zero_le _) le_rfl x)
  | some u => Sum.inr (singleOutput letter τ (some u) x)

/-- Root preparation retains actual discovery, then pays its selected records. -/
noncomputable def prepare (letter : S → TMat 4) (τ : ℝ) (x : Fin (2 ^ L) → S) :=
  (PaidRightContext.discover letter τ x,
    payload letter τ (PaidRightContext.discover letter τ x) x)

open Classical in
/-- Both branches have actual supported factors of cost at most `36 K₃ sqrt(N)`;
the no-hull branch uses the canonical gap construction, not a supplied oracle. -/
theorem supported_payload {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (q : Option (DyadicNode L)) :
    HasSupportedDual read (fun x => payload letter τ q (read x)) Set.univ
      (36 * WidthThree.fullDualConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  cases q with
  | none =>
    have hg := (supported_gapWithTable hL read τ 0 (2 ^ L)
      (Nat.zero_le _) le_rfl).support_mono (Set.subset_univ _)
    have hh := hg.ofKer (g := fun x => payload letter τ none (read x))
      (fun x y => by simp only [payload, Sum.inl.injEq])
    apply hh.cost_mono
    simp only [Nat.sub_zero]
    have hK := WidthThree.fullDualConstant_nonneg
    have hs := Real.sqrt_nonneg (((2 ^ L : ℕ) : ℝ))
    nlinarith
  | some u =>
    exact (supported_singleOutput hL read τ (some u)).ofKer
      (fun x y => by simp only [payload, Sum.inr.injEq])

open Classical in
/-- Total root preparation costs `(32 K₄ + 36 K₃) sqrt(N)`, including discovery
on the original input and the selected payload on its exact reaching fiber. -/
theorem supported_prepare {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) :
    HasSupportedProfile read (fun x => prepare letter τ (read x))
      (fun _ => Set.univ)
      (fun _ => (32 * widthFourSaturationConstant + 36 * WidthThree.fullDualConstant) *
        Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  have hf := PaidRightContext.supported_discover hL read τ
  have hh := hf.descriptorCompose
    (g := fun x => payload letter τ (PaidRightContext.discover letter τ (read x)) (read x))
    (t := fun _ => Set.univ)
    (d := fun _ => 36 * WidthThree.fullDualConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ))
    (fun q => ((supported_payload hL
      (fiberRead read (fun x => PaidRightContext.discover letter τ (read x)) q)
        τ q).supportedProfile).ofKer
        (fun z w => by simp only [z.property, w.property]; rfl))
  exact hh.mono (fun _ => le_of_eq (by ring)) (fun _ => Set.subset_univ _)

/-- Exact prefix acceptance detects whether the discovered last hull is the
unique intrinsic hull. The test reads already retained validation records. -/
theorem prefix_accepted_iff_unique {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (x : Fin (2 ^ L) → S)
    {u : DyadicNode L} (hu : PaidRightContext.discover letter τ x = some u) :
    (gap letter τ 0 u.lo x).2 ≠ none ↔
      ∀ v, MinimalSaturated letter x τ v → v = u := by
  have hl := PaidRightContext.discover_sound hL τ x hu
  constructor
  · intro ha v hv
    by_contra hne
    have hd := minimalSaturated_disjoint hv hl.1 hne
    have hh := hl.2.2 v hv
      ((positions_subset_window_iff v _ _).mpr ⟨Nat.zero_le _, v.hi_le_length⟩)
    have hb := WindowHullSearch.hi_le_lo_of_disjoint_of_hi_le hd hh
    exact ha ((validatedGap_eq_none hL τ 0 u.lo x).mpr
      ⟨v, hv, (positions_subset_window_iff v _ _).mpr ⟨Nat.zero_le _, hb⟩⟩)
  · intro hs ha
    obtain ⟨v, hv, hp⟩ := (validatedGap_eq_none hL τ 0 u.lo x).mp ha
    have he := hs v hv
    subst v
    have hb := (positions_subset_window_iff u _ _).mp hp
    have hn := u.lo_lt_hi
    omega

/-- A returned solved table is selected solely from paid acceptance flags.
Rejected multi-hull candidates are not promoted to certified tables. -/
noncomputable def solved (r : RootRecord L) : Option (RetainedTable 2 (2 ^ L - 0)) := by
  classical
  exact match r with
  | Sum.inl p => if p.1.2 ≠ none then some p.2 else none
  | Sum.inr none => none
  | Sum.inr (some p) => if p.1.1.2 ≠ none then some p.2 else none

/-- When discovery finds no hull, the full original gap validator accepts. -/
theorem zero_accepted {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → S)
    (hn : PaidRightContext.discover letter τ x = none) :
    (gap letter τ 0 (2 ^ L) x).2 ≠ none := by
  intro he
  obtain ⟨v, hv, _⟩ := (validatedGap_eq_none hL τ 0 (2 ^ L) x).mp he
  exact ((PaidRightContext.discover_none_iff hL τ x).mp hn)
    (saturated_hereditary hL x τ (below_root v) hv.1)

/-- The zero-hull branch returns a complete valid original-word path table. -/
theorem zero_solved {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → S)
    (hn : PaidRightContext.discover letter τ x = none) :
    solved (prepare letter τ x).2 =
      some (gapTable letter τ 0 (2 ^ L) (Nat.zero_le _) le_rfl x) ∧
    (gapTable letter τ 0 (2 ^ L) (Nat.zero_le _) le_rfl x).Valid τ letter
      (intervalWord x 0 (2 ^ L - 0) (by simp)) := by
  have ha := zero_accepted hL τ x hn
  exact ⟨by simp [prepare, hn, payload, solved, gapWithTable, ha],
    gapTable_valid_of_accepted hL τ 0 (2 ^ L) (Nat.zero_le _) le_rfl x ha⟩

/-- Accepted last-hull preparation returns a valid full-word table, with no
external uniqueness promise: the paid prefix flag supplies the hypothesis. -/
theorem single_solved {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → S) {u : DyadicNode L}
    (hu : PaidRightContext.discover letter τ x = some u)
    (ha : (gap letter τ 0 u.lo x).2 ≠ none) :
    ∃ h : 0 < u.height,
      solved (prepare letter τ x).2 =
        some (finalTable letter τ 0 u h (Nat.zero_le _) x) ∧
      (finalTable letter τ 0 u h (Nat.zero_le _) x).Valid τ letter
        (intervalWord x 0 (2 ^ L - 0) (by simp)) := by
  obtain ⟨h, _, hv⟩ := singleContext_valid hL τ u x hu
    ((prefix_accepted_iff_unique hL τ x hu).mp ha)
  exact ⟨h, by simp [prepare, hu, payload, singleOutput, h, solved, finalWithTable, ha], hv⟩

/-- Every table actually returned by the total root preparation is valid on
the entire original word, including all its retained witness paths. -/
theorem solved_valid {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → S) (R : RetainedTable 2 (2 ^ L - 0))
    (hR : solved (prepare letter τ x).2 = some R) :
    R.Valid τ letter (intervalWord x 0 (2 ^ L - 0) (by simp)) := by
  cases he : PaidRightContext.discover letter τ x with
  | none =>
    obtain ⟨hr, hv⟩ := zero_solved hL τ x he
    rw [hr] at hR
    exact Option.some.inj hR ▸ hv
  | some u =>
    obtain ⟨_, h, _, _⟩ := (minimalSaturated_iff_children hL x τ u).mp
      (PaidRightContext.discover_sound hL τ x he).1
    by_cases ha : (gap letter τ 0 u.lo x).2 ≠ none
    · obtain ⟨h', hr, hv⟩ := single_solved hL τ x he ha
      rw [hr] at hR
      exact Option.some.inj hR ▸ hv
    · simp [prepare, he, payload, singleOutput, h, solved, finalWithTable, ha] at hR

/-- Unsolved preparation retains the true discovered last hull, and an actual
second minimal hull exists; no free input-dependent label is required. -/
theorem unsolved_multiple {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → S)
    (hn : solved (prepare letter τ x).2 = none) :
    ∃ u v, (prepare letter τ x).1 = some u ∧
      MinimalSaturated letter x τ u ∧ MinimalSaturated letter x τ v ∧ v ≠ u := by
  classical
  cases he : PaidRightContext.discover letter τ x with
  | none =>
    have hh := (zero_solved hL τ x he).1
    rw [hn] at hh
    contradiction
  | some u =>
    have ha : ¬ (gap letter τ 0 u.lo x).2 ≠ none := by
      intro ha
      obtain ⟨_, hh, _⟩ := single_solved hL τ x he ha
      rw [hn] at hh
      contradiction
    have hm := mt (prefix_accepted_iff_unique hL τ x he).mpr ha
    push Not at hm
    obtain ⟨v, hv, hne⟩ := hm
    exact ⟨u, v, he, (PaidRightContext.discover_sound hL τ x he).1, hv, hne⟩

/-- Multiple intrinsic hulls force the paid preparation to remain unsolved;
this is an exact branch classification, not merely a one-sided soundness fact. -/
theorem unsolved_iff_multiple {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → S) :
    solved (prepare letter τ x).2 = none ↔
      ∃ u v, MinimalSaturated letter x τ u ∧ MinimalSaturated letter x τ v ∧ u ≠ v := by
  classical
  constructor
  · intro hn
    obtain ⟨u, v, _, hu, hv, hne⟩ := unsolved_multiple hL τ x hn
    exact ⟨u, v, hu, hv, Ne.symm hne⟩
  · rintro ⟨u, v, hu, hv, hne⟩
    cases he : PaidRightContext.discover letter τ x with
    | none =>
      exact False.elim (((PaidRightContext.discover_none_iff hL τ x).mp he)
        (saturated_hereditary hL x τ (below_root u) hu.1))
    | some q =>
      have ha : ¬ (gap letter τ 0 q.lo x).2 ≠ none := by
        intro ha
        have hs := (prefix_accepted_iff_unique hL τ x he).mp ha
        exact hne ((hs u hu).trans (hs v hv).symm)
      obtain ⟨_, h, _, _⟩ := (minimalSaturated_iff_children hL x τ q).mp
        (PaidRightContext.discover_sound hL τ x he).1
      simp [prepare, he, payload, singleOutput, h, solved, finalWithTable, ha]

/-- On every literal root-output fiber, the retained nonempty label is the
true globally last hull required by subsequent block locators. -/
theorem retained_last {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (r : Option (DyadicNode L) × RootRecord L) (u : DyadicNode L)
    (hr : r.1 = some u) (x : {x : X // prepare letter τ (read x) = r}) :
    WindowHullSearch.Last (Saturated letter (read x.val) τ) 0 (2 ^ L) u := by
  apply PaidRightContext.discover_sound hL τ (read x.val)
  exact (congrArg Prod.fst x.property).trans hr

/-- The paid root label with its certified terminal readout retained literally. -/
noncomputable def prepareWithSolution (letter : S → TMat 4) (τ : ℝ)
    (x : Fin (2 ^ L) → S) :=
  (prepare letter τ x, solved (prepare letter τ x).2)

open Classical in
/-- Terminal classification and complete retained path tables add no clean
load to root preparation: the explicit width-three coefficient is `164`. -/
theorem supported_prepareWithSolution {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S) (τ : ℝ) :
    HasSupportedProfile read (fun x => prepareWithSolution letter τ (read x))
      (fun _ => Set.univ)
      (fun _ => 164 * WidthThree.fullDualConstant * Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  have hh := (supported_prepare hL read τ).ofKer
    (g := fun x => prepareWithSolution letter τ (read x)) (by
      intro x y
      constructor
      · intro he
        exact Prod.ext he (congrArg (fun p : Option (DyadicNode L) × RootRecord L => solved p.2) he)
      · exact fun he => congrArg Prod.fst he)
  apply hh.mono (fun _ => ?_) (fun _ => Set.Subset.refl _)
  rw [widthFourSaturationConstant]
  ring_nf
  exact le_rfl

end MonoidProduct.Tropical.LocalQuery.PaidRootCases
