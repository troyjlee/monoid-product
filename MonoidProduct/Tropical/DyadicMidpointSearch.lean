import MonoidProduct.Tropical.DyadicSearchPrograms

set_option linter.style.header false

/-!
# Canonical capped midpoint searches in the original tree

The midpoint window is `(a,b]`: its exact integer test is
`2*a < lo+hi ∧ lo+hi ≤ 2*b`. Thus a midpoint on the left boundary is
excluded and one on the right boundary is included. No rounded midpoint
or reconstructed tree is used. The algorithm combines one whole-window
extremal search and the two capped endpoint-crossing searches; its final
comparison uses only public geometry of these at most three returned nodes.

Correctness requires `b-a ≤ R`. In particular this holds for the manuscript
cap `R=4*(b-a)`. Without this restriction, rejecting an oversized first whole
hull need not find the next eligible hull. All oracle tests are explicit
exact Boolean tests; no quantum saturation implementation is claimed here.
-/

namespace MonoidProduct.DyadicNode.MidpointHullSearch

open WindowHullSearch

variable {L : ℕ}

/-- Twice the original boundary-coordinate midpoint, with no rounding. -/
def midpoint2 (u : DyadicNode L) : ℕ := u.lo + u.hi

/-- Strict-left, inclusive-right midpoint ownership and a public length cap. -/
def Fits (a b R : ℕ) (u : DyadicNode L) : Prop :=
  2 * a < midpoint2 u ∧ midpoint2 u ≤ 2 * b ∧ 2 ^ u.height ≤ R

/-- Executable geometry-only eligibility check; no marking oracle is queried. -/
def fitsTest (a b R : ℕ) (u : DyadicNode L) : Bool :=
  decide (2 * a < midpoint2 u ∧ midpoint2 u ≤ 2 * b ∧ 2 ^ u.height ≤ R)

/-- The public geometry check recognizes the exact half-open convention. -/
@[simp] theorem fitsTest_eq_true (a b R : ℕ) (u : DyadicNode L) :
    fitsTest a b R u = true ↔ Fits a b R u := by simp [fitsTest, Fits]

/-- An eligible hull is an intrinsic original-tree minimal hull, not merely
an element of a supplied hidden family. -/
def Eligible (S : DyadicNode L → Prop) (a b R : ℕ) (u : DyadicNode L) : Prop :=
  Minimal S u ∧ Fits a b R u

/-- Minimal hulls have positive height whenever leaves are unmarked. For
actual pure saturation the leaf premise is `not_saturated_leaf`, so singleton
nodes never belong to the midpoint hull family. -/
theorem minimal_height_pos {S : DyadicNode L → Prop}
    (hleaf : ∀ u, u.height = 0 → ¬ S u) {u : DyadicNode L} (hu : Minimal S u) :
    0 < u.height := by
  by_contra hn
  exact hleaf u (by omega) hu.1

/-- Public natural key: increasing midpoint for first, decreasing for last. -/
def key (last : Bool) (u : DyadicNode L) : ℕ :=
  if last then 2 * 2 ^ L - midpoint2 u else midpoint2 u

/-- The doubled midpoint never exceeds twice the original word length. -/
theorem midpoint2_le_length (u : DyadicNode L) : midpoint2 u ≤ 2 * 2 ^ L := by
  have := u.hi_le_length
  have := u.lo_lt_hi
  dsimp [midpoint2]
  omega

/-- For intrinsic minimal hulls, left-endpoint order implies midpoint order. -/
theorem midpoint2_le_of_lo_le {S : DyadicNode L → Prop} {u v : DyadicNode L}
    (hu : Minimal S u) (hv : Minimal S v) (h : u.lo ≤ v.lo) :
    midpoint2 u ≤ midpoint2 v := by
  by_cases he : u = v
  · subst v; exact le_rfl
  have hs := hi_le_lo_of_disjoint_of_lo_le (hu.disjoint hv he) h
  have := u.lo_lt_hi
  have := v.lo_lt_hi
  dsimp [midpoint2]
  omega

/-- Right-endpoint order on minimal hulls likewise implies midpoint order. -/
theorem midpoint2_le_of_hi_le {S : DyadicNode L → Prop} {u v : DyadicNode L}
    (hu : Minimal S u) (hv : Minimal S v) (h : u.hi ≤ v.hi) :
    midpoint2 u ≤ midpoint2 v := by
  by_cases he : u = v
  · subst v; exact le_rfl
  have hs := hi_le_lo_of_disjoint_of_hi_le (hu.disjoint hv he) h
  have := u.lo_lt_hi
  have := v.lo_lt_hi
  dsimp [midpoint2]
  omega

/-- Distinct intrinsic minimal hulls have distinct exact midpoint keys. -/
theorem key_injective_on_minimal {S : DyadicNode L → Prop} (last : Bool)
    {u v : DyadicNode L} (hu : Minimal S u) (hv : Minimal S v)
    (he : key last u = key last v) : u = v := by
  have hm : midpoint2 u = midpoint2 v := by
    have := midpoint2_le_length u
    have := midpoint2_le_length v
    cases last <;> simp only [key, Bool.false_eq_true, ite_false, ite_true] at he <;> omega
  by_contra hn
  have hd := hu.disjoint hv hn
  rcases le_total u.lo v.lo with hl | hl
  · have hs := hi_le_lo_of_disjoint_of_lo_le hd hl
    have := u.lo_lt_hi
    have := v.lo_lt_hi
    dsimp [midpoint2] at hm
    omega
  · have hs := hi_le_lo_of_disjoint_of_lo_le hd.symm hl
    have := u.lo_lt_hi
    have := v.lo_lt_hi
    dsimp [midpoint2] at hm
    omega

/-- Every midpoint-window node is either fully contained in the corresponding
position window or strictly crosses one of its two endpoints. This includes
exact endpoint equality of its midpoint under the stated ownership rule. -/
theorem fits_contained_or_crosses {a b R : ℕ} {u : DyadicNode L}
    (hu : Fits a b R u) :
    u.positions ⊆ window L a b ∨ u.Crosses a ∨ u.Crosses b := by
  rw [positions_subset_window_iff, crosses_iff_endpoints, crosses_iff_endpoints]
  have := u.lo_lt_hi
  dsimp [Fits, midpoint2] at hu
  omega

/-- Whole-window hulls automatically satisfy the midpoint bounds and cap
when the public window length is at most the cap. -/
theorem fits_of_contained {a b R : ℕ} (hwidth : b - a ≤ R) {u : DyadicNode L}
    (hu : u.positions ⊆ window L a b) : Fits a b R u := by
  have he := (positions_subset_window_iff u a b).mp hu
  have hp := u.lo_lt_hi
  have hlen : u.hi = u.lo + 2 ^ u.height := by simp [hi, lo, Nat.add_mul]
  dsimp [Fits, midpoint2]
  omega

/-- The whole-window extremal subroutine follows the chosen search direction. -/
def whole (last : Bool) (test : DyadicNode L → Bool) (a b : ℕ) : Option (DyadicNode L) :=
  if last then lastViaCover test a b else firstViaCover test a b

/-- Whole-window success is minimal, contained, and extremal by the exact
midpoint key. All three properties follow from the original-tree descent. -/
theorem whole_sound {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (last : Bool) (a b : ℕ) {u : DyadicNode L} (hu : whole last test a b = some u) :
    Minimal S u ∧ u.positions ⊆ window L a b ∧
      ∀ v, Minimal S v → v.positions ⊆ window L a b → key last u ≤ key last v := by
  cases last with
  | false =>
    have hs := firstViaCover_sound test hexact hmono hleaf a b hu
    exact ⟨hs.1, hs.2.1, fun v hv hw => midpoint2_le_of_lo_le hs.1 hv (hs.2.2 v hv hw)⟩
  | true =>
    have hs := lastViaCover_sound test hexact hmono hleaf a b hu
    refine ⟨hs.1, hs.2.1, ?_⟩
    intro v hv hw
    exact Nat.sub_le_sub_left (midpoint2_le_of_hi_le hv hs.1 (hs.2.2 v hv hw)) _

/-- A contained intrinsic minimal hull guarantees that the whole-window
subroutine succeeds; no hidden family enumeration is supplied. -/
theorem whole_exists {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (last : Bool) (a b : ℕ)
    {v : DyadicNode L} (hv : Minimal S v) (hw : v.positions ⊆ window L a b) :
    ∃ u, whole last test a b = some u := by
  cases he : whole last test a b with
  | some u => exact ⟨u, rfl⟩
  | none =>
    cases last with
    | false => exact ((firstViaCover_none_iff test hexact hmono a b).mp he ⟨v, hv, hw⟩).elim
    | true => exact ((lastViaCover_none_iff test hexact hmono a b).mp he ⟨v, hv, hw⟩).elim

/-- At most three oracle-produced candidates: one whole-window extreme and
the unique possible capped minimal hull crossing each endpoint. -/
def candidates (last : Bool) (test : DyadicNode L → Bool) (a b R : ℕ) : List (DyadicNode L) :=
  (whole last test a b).toList ++ (scanCrossing test a R).toList ++
    (scanCrossing test b R).toList

/-- Candidates are bounded in number independently of the hidden hull family. -/
theorem candidates_length_le (last : Bool) (test : DyadicNode L → Bool) (a b R : ℕ) :
    (candidates last test a b R).length ≤ 3 := by
  unfold candidates
  cases whole last test a b <;> cases scanCrossing test a R <;>
    cases scanCrossing test b R <;> simp

/-- Every returned candidate is an intrinsic minimal hull. -/
theorem candidates_minimal {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (last : Bool) (a b R : ℕ) {u : DyadicNode L}
    (hu : u ∈ candidates last test a b R) : Minimal S u := by
  simp only [candidates, List.mem_append, Option.mem_toList] at hu
  rcases hu with (hu | hu) | hu
  · exact (whole_sound test hexact hmono hleaf last a b hu).1
  · exact ((scanCrossing_eq_some_iff test hexact hmono hleaf u).mp hu).2.2
  · exact ((scanCrossing_eq_some_iff test hexact hmono hleaf u).mp hu).2.2

/-- Actual candidate coverage: each eligible hull is either returned by an
endpoint scan or dominated by the returned whole-window candidate, which
itself is eligible. This is derived, not an input promise about a family. -/
theorem candidates_cover {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (last : Bool) (a b R : ℕ) (hwidth : b - a ≤ R)
    {v : DyadicNode L} (hv : Eligible S a b R v) :
    ∃ u ∈ candidates last test a b R, Fits a b R u ∧ key last u ≤ key last v := by
  rcases fits_contained_or_crosses hv.2 with hw | hc | hc
  · obtain ⟨u, hu⟩ := whole_exists test hexact hmono last a b hv.1 hw
    have hs := whole_sound test hexact hmono hleaf last a b hu
    refine ⟨u, ?_, fits_of_contained hwidth hs.2.1, hs.2.2 v hv.1 hw⟩
    simp only [candidates, List.mem_append, Option.mem_toList]
    exact Or.inl (Or.inl hu)
  · refine ⟨v, ?_, hv.2, le_rfl⟩
    simp only [candidates, List.mem_append, Option.mem_toList]
    exact Or.inl (Or.inr ((scanCrossing_eq_some_iff test hexact hmono hleaf v).mpr
      ⟨hc, hv.2.2.2, hv.1⟩))
  · refine ⟨v, ?_, hv.2, le_rfl⟩
    simp only [candidates, List.mem_append, Option.mem_toList]
    exact Or.inr ((scanCrossing_eq_some_iff test hexact hmono hleaf v).mpr
      ⟨hc, hv.2.2.2, hv.1⟩)

/-- Canonical capped midpoint search. The final selection queries only public
geometry of three already-discovered nodes, not all hidden hulls. -/
def search (last : Bool) (test : DyadicNode L → Bool) (a b R : ℕ) : Option (DyadicNode L) :=
  selectMin (fitsTest a b R) (key last) (candidates last test a b R)

/-- Direction-parametric canonical specification among all actual minimal hulls. -/
def Extreme (last : Bool) (S : DyadicNode L → Prop) (a b R : ℕ) (u : DyadicNode L) : Prop :=
  Eligible S a b R u ∧ ∀ v, Eligible S a b R v → key last u ≤ key last v

/-- An extremal midpoint hull is unique. -/
theorem Extreme.unique {S : DyadicNode L → Prop} {last : Bool} {a b R : ℕ}
    {u v : DyadicNode L} (hu : Extreme last S a b R u) (hv : Extreme last S a b R v) :
    u = v :=
  key_injective_on_minimal last hu.1.1 hv.1.1 (Nat.le_antisymm (hu.2 v hv.1) (hv.2 u hu.1))

/-- Search success returns the canonical first or last eligible midpoint,
under the explicit width-cap hypothesis. -/
theorem search_sound {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (last : Bool) (a b R : ℕ) (hwidth : b - a ≤ R)
    {u : DyadicNode L} (hu : search last test a b R = some u) : Extreme last S a b R u := by
  have hs := selectMin_some (fitsTest a b R) (key last) (candidates last test a b R) hu
  refine ⟨⟨candidates_minimal test hexact hmono hleaf last a b R hs.1,
    (fitsTest_eq_true a b R u).mp hs.2.1⟩, ?_⟩
  intro v hv
  obtain ⟨w, hw, hfit, hkey⟩ := candidates_cover test hexact hmono hleaf last a b R hwidth hv
  exact (hs.2.2 w hw ((fitsTest_eq_true a b R w).mpr hfit)).trans hkey

/-- Exact failure means that no eligible intrinsic hull exists. -/
theorem search_eq_none_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (last : Bool) (a b R : ℕ) (hwidth : b - a ≤ R) :
    search last test a b R = none ↔ ¬ ∃ u, Eligible S a b R u := by
  constructor
  · intro hn ⟨v, hv⟩
    obtain ⟨u, hu, hfit, _⟩ := candidates_cover test hexact hmono hleaf last a b R hwidth hv
    exact (selectMin_none_iff (fitsTest a b R) (key last) _).mp hn u hu
      ((fitsTest_eq_true a b R u).mpr hfit)
  · intro hn
    cases he : search last test a b R with
    | none => rfl
    | some u => exact (hn ⟨u, (search_sound test hexact hmono hleaf last a b R hwidth he).1⟩).elim

/-- Bidirectional canonical-output theorem for both midpoint search directions. -/
theorem search_eq_some_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (last : Bool) (a b R : ℕ) (hwidth : b - a ≤ R) (u : DyadicNode L) :
    search last test a b R = some u ↔ Extreme last S a b R u := by
  constructor
  · exact search_sound test hexact hmono hleaf last a b R hwidth
  · intro hu
    cases he : search last test a b R with
    | none =>
      exact ((search_eq_none_iff test hexact hmono hleaf last a b R hwidth).mp he ⟨u, hu.1⟩).elim
    | some v => rw [(search_sound test hexact hmono hleaf last a b R hwidth he).unique hu]

/-- The first-hull specification minimizes the unrounded original midpoint. -/
theorem extreme_first_iff (S : DyadicNode L → Prop) (a b R : ℕ) (u : DyadicNode L) :
    Extreme false S a b R u ↔ Eligible S a b R u ∧
      ∀ v, Eligible S a b R v → midpoint2 u ≤ midpoint2 v := by rfl

/-- The last-hull specification maximizes the unrounded original midpoint. -/
theorem extreme_last_iff (S : DyadicNode L → Prop) (a b R : ℕ) (u : DyadicNode L) :
    Extreme true S a b R u ↔ Eligible S a b R u ∧
      ∀ v, Eligible S a b R v → midpoint2 v ≤ midpoint2 u := by
  have hu := midpoint2_le_length u
  unfold Extreme key
  simp only [ite_true]
  constructor
  · rintro ⟨he, h⟩
    refine ⟨he, ?_⟩
    intro v hv
    have hv' := midpoint2_le_length v
    have := h v hv
    omega
  · rintro ⟨he, h⟩
    exact ⟨he, fun v hv => Nat.sub_le_sub_left (h v hv) _⟩

/-- First eligible original midpoint in `(a,b]`, with a public length cap. -/
def firstCapped (test : DyadicNode L → Bool) (a b R : ℕ) : Option (DyadicNode L) :=
  search false test a b R

/-- Last eligible original midpoint in `(a,b]`, with a public length cap. -/
def lastCapped (test : DyadicNode L → Bool) (a b R : ℕ) : Option (DyadicNode L) :=
  search true test a b R

/-- The manuscript's cap `4W`, where `W=b-a`, always meets the correctness
hypothesis, including empty and reversed public windows. -/
theorem search_four_width_eq_some_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (last : Bool) (a b : ℕ) (u : DyadicNode L) :
    search last test a b (4 * (b - a)) = some u ↔
      Extreme last S a b (4 * (b - a)) u :=
  search_eq_some_iff test hexact hmono hleaf last a b _ (by omega) u

/-- Specialization to the actual widest-switch saturation of pure original
products. The exact Boolean test remains an explicit input; no computable
real comparison or quantum oracle implementation is inferred. -/
theorem search_saturated_eq_some_iff {k : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ L) → σ) (τ : ℝ)
    (test : DyadicNode L → Bool)
    (hexact : ∀ u, test u = true ↔ Saturated letter x τ u)
    (last : Bool) (a b R : ℕ) (hwidth : b - a ≤ R) (u : DyadicNode L) :
    search last test a b R = some u ↔ Extreme last (Saturated letter x τ) a b R u :=
  search_eq_some_iff test hexact (saturated_hereditary hL x τ)
    (not_saturated_leaf hL x τ) last a b R hwidth u

end MonoidProduct.DyadicNode.MidpointHullSearch
