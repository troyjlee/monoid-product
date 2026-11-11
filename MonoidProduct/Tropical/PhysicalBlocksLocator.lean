import MonoidProduct.Tropical.PhysicalBlocks
import Mathlib.Algebra.Order.Archimedean.Basic
set_option linter.style.header false

/-!
# Length-capped midpoint geometry

These are intrinsic interval facts, not an implementation of a paid locator.
`Eligible` and `NearestBrackets` specify the mathematical output conditions of
hypothetical successful boundary searches. We prove that these conditions
force consecutive actual boundaries, and that the true boundaries satisfy
them at a doubling radius at most twice their mass (when the mass is at least
one lattice unit). Constructing/searching/validating those outputs at the
claimed clean quantum query cost remains a separate obligation.
-/

namespace MonoidProduct.Tropical.PhysicalBlocks.HullFamily

noncomputable section

variable {n : ℕ} (F : HullFamily n)

/-- A right cut strictly beyond an unknown hull midpoint is beyond the
entire hull, by disjointness of the original hull family. -/
theorem right_le_logicalCut_of_gap {j b : ℕ}
    (hjb : j + 1 < b) (hb : b ≤ n + 1) : F.right j ≤ F.logicalCut b := by
  cases b with
  | zero => omega
  | succ k =>
    by_cases hk : k < n
    · rw [F.logicalCut_succ hk]
      exact (F.separated j k (by omega) (by omega)).trans
        (F.midpoint_internal (by omega)).1.le
    · have heq : k = n := by omega
      subst k
      simpa using F.right_le j (by omega)

/-- An omitted hull between two logical boundaries fits wholly between
them. Sentinels are included, and the omitted hull cannot be the known last
hull because its midpoint is not a logical delimiter. -/
theorem omitted_hull_contained {a j b : ℕ}
    (haj : a < j + 1) (hjb : j + 1 < b) (hb : b ≤ n + 1) :
    F.logicalCut a ≤ F.left j ∧ F.right j ≤ F.logicalCut b := by
  constructor
  · exact (F.logicalCut_mono (by omega : a ≤ j) (by omega)).trans
      (F.logicalCut_le_left (by omega))
  · exact F.right_le_logicalCut_of_gap hjb hb

/-- **Length-cap completeness.** Any omitted disjoint hull between two
midpoint/sentinel boundaries has length at most their separation. This is
proved from actual endpoints, not assumed as a locator property. -/
theorem omitted_hull_length_le_separation {a j b : ℕ}
    (haj : a < j + 1) (hjb : j + 1 < b) (hb : b ≤ n + 1) :
    F.hullLength j ≤ F.logicalCut b - F.logicalCut a := by
  obtain ⟨hl, hr⟩ := F.omitted_hull_contained haj hjb hb
  dsimp [hullLength]
  linarith

/-- If the two bracketing boundaries lie within symmetric radius `W`, an
omitted hull has length at most `2W`, hence passes the looser `4W` cap. -/
theorem omitted_hull_length_le_two_radius {a j b : ℕ} {p W : ℝ}
    (haj : a < j + 1) (hjb : j + 1 < b) (hb : b ≤ n + 1)
    (hl : p - W ≤ F.logicalCut a) (hr : F.logicalCut b ≤ p + W) :
    F.hullLength j ≤ 2 * W := by
  have h := F.omitted_hull_length_le_separation haj hjb hb
  linarith

/-- Eligible logical boundaries are within radius `W` and are either
sentinels or midpoints of unknown hulls of length at most `4W`.
A sentinel is eligible only once it lies in the window. -/
def Eligible (p W : ℝ) (i : ℕ) : Prop :=
  i ≤ n + 1 ∧ p - W ≤ F.logicalCut i ∧ F.logicalCut i ≤ p + W ∧
    (i = 0 ∨ i = n + 1 ∨ F.hullLength (i - 1) ≤ 4 * W)

/-- Specification of nearest eligible boundaries with the paper's
strict-left/inclusive-right convention. This is a mathematical predicate,
not an assumed search algorithm or a quantum query-cost certificate. -/
structure NearestBrackets (p W : ℝ) (a b : ℕ) : Prop where
  left_eligible : F.Eligible p W a
  right_eligible : F.Eligible p W b
  left_lt : F.logicalCut a < p
  le_right : p ≤ F.logicalCut b
  nearest_left : ∀ j, F.Eligible p W j → F.logicalCut j < p →
    F.logicalCut j ≤ F.logicalCut a
  nearest_right : ∀ j, F.Eligible p W j → p ≤ F.logicalCut j →
    F.logicalCut b ≤ F.logicalCut j

/-- **Capped nearest boundaries are truly consecutive.** An intervening
hull would fit within their separation, pass the cap, and contradict one
of the two nearestness conditions. -/
theorem capped_nearest_consecutive {p W : ℝ} {a b : ℕ} (hW : 0 ≤ W)
    (h : F.NearestBrackets p W a b) : b = a + 1 := by
  have ha := h.left_eligible.1
  have hb := h.right_eligible.1
  have hab : a < b := by
    by_contra hnot
    have hh := F.logicalCut_mono (by omega : b ≤ a) ha
    linarith [h.left_lt, h.le_right]
  by_contra hnot
  have hgap : a + 1 < b := by omega
  have hlen := F.omitted_hull_length_le_two_radius (p := p) (W := W)
    (by omega : a < a + 1) hgap hb h.left_eligible.2.1 h.right_eligible.2.2.1
  have hmidleft := F.logicalCut_strict (by omega : a < a + 1) (by omega)
  have hmidright := F.logicalCut_strict hgap hb
  have he : F.Eligible p W (a + 1) := by
    refine ⟨by omega, ?_, ?_, Or.inr (Or.inr ?_)⟩
    · exact h.left_eligible.2.1.trans hmidleft.le
    · exact hmidright.le.trans h.right_eligible.2.2.1
    · simpa only [Nat.add_sub_cancel] using (show F.hullLength a ≤ 4 * W by linarith)
  by_cases hside : F.logicalCut (a + 1) < p
  · exact (not_le_of_gt hmidleft) (h.nearest_left (a + 1) he hside)
  · exact (not_le_of_gt hmidright) (h.nearest_right (a + 1) he (le_of_not_gt hside))

/-- The bracket specification identifies one actual containing block, not
a merged interval skipping a hidden long hull. -/
theorem capped_nearest_identifies_block {p W : ℝ} {a b : ℕ} (hW : 0 ≤ W)
    (h : F.NearestBrackets p W a b) :
    a ≤ n ∧ b = a + 1 ∧ p ∈ F.logicalBlock a := by
  have heq := F.capped_nearest_consecutive hW h
  refine ⟨by have hb := h.right_eligible.1; omega, heq, h.left_lt, ?_⟩
  simpa [heq] using h.le_right

/-- A point in a logical block is within that block's mass of both endpoints. -/
theorem containing_block_endpoint_distances {p : ℝ} {i : ℕ}
    (hp : p ∈ F.logicalBlock i) :
    p - F.logicalCut i ≤ F.mass i ∧ F.logicalCut (i + 1) - p ≤ F.mass i := by
  rcases hp with ⟨hl, hr⟩
  dsimp [mass]
  constructor <;> linarith

/-- At radius at least the true mass, both endpoints are in range and each
unknown incident hull passes the `4W` cap; sentinels need only be in range. -/
theorem containing_block_boundaries_eligible {p W : ℝ} {i : ℕ}
    (hi : i ≤ n) (hp : p ∈ F.logicalBlock i) (hW : F.mass i ≤ W) :
    F.Eligible p W i ∧ F.Eligible p W (i + 1) := by
  have hWpos : 0 ≤ W := (F.mass_pos hi).le.trans hW
  have hd := F.containing_block_endpoint_distances hp
  rcases hp with ⟨hpL, hpR⟩
  have hlcap : i = 0 ∨ i = n + 1 ∨ F.hullLength (i - 1) ≤ 4 * W := by
    cases i with
    | zero => exact Or.inl rfl
    | succ j =>
      right; right
      have hh := F.left_incident_length_le_two_mass (by omega : j < n)
      simpa only [Nat.add_sub_cancel] using (show F.hullLength j ≤ 4 * W by linarith)
  have hrcap : i + 1 = 0 ∨ i + 1 = n + 1 ∨ F.hullLength (i + 1 - 1) ≤ 4 * W := by
    by_cases h : i = n
    · exact Or.inr (Or.inl (by omega))
    · right; right
      have hh := F.right_incident_length_le_two_mass (by omega : i < n)
      simpa only [Nat.add_sub_cancel] using (show F.hullLength i ≤ 4 * W by linarith)
  constructor
  · exact ⟨by omega, by linarith [hd.1], by linarith, hlcap⟩
  · exact ⟨by omega, by linarith, by linarith [hd.2], hrcap⟩

/-- At a sufficient radius the true block endpoints are indeed the nearest
eligible boundaries, with strict-left/inclusive-right endpoint ownership. -/
theorem containing_block_nearest {p W : ℝ} {i : ℕ}
    (hi : i ≤ n) (hp : p ∈ F.logicalBlock i) (hW : F.mass i ≤ W) :
    F.NearestBrackets p W i (i + 1) := by
  obtain ⟨hl, hr⟩ := F.containing_block_boundaries_eligible hi hp hW
  refine ⟨hl, hr, hp.1, hp.2, ?_, ?_⟩
  · intro j hj hjp
    have hji : j ≤ i := by
      by_contra hnot
      have hh := F.logicalCut_mono (by omega : i + 1 ≤ j) hj.1
      linarith [hp.2]
    exact F.logicalCut_mono hji (by omega)
  · intro j hj hpj
    have hij : i + 1 ≤ j := by
      by_contra hnot
      have hh := F.logicalCut_mono (by omega : j ≤ i) (by omega)
      linarith [hp.1]
    exact F.logicalCut_mono hij hj.1

/-- Geometric termination of doubling radii, in units where `D ≥ 1`:
a radius `W = 2^t` between `D` and `2D` supplies the true nearest brackets.
This proves availability of the answers, not a search/validation algorithm
or its clean cost. For smaller real masses, use `max 1 D` instead. -/
theorem doubling_radius_suffices {p : ℝ} {i : ℕ} (hi : i ≤ n)
    (hp : p ∈ F.logicalBlock i) (hunit : 1 ≤ F.mass i) :
    ∃ t : ℕ, F.mass i ≤ (2 : ℝ) ^ t ∧ (2 : ℝ) ^ t ≤ 2 * F.mass i ∧
      F.NearestBrackets p ((2 : ℝ) ^ t) i (i + 1) := by
  obtain ⟨t, htlo, hthi⟩ := exists_nat_pow_near hunit (by norm_num : (1 : ℝ) < 2)
  have hup : (2 : ℝ) ^ (t + 1) ≤ 2 * F.mass i := by
    rw [pow_succ]
    linarith
  exact ⟨t + 1, hthi.le, hup, F.containing_block_nearest hi hp hthi.le⟩

/-- Without a lattice lower bound, doubling starts at `1` and terminates at
a radius at most `2 max(1,D)`. This states the necessary small-mass caveat
rather than asserting a false uniform `O(D)` bound for arbitrary reals. -/
theorem doubling_radius_suffices_real {p : ℝ} {i : ℕ} (hi : i ≤ n)
    (hp : p ∈ F.logicalBlock i) :
    ∃ t : ℕ, F.mass i ≤ (2 : ℝ) ^ t ∧ (2 : ℝ) ^ t ≤ 2 * max 1 (F.mass i) ∧
      F.NearestBrackets p ((2 : ℝ) ^ t) i (i + 1) := by
  by_cases hunit : 1 ≤ F.mass i
  · simpa [max_eq_right hunit] using F.doubling_radius_suffices hi hp hunit
  · have hsmall : F.mass i ≤ 1 := le_of_not_ge hunit
    refine ⟨0, by simpa using hsmall, ?_, ?_⟩
    · simp [max_eq_left hsmall]
    · simpa using F.containing_block_nearest hi hp hsmall

/-- For original word hulls of length at least one, no rescaling assumption
is needed: a doubling radius at most `4D` supplies the true brackets.
Only the current block's own hull needs this unit-length lower bound. -/
theorem doubling_radius_suffices_unit_hull {p : ℝ} {i : ℕ} (hi : i ≤ n)
    (hp : p ∈ F.logicalBlock i) (hunit : 1 ≤ F.hullLength i) :
    ∃ t : ℕ, F.mass i ≤ (2 : ℝ) ^ t ∧ (2 : ℝ) ^ t ≤ 4 * F.mass i ∧
      F.NearestBrackets p ((2 : ℝ) ^ t) i (i + 1) := by
  obtain ⟨t, hlo, hhi, hnear⟩ := F.doubling_radius_suffices_real hi hp
  have hhalf := F.half_le_mass_of_unit_hull hi hunit
  have hmax : max 1 (F.mass i) ≤ 2 * F.mass i := by
    apply max_le <;> linarith
  exact ⟨t, hlo, by linarith, hnear⟩

end

end MonoidProduct.Tropical.PhysicalBlocks.HullFamily
