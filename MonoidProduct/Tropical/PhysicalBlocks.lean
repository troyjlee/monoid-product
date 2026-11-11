import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
set_option linter.style.header false

/-!
# Physical sources and midpoint masses

This file formalizes the interval geometry in `constant.tex`, paragraphs
“Right boundary and physical sources” and “Inputwise containing-block locator”.
A paper hull `[l,r]` is represented in boundary coordinates as `(l-1,r]`.
Real coordinates avoid rounding: integral original positions are recovered by
intersecting these sets with the integer lattice. No search algorithm, query
cost, saturation claim, or validation procedure is assumed or constructed.

There are `n+1` actual nonempty disjoint hulls, indexed `0,...,n`. Hull `n`
is the known final hull. Its midpoint is deliberately *not* a delimiter.
The final physical block contains that whole hull and its following tail.
-/

namespace MonoidProduct.Tropical.PhysicalBlocks

/-- Actual ordered hull endpoints inside `(0,N]`. The final hull, indexed
`n`, is retained as known right context rather than as an unknown delimiter.
No dyadic or saturation assumptions are needed for this geometric layer. -/
structure HullFamily (n : ℕ) where
  N : ℝ
  left : ℕ → ℝ
  right : ℕ → ℝ
  left_nonneg : ∀ i, i ≤ n → 0 ≤ left i
  nonempty : ∀ i, i ≤ n → left i < right i
  right_le : ∀ i, i ≤ n → right i ≤ N
  separated : ∀ i j, i < j → j ≤ n → right i ≤ left j

namespace HullFamily

noncomputable section

variable {n : ℕ} (F : HullFamily n)

/-- Length of an actual hull in original boundary coordinates. -/
def hullLength (i : ℕ) : ℝ := F.right i - F.left i

/-- The midpoint of an actual hull. The known last midpoint is not used
as a logical boundary. -/
def midpoint (i : ℕ) : ℝ := (F.left i + F.right i) / 2

/-- Physical source cut: `0`, each unknown hull's right endpoint, then `N`.
Values beyond the final cut also equal `N` and have no block interpretation. -/
def physicalCut : ℕ → ℝ
  | 0 => 0
  | i + 1 => if i < n then F.right i else F.N

/-- Logical cut: `0`, each unknown hull's midpoint, then the right sentinel
`N`. In particular the known final hull is excluded from the unknown family. -/
def logicalCut : ℕ → ℝ
  | 0 => 0
  | i + 1 => if i < n then F.midpoint i else F.N

/-- Original positions represented by block `i`, using left-open,
right-closed intervals to avoid duplication at endpoints. -/
def physicalBlock (i : ℕ) : Set ℝ := Set.Ioc (F.physicalCut i) (F.physicalCut (i + 1))

/-- The logical interval assigned to the same physical block. -/
def logicalBlock (i : ℕ) : Set ℝ := Set.Ioc (F.logicalCut i) (F.logicalCut (i + 1))

/-- Logical mass of block `i`; these masses sum to the original word length. -/
def mass (i : ℕ) : ℝ := F.logicalCut (i + 1) - F.logicalCut i

/-- Left endpoint of the full physical support: the preceding hull's
left endpoint, or the left sentinel for the first block. -/
def supportLeft : ℕ → ℝ
  | 0 => 0
  | i + 1 => F.left i

/-- Full support for a block and its incident hulls. The final support also
contains the known last hull and its tail, literally in original coordinates. -/
def support (i : ℕ) : Set ℝ := Set.Ioc (F.supportLeft i) (F.physicalCut (i + 1))

@[simp] theorem physicalCut_zero : F.physicalCut 0 = 0 := rfl
@[simp] theorem logicalCut_zero : F.logicalCut 0 = 0 := rfl
@[simp] theorem supportLeft_zero : F.supportLeft 0 = 0 := rfl

/-- Unknown hulls supply the non-sentinel physical cuts. -/
theorem physicalCut_succ {i : ℕ} (hi : i < n) : F.physicalCut (i + 1) = F.right i := by
  simp [physicalCut, hi]

/-- Only unknown hulls supply non-sentinel logical cuts. -/
theorem logicalCut_succ {i : ℕ} (hi : i < n) : F.logicalCut (i + 1) = F.midpoint i := by
  simp [logicalCut, hi]

@[simp] theorem physicalCut_last : F.physicalCut (n + 1) = F.N := by simp [physicalCut]
@[simp] theorem logicalCut_last : F.logicalCut (n + 1) = F.N := by simp [logicalCut]

/-- Actual hulls have positive lengths. -/
theorem hullLength_pos {i : ℕ} (hi : i ≤ n) : 0 < F.hullLength i := by
  exact sub_pos.mpr (F.nonempty i hi)

/-- A midpoint is strictly inside its nonempty hull. -/
theorem midpoint_internal {i : ℕ} (hi : i ≤ n) :
    F.left i < F.midpoint i ∧ F.midpoint i < F.right i := by
  have h := F.nonempty i hi
  dsimp [midpoint]
  constructor <;> linarith

/-- Actual hull midpoints inherit the strict physical order. -/
theorem midpoint_strict {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    F.midpoint i < F.midpoint j := by
  have ha := (F.midpoint_internal (by omega : i ≤ n)).2
  have hb := (F.midpoint_internal hj).1
  have hab := F.separated i j hij hj
  linarith

/-- A physical block begins no later than its own whole hull. -/
theorem physicalCut_le_left {i : ℕ} (hi : i ≤ n) : F.physicalCut i ≤ F.left i := by
  cases i with
  | zero => exact F.left_nonneg 0 hi
  | succ i =>
    rw [F.physicalCut_succ (by omega)]
    exact F.separated i (i + 1) (by omega) hi

/-- A physical block ends no earlier than its own whole hull, including
the final hull whose endpoint is replaced by the right sentinel. -/
theorem right_le_physicalCut {i : ℕ} (hi : i ≤ n) :
    F.right i ≤ F.physicalCut (i + 1) := by
  by_cases h : i < n
  · rw [F.physicalCut_succ h]
  · have : i = n := by omega
    subst i
    simpa using F.right_le n le_rfl

/-- The logical left cut is before its block's actual hull. -/
theorem logicalCut_le_left {i : ℕ} (hi : i ≤ n) : F.logicalCut i ≤ F.left i := by
  cases i with
  | zero => exact F.left_nonneg 0 hi
  | succ i =>
    rw [F.logicalCut_succ (by omega)]
    exact (F.midpoint_internal (by omega)).2.le.trans
      (F.separated i (i + 1) (by omega) hi)

/-- Every represented physical block is nonempty. -/
theorem physicalCut_lt_succ {i : ℕ} (hi : i ≤ n) :
    F.physicalCut i < F.physicalCut (i + 1) :=
  (F.physicalCut_le_left hi).trans_lt ((F.nonempty i hi).trans_le
    (F.right_le_physicalCut hi))

/-- Every logical block has strictly increasing endpoints. -/
theorem logicalCut_lt_succ {i : ℕ} (hi : i ≤ n) :
    F.logicalCut i < F.logicalCut (i + 1) := by
  by_cases h : i < n
  · rw [F.logicalCut_succ h]
    exact (F.logicalCut_le_left hi).trans_lt (F.midpoint_internal hi).1
  · have : i = n := by omega
    subst i
    exact (F.logicalCut_le_left le_rfl).trans_lt
      ((F.nonempty n le_rfl).trans_le (by simpa using F.right_le n le_rfl))

private theorem cut_mono {c : ℕ → ℝ} (hc : ∀ i ≤ n, c i < c (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n + 1) : c i ≤ c j := by
  induction j with
  | zero =>
    have heq : i = 0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst i; exact le_rfl
    · exact (ih (by omega) (by omega)).trans (hc j (by omega)).le

/-- Physical source cuts are ordered on all valid boundary indices. -/
theorem physicalCut_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n + 1) :
    F.physicalCut i ≤ F.physicalCut j :=
  cut_mono (c := F.physicalCut) (fun _ hi => F.physicalCut_lt_succ hi) hij hj

/-- Logical cuts are ordered on all valid boundary indices. -/
theorem logicalCut_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n + 1) :
    F.logicalCut i ≤ F.logicalCut j :=
  cut_mono (c := F.logicalCut) (fun _ hi => F.logicalCut_lt_succ hi) hij hj

/-- Strict logical cut order, useful for interpreting nearestness. -/
theorem logicalCut_strict {i j : ℕ} (hij : i < j) (hj : j ≤ n + 1) :
    F.logicalCut i < F.logicalCut j :=
  (F.logicalCut_lt_succ (by omega)).trans_le (F.logicalCut_mono (by omega) hj)

/-- Each original hull is wholly present in its own physical block. -/
theorem hull_subset_physicalBlock {i : ℕ} (hi : i ≤ n) :
    Set.Ioc (F.left i) (F.right i) ⊆ F.physicalBlock i := by
  intro x hx
  exact ⟨(F.physicalCut_le_left hi).trans_lt hx.1, hx.2.trans (F.right_le_physicalCut hi)⟩

/-- Distinct represented original subwords are disjoint; no endpoint or
hull is duplicated, even though validation supports may overlap. -/
theorem physicalBlocks_disjoint {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j) :
    Disjoint (F.physicalBlock i) (F.physicalBlock j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hne with hij | hji
  · have h := F.physicalCut_mono (by omega : i + 1 ≤ j) (by omega)
    exact (not_lt_of_ge (hx.2.trans h)) hy.1
  · have h := F.physicalCut_mono (by omega : j + 1 ≤ i) (by omega)
    exact (not_lt_of_ge (hy.2.trans h)) hx.1

private theorem exists_interval {c : ℕ → ℝ} {m : ℕ} {x : ℝ}
    (hx : c 0 < x) (hx' : x ≤ c m) : ∃ i < m, c i < x ∧ x ≤ c (i + 1) := by
  induction m with
  | zero => exact (not_lt_of_ge hx' hx).elim
  | succ m ih =>
    by_cases hm : x ≤ c m
    · obtain ⟨i, hi, hxi⟩ := ih hm
      exact ⟨i, by omega, hxi⟩
    · exact ⟨m, by omega, lt_of_not_ge hm, hx'⟩

/-- The represented blocks cover exactly the original word interval `(0,N]`.
Intersecting with integral positions gives a disjoint partition of the word. -/
theorem physicalBlocks_cover {x : ℝ} :
    (∃ i ≤ n, x ∈ F.physicalBlock i) ↔ x ∈ Set.Ioc 0 F.N := by
  constructor
  · rintro ⟨i, hi, hx⟩
    have hlo := F.physicalCut_mono (Nat.zero_le i) (by omega)
    have hhi := F.physicalCut_mono (by omega : i + 1 ≤ n + 1) le_rfl
    simp only [physicalCut_zero, physicalCut_last] at hlo hhi
    exact ⟨hlo.trans_lt hx.1, hx.2.trans hhi⟩
  · intro hx
    obtain ⟨i, hi, hxi⟩ := exists_interval (c := F.physicalCut) (m := n + 1)
      (by simpa using hx.1) (by simpa using hx.2)
    exact ⟨i, by omega, hxi⟩

/-- Every original point belongs to a unique represented physical block. -/
theorem physicalBlock_unique {x : ℝ} (hx : x ∈ Set.Ioc 0 F.N) :
    ∃! i : Fin (n + 1), x ∈ F.physicalBlock i := by
  obtain ⟨i, hi, hxi⟩ := F.physicalBlocks_cover.mpr hx
  refine ⟨⟨i, by omega⟩, hxi, ?_⟩
  intro j hj
  apply Fin.ext
  by_contra h
  exact Set.disjoint_left.mp (F.physicalBlocks_disjoint (by omega) hi h) hj hxi

/-- The real-coordinate partition gives a unique block for every original
word address `j+1`, when the total length is the natural number `N`. -/
theorem original_position_unique (N : ℕ) (hN : F.N = N) (j : Fin N) :
    ∃! i : Fin (n + 1), ((j.val + 1 : ℕ) : ℝ) ∈ F.physicalBlock i := by
  apply F.physicalBlock_unique
  constructor
  · exact_mod_cast (by omega : 0 < j.val + 1)
  · rw [hN]
    exact_mod_cast (by omega : j.val + 1 ≤ N)

/-- Logical blocks cover the same total interval; the left-open/right-closed
convention gives a containing block even at a midpoint delimiter. -/
theorem logicalBlocks_cover {x : ℝ} :
    (∃ i ≤ n, x ∈ F.logicalBlock i) ↔ x ∈ Set.Ioc 0 F.N := by
  constructor
  · rintro ⟨i, hi, hx⟩
    have hlo := F.logicalCut_mono (Nat.zero_le i) (by omega)
    have hhi := F.logicalCut_mono (by omega : i + 1 ≤ n + 1) le_rfl
    simp only [logicalCut_zero, logicalCut_last] at hlo hhi
    exact ⟨hlo.trans_lt hx.1, hx.2.trans hhi⟩
  · intro hx
    obtain ⟨i, hi, hxi⟩ := exists_interval (c := F.logicalCut) (m := n + 1)
      (by simpa using hx.1) (by simpa using hx.2)
    exact ⟨i, by omega, hxi⟩

/-- Logical masses are positive. -/
theorem mass_pos {i : ℕ} (hi : i ≤ n) : 0 < F.mass i :=
  sub_pos.mpr (F.logicalCut_lt_succ hi)

/-- Between two unknown hulls the logical mass is half of each incident
hull length plus the intervening physical gap length. -/
theorem interior_mass_decomposition {i : ℕ} (hi : i + 1 < n) :
    F.mass (i + 1) = F.hullLength i / 2 +
      (F.left (i + 1) - F.right i) + F.hullLength (i + 1) / 2 := by
  simp only [mass, F.logicalCut_succ hi, F.logicalCut_succ (by omega : i < n),
    hullLength, midpoint]
  ring

/-- Midpoint masses telescope exactly to `N`, including both sentinels. -/
theorem sum_mass : ∑ i ∈ Finset.range (n + 1), F.mass i = F.N := by
  simp only [mass, Finset.sum_range_sub, logicalCut_last, logicalCut_zero, sub_zero]

/-- The physical block is contained in its full boundary-validation support. -/
theorem physicalBlock_subset_support {i : ℕ} (hi : i ≤ n) :
    F.physicalBlock i ⊆ F.support i := by
  have h : F.supportLeft i ≤ F.physicalCut i := by
    cases i with
    | zero => exact le_rfl
    | succ i =>
      rw [F.physicalCut_succ (by omega)]
      exact (F.nonempty i (by omega)).le
  intro x hx
  exact ⟨h.trans_lt hx.1, hx.2⟩

/-- Full support length is at most twice the midpoint mass. This includes
the first block, the known-last-hull/tail sentinel, and the single-block case. -/
theorem support_length_le_two_mass {i : ℕ} (hi : i ≤ n) :
    F.physicalCut (i + 1) - F.supportLeft i ≤ 2 * F.mass i := by
  cases i with
  | zero =>
    by_cases hn : 0 < n
    · rw [F.physicalCut_succ hn]
      simp only [mass, F.logicalCut_succ hn, logicalCut_zero, supportLeft_zero, sub_zero]
      have h := F.left_nonneg 0 (by omega)
      dsimp [midpoint]
      linarith
    · have : n = 0 := by omega
      subst n
      simp only [mass, physicalCut_last, logicalCut_last, logicalCut_zero,
        supportLeft_zero, sub_zero]
      have h := (F.left_nonneg 0 le_rfl).trans ((F.nonempty 0 le_rfl).le.trans
        (F.right_le 0 le_rfl))
      linarith
  | succ j =>
    have hj : j < n := by omega
    by_cases h : j + 1 < n
    · rw [F.physicalCut_succ h]
      simp only [mass, F.logicalCut_succ h, F.logicalCut_succ hj, supportLeft]
      have hgap := F.separated j (j + 1) (by omega) hi
      dsimp [midpoint]
      linarith
    · have heq : j + 1 = n := by omega
      have hp : F.physicalCut (j + 1 + 1) = F.N := by simp [heq]
      have hl : F.logicalCut (j + 1 + 1) = F.N := by simp [heq]
      simp only [mass, hp, hl, F.logicalCut_succ hj, supportLeft]
      have hN := F.right_le j (by omega)
      dsimp [midpoint]
      linarith

/-- The represented payload length is at most twice the logical mass. -/
theorem payload_length_le_two_mass {i : ℕ} (hi : i ≤ n) :
    F.physicalCut (i + 1) - F.physicalCut i ≤ 2 * F.mass i := by
  have h := F.support_length_le_two_mass hi
  have hleft : F.supportLeft i ≤ F.physicalCut i := by
    cases i with
    | zero => exact le_rfl
    | succ i =>
      rw [F.physicalCut_succ (by omega)]
      exact (F.nonempty i (by omega)).le
  linarith

/-- Every block's own hull, including the known final hull, has length
at most twice the logical mass. -/
theorem own_hull_length_le_two_mass {i : ℕ} (hi : i ≤ n) :
    F.hullLength i ≤ 2 * F.mass i := by
  have hl := F.physicalCut_le_left hi
  have hr := F.right_le_physicalCut hi
  have hp := F.payload_length_le_two_mass hi
  dsimp [hullLength]
  linarith

/-- A nonempty hull of at least one original position ensures its block
mass is at least one half, including the sentinel cases. -/
theorem half_le_mass_of_unit_hull {i : ℕ} (hi : i ≤ n)
    (hunit : 1 ≤ F.hullLength i) : (1 : ℝ) / 2 ≤ F.mass i := by
  have h := F.own_hull_length_le_two_mass hi
  linarith

/-- An unknown right delimiter hull has length at most twice its block mass. -/
theorem right_incident_length_le_two_mass {i : ℕ} (hi : i < n) :
    F.hullLength i ≤ 2 * F.mass i := by
  have h := F.logicalCut_le_left hi.le
  simp only [mass, F.logicalCut_succ hi, hullLength, midpoint]
  linarith

/-- An unknown left delimiter hull has length at most twice the following
block mass, including the final known-context block. -/
theorem left_incident_length_le_two_mass {i : ℕ} (hi : i < n) :
    F.hullLength i ≤ 2 * F.mass (i + 1) := by
  have h : F.right i ≤ F.logicalCut (i + 1 + 1) := by
    by_cases hnext : i + 1 < n
    · rw [F.logicalCut_succ hnext]
      exact (F.separated i (i + 1) (by omega) (by omega)).trans
        (F.midpoint_internal (by omega)).1.le
    · have heq : i + 1 = n := by omega
      rw [heq, F.logicalCut_last]
      exact F.right_le i hi.le
  simp only [mass, F.logicalCut_succ hi, hullLength, midpoint]
  linarith

/-- The final physical block contains the known last hull and its whole tail. -/
theorem known_context_subset_last :
    Set.Ioc (F.left n) F.N ⊆ F.physicalBlock n := by
  intro x hx
  exact ⟨(F.physicalCut_le_left le_rfl).trans_lt hx.1, by simpa using hx.2⟩

/-- With only the known final hull, the one physical block is the whole word. -/
theorem single_block (G : HullFamily 0) : G.physicalBlock 0 = Set.Ioc 0 G.N := by
  simp [physicalBlock, physicalCut]

end

end HullFamily

end MonoidProduct.Tropical.PhysicalBlocks
