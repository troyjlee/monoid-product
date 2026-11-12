import MonoidProduct.Tropical.HiddenAtoms.Utri.HullMid
import MonoidProduct.Tropical.HiddenAtoms.Utri.Gaps
import MonoidProduct.Tropical.HiddenAtoms.Utri.Checks

set_option linter.style.header false

/-!
# Regression checks for the dyadic saturation geometry

On the host `[0, 10)` with atoms `[0, 1)`, `[1, 9)`, `[9, 10)` (payload: the left end), with the
tree of depth `4` (ticks `[0, 16)`, past the host end):

* `ex_nStarts_small`: the node `[4, 6)` is assigned the atom `[1, 9)`, whose center `5` it
  contains, although the atom extends far beyond it on both sides.
* `ex_winSpan_small`: the size-capped scans of `[4, 6)` at its own scale `2` (mass cap `4`)
  miss that lone atom of mass `8`; `ex_small_not_sat`: the node is unsaturated anyway (one
  atom), which is why a missed lone atom never changes a saturation test.
* `ex_nStarts_left`, `ex_winSpan_left`: the node `[0, 8)` is assigned two atoms; its scans at
  its own scale are exact and its paid span `[0, 9)` ends past the node.
* `ex_nStarts_right`, `ex_nStarts_past`: the node `[8, 16)` is assigned the last atom; the
  node `[12, 16)`, past the host end, is assigned nothing.

On ordinary arrays (unit atoms, `TwoStream.unitArr`) of length `2^D`:

* `unit_nStarts`: a node is assigned exactly its positions.
* `unit_nprod_eq`: the word of a node is the array development's node product
  `DyadicNode.product`.
* `unit_nodeSat_iff`, `unit_isHull_iff`: saturation and hulls are the array development's
  `DyadicNode.Saturated` and `DyadicNode.MinimalSaturated`.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular.DyadicChecks

open Finset MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.HiddenAtoms.InterfaceChecks (ex ex_atom ex_stop0 ex_stop1 ex_stop9 ex_starts
  ex_mem_candidates)
open MonoidProduct.HiddenAtoms.TwoStream (unitArr)
open MonoidProduct.HiddenAtoms.Unitriangular.Checks (unitLetter)

/-! ## The example host -/

section Example

lemma ex_mem_cStarts {a b : ℝ} {s : ℕ} :
    s ∈ cStarts ex () a b ↔ (s = 0 ∧ a ≤ 1 / 2 ∧ 1 / 2 < b) ∨
      (s = 1 ∧ a ≤ 5 ∧ 5 < b) ∨ (s = 9 ∧ a ≤ 19 / 2 ∧ 19 / 2 < b) := by
  rw [mem_cStarts, ex_starts]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, h1, h2⟩
    · left
      simp only [center, ex_stop0] at h1 h2
      norm_num at h1 h2 ⊢
      exact ⟨h1, h2⟩
    · right; left
      simp only [center, ex_stop1] at h1 h2
      norm_num at h1 h2 ⊢
      exact ⟨h1, h2⟩
    · right; right
      simp only [center, ex_stop9] at h1 h2
      norm_num at h1 h2 ⊢
      exact ⟨h1, h2⟩
  · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
    · refine ⟨by simp, ?_⟩
      simp only [center, ex_stop0]
      norm_num
      exact ⟨h1, h2⟩
    · refine ⟨by simp, ?_⟩
      simp only [center, ex_stop1]
      norm_num
      exact ⟨h1, h2⟩
    · refine ⟨by simp, ?_⟩
      simp only [center, ex_stop9]
      norm_num
      exact ⟨h1, h2⟩

/-- The node `[4, 6)` of the tree of depth `4`. -/
def small : DyadicNode 4 := ⟨1, 2, by norm_num, by norm_num⟩

/-- The node `[0, 8)`. -/
def leftHalf : DyadicNode 4 := ⟨3, 0, by norm_num, by norm_num⟩

/-- The node `[8, 16)`. -/
def rightHalf : DyadicNode 4 := ⟨3, 1, by norm_num, by norm_num⟩

/-- The node `[12, 16)`, past the host end. -/
def past : DyadicNode 4 := ⟨2, 3, by norm_num, by norm_num⟩

lemma nlo_small : nlo ex small = 4 := rfl
lemma nhi_small : nhi ex small = 6 := rfl
lemma nlo_leftHalf : nlo ex leftHalf = 0 := rfl
lemma nhi_leftHalf : nhi ex leftHalf = 8 := rfl
lemma nlo_rightHalf : nlo ex rightHalf = 8 := rfl
lemma nhi_rightHalf : nhi ex rightHalf = 16 := rfl
lemma nlo_past : nlo ex past = 12 := rfl
lemma nhi_past : nhi ex past = 16 := rfl

/-- **Center assignment**: the node `[4, 6)` is assigned the large atom `[1, 9)`. -/
theorem ex_nStarts_small : nStarts ex () small = {1} := by
  ext s
  rw [nStarts, nlo_small, nhi_small, ex_mem_cStarts, mem_singleton]
  constructor
  · rintro (⟨-, h, -⟩ | ⟨rfl, -⟩ | ⟨-, -, h⟩) <;> first | rfl | norm_num at h
  · rintro rfl
    exact Or.inr (Or.inl ⟨rfl, by norm_num, by norm_num⟩)

/-- **A missed lone atom**: at the node's own scale the scans of `[4, 6)` report nothing. -/
theorem ex_winSpan_small : winSpan ex 2 4 6 () = none := by
  have h : ex.firstIn () 2 4 6 = none := by
    rw [firstIn_eq_none_iff, eq_empty_iff_forall_notMem]
    intro s hs
    rcases ex_mem_candidates.1 hs with ⟨-, h, -⟩ | ⟨-, -, -, h⟩ | ⟨-, -, h, -⟩ <;> norm_num at h
  rw [winSpan, h]
  rfl

/-- The node `[4, 6)` is unsaturated whatever the letters and the threshold. -/
theorem ex_small_not_sat {k : ℕ} {L : ℕ × ℕ × ℕ → TMat (k + 4)} (hL : ∀ w, IsPure (L w))
    (τ : ℝ) : ¬ NodeSat ex L τ () small := by
  refine not_sat_cprod_of_card_le_one hL τ ?_
  change (nStarts ex () small).card ≤ 1
  rw [ex_nStarts_small, card_singleton]

theorem ex_nStarts_left : nStarts ex () leftHalf = {0, 1} := by
  ext s
  rw [nStarts, nlo_leftHalf, nhi_leftHalf, ex_mem_cStarts]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, h⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · norm_num at h
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, by norm_num, by norm_num⟩
    · exact Or.inr (Or.inl ⟨rfl, by norm_num, by norm_num⟩)

/-- **Exact scans with two atoms**: the paid span of `[0, 8)` at its own scale is `[0, 9)`,
which ends past the node. -/
theorem ex_winSpan_left : winSpan ex 8 0 8 () = some (0, 9) := by
  have h0 : 0 ∈ ex.candidates () 8 0 8 :=
    ex_mem_candidates.2 (Or.inl ⟨rfl, by norm_num⟩)
  have h1 : 1 ∈ ex.candidates () 8 0 8 :=
    ex_mem_candidates.2 (Or.inr (Or.inl ⟨rfl, by norm_num⟩))
  have hf : ex.firstIn () 8 0 8 = some (0, 1, 0) := by
    rw [firstIn_eq_of h0 fun s _ => Nat.zero_le s]
    exact congrArg some (ex_atom 0 0 1 (by simp) (by simp) le_rfl (by norm_num) (by decide))
  have hl : ex.lastIn () 8 0 8 = some (1, 9, 1) := by
    rw [lastIn_eq_of h1 fun s hs => ?_]
    · exact congrArg some (ex_atom 1 1 9 (by simp) (by simp) le_rfl (by norm_num) (by decide))
    · rcases ex_mem_candidates.1 hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, h, -⟩
      · exact Nat.zero_le 1
      · exact le_rfl
      · norm_num at h
  rw [winSpan, hf, hl]
  rfl

theorem ex_nStarts_right : nStarts ex () rightHalf = {9} := by
  ext s
  rw [nStarts, nlo_rightHalf, nhi_rightHalf, ex_mem_cStarts, mem_singleton]
  constructor
  · rintro (⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨rfl, -⟩) <;> first | rfl | norm_num at h
  · rintro rfl
    exact Or.inr (Or.inr ⟨rfl, by norm_num, by norm_num⟩)

/-- **Past the host end** a node is assigned nothing. -/
theorem ex_nStarts_past : nStarts ex () past = ∅ := by
  ext s
  rw [nStarts, nlo_past, nhi_past, ex_mem_cStarts]
  simp only [notMem_empty, iff_false]
  rintro (⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩) <;> norm_num at h

end Example

/-! ## Ordinary arrays -/

section Unit

variable {V : Type} {n D k : ℕ}

theorem unit_mem_starts {x : Fin n → V} {s : ℕ} : s ∈ (unitArr V n).starts x ↔ s < n := by
  rw [mem_starts, unit_mem_bd]
  change s ≤ n ∧ s < n ↔ s < n
  omega

/-- **A node of an ordinary array is assigned exactly its positions.** -/
theorem unit_nStarts (x : Fin n → V) (u : DyadicNode D) :
    nStarts (unitArr V n) x u = (Ico u.lo u.hi).filter (· < n) := by
  ext s
  rw [nStarts, mem_cStarts, mem_filter, mem_Ico, unit_mem_starts]
  constructor
  · rintro ⟨hs, h1, h2⟩
    have hc : (unitArr V n).center x s = s + 1 / 2 := by
      rw [center, unit_stop hs]
      push_cast
      ring
    rw [hc] at h1 h2
    have h1' : (u.lo : ℝ) < s + 1 := by
      have : ((nlo (unitArr V n) u : ℕ) : ℝ) = u.lo := by simp [nlo, unitPartition]
      linarith
    have h2' : (s : ℝ) < u.hi := by
      have : ((nhi (unitArr V n) u : ℕ) : ℝ) = u.hi := by simp [nhi, unitPartition]
      linarith
    refine ⟨⟨?_, ?_⟩, hs⟩
    · exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h1')
    · exact_mod_cast h2'
  · rintro ⟨⟨h1, h2⟩, hs⟩
    refine ⟨hs, ?_, ?_⟩
    · rw [center, unit_stop hs]
      simp only [nlo, unitPartition, zero_add]
      push_cast
      have : (u.lo : ℝ) ≤ s := by exact_mod_cast h1
      linarith
    · rw [center, unit_stop hs]
      simp only [nhi, unitPartition, zero_add]
      push_cast
      have : (s : ℝ) + 1 ≤ u.hi := by exact_mod_cast h2
      linarith

/-- **On ordinary arrays the word of a node is the array node product.** -/
theorem unit_nprod_eq [Fintype V] [DecidableEq V] (M : V → TMat k) (x : Fin (2 ^ D) → V)
    (u : DyadicNode D) :
    nprod (unitArr V (2 ^ D)) (unitLetter M) u x = DyadicNode.product M x u := by
  obtain ⟨j, p, hj, hp⟩ := u
  unfold DyadicNode.product
  induction j generalizing p with
  | zero =>
    have hp' : p < 2 ^ D := by simpa using hp
    have hs : nStarts (unitArr V (2 ^ D)) x ⟨0, p, hj, hp⟩ = {p} := by
      rw [unit_nStarts]
      ext s
      simp only [mem_filter, mem_Ico, mem_singleton, DyadicNode.lo, DyadicNode.hi, pow_zero,
        mul_one]
      omega
    rw [nprod, cprod_single _ hs, unit_locate hp']
    simp [unitLetter, nodeProd, hp']
  | succ j ih =>
    have h0 : 0 < (⟨j + 1, p, hj, hp⟩ : DyadicNode D).height := Nat.succ_pos j
    rw [nprod_split _ _ h0]
    exact congrArg₂ tmul (ih (2 * p) _ _) (ih (2 * p + 1) _ _)

/-- **Saturation on ordinary arrays** is the array development's saturation. -/
theorem unit_nodeSat_iff [Fintype V] [DecidableEq V] (M : V → TMat (k + 4))
    (x : Fin (2 ^ D) → V) (τ : ℝ) (u : DyadicNode D) :
    NodeSat (unitArr V (2 ^ D)) (unitLetter M) τ x u ↔ DyadicNode.Saturated M x τ u := by
  rw [NodeSat, unit_nprod_eq]
  rfl

/-- **Hulls on ordinary arrays** are the array development's minimal saturated nodes. -/
theorem unit_isHull_iff [Fintype V] [DecidableEq V] (M : V → TMat (k + 4))
    (x : Fin (2 ^ D) → V) (τ : ℝ) (u : DyadicNode D) :
    IsHull (unitArr V (2 ^ D)) (unitLetter M) τ x u ↔ DyadicNode.MinimalSaturated M x τ u := by
  have h : NodeSat (unitArr V (2 ^ D)) (unitLetter M) τ x = DyadicNode.Saturated M x τ :=
    funext fun v => propext (unit_nodeSat_iff M x τ v)
  rw [IsHull, h]
  rfl

end Unit

end MonoidProduct.HiddenAtoms.Unitriangular.DyadicChecks
