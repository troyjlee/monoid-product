import MonoidProduct.Tropical.DyadicMidpointPrograms

set_option linter.style.header false

/-!
# Excluding the actual known last hull by public clipping

For an actual rightmost intrinsic minimal hull `q`, all other intrinsic
minimal hulls end at or before `q.lo`. Their midpoints are strictly before
`q.lo`, whereas `q`'s own midpoint is strictly after it. Therefore replacing
the inclusive right midpoint endpoint `b` by `min b q.lo` excludes exactly
the known last hull, without renumbering the remaining original family.
The original cap is retained, rather than reset from the clipped width.
-/

namespace MonoidProduct.DyadicNode.MidpointHullSearch

open WindowHullSearch

variable {L : ℕ}

/-- Every intrinsic minimal hull other than the actual rightmost hull ends
before that hull starts, including the adjacent case. -/
theorem hi_le_knownLast_lo {S : DyadicNode L → Prop} {q u : DyadicNode L}
    (hq : Last S 0 (2 ^ L) q) (hu : Minimal S u) (hne : u ≠ q) : u.hi ≤ q.lo := by
  have hw : u.positions ⊆ window L 0 (2 ^ L) :=
    (positions_subset_window_iff u 0 (2 ^ L)).mpr ⟨Nat.zero_le _, u.hi_le_length⟩
  exact hi_le_lo_of_disjoint_of_hi_le (hu.disjoint hq.1 hne) (hq.2.2 u hu hw)

/-- Clipping before the known last hull's start preserves every other
eligible midpoint and removes exactly that last hull, with the cap unchanged. -/
theorem eligible_clip_iff {S : DyadicNode L → Prop} {q : DyadicNode L}
    (hq : Last S 0 (2 ^ L) q) (a b R : ℕ) (u : DyadicNode L) :
    Eligible S a (min b q.lo) R u ↔ Eligible S a b R u ∧ u ≠ q := by
  constructor
  · rintro ⟨hu, hf⟩
    have hbound := min_le_left b q.lo
    have hclip := min_le_right b q.lo
    have hp := q.lo_lt_hi
    refine ⟨⟨hu, ?_⟩, ?_⟩
    · dsimp [Fits, midpoint2] at hf ⊢
      omega
    · intro he
      subst u
      dsimp [Fits, midpoint2] at hf
      omega
  · rintro ⟨⟨hu, hf⟩, hne⟩
    have hs := hi_le_knownLast_lo hq hu hne
    have hp := u.lo_lt_hi
    refine ⟨hu, ?_⟩
    dsimp [Fits, midpoint2] at hf ⊢
    omega

/-- Canonical first/last midpoint among the unknown family obtained by
removing only the actual known last hull. -/
def UnknownExtreme (last : Bool) (S : DyadicNode L → Prop)
    (a b R : ℕ) (q u : DyadicNode L) : Prop :=
  (Eligible S a b R u ∧ u ≠ q) ∧
    ∀ v, Eligible S a b R v → v ≠ q → key last u ≤ key last v

/-- The clipped canonical specification equals the unknown-family one. -/
theorem extreme_clip_iff {S : DyadicNode L → Prop} {q : DyadicNode L}
    (hq : Last S 0 (2 ^ L) q) (last : Bool) (a b R : ℕ) (u : DyadicNode L) :
    Extreme last S a (min b q.lo) R u ↔ UnknownExtreme last S a b R q u := by
  simp only [Extreme, UnknownExtreme, eligible_clip_iff hq, and_imp]

/-- A clipped search computes exactly the canonical unknown midpoint, keeping
the original cap even when clipping shortens or empties the window. -/
theorem search_clip_eq_some_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (last : Bool) (a b R : ℕ) (hwidth : b - a ≤ R) (u : DyadicNode L) :
    search last test a (min b q.lo) R = some u ↔ UnknownExtreme last S a b R q u := by
  rw [search_eq_some_iff test hexact hmono hleaf last a (min b q.lo) R
    (by have := min_le_left b q.lo; omega), extreme_clip_iff hq]

/-- The clipping hypothesis can be furnished by the executable full-word
last-hull search rather than by an assumed hidden delimiter family. -/
theorem search_clip_of_lastCover {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : lastViaCover test 0 (2 ^ L) = some q)
    (last : Bool) (a b R : ℕ) (hwidth : b - a ≤ R) (u : DyadicNode L) :
    search last test a (min b q.lo) R = some u ↔ UnknownExtreme last S a b R q u :=
  search_clip_eq_some_iff test hexact hmono hleaf
    (lastViaCover_sound test hexact hmono hleaf 0 (2 ^ L) hq) last a b R hwidth u

/-- Clipping preserves the original `56√W` bound when its cap remains `4W`.
This is the actual interpreted trace bound, even if clipping empties the window. -/
theorem clipped_program_four_width_sqrt_bound (last : Bool)
    (test : DyadicNode L → Bool) (a b cut : ℕ) :
    (((NodeProgram.run test (program last L a (min b cut) (4 * (b - a)))).2).map
      (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
        56 * Real.sqrt ((b - a : ℕ) : ℝ) := by
  rw [run_program]
  have h := trace_sqrt_length_bound last test a (min b cut) (4 * (b - a))
  have hw : min b cut - a ≤ b - a := Nat.sub_le_sub_right (min_le_left b cut) a
  have hs := Real.sqrt_le_sqrt (Nat.cast_le.mpr hw :
    ((min b cut - a : ℕ) : ℝ) ≤ (b - a : ℕ))
  have hfour : Real.sqrt ((4 * (b - a) : ℕ) : ℝ) = 2 * Real.sqrt ((b - a : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (4 : ℕ))]
    norm_num only [Nat.cast_ofNat]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hfour] at h
  linarith

end MonoidProduct.DyadicNode.MidpointHullSearch
