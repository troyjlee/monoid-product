import MonoidProduct.Stock.ColoredValidityPrimitives

set_option linter.style.header false
set_option maxSynthPendingDepth 32
set_option linter.unusedSectionVars false

/-!
# Exact validity duals for every primary label

Pair labels use two physical records. Whole-compatible labels use extrema.
Erasure labels use extrema on the erased band, its two guards, and one
canonical-right-prefix compatibility test. Structural invalidity is rejected
without queries, and the verifier load is charged to the emitted band size.
-/
namespace MonoidProduct.ColoredInversion
open QuantumQueryComplexity

variable {n : ℕ} {V : Type} [Fintype V] [LinearOrder V]

/-- The immediate left guard, or the idle sentinel at the physical left endpoint. -/
def leftGuardRecord (l : Fin (n + 1)) (x : CWord n V) : CRecord V :=
  if h : 0 < l.val then x ⟨l.val - 1, by have := l.isLt; omega⟩ else .idle

/-- The immediate right guard, or the idle sentinel at the physical right endpoint. -/
def rightGuardRecord (r : Fin (n + 1)) (x : CWord n V) : CRecord V :=
  if h : r.val < n then x ⟨r.val, h⟩ else .idle

/-- One known guard coordinate costs a constant number of physical queries. -/
theorem hasDual_leftGuardRecord (l : Fin (n + 1)) : HasDual (leftGuardRecord (V := V) l) 2 := by
  by_cases h : 0 < l.val
  · exact (hasDual_ofCoord ⟨l.val - 1, by have := l.isLt; omega⟩ (id : CRecord V → CRecord V)).ofEq
      (fun x => by simp [leftGuardRecord, h])
  · exact (hasDual_const (f := leftGuardRecord (V := V) l)
      (fun x y => by simp [leftGuardRecord, h])).mono (by norm_num)

/-- The right endpoint guard has the same constant physical-query cost. -/
theorem hasDual_rightGuardRecord (r : Fin (n + 1)) : HasDual (rightGuardRecord (V := V) r) 2 := by
  by_cases h : r.val < n
  · exact (hasDual_ofCoord ⟨r.val, h⟩ (id : CRecord V → CRecord V)).ofEq
      (fun x => by simp [rightGuardRecord, h])
  · exact (hasDual_const (f := rightGuardRecord (V := V) r)
      (fun x y => by simp [rightGuardRecord, h])).mono (by norm_num)

/-- Equal extrema and the same left guard determine the strict left-guard predicate. -/
theorem leftGuard_determined (l r : Fin (n + 1)) (x y : CWord n V)
    (he : extremaData (interval n l.val r.val) x = extremaData (interval n l.val r.val) y)
    (hg : leftGuardRecord l x = leftGuardRecord l y) : LeftGuard x l.val r.val ↔ LeftGuard y l.val r.val := by
  suffices h : ∀ x y : CWord n V,
      extremaData (interval n l.val r.val) x = extremaData (interval n l.val r.val) y →
      leftGuardRecord l x = leftGuardRecord l y → LeftGuard x l.val r.val → LeftGuard y l.val r.val from
    ⟨h x y he hg, h y x he.symm hg.symm⟩
  intro x y he hg hx hl
  obtain ⟨g, hgv, k, hk, a, b, hgb, hka, hab⟩ := hx hl
  have hidx : (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin n) = g := Fin.ext hgv.symm
  have hxy : x g = y g := by simpa [leftGuardRecord, hl, hidx] using hg
  obtain ⟨k', hk', a', hka', ha'b⟩ := (red_below_determined _ x y he b).mp ⟨k, hk, a, hka, hab⟩
  exact ⟨g, hgv, k', hk', a', b, hxy.symm.trans hgb, hka', ha'b⟩

/-- Equal extrema and the same right guard determine the strict right-guard predicate. -/
theorem rightGuard_determined (l r : Fin (n + 1)) (x y : CWord n V)
    (he : extremaData (interval n l.val r.val) x = extremaData (interval n l.val r.val) y)
    (hg : rightGuardRecord r x = rightGuardRecord r y) : RightGuard x l.val r.val ↔ RightGuard y l.val r.val := by
  suffices h : ∀ x y : CWord n V,
      extremaData (interval n l.val r.val) x = extremaData (interval n l.val r.val) y →
      rightGuardRecord r x = rightGuardRecord r y → RightGuard x l.val r.val → RightGuard y l.val r.val from
    ⟨h x y he hg, h y x he.symm hg.symm⟩
  intro x y he hg hx hr
  obtain ⟨g, hgv, k, hk, a, b, hga, hkb, hab⟩ := hx hr
  have hidx : (⟨r.val, hr⟩ : Fin n) = g := Fin.ext hgv.symm
  have hxy : x g = y g := by simpa [rightGuardRecord, hr, hidx] using hg
  obtain ⟨k', hk', b', hkb', hab'⟩ := (blue_above_determined _ x y he a).mp ⟨k, hk, b, hkb, hab⟩
  exact ⟨g, hgv, k', hk', a, b', hxy.symm.trans hga, hkb', hab'⟩

/-- The extra right-prefix test is vacuous when the band reaches the physical endpoint. -/
def canonicalRightSet (p : Fin n) (r : Fin (n + 1)) : Finset (Fin n) :=
  if r.val < n then interval n p.val (r.val + 1) else ∅

/-- Exact data sufficient to determine every erasure-label validity condition. -/
noncomputable def erasureVerifierData (p : Fin n) (l r : Fin (n + 1)) (x : CWord n V) :=
  (((extremaData (interval n l.val r.val) x, leftGuardRecord l x), rightGuardRecord r x),
    compatibleBool (canonicalRightSet p r) x)

/-- Erasure validity is determined by local extrema, two guards, and one prefix test. -/
theorem erasureValid_determined (p : Fin n) (l r : Fin (n + 1)) (x y : CWord n V)
    (he : erasureVerifierData p l r x = erasureVerifierData p l r y) :
    PrimaryValid x (.erase p l r) ↔ PrimaryValid y (.erase p l r) := by
  have heE := congrArg (fun z => z.1.1.1) he
  have heL := congrArg (fun z => z.1.1.2) he
  have heR := congrArg (fun z => z.1.2) he
  have heP := congrArg (fun z => z.2) he
  have hc : Compatible x (interval n l.val r.val) ↔ Compatible y (interval n l.val r.val) :=
    compatible_determined _ x y heE
  have hl := leftGuard_determined l r x y heE heL
  have hr := rightGuard_determined l r x y heE heR
  have hg : Guarded x l.val r.val ↔ Guarded y l.val r.val := by
    constructor
    · intro h; exact ⟨h.nonempty, h.endpoint, hc.mp h.compatible, hl.mp h.left, hr.mp h.right⟩
    · intro h; exact ⟨h.nonempty, h.endpoint, hc.mpr h.compatible, hl.mpr h.left, hr.mpr h.right⟩
  have hp : (r.val < n → ¬ Compatible x (interval n p.val (r.val + 1))) ↔
      (r.val < n → ¬ Compatible y (interval n p.val (r.val + 1))) := by
    by_cases h : r.val < n
    · have heC : Compatible x (interval n p.val (r.val + 1)) ↔ Compatible y (interval n p.val (r.val + 1)) := by
        change compatibleBool (canonicalRightSet p r) x = compatibleBool (canonicalRightSet p r) y at heP
        unfold compatibleBool at heP
        have ht := decide_eq_decide.mp heP
        simpa only [canonicalRightSet, if_pos h] using ht
      simp only [h, true_implies, not_congr heC]
    · simp [h]
  simp only [PrimaryValid, hg, hp]

local instance erasureDataPairDecidableEq :
    DecidableEq (((WithTop V)ᵒᵈ × WithBot V) × CRecord V) := inferInstance
local instance erasureDataTripleDecidableEq :
    DecidableEq ((((WithTop V)ᵒᵈ × WithBot V) × CRecord V) × CRecord V) := inferInstance
local instance erasureDataDecidableEq :
    DecidableEq (((((WithTop V)ᵒᵈ × WithBot V) × CRecord V) × CRecord V) × Bool) := inferInstance

/-- An erasure verifier uses only a constant times the square root of its band size. -/
theorem hasDual_erasureVerifierData (p : Fin n) (l r : Fin (n + 1))
    (hlp : l.val ≤ p.val) (hpr : p.val < r.val) :
    HasDual (erasureVerifierData (V := V) p l r)
      (1560 * Real.sqrt (r.val - l.val : ℕ)) := by
  have hrn : r.val ≤ n := by have := r.isLt; omega
  have hd : 1 ≤ r.val - l.val := by omega
  have hs1 : 1 ≤ Real.sqrt (r.val - l.val : ℕ) := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  have hE : HasDual (extremaData (V := V) (interval n l.val r.val))
      (96 * Real.sqrt (r.val - l.val : ℕ)) := by
    simpa only [card_interval hrn] using hasDual_extremaData (V := V) (interval n l.val r.val)
  have hL := (hasDual_leftGuardRecord (V := V) l).mono (show 2 ≤ 2 * Real.sqrt (r.val - l.val : ℕ) by linarith)
  have hR := (hasDual_rightGuardRecord (V := V) r).mono (show 2 ≤ 2 * Real.sqrt (r.val - l.val : ℕ) by linarith)
  have hcard : (canonicalRightSet p r).card ≤ 2 * (r.val - l.val) := by
    by_cases hr : r.val < n
    · rw [canonicalRightSet, if_pos hr, card_interval (by omega)]
      omega
    · simp [canonicalRightSet, hr]
  have hs : Real.sqrt ((canonicalRightSet p r).card : ℝ) ≤ 2 * Real.sqrt (r.val - l.val : ℕ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hc : ((canonicalRightSet p r).card : ℝ) ≤ 2 * (r.val - l.val : ℕ) := by exact_mod_cast hcard
    nlinarith [Nat.cast_nonneg (r.val - l.val) (α := ℝ)]
  have hP : HasDual (compatibleBool (V := V) (canonicalRightSet p r))
      (384 * Real.sqrt (r.val - l.val : ℕ)) :=
    (hasDual_compatible _).mono (by nlinarith)
  have h := hasDual_pair (by positivity) (by positivity)
    (hasDual_pair (by positivity) (by positivity)
      (hasDual_pair (by positivity) (by positivity) hE hL) hR) hP
  convert h using 1 <;> first | rfl | ring

/-- Exact primary-label validity has a dual bounded by its emitted label's
verifier scale, even when the label is wrong on the current input. -/
theorem hasDual_primaryValid (label : PrimaryLabel n) :
    HasDual (fun x : CWord n V => primaryValid x label) (4096 * primaryVerifierScale label) := by
  classical
  cases label with
  | fail =>
      exact (hasDual_const (f := fun x : CWord n V => primaryValid x .fail)
        (fun x y => by simp [primaryValid, PrimaryValid]; rfl)).mono (by simp [primaryVerifierScale])
  | pair i j =>
      have h := HasDual.combine₂ (fun a b : CRecord V =>
        decide (i < j ∧ ∃ u v, a = .red u ∧ b = .blue v ∧ u < v))
        (by norm_num) (by norm_num) (hasDual_ofCoord i id) (hasDual_ofCoord j id)
      have he := h.ofEq (g := fun x : CWord n V => primaryValid x (.pair i j))
        (fun x => by simp [primaryValid, PrimaryValid, IsWitness])
      exact he.mono (by norm_num [primaryVerifierScale])
  | zero =>
      have h := hasDual_compatible (V := V) (interval n 0 n)
      have he := h.ofEq (g := fun x : CWord n V => primaryValid x .zero)
        (fun x => by simp [primaryValid, PrimaryValid, compatibleBool]; rfl)
      exact he.mono (by
        simp only [primaryVerifierScale, card_interval le_rfl, Nat.sub_zero]
        have := Real.sqrt_nonneg (n : ℝ)
        nlinarith)
  | erase p l r =>
      by_cases hs : CentralPivot n p ∧ l.val ≤ p.val ∧ p.val < r.val ∧ (0 < l.val ∨ r.val < n)
      · have h := (hasDual_erasureVerifierData (V := V) p l r hs.2.1 hs.2.2.1).postcomp_of_determined
          (by positivity) (g := fun x => primaryValid x (.erase p l r))
          (fun x y hxy => by simp only [primaryValid, Bool.decide_congr (erasureValid_determined p l r x y hxy)])
        exact h.mono (by dsimp [primaryVerifierScale]; have := Real.sqrt_nonneg (r.val - l.val : ℕ); nlinarith)
      · have hz (x : CWord n V) : primaryValid x (.erase p l r) = false := by
          simp only [primaryValid, decide_eq_false_iff_not]
          intro hv
          exact hs ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩
        exact (hasDual_const (fun x y => by rw [hz x, hz y])).mono
          (by dsimp [primaryVerifierScale]; positivity)

end MonoidProduct.ColoredInversion
