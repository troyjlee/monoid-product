import MonoidProduct.Tropical.PaidDerivedAuxiliary

set_option linter.style.header false

/-! # Public small-erasure gate for actual auxiliary discovery
The decision uses only the public pivot cell, retained host endpoints, and paid
boundary coordinates. Large erasures and terminal hosts execute no auxiliary
queries. This is the small-erasure preparation step of `lem:ut-hidden-or`.
-/
namespace MonoidProduct.DyadicNode.PaidSmallAuxiliary
open PaidBlockLocator PaidAuxiliaryCalls PaidAuxiliaryHistory
open PaidDerivedAuxiliary PaidPrimaryHistory
open Tropical Tropical.ExactHistory Tropical.LocalQuery
open scoped BigOperators

/-- Executable small-central test. All numbers are public retained coordinates;
the hidden original block ordinal is not an argument. -/
def Gate {L : ℕ} (lo m c : ℕ) (d : Boundary L × Boundary L) : Prop :=
  1 < m ∧ lo ≤ d.1.coordinate / 2 ∧ d.1.coordinate / 2 ≤ c + 1 ∧
  c + 1 ≤ d.2.coordinate / 2 ∧ d.2.coordinate / 2 ≤ lo + m ∧
  3 * m ≤ 8 * (c + 1 - lo) ∧ 8 * (c + 1 - lo) ≤ 5 * m ∧
  8 * (d.2.coordinate / 2 - d.1.coordinate / 2) ≤ m

/-- The public gate is decidable without any hidden-block predicate. -/
instance {L : ℕ} (lo m c : ℕ) (d : Boundary L × Boundary L) :
    Decidable (Gate lo m c d) := inferInstanceAs (Decidable (_ ∧ _))

/-- Central small erasures leave both physical children at least one quarter
of the parent, in the integer-coordinate form of `central_small_lower`. -/
theorem gate_lower {L lo m c : ℕ} {d : Boundary L × Boundary L}
    (hg : Gate lo m c d) :
    m ≤ 4 * (d.1.coordinate / 2 - lo) ∧
      m ≤ 4 * (lo + m - d.2.coordinate / 2) := by
  unfold Gate at hg
  omega

/-- A terminal retained host skips auxiliary preparation. -/
theorem terminal_not_gate {L lo m c : ℕ} {d : Boundary L × Boundary L}
    (hm : m ≤ 1) : ¬ Gate lo m c d := by
  intro hg
  exact (Nat.not_lt_of_ge hm) hg.1

/-- Large paid erasures skip auxiliary preparation. -/
theorem large_not_gate {L lo m c : ℕ} {d : Boundary L × Boundary L}
    (hd : m < 8 * (d.2.coordinate / 2 - d.1.coordinate / 2)) :
    ¬ Gate lo m c d := by
  unfold Gate
  omega

variable {L N : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
  {h : ∀ x, 0 < hullCount (S x)} {lo m : ℕ}

/-- On a true retained history containing a central public pivot, the executable
gate is exactly the physical small-erasure test. All containment conditions are
derived from the paid descriptor and original integral cuts. -/
theorem gate_iff_small (G : RetainedHost S h lo m) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (c : ℕ) (d : Boundary L × Boundary L) (hm : 1 < m)
    (hc : 3 * (m : ℝ) ≤ 8 * ((c + 1 : ℝ) - lo) ∧
      8 * ((c + 1 : ℝ) - lo) ≤ 5 * (m : ℝ))
    (x : Fiber S h i d)
    (hp : (c + 1 : ℝ) ∈ (physicalFamily (S x.val) (h x.val)).logicalBlock (i x.val)) :
    Gate lo m c d ↔ 8 * (physicalFamily (S x.val) (h x.val)).mass (i x.val) ≤ m := by
  let K := PaidRetainedHosts.RetainedHost.comap G (fun y : Fiber S h i d => y.val)
  have ha (y : Fiber S h i d) : d.1 = physicalBoundary (S y.val) (h y.val) (i y.val) :=
    (congrArg Prod.fst y.property).symm
  have hb (y : Fiber S h i d) : d.2 = physicalBoundary (S y.val) (h y.val) (i y.val + 1) :=
    (congrArg Prod.snd y.property).symm
  have hg := PaidRetainedHosts.RetainedHost.label_geometry K (fun y => i y.val)
    (fun y => hin y.val) d.1 d.2 ha hb x
  have hcount := h x.val
  have hi : i x.val + 1 ≤ hullCount (S x.val) - 1 + 1 := by
    have := hin x.val; have := (G.host x.val).bounded; omega
  have he₁ : ((d.1.coordinate / 2 : ℕ) : ℝ) =
      (physicalFamily (S x.val) (h x.val)).logicalCut (i x.val) := by
    rw [ha x, ← PaidRetainedHosts.cut_eq_boundary (h x.val) (G.cuts x.val) (by omega),
      (G.cuts x.val).agrees _ (by omega)]
  have he₂ : ((d.2.coordinate / 2 : ℕ) : ℝ) =
      (physicalFamily (S x.val) (h x.val)).logicalCut (i x.val + 1) := by
    rw [hb x, ← PaidRetainedHosts.cut_eq_boundary (h x.val) (G.cuts x.val) (by omega),
      (G.cuts x.val).agrees _ hi]
  have hp₁ : d.1.coordinate / 2 ≤ c + 1 := by
    have ht := hp.1.le
    rw [← he₁] at ht
    exact_mod_cast ht
  have hp₂ : c + 1 ≤ d.2.coordinate / 2 := by
    have ht := hp.2
    rw [← he₂] at ht
    exact_mod_cast ht
  have hlo : lo ≤ c + 1 := hg.1.trans hp₁
  have hc' : 3 * m ≤ 8 * (c + 1 - lo) ∧ 8 * (c + 1 - lo) ≤ 5 * m := by
    have h₁ : (3 * m : ℕ) ≤ 8 * (c + 1 - lo) := by
      exact_mod_cast (show (3 : ℝ) * m ≤ 8 * ((c + 1 - lo : ℕ) : ℝ) by
        simpa only [Nat.cast_sub hlo, Nat.cast_add, Nat.cast_one] using hc.1)
    have h₂ : 8 * (c + 1 - lo) ≤ 5 * m := by
      exact_mod_cast (show (8 : ℝ) * ((c + 1 - lo : ℕ) : ℝ) ≤ 5 * m by
        simpa only [Nat.cast_sub hlo, Nat.cast_add, Nat.cast_one] using hc.2)
    exact ⟨h₁, h₂⟩
  have he : (((d.2.coordinate / 2 - d.1.coordinate / 2 : ℕ) : ℝ)) =
      (physicalFamily (S x.val) (h x.val)).mass (i x.val) := by
    rw [Nat.cast_sub hg.2.1.le, he₁, he₂]
    rfl
  have hs : 8 * (d.2.coordinate / 2 - d.1.coordinate / 2) ≤ m ↔
      8 * (physicalFamily (S x.val) (h x.val)).mass (i x.val) ≤ m := by
    rw [← he]
    exact_mod_cast (Iff.rfl : 8 * (d.2.coordinate / 2 - d.1.coordinate / 2) ≤ m ↔ _)
  exact ⟨fun H => hs.mp H.2.2.2.2.2.2.2,
    fun H => ⟨hm, hg.1, hp₁, hp₂, hg.2.2, hc'.1, hc'.2, hs.mpr H⟩⟩

/-- The actual left call is retained only on a small-central paid descriptor. -/
noncomputable def left (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (c : ℕ) (d : Boundary L × Boundary L) :=
  if Gate lo m c d then leftOnFiber G hN i hin d else none

/-- The actual right call uses the same public gate and fresh public seed. -/
noncomputable def right (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (c : ℕ) (d : Boundary L × Boundary L) :=
  if Gate lo m c d then rightOnFiber G hN i hin d else none

/-- An accepted gate executes both genuine child calls, never an empty child. -/
theorem accepted_present (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (c : ℕ) (d : Boundary L × Boundary L) (hg : Gate lo m c d) :
    (left G hN i hin c d).isSome = true ∧
      (right G hN i hin c d).isSome = true := by
  have hlower := gate_lower hg
  have hgl : lo < d.1.coordinate / 2 ∧ d.1.coordinate / 2 ≤ lo + m := by
    unfold Gate at hg; omega
  have hgr : lo ≤ d.2.coordinate / 2 ∧ d.2.coordinate / 2 < lo + m := by
    unfold Gate at hg; omega
  simp [left, right, hg, leftOnFiber, rightOnFiber,
    PaidDerivedAuxiliary.left, PaidDerivedAuxiliary.right, hgl, hgr]

/-- A rejected public gate executes two pure returns, with zero profile. -/
theorem skipped (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (c : ℕ) (d : Boundary L × Boundary L) (hg : ¬ Gate lo m c d)
    (q : DyadicNode L) (r : PublicCellSeeds.Seed N) (A : ℝ) (x : Fiber S h i d) :
    program (left G hN i hin c d) q r = .pure (none, none) ∧
    program (right G hN i hin c d) q r = .pure (none, none) ∧
    profile (left G hN i hin c d) A r x +
      profile (right G hN i hin c d) A r x = 0 := by
  simp [left, right, hg, program, profile]

/-- The gated actual calls inherit the proved own-host expected charges. -/
theorem expected_profile (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (c : ℕ) (d : Boundary L × Boundary L) (A : ℝ) (x : Fiber S h i d) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
      (profile (left G hN i hin c d) A r x +
        profile (right G hN i hin c d) A r x)) ≤
      charge (left G hN i hin c d) A x + charge (right G hN i hin c d) A x :=
  expected_pair_profile _ _ A x

/-- A retained host's real mass is its public integer length. -/
theorem retained_mass (G : RetainedHost S h lo m) (x : X) :
    (G.host x).mass = (m : ℝ) := by
  exact ((G.cuts x).length_eq (G.host x).ordered (G.host x).bounded).symm.trans
    (congrArg (fun n : ℕ => (n : ℝ)) (G.length_eq x))

/-- Quarter-size children convert their own potential-per-mass charges to the
parent denominator. This elementary step does not assume an averaged load. -/
theorem quarter_charge {M a b p q P A : ℝ} (hM : 0 < M) (hA : 0 ≤ A)
    (ha : M ≤ 4 * a) (hb : M ≤ 4 * b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p + q ≤ P) :
    14336 * A * p / a + 14336 * A * q / b ≤ 4 * 14336 * A * P / M := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hl : 14336 * A * p / a ≤ 4 * 14336 * A * p / M := by
    apply (div_le_div_iff₀ ha0 hM).mpr
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 14336) hA) hp]
  have hr : 14336 * A * q / b ≤ 4 * 14336 * A * q / M := by
    apply (div_le_div_iff₀ hb0 hM).mpr
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 14336) hA) hq]
  calc
    _ ≤ 4 * 14336 * A * p / M + 4 * 14336 * A * q / M := add_le_add hl hr
    _ = 4 * 14336 * A * (p + q) / M := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by positivity)) hM.le

/-- On the small-central branch both children are genuine; their potential
sum is bounded by the original parent's potential by literal block erasure. -/
theorem charges_le (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (c : ℕ) (d : Boundary L × Boundary L) (A : ℝ) (hA : 0 ≤ A)
    (x : Fiber S h i d) :
    charge (left G hN i hin c d) A x + charge (right G hN i hin c d) A x ≤
      4 * 14336 * A * (G.host x.val).pot / (m : ℝ) := by
  classical
  have hpot := (NeighborBlockGeometry.potential_bounds
    (physicalFamily (S x.val) (h x.val))
    (G.host x.val).ordered (G.host x.val).bounded).1
  by_cases hg : Gate lo m c d
  · have hlower := gate_lower hg
    have hgl : lo < d.1.coordinate / 2 ∧ d.1.coordinate / 2 ≤ lo + m := by
      unfold Gate at hg; omega
    have hgr : lo ≤ d.2.coordinate / 2 ∧ d.2.coordinate / 2 < lo + m := by
      unfold Gate at hg; omega
    simp only [left, right, ite_eq_left hg, leftOnFiber, rightOnFiber,
      PaidDerivedAuxiliary.left, PaidDerivedAuxiliary.right,
      dite_eq_left hgl, dite_eq_left hgr, charge]
    rw [retained_mass, retained_mass]
    apply quarter_charge (M := (m : ℝ))
    · exact_mod_cast (by have := hg.1; omega : 0 < m)
    · exact hA
    · exact_mod_cast hlower.1
    · exact_mod_cast hlower.2
    · change 0 ≤ NeighborBlockGeometry.potential _ (G.host x.val).left (i x.val)
      exact (NeighborBlockGeometry.potential_bounds _ (by
        have := hin x.val; omega) (by
        have := hin x.val; have := (G.host x.val).bounded; omega)).1
    · change 0 ≤ NeighborBlockGeometry.potential _ (i x.val + 1) (G.host x.val).right
      exact (NeighborBlockGeometry.potential_bounds _ (by
        have := hin x.val; omega) (G.host x.val).bounded).1
    · change NeighborBlockGeometry.potential _ (G.host x.val).left (i x.val) +
        NeighborBlockGeometry.potential _ (i x.val + 1) (G.host x.val).right ≤
        NeighborBlockGeometry.potential _ (G.host x.val).left (G.host x.val).right
      rw [NeighborBlockGeometry.potential_split _ (hin x.val).1 (hin x.val).2]
      apply sub_le_self
      unfold NeighborPotential.massPotential
      apply mul_nonneg
      · exact (PhysicalBlocks.HullFamily.mass_pos _ (by
          have := hin x.val; have := (G.host x.val).bounded; omega)).le
      · exact Real.sqrt_nonneg _
  · simp only [left, right, ite_eq_right hg, charge, add_zero]
    exact div_nonneg (mul_nonneg (by positivity) hpot) (Nat.cast_nonneg _)

/-- Expected preparation for the actual gated calls is at most
`4 * 14336 * A * P/M`, derived from uniform-cell sampling and physical splitting. -/
theorem expected_profile_le (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (c : ℕ) (d : Boundary L × Boundary L) (A : ℝ) (hA : 0 ≤ A)
    (x : Fiber S h i d) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
      (profile (left G hN i hin c d) A r x +
        profile (right G hN i hin c d) A r x)) ≤
      4 * 14336 * A * (G.host x.val).pot / (m : ℝ) :=
  (expected_profile G hN i hin c d A x).trans (charges_le G hN i hin c d A hA x)

/-- Decode an executed optional call. The skipped branch yields the fixed
observation zero, suitable for the large-erasure continuation inequality. -/
noncomputable def sample (child : Option (Child S h N)) (test : DyadicNode L → Bool)
    (q : DyadicNode L) (r : PublicCellSeeds.Seed N) : ℝ :=
  match child with
  | none => 0
  | some child => observation child.size (NodeProgram.run test (program (some child) q r)).1

/-- Rejected gates have constant zero observations, not unavailable samples. -/
theorem skipped_samples (G : RetainedHost S h lo m) (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (c : ℕ) (d : Boundary L × Boundary L) (hg : ¬ Gate lo m c d)
    (test : DyadicNode L → Bool) (q : DyadicNode L) (r : PublicCellSeeds.Seed N) :
    sample (left G hN i hin c d) test q r = 0 ∧
      sample (right G hN i hin c d) test q r = 0 := by
  simp [left, right, hg, sample]

/-- Every present optional call decodes its true original-host sample. -/
theorem sample_true (child : Child S h N)
    (test : X → DyadicNode L → Bool) (hexact : ∀ x u, test x u = true ↔ S x u)
    (hmono : ∀ x, Hereditary (S x)) (hleaf : ∀ x u, u.height = 0 → ¬ S x u)
    (q : DyadicNode L) (hq : ∀ x, WindowHullSearch.Last (S x) 0 (2 ^ L) q)
    (r : PublicCellSeeds.Seed N) (x : X) :
    sample (some child) (test x) q r =
      (child.geometry.host x).sample (child.geometry.cell child.positive child.bounded r x) :=
  observation_true child test hexact hmono hleaf q hq r x

variable {σ : Type} [Fintype σ] [DecidableEq σ] [Fintype X]

/-- Actual gated auxiliary factors on a paid descriptor fiber, with both child hosts
derived from the parent and its paid labels. Empty children have zero costs.
The root and parent host are prior retained history; no child factor is assumed. -/
theorem widthFour_supported {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (G : RetainedHost (fun x => Saturated letter (read x) τ) h lo m)
    (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (c : ℕ) (d : Boundary L × Boundary L) (r : PublicCellSeeds.Seed N) :
    let leftChild := left G hN i hin c d
    let rightChild := right G hN i hin c d
    let test := fun x : Fiber (fun x => Saturated letter (read x) τ) h i d =>
      fun u => saturationBit τ (u.product letter (read x.val))
    HasSupportedProfile (fun x => read x.val)
      (fun x => ((NodeProgram.run (test x) (program leftChild q r)).1,
        (NodeProgram.run (test x) (program rightChild q r)).1))
      (fun x => callSupport (test x) (program leftChild q r) ∪
        callSupport (test x) (program rightChild q r))
      (fun x => profile leftChild WidthThree.fullDualConstant r x +
        profile rightChild WidthThree.fullDualConstant r x) := by
  classical
  exact widthFour_pair_supported hL
    (fun x : Fiber (fun x => Saturated letter (read x) τ) h i d => read x.val) τ q
    (fun x => hq x.val) (fun x => h x.val)
    (left G hN i hin c d) (right G hN i hin c d) r


end MonoidProduct.DyadicNode.PaidSmallAuxiliary
