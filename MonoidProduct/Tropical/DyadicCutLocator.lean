import MonoidProduct.Tropical.DyadicHulls
import MonoidProduct.Tropical.DyadicGapsBounds
set_option linter.style.header false

/-!
# Crossing-cut geometry in the fixed original dyadic tree

Nodes crossing a physical cut form a single ancestor chain. A length cap
therefore gives a local geometric scan, with a square-root sum of node sizes.
The first saturated crossing node decides whether a minimal saturated hull
crosses that cut, using the two-child test. These are exact geometric and
correctness statements, not implementations of quantum node tests.
-/

namespace MonoidProduct.DyadicNode

variable {L c : ℕ}

/-- A node contains original positions strictly on both sides of the cut
between `c - 1` and `c`. Cuts at either outer endpoint have no crossing node. -/
def Crosses (u : DyadicNode L) (c : ℕ) : Prop :=
  ∃ i j : Fin (2 ^ L), i ∈ u.positions ∧ j ∈ u.positions ∧ i.val < c ∧ c ≤ j.val

/-- Original positions in one dyadic node form a contiguous interval. -/
theorem positions_convex {u : DyadicNode L} {i j t : Fin (2 ^ L)}
    (hi : i ∈ u.positions) (hj : j ∈ u.positions) (hit : i ≤ t) (htj : t ≤ j) :
    t ∈ u.positions := by
  change i ∈ nodeSet L u.height u.prefix at hi
  change j ∈ nodeSet L u.height u.prefix at hj
  change t ∈ nodeSet L u.height u.prefix
  rw [mem_nodeSet] at hi hj ⊢
  have hlo := Nat.div_le_div_right (c := 2 ^ u.height) (show i.val ≤ t.val from hit)
  have hhi := Nat.div_le_div_right (c := 2 ^ u.height) (show t.val ≤ j.val from htj)
  exact le_antisymm (by simpa [hj] using hhi)
    (by simpa [hi] using hlo)

/-- Every node crossing a cut contains the original position immediately
right of it. In particular the cut lies strictly inside the original word. -/
theorem cut_mem_of_crosses {u : DyadicNode L} (hu : u.Crosses c) :
    ∃ hc : c < 2 ^ L, (⟨c, hc⟩ : Fin (2 ^ L)) ∈ u.positions := by
  obtain ⟨i, j, hi, hj, hic, hcj⟩ := hu
  have hc := lt_of_le_of_lt hcj j.isLt
  exact ⟨hc, positions_convex hi hj (by change i.val ≤ c; omega) hcj⟩

/-- A physical cut crossing two nodes fixes their ancestor order by height. -/
theorem below_of_crosses {u v : DyadicNode L} (hu : u.Crosses c) (hv : v.Crosses c)
    (hh : u.height ≤ v.height) : u.Below v := by
  obtain ⟨hc, hi⟩ := cut_mem_of_crosses hu
  obtain ⟨_, hj⟩ := cut_mem_of_crosses hv
  exact below_of_common hh hi hj

/-- All nodes crossing a fixed cut lie on one original ancestor chain. -/
theorem crossing_chain {u v : DyadicNode L} (hu : u.Crosses c) (hv : v.Crosses c) :
    u.Below v ∨ v.Below u := by
  rcases le_total u.height v.height with hh | hh
  · exact Or.inl (below_of_crosses hu hv hh)
  · exact Or.inr (below_of_crosses hv hu hh)

/-- There is at most one crossing node at each dyadic height. -/
theorem eq_of_crosses_of_height_eq {u v : DyadicNode L}
    (hu : u.Crosses c) (hv : v.Crosses c) (hh : u.height = v.height) : u = v :=
  eq_of_below_of_height_eq (below_of_crosses hu hv hh.le) hh

/-- At most one intrinsic minimal marked hull can cross a given physical cut. -/
theorem minimal_crossing_unique {S : DyadicNode L → Prop} {u v : DyadicNode L}
    (hu : Minimal S u) (hv : Minimal S v) (huc : u.Crosses c) (hvc : v.Crosses c) :
    u = v := by
  rcases crossing_chain huc hvc with huv | hvu
  · exact hu.antichain hv huv
  · exact (hv.antichain hu hvu).symm

/-- Two positions in one node differ by strictly less than its dyadic length. -/
theorem positions_distance_lt {u : DyadicNode L} {i j : Fin (2 ^ L)}
    (hi : i ∈ u.positions) (hj : j ∈ u.positions) : i.val < j.val + 2 ^ u.height := by
  change i ∈ nodeSet L u.height u.prefix at hi
  change j ∈ nodeSet L u.height u.prefix at hj
  rw [mem_nodeSet] at hi hj
  have hi_eq := Nat.mod_add_div i.val (2 ^ u.height)
  have hj_eq := Nat.mod_add_div j.val (2 ^ u.height)
  have hi_mod := Nat.mod_lt i.val (Nat.two_pow_pos u.height)
  rw [hi] at hi_eq
  rw [hj] at hj_eq
  omega

/-- A crossing node of length at most `R` reads only the radius-`R`
neighborhood of the cut. The two inequalities avoid truncated subtraction. -/
theorem crossing_support_local {u : DyadicNode L} {R : ℕ}
    (hu : u.Crosses c) (hsize : 2 ^ u.height ≤ R) {i : Fin (2 ^ L)}
    (hi : i ∈ u.positions) : i.val < c + R ∧ c < i.val + R := by
  obtain ⟨hc, hj⟩ := cut_mem_of_crosses hu
  have h₁ := positions_distance_lt hi hj
  have h₂ := positions_distance_lt hj hi
  change i.val < c + 2 ^ u.height at h₁
  change c < i.val + 2 ^ u.height at h₂
  omega

/-- Correctness of testing the first marked crossing node below a length cap.
A minimal marked crossing hull exists under that cap exactly when this first
marked node itself is minimal. No larger ancestor can repair a failed test. -/
theorem minimal_crossing_iff_first {S : DyadicNode L → Prop} {R : ℕ}
    (u : DyadicNode L) (huc : u.Crosses c) (hsize : 2 ^ u.height ≤ R) (hu : S u)
    (hfirst : ∀ v, v.Crosses c → 2 ^ v.height ≤ R → v.height < u.height → ¬ S v) :
    (∃ v, v.Crosses c ∧ 2 ^ v.height ≤ R ∧ Minimal S v) ↔ Minimal S u := by
  constructor
  · rintro ⟨v, hvc, hvsize, hvmin⟩
    have hheight : u.height ≤ v.height := by
      by_contra hn
      exact hfirst v hvc hvsize (not_le.mp hn) hvmin.1
    have heq := hvmin.2 u (below_of_crosses huc hvc hheight) hu
    simpa [heq] using hvmin
  · intro hmin
    exact ⟨u, huc, hsize, hmin⟩

/-- For an ancestor-hereditary marking with unmarked leaves, the first-true
crossing-node test reduces exactly to checking its two children. -/
theorem minimal_crossing_iff_children {S : DyadicNode L → Prop} {R : ℕ}
    (hmono : Hereditary S) (hleaf : ∀ v, v.height = 0 → ¬ S v)
    (u : DyadicNode L) (huc : u.Crosses c) (hsize : 2 ^ u.height ≤ R) (hu : S u)
    (hfirst : ∀ v, v.Crosses c → 2 ^ v.height ≤ R → v.height < u.height → ¬ S v) :
    (∃ v, v.Crosses c ∧ 2 ^ v.height ≤ R ∧ Minimal S v) ↔
      ∃ h : 0 < u.height, ¬ S (u.left h) ∧ ¬ S (u.right h) := by
  rw [minimal_crossing_iff_first u huc hsize hu hfirst, minimal_iff_children hmono hleaf]
  simp only [hu, true_and]

/-- A finite scan of original crossing nodes up to length `R` has a bounded
sum of square-root sizes. This charges the nodes themselves, not a query
algorithm implementing their saturation tests. -/
theorem crossing_scan_sqrt_bound (F : Finset (DyadicNode L)) (R : ℕ)
    (hcross : ∀ u ∈ F, u.Crosses c) (hsize : ∀ u ∈ F, 2 ^ u.height ≤ R) :
    (∑ u ∈ F, Real.sqrt ((2 : ℝ) ^ u.height)) ≤ 8 * Real.sqrt R := by
  apply sum_sqrt_dyadic_lengths_le F DyadicNode.height R _ hsize
  intro j
  apply le_trans (show (F.filter fun u => u.height = j).card ≤ 1 from ?_) (by omega)
  apply Finset.card_le_one.mpr
  intro u hu v hv
  obtain ⟨huF, huj⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvF, hvj⟩ := Finset.mem_filter.mp hv
  exact eq_of_crosses_of_height_eq (hcross u huF) (hcross v hvF) (huj.trans hvj.symm)

/-- No original node crosses either outer boundary of the padded word. -/
theorem not_crosses_outer (u : DyadicNode L) : ¬ u.Crosses 0 ∧ ¬ u.Crosses (2 ^ L) := by
  constructor
  · rintro ⟨i, j, hi, hj, hlt, hle⟩
    omega
  · rintro ⟨i, j, hi, hj, hlt, hle⟩
    have hjlt := j.isLt
    omega

/-- The first-true crossing-node test for the actual widest-switch
saturation predicate on a fixed original pure word. Its two-child test uses
proved saturation heredity and singleton unsaturation, not assumed marking
properties. The test's implementation and clean-query cost remain separate. -/
theorem minimalSaturated_crossing_iff_children {k : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ L) → σ) (τ : ℝ) {R : ℕ}
    (u : DyadicNode L) (huc : u.Crosses c) (hsize : 2 ^ u.height ≤ R)
    (hu : Saturated letter x τ u)
    (hfirst : ∀ v, v.Crosses c → 2 ^ v.height ≤ R → v.height < u.height →
      ¬ Saturated letter x τ v) :
    (∃ v, v.Crosses c ∧ 2 ^ v.height ≤ R ∧ MinimalSaturated letter x τ v) ↔
      ∃ h : 0 < u.height, ¬ Saturated letter x τ (u.left h) ∧
        ¬ Saturated letter x τ (u.right h) :=
  minimal_crossing_iff_children (saturated_hereditary hL x τ)
    (not_saturated_leaf hL x τ) u huc hsize hu hfirst

end MonoidProduct.DyadicNode
