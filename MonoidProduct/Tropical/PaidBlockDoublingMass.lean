import MonoidProduct.Tropical.PaidBlockDoubling
import MonoidProduct.Tropical.PaidBlockSentinelsComplete

set_option linter.style.header false

/-! # Actual adaptive doubling at containing-block mass cost
The physical family appears only in correctness and cost proofs. The program
receives only its public tree geometry, pivot, and previously retained cut.
-/
namespace MonoidProduct.DyadicNode.PaidBlockLocator

open MidpointHullSearch WindowHullSearch
variable {L : ℕ}

/-- Actual paid doubling has a successful radius within its public horizon
and at most four times the mass of the true containing logical block. -/
theorem doubling_mass_radius {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (h : 0 < hullCount S) {c i : ℕ} (hi : i < hullCount S)
    (hp : (c + 1 : ℝ) ∈ (physicalFamily S h).logicalBlock i) :
    ∃ T ≤ L,
      complete (NodeProgram.run test (doublingRound L c q.lo T)).1 = true ∧
      (2 : ℝ) ^ T ≤ 4 * (physicalFamily S h).mass i := by
  have hpN := (physicalFamily S h).logicalBlocks_cover.mp ⟨i, by omega, hp⟩
  have hc : c ≤ 2 ^ L := by
    have hn : (c + 1 : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := hpN.2
    have hn' : c + 1 ≤ 2 ^ L := by exact_mod_cast hn
    omega
  apply exists_success_radius_le_mass test c q.lo hc ((physicalFamily S h).mass i)
  · obtain ⟨t, hlo, hhi, _⟩ := physicalFamily_doubling_radius S h hi hp
    exact ⟨t, hlo, hhi⟩
  · intro t ht
    have hr := round_mass_complete test hexact hmono hleaf hq h hi hp
      (W := 2 ^ t) (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using ht)
    change complete (NodeProgram.run test
      (round L (c - 2 ^ t) c (c + 2 ^ t + 1) q.lo)).1 = true
    rw [hr]
    rfl

/-- The full actual adaptive trace, with repetitions, costs at most
`1792 sqrt(D)` for the true containing block mass `D`. No radius, cost bound,
or hidden boundary list is supplied to the executable program. -/
theorem doubling_sqrt_mass_bound {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (h : 0 < hullCount S) {c i : ℕ} (hi : i < hullCount S)
    (hp : (c + 1 : ℝ) ∈ (physicalFamily S h).logicalBlock i) :
    (((NodeProgram.run test (doubling L c q.lo)).2).map
      (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
      1792 * Real.sqrt ((physicalFamily S h).mass i) := by
  obtain ⟨T, hT, hs, hbound⟩ := doubling_mass_radius test hexact hmono hleaf hq h hi hp
  have hcost := doubling_sqrt_bound_of_success test c q.lo T hT hs
  have hsqrt := Real.sqrt_le_sqrt hbound
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hsqrt
  have hfour : Real.sqrt (4 : ℝ) = 2 := by norm_num [Real.sqrt_eq_iff_eq_sq]
  rw [hfour] at hsqrt
  linarith

/-- The first successful adaptive round returns exactly the two original
physical labels of the true containing block, including either sentinel. -/
theorem doubling_eq_physical_boundaries {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (h : 0 < hullCount S) {c i : ℕ} (hi : i < hullCount S)
    (hp : (c + 1 : ℝ) ∈ (physicalFamily S h).logicalBlock i) :
    (NodeProgram.run test (doubling L c q.lo)).1 =
      (some (physicalBoundary S h i), some (physicalBoundary S h (i + 1))) := by
  have hpN := (physicalFamily S h).logicalBlocks_cover.mp ⟨i, by omega, hp⟩
  have hc : c < 2 ^ L := by
    have hn : (c + 1 : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := hpN.2
    have hn' : c + 1 ≤ 2 ^ L := by exact_mod_cast hn
    omega
  obtain ⟨T, _, hs, _, hout⟩ := doublingFrom_first_success test c q.lo 0 (L + 1)
    (doubling_complete test c q.lo hc.le)
  simp only [Nat.zero_add] at hs hout
  have hex : ∃ x y : Boundary L,
      (NodeProgram.run test (doublingRound L c q.lo T)).1 = (some x, some y) := by
    generalize (NodeProgram.run test (doublingRound L c q.lo T)).1 = v at hs ⊢
    rcases v with ⟨a, b⟩
    cases a <;> cases b <;> simp_all [complete]
  obtain ⟨x, y, hxy⟩ := hex
  have hx := congrArg Prod.fst hxy
  have hy := congrArg Prod.snd hxy
  obtain ⟨j, hj, hjx, hjy, hjp⟩ := round_success_containing_block test hexact hmono
    hleaf hq h (Nat.sub_le c (2 ^ T)) (Nat.le_add_right c (2 ^ T + 1)) hc hx hy
  have hij := logicalBlock_index_unique S h hi hj hp hjp
  subst j
  change (NodeProgram.run test (doublingFrom L c q.lo 0 (L + 1))).1 = _
  rw [hout, hxy, hjx, hjy]

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory

/-- Inputwise exact-history clean profile for the actual adaptive locator:
`3584 C sqrt(D(x))`. The retained last hull is fixed by prior history; the
marking family and containing block may vary with the input. -/
theorem doubling_profile_mass {I σ X : Type} [Fintype I] [DecidableEq σ]
    [Fintype X] {read : X → I → σ}
    (test : X → DyadicNode L → Bool) (S : X → DyadicNode L → Prop)
    (hexact : ∀ x u, test x u = true ↔ S x u)
    (hmono : ∀ x, Hereditary (S x)) (hleaf : ∀ x u, u.height = 0 → ¬ S x u)
    (q : DyadicNode L) (hq : ∀ x, Last (S x) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (S x)) (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (S x))
    (hp : ∀ x, (c + 1 : ℝ) ∈ (physicalFamily (S x) (h x)).logicalBlock (i x))
    (C : ℝ) (hC : 0 ≤ C)
    (hnode : NodeProgram.LocalProfiles read (doubling L c q.lo) test
      (fun u _ => C * Real.sqrt (u.positions.card : ℝ))) :
    HasProfile read (fun x => (NodeProgram.run (test x) (doubling L c q.lo)).1)
      (fun x => 3584 * C * Real.sqrt ((physicalFamily (S x) (h x)).mass (i x))) := by
  classical
  have hf := NodeProgram.profile_run_bound (doubling L c q.lo) test
    (fun u _ => C * Real.sqrt (u.positions.card : ℝ)) hnode
    (fun x => C * (1792 * Real.sqrt ((physicalFamily (S x) (h x)).mass (i x))))
    (fun x => by
      rw [List.sum_map_mul_left]
      exact mul_le_mul_of_nonneg_left
        (doubling_sqrt_mass_bound (test x) (hexact x) (hmono x) (hleaf x)
          (hq x) (h x) (hi x) (hp x)) hC)
  exact hf.mono fun _ => le_of_eq (by ring)

end MonoidProduct.DyadicNode.PaidBlockLocator
