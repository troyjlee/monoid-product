import MonoidProduct.Tropical.ParametricTerminationBlocks
import MonoidProduct.Tropical.ParametricPaidHistoryFullPrimary

set_option linter.style.header false

/-! # Terminal branching of actual paid three-payload records
The decision and child selector are pure readouts, retained beside the full
paid record so that their addition preserves its exact-history factor.
-/
namespace MonoidProduct.DyadicNode.ParametricTerminationPrimary
open Tropical Tropical.LocalQuery Tropical.ExactHistory Tropical.NeighborPrimaryHistory
open PaidBlockLocator ParametricPaidHistoryFullBlocks ParametricTerminationBlocks PaidPrimaryHistory
open WidthParametricPayload
variable {L k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
variable (H : SmallerOutput σ k)

/-- Actual three-locator answer type, including optional boundary pairs. -/
abbrev Boundaries (L : ℕ) := ((Boundary L × Boundary L) ×
  (Option (Boundary L) × Option (Boundary L))) ×
  (Option (Boundary L) × Option (Boundary L))

/-- The complete paid primary record includes all boundary calls and all three
canonical payloads; no component is discarded when computing the branch. -/
abbrev Record (L : ℕ) := Boundaries L ×
  ((Output H L × Option (Output H L)) × Option (Output H L))

/-- Terminal semantics reads precisely the actual pivot and optional neighbor
payloads from the complete paid record. -/
def retained (r : Record H L) : DescriptorHistory (Boundary L × Boundary L) (Output H L) :=
  (((r.1.1.1, r.2.1.1), r.2.1.2), r.2.2)

/-- Actual primary record, built by the paid boundary calls and canonical
validators rather than supplied block labels. -/
noncomputable def record
    (letter : σ → TMat (k + 4)) (τ : ℝ) (q : DyadicNode L) (lo hi : ℕ)
    (d : Boundary L × Boundary L) (x : Fin (2 ^ L) → σ) : Record H L :=
  let a := ParametricPaidHistoryFullPrimary.history letter τ q lo hi d x
  (a, ParametricPaidHistoryFullPrimary.payloads H letter τ q a x)

/-- The executed paid record contains exactly the actual pivot and within-host
neighbor payloads. Missing neighbors execute no payload validation. -/
theorem retained_record
    {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (q : DyadicNode L) (x : Fin (2 ^ L) → σ)
    (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q)
    (h : 0 < hullCount (Saturated letter x τ)) (i : ℕ)
    (hi : i < hullCount (Saturated letter x τ)) (lo hiHost : ℕ)
    (hl : lo < (physicalBoundary (Saturated letter x τ) h i).coordinate / 2 → 0 < i)
    (hr : (physicalBoundary (Saturated letter x τ) h (i + 1)).coordinate / 2 < hiHost →
      i + 1 < hullCount (Saturated letter x τ)) :
    let d := fun j => descriptor (Saturated letter x τ) h j
    let p := fun j => output H letter τ q (d j) x
    retained H (record H letter τ q lo hiHost (d i) x) =
      (((d i, p i), if lo < (d i).1.coordinate / 2 then some (p (i - 1)) else none),
        if (d i).2.coordinate / 2 < hiHost then some (p (i + 1)) else none) := by
  dsimp only
  unfold retained record
  dsimp only
  rw [ParametricPaidHistoryFullPrimary.payloads_eq H hL τ q x hq h i hi lo hiHost hl hr]
  rfl

/-- Concrete terminal flags on the actual primary record are exactly the
pivot vertex and its two existing original incident edges. -/
theorem terminal_actual
    {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (q : DyadicNode L) (x : Fin (2 ^ L) → σ)
    (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q)
    (h : 0 < hullCount (Saturated letter x τ))
    (C : NeighborBlockGeometry.IntegralCuts (physicalFamily (Saturated letter x τ) h))
    (a b i : ℕ) (hai : a ≤ i) (hib : i < b) (hb : b ≤ hullCount (Saturated letter x τ)) :
    let d := fun j => descriptor (Saturated letter x τ) h j
    let p := fun j => output H letter τ q (d j) x
    terminal (vertex H τ) (edge H τ)
      (retained H (record H letter τ q (C.cut a) (C.cut b) (d i) x)) ↔
      vertex H τ (p i) ∨ (a < i ∧ edge H τ (p (i - 1)) (p i)) ∨
        (i + 1 < b ∧ edge H τ (p i) (p (i + 1))) := by
  classical
  dsimp only
  have he₀ := PaidRetainedHosts.cut_eq_boundary h C (by omega : i ≤ hullCount _)
  have he₁ := PaidRetainedHosts.cut_eq_boundary h C (by omega : i + 1 ≤ hullCount _)
  have hg₀ : C.cut a < (physicalBoundary (Saturated letter x τ) h i).coordinate / 2 ↔ a < i := by
    rw [← he₀]
    exact NeighborLocalAlgorithm.cut_lt C (by omega) (by omega)
  have hg₁ : (physicalBoundary (Saturated letter x τ) h (i + 1)).coordinate / 2 < C.cut b ↔
      i + 1 < b := by
    rw [← he₁]
    exact NeighborLocalAlgorithm.cut_lt C (by omega) (by omega)
  rw [retained_record H hL τ q x hq h i (by omega) (C.cut a) (C.cut b)
    (fun ht => by have := hg₀.mp ht; omega) (fun ht => by have := hg₁.mp ht; omega)]
  simp only [terminal, descriptor, hg₀, hg₁]
  by_cases hl : a < i <;> by_cases hr : i + 1 < b <;> simp [hl, hr]

/-- A positive concrete flag terminates; otherwise the only children are the
original left and right physical hosts determined by the retained descriptor. -/
noncomputable def branch (τ : ℝ) (host : NeighborLocalAlgorithm.State) (r : Record H L) :
    Option (NeighborLocalAlgorithm.State × NeighborLocalAlgorithm.State) :=
  if terminalBit H τ (retained H r) then none else some (childHosts host r.1.1.1)

/-- Termination is exactly the concrete accepted vertex/neighbor test. -/
theorem branch_none_iff (τ : ℝ) (host : NeighborLocalAlgorithm.State) (r : Record H L) :
    branch H τ host r = none ↔ terminal (vertex H τ) (edge H τ) (retained H r) := by
  rw [← terminalBit_correct H τ (retained H r)]
  cases ht : terminalBit H τ (retained H r) <;> simp [branch, ht]

/-- Every negative record branches to its two retained original physical
children, without inserting a new edge across the erased pivot. -/
theorem branch_negative (τ : ℝ) (host : NeighborLocalAlgorithm.State) (r : Record H L)
    (hn : ¬ terminal (vertex H τ) (edge H τ) (retained H r)) :
    branch H τ host r = some (childHosts host r.1.1.1) := by
  have ht : terminalBit H τ (retained H r) = false := by
    apply Bool.eq_false_iff.mpr
    exact fun h => hn ((terminalBit_correct H τ _).mp h)
  simp only [branch, ht, Bool.false_eq_true, ↓reduceIte]

open Classical in
/-- Keeping the branch beside the complete paid record preserves the exact
supported profile. This does not add a fresh disagreement mask or query. -/
theorem supported_branch {X I S : Type} [Fintype X] [Fintype I] [DecidableEq S]
    (read : X → I → S) (τ : ℝ) (host : NeighborLocalAlgorithm.State)
    (r : X → Record H L) (support : X → Set I) (cost : X → ℝ)
    (h : HasSupportedProfile read r support cost) :
    HasSupportedProfile read (fun x => (r x, branch H τ host (r x))) support cost := by
  apply h.ofKer
  intro x y
  constructor
  · intro he
    exact Prod.ext he (congrArg (branch H τ host) he)
  · exact congrArg Prod.fst

/-- A shared complete paid record has the same branch and same physical child
hosts, regardless of hidden ordinal differences between the inputs. -/
theorem shared_branch (τ : ℝ) (host : NeighborLocalAlgorithm.State)
    {r s : Record H L} (he : r = s) :
    branch H τ host r = branch H τ host s ∧ childHosts host r.1.1.1 = childHosts host s.1.1.1 := by
  cases he
  exact ⟨rfl, rfl⟩

/-- Both actual selected child hosts have smaller physical rank whenever the
retained pivot is nonempty and contained in the current physical host. -/
theorem children_smaller (host : NeighborLocalAlgorithm.State) (r : Record H L)
    (hl : host.1 ≤ r.1.1.1.1.coordinate / 2)
    (hm : r.1.1.1.1.coordinate / 2 < r.1.1.1.2.coordinate / 2)
    (hr : r.1.1.1.2.coordinate / 2 ≤ host.2) :
    NeighborLocalAlgorithm.rank (childHosts host r.1.1.1).1 < NeighborLocalAlgorithm.rank host ∧
    NeighborLocalAlgorithm.rank (childHosts host r.1.1.1).2 < NeighborLocalAlgorithm.rank host :=
  NeighborLocalAlgorithm.children_smaller host _ hl hm hr

/-- Valid original host geometry automatically gives strict descent for both
children of the actual paid record; no new partition or rank premise is needed. -/
theorem actual_children_smaller
    (letter : σ → TMat (k + 4)) (τ : ℝ) (q : DyadicNode L) (x : Fin (2 ^ L) → σ)
    (h : 0 < hullCount (Saturated letter x τ))
    (C : NeighborBlockGeometry.IntegralCuts (physicalFamily (Saturated letter x τ) h))
    (a b i : ℕ) (hai : a ≤ i) (hib : i < b) (hb : b ≤ hullCount (Saturated letter x τ)) :
    let r := record H letter τ q (C.cut a) (C.cut b) (descriptor (Saturated letter x τ) h i) x
    NeighborLocalAlgorithm.rank (childHosts (C.cut a, C.cut b) r.1.1.1).1 <
      NeighborLocalAlgorithm.rank (C.cut a, C.cut b) ∧
    NeighborLocalAlgorithm.rank (childHosts (C.cut a, C.cut b) r.1.1.1).2 <
      NeighborLocalAlgorithm.rank (C.cut a, C.cut b) := by
  dsimp only
  apply children_smaller H
  · change C.cut a ≤ (physicalBoundary (Saturated letter x τ) h i).coordinate / 2
    rw [← PaidRetainedHosts.cut_eq_boundary h C (by omega)]
    exact (NeighborLocalAlgorithm.cut_le C (by omega) (by omega)).mpr hai
  · change (physicalBoundary (Saturated letter x τ) h i).coordinate / 2 <
      (physicalBoundary (Saturated letter x τ) h (i + 1)).coordinate / 2
    rw [← PaidRetainedHosts.cut_eq_boundary h C (by omega),
      ← PaidRetainedHosts.cut_eq_boundary h C (by omega)]
    exact (NeighborLocalAlgorithm.cut_lt C (by omega) (by omega)).mpr (by omega)
  · change (physicalBoundary (Saturated letter x τ) h (i + 1)).coordinate / 2 ≤ C.cut b
    rw [← PaidRetainedHosts.cut_eq_boundary h C (by omega)]
    exact (NeighborLocalAlgorithm.cut_le C (by omega) (by omega)).mpr (by omega)

/-- A terminal actual paid record certifies the true original induced path OR;
thus every valid input on that exact terminal record fiber is positive. -/
theorem actual_positive
    {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (q : DyadicNode L) (x : Fin (2 ^ L) → σ)
    (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q)
    (h : 0 < hullCount (Saturated letter x τ))
    (C : NeighborBlockGeometry.IntegralCuts (physicalFamily (Saturated letter x τ) h))
    (a b i : ℕ) (hai : a ≤ i) (hib : i < b) (hb : b ≤ hullCount (Saturated letter x τ)) :
    let d := fun j => descriptor (Saturated letter x τ) h j
    let p := fun j => output H letter τ q (d j) x
    branch H τ (C.cut a, C.cut b)
      (record H letter τ q (C.cut a) (C.cut b) (d i) x) = none →
    NeighborLocalAlgorithm.physicalPath C (C.cut a, C.cut b)
      (fun j => vertex H τ (p j)) (fun j => edge H τ (p j) (p (j + 1))) := by
  dsimp only
  intro ht
  have ht := (terminal_actual H hL τ q x hq h C a b i hai hib hb).mp
    ((branch_none_iff H τ _ _).mp ht)
  rw [NeighborLocalAlgorithm.physicalPath_cuts C (by omega) (by omega)]
  rcases ht with hv | ⟨hl, he⟩ | ⟨hr, he⟩
  · exact Or.inl ⟨i, hai, hib, hv⟩
  · refine Or.inr ⟨i - 1, by omega, by omega, ?_⟩
    simpa only [show i - 1 + 1 = i by omega] using he
  · exact Or.inr ⟨i, hai, hr, he⟩

/-- A nonterminal actual paid record erases only its original pivot. The
unresolved neighbor vertices and all other edges remain in the two physical
children named by that same retained descriptor. -/
theorem actual_erase
    {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (q : DyadicNode L) (x : Fin (2 ^ L) → σ)
    (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q)
    (h : 0 < hullCount (Saturated letter x τ))
    (C : NeighborBlockGeometry.IntegralCuts (physicalFamily (Saturated letter x τ) h))
    (a b i : ℕ) (hai : a ≤ i) (hib : i < b) (hb : b ≤ hullCount (Saturated letter x τ)) :
    let d := fun j => descriptor (Saturated letter x τ) h j
    let p := fun j => output H letter τ q (d j) x
    ¬ terminal (vertex H τ) (edge H τ)
      (retained H (record H letter τ q (C.cut a) (C.cut b) (d i) x)) →
    (NeighborLocalAlgorithm.physicalPath C (C.cut a, C.cut b)
      (fun j => vertex H τ (p j)) (fun j => edge H τ (p j) (p (j + 1))) ↔
    NeighborLocalAlgorithm.physicalPath C (childHosts (C.cut a, C.cut b) (d i)).1
      (fun j => vertex H τ (p j)) (fun j => edge H τ (p j) (p (j + 1))) ∨
    NeighborLocalAlgorithm.physicalPath C (childHosts (C.cut a, C.cut b) (d i)).2
      (fun j => vertex H τ (p j)) (fun j => edge H τ (p j) (p (j + 1)))) := by
  dsimp only
  intro hn
  have ht := (terminal_actual H hL τ q x hq h C a b i hai hib hb).not.mp hn
  have he₀ := PaidRetainedHosts.cut_eq_boundary h C (by omega : i ≤ hullCount _)
  have he₁ := PaidRetainedHosts.cut_eq_boundary h C (by omega : i + 1 ≤ hullCount _)
  simp only [childHosts, PaidTermination.childHosts, descriptor]
  rw [← he₀, ← he₁]
  apply NeighborLocalAlgorithm.physical_erase C hai hib (by omega)
  · exact fun hv => ht (Or.inl hv)
  · intro hl he
    apply ht
    apply Or.inr ∘ Or.inl
    exact ⟨hl, by simpa only [descriptor, show i - 1 + 1 = i by omega] using he⟩
  · intro hr he
    exact ht (Or.inr (Or.inr ⟨hr, he⟩))

end MonoidProduct.DyadicNode.ParametricTerminationPrimary
