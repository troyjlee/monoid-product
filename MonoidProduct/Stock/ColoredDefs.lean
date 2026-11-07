import Mathlib

/-!
# Colored-inversion inputs and compatible intervals

Definitions for Sections 1 and 3 of `colored_inversion_stock_root_proof.tex`.
A full-value record query returns one complete `CRecord`. Compatibility ignores
chronology; an inversion additionally requires the red position to precede the blue.
-/
set_option linter.unusedSectionVars false

namespace MonoidProduct.ColoredInversion

/-- One full-value record: idle, a red value, or a blue value. -/
inductive CRecord (V : Type*) where
  | idle
  | red (value : V)
  | blue (value : V)
  deriving DecidableEq, Fintype, Inhabited

/-- A length-`n` input to the colored-inversion problem. -/
abbrev CWord (n : ℕ) (V : Type*) := Fin n → CRecord V

variable {V : Type*} [LinearOrder V] {n : ℕ}

/-- A chronological red-blue pair with strictly increasing values. -/
def IsWitness (x : CWord n V) (i j : Fin n) : Prop :=
  i < j ∧ ∃ a b, x i = .red a ∧ x j = .blue b ∧ a < b

/-- The Boolean colored-inversion decision function. -/
noncomputable def CIP (n : ℕ) (x : CWord n V) : Bool :=
  by classical exact decide (∃ i j, IsWitness x i j)

/-- The half-open physical interval `[l,r)` in a length-`n` word. -/
def interval (n l r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => l ≤ i.val ∧ i.val < r

@[simp] theorem mem_interval {l r : ℕ} {i : Fin n} :
    i ∈ interval n l r ↔ l ≤ i.val ∧ i.val < r := by
  simp [interval]

/-- The inversion predicate restricted to a set of physical positions. -/
def HasInversion (x : CWord n V) (S : Finset (Fin n)) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, IsWitness x i j

/-- All red values in `S` are at least all blue values in `S`. -/
def Compatible (x : CWord n V) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ a b, x i = .red a → x j = .blue b → b ≤ a

/-- Reindex a physical interval as a shorter word. -/
def subword (x : CWord n V) (l r : ℕ) (hr : r ≤ n) : CWord (r - l) V :=
  fun i => x ⟨l + i.val, by have := i.isLt; omega⟩

/-- Reindexing map from a shorter physical interval into its parent. -/
def subwordIndex (l r : ℕ) (hr : r ≤ n) (i : Fin (r - l)) : Fin n :=
  ⟨l + i.val, by have := i.isLt; omega⟩

@[simp] theorem subword_apply (x : CWord n V) (l r : ℕ) (hr : r ≤ n)
    (i : Fin (r - l)) : subword x l r hr i = x (subwordIndex l r hr i) := rfl

/-- Every interval coordinate maps into its specified physical interval. -/
theorem subwordIndex_mem (l r : ℕ) (hr : r ≤ n) (i : Fin (r - l)) :
    subwordIndex l r hr i ∈ interval n l r := by
  simp only [mem_interval, subwordIndex]
  have := i.isLt
  omega

/-- Physical intervals are monotone under inclusion of their endpoints. -/
theorem interval_subset {a b l r : ℕ} (hal : a ≤ l) (hrb : r ≤ b) :
    interval n l r ⊆ interval n a b := by
  intro i hi
  simp only [mem_interval] at *
  omega

/-- Compatibility is inherited by arbitrary subsets, not just subintervals. -/
theorem Compatible.mono {x : CWord n V} {S T : Finset (Fin n)}
    (h : Compatible x T) (hST : S ⊆ T) : Compatible x S := by
  intro i hi j hj a b hai hbj
  exact h i (hST hi) j (hST hj) a b hai hbj

/-- The empty set is compatible. -/
@[simp] theorem compatible_empty (x : CWord n V) : Compatible x ∅ := by
  simp [Compatible]

/-- A singleton is compatible because a record cannot have both colors. -/
@[simp] theorem compatible_singleton (x : CWord n V) (i : Fin n) :
    Compatible x {i} := by
  intro j hj k hk a b ha hb
  simp only [Finset.mem_singleton] at hj hk
  subst j; subst k
  rw [ha] at hb
  cases hb

/-- A compatible set contains no chronological colored inversion. -/
theorem Compatible.no_inversion {x : CWord n V} {S : Finset (Fin n)}
    (h : Compatible x S) : ¬ HasInversion x S := by
  rintro ⟨i, hi, j, hj, hij, a, b, ha, hb, hab⟩
  exact (not_lt_of_ge (h i hi j hj a b ha hb)) hab

/-- An inversion survives inclusion in a larger set of coordinates. -/
theorem HasInversion.mono {x : CWord n V} {S T : Finset (Fin n)}
    (h : HasInversion x S) (hST : S ⊆ T) : HasInversion x T := by
  obtain ⟨i, hi, j, hj, hw⟩ := h
  exact ⟨i, hST hi, j, hST hj, hw⟩

@[simp] theorem cip_eq_true (x : CWord n V) :
    CIP n x = true ↔ ∃ i j, IsWitness x i j := by
  classical
  simp [CIP]

/-- Witnesses correspond exactly under order-preserving interval reindexing. -/
theorem subword_isWitness (x : CWord n V) (l r : ℕ) (hr : r ≤ n)
    (i j : Fin (r - l)) :
    IsWitness (subword x l r hr) i j ↔
      IsWitness x (subwordIndex l r hr i) (subwordIndex l r hr j) := by
  simp only [IsWitness, subword_apply, Fin.lt_def, subwordIndex, Nat.add_lt_add_iff_left]

/-- The decision on an actual shorter word is the inversion predicate on its physical interval. -/
theorem subword_cip (x : CWord n V) (l r : ℕ) (hr : r ≤ n) :
    CIP (r - l) (subword x l r hr) = true ↔ HasInversion x (interval n l r) := by
  rw [cip_eq_true]
  constructor
  · rintro ⟨i, j, hw⟩
    exact ⟨_, subwordIndex_mem l r hr i, _, subwordIndex_mem l r hr j,
      (subword_isWitness x l r hr i j).mp hw⟩
  · rintro ⟨i, hi, j, hj, hw⟩
    simp only [mem_interval] at hi hj
    let i' : Fin (r - l) := ⟨i.val - l, by omega⟩
    let j' : Fin (r - l) := ⟨j.val - l, by omega⟩
    refine ⟨i', j', (subword_isWitness x l r hr i' j').mpr ?_⟩
    have hei : subwordIndex l r hr i' = i := by apply Fin.ext; dsimp [subwordIndex, i']; omega
    have hej : subwordIndex l r hr j' = j := by apply Fin.ext; dsimp [subwordIndex, j']; omega
    simpa [hei, hej] using hw

end MonoidProduct.ColoredInversion
