import MonoidProduct.Tropical.PaidGapPaths
import MonoidProduct.Tropical.RestrictProduct

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Arbitrary-width reconstruction from paid principal path tables

The decoder uses only two smaller full tables and the supplied capped matrix.
It lifts stored boundary vectors without consulting the original word.
-/
namespace MonoidProduct.Tropical.CappedProduct

/-- An uncapped product and supplied boundary vectors, independent of any word.
Vectors at bottom entries are arbitrary and need not be correct. -/
structure FullTable (d n : ℕ) where
  matrix : TMat d
  path : Fin d → Fin d → Fin (n + 1) → Fin d

/-- A full table records the exact product and an attaining monotone path for
each finite entry. This is a previous-width specification, not a current solver. -/
def FullTable.Valid {d n : ℕ} {S : Type} (R : FullTable d n)
    (letter : S → TMat d) (x : Fin n → S) : Prop :=
  R.matrix = linProd letter n x ∧ ∀ s t, R.matrix s t ≠ ⊥ →
    R.path s t ∈ tpathMono n s t ∧ tpathWeight letter x (R.path s t) = R.matrix s t

/-- Lift a smaller leading path by preserving every state number. -/
theorem leading_path_mem {d n : ℕ} {s t : Fin d} {p : Fin (n + 1) → Fin d}
    (h : p ∈ tpathMono n s t) :
    (fun i => (p i).castSucc) ∈ tpathMono n s.castSucc t.castSucc := by
  obtain ⟨hs, ht, hm⟩ := mem_tpathMono.mp h
  exact mem_tpathMono.mpr ⟨congrArg Fin.castSucc hs, congrArg Fin.castSucc ht,
    fun i => Fin.castSucc_le_castSucc_iff.mpr (hm i)⟩

/-- Lift a smaller trailing path by increasing every state number by one. -/
theorem trailing_path_mem {d n : ℕ} {s t : Fin d} {p : Fin (n + 1) → Fin d}
    (h : p ∈ tpathMono n s t) :
    (fun i => (p i).succ) ∈ tpathMono n s.succ t.succ := by
  obtain ⟨hs, ht, hm⟩ := mem_tpathMono.mp h
  exact mem_tpathMono.mpr ⟨congrArg Fin.succ hs, congrArg Fin.succ ht,
    fun i => Fin.succ_le_succ_iff.mpr (hm i)⟩

/-- Lift the appropriate stored principal vector. Impossible endpoints receive
a constant default; validity proves that no finite entry uses that default. -/
def principalBoundary {k n : ℕ} (A B : FullTable (k + 1) n)
    (s t : Fin (k + 2)) : Fin (n + 1) → Fin (k + 2) :=
  if h : s.val < k + 1 ∧ t.val < k + 1 then
    fun i => (A.path ⟨s.val, h.1⟩ ⟨t.val, h.2⟩ i).castSucc
  else if h : 0 < s.val ∧ 0 < t.val then
    fun i => (B.path ⟨s.val - 1, by omega⟩ ⟨t.val - 1, by omega⟩ i).succ
  else fun _ => s

/-- Reconstruct all retained vectors from paid smaller tables and a paid matrix.
No original word, letter oracle, or semantic optimal-path choice is used. -/
def principalTable {k n : ℕ} (A B : FullTable (k + 1) n)
    (M : TMat (k + 2)) : RetainedTable k n where
  matrix := M
  path s t _ := principalBoundary A B s t

/-- The reconstructed table preserves the paid capped matrix exactly. -/
@[simp] theorem principalTable_matrix {k n : ℕ} (A B : FullTable (k + 1) n)
    (M : TMat (k + 2)) : (principalTable A B M).matrix = M := rfl

/-- Two correct smaller full tables suffice for every finite path in an
unsaturated current-width product. The full top is discarded by the cap. -/
theorem principalTable_valid {k n : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    {letter : S → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) {x : Fin n → S} {τ : ℝ}
    {A B : FullTable (k + 1) n}
    (hA : A.Valid (fun a => leadingPrincipal (letter a)) x)
    (hB : B.Valid (fun a => trailingPrincipal (letter a)) x)
    (hu : linProd letter n x 0 (Fin.last (k + 1)) ≤ (τ : Trop)) :
    (principalTable A B (cap τ (linProd letter n x))).Valid τ letter x := by
  refine ⟨(cappedLinProd_eq_cap hL τ n x).symm, ?_⟩
  intro s t hn
  change cap τ (linProd letter n x) s t ≠ ⊥ at hn
  have hp : ¬ (s = 0 ∧ t = Fin.last (k + 1)) := by
    rintro ⟨rfl, rfl⟩
    exact hn (cap_top_of_le hu)
  have he := cap_proper τ (linProd letter n x) s t hp
  have hf : linProd letter n x s t ≠ ⊥ := by rwa [he] at hn
  have hst : s ≤ t := le_of_not_gt (fun h => hf ((isUtri_linProd hL n x).below s t h))
  change principalBoundary A B s t ∈ tpathMono n s t ∧
    tpathWeight letter x (principalBoundary A B s t) = cap τ (linProd letter n x) s t
  rw [he]
  by_cases hl : s.val < k + 1 ∧ t.val < k + 1
  · let a : Fin (k + 1) := ⟨s.val, hl.1⟩
    let b : Fin (k + 1) := ⟨t.val, hl.2⟩
    have ha : a.castSucc = s := Fin.ext rfl
    have hb : b.castSucc = t := Fin.ext rfl
    have hm : A.matrix a b = linProd letter n x s t := by
      rw [hA.1, ← leadingPrincipal_linProd hL]
      change linProd letter n x a.castSucc b.castSucc = _
      rw [ha, hb]
    have hv := hA.2 a b (hm ▸ hf)
    simp only [principalBoundary, dite_eq_left hl]
    refine ⟨?_, ?_⟩
    · simpa only [ha, hb] using leading_path_mem hv.1
    · exact hv.2.trans hm
  · have hr : 0 < s.val ∧ 0 < t.val := by
      have hs : s.val ≤ t.val := hst
      have ht : t.val = k + 1 := by omega
      have hs0 : s.val ≠ 0 := by
        intro hz
        apply hp
        exact ⟨Fin.ext hz, Fin.ext ht⟩
      omega
    let a : Fin (k + 1) := ⟨s.val - 1, by omega⟩
    let b : Fin (k + 1) := ⟨t.val - 1, by omega⟩
    have ha : a.succ = s := Fin.ext (by simp only [Fin.val_succ]; dsimp [a]; omega)
    have hb : b.succ = t := Fin.ext (by simp only [Fin.val_succ]; dsimp [b]; omega)
    have hm : B.matrix a b = linProd letter n x s t := by
      rw [hB.1, ← trailingPrincipal_linProd hL]
      change linProd letter n x a.succ b.succ = _
      rw [ha, hb]
    have hv := hB.2 a b (hm ▸ hf)
    simp only [principalBoundary, dite_eq_right hl, dite_eq_left hr]
    refine ⟨?_, ?_⟩
    · simpa only [ha, hb] using trailing_path_mem hv.1
    · exact hv.2.trans hm

end MonoidProduct.Tropical.CappedProduct
