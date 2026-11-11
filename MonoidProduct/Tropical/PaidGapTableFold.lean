import MonoidProduct.Tropical.PaidGapPaths
import MonoidProduct.Tropical.OrderedGapCover

set_option linter.style.header false

/-! # Original-order folds of retained gap tables -/
namespace MonoidProduct.Tropical.CappedProduct

/-- The empty word retains only constant boundary vectors, without reading any letter. -/
noncomputable def RetainedTable.empty (k : ℕ) : RetainedTable k 0 where
  matrix := tone (k + 2)
  path s _ _ := fun _ => s

/-- The empty retained table is correct for every empty input. -/
theorem RetainedTable.empty_valid {k : ℕ} {S : Type} (τ : ℝ)
    (letter : S → TMat (k + 2)) (x : Fin 0 → S) :
    (RetainedTable.empty k).Valid τ letter x := by
  refine ⟨rfl, ?_⟩
  intro s t h
  have he : s = t := by simpa [RetainedTable.empty, tone] using h
  subst t
  constructor
  · exact mem_tpathMono.mpr ⟨rfl, rfl, fun i => Fin.elim0 i⟩
  · simp [tpathWeight, RetainedTable.empty, tone]

/-- Transport a retained boundary table along a public equality of lengths. -/
def RetainedTable.cast {k n m : ℕ} (h : n = m) (R : RetainedTable k n) :
    RetainedTable k m := h ▸ R

/-- Public length transport preserves correctness on the identically transported word. -/
theorem RetainedTable.Valid.cast {k n m : ℕ} {S : Type} {τ : ℝ}
    {letter : S → TMat (k + 2)} {R : RetainedTable k n} {x : Fin n → S}
    (hR : R.Valid τ letter x) (h : n = m) :
    (R.cast h).Valid τ letter (fun i => x (Fin.cast h.symm i)) := by
  subst m
  exact hR

end MonoidProduct.Tropical.CappedProduct

namespace MonoidProduct.DyadicNode
open Tropical Tropical.CappedProduct
variable {L k : ℕ}

/-- Sum of the original lengths of a public ordered tile list. -/
def tableLength : List (DyadicNode L) → ℕ
  | [] => 0
  | u :: us => 2 ^ u.height + tableLength us

/-- Concatenate the actual local words in the supplied tile order. -/
def tableWord {S : Type} (x : Fin (2 ^ L) → S) :
    (us : List (DyadicNode L)) → Fin (tableLength us) → S
  | [] => Fin.elim0
  | u :: us => Fin.append (fun i => x (u.localAddress i)) (tableWord x us)

/-- Fold supplied original tile tables; all choices use retained data alone. -/
noncomputable def foldTables (τ : ℝ)
    (R : ∀ u : DyadicNode L, RetainedTable k (2 ^ u.height)) :
    (us : List (DyadicNode L)) → RetainedTable k (tableLength us)
  | [] => RetainedTable.empty k
  | u :: us => (R u).append τ (foldTables τ R us)

/-- Valid local tables compose to valid paths on their ordered concatenation. -/
theorem foldTables_valid {S : Type} {letter : S → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) (τ : ℝ) (x : Fin (2 ^ L) → S)
    (R : ∀ u : DyadicNode L, RetainedTable k (2 ^ u.height))
    (us : List (DyadicNode L))
    (hR : ∀ u ∈ us, (R u).Valid τ letter (fun i => x (u.localAddress i))) :
    (foldTables τ R us).Valid τ letter (tableWord x us) := by
  induction us with
  | nil => exact RetainedTable.empty_valid τ letter _
  | cons u us ih =>
      exact (hR u (List.mem_cons_self ..)).append hL
        (ih fun v hv => hR v (List.mem_cons_of_mem u hv))

/-- Only the supplied tables at members of the public list affect its fold. -/
theorem foldTables_congr (τ : ℝ)
    (R Q : ∀ u : DyadicNode L, RetainedTable k (2 ^ u.height))
    (us : List (DyadicNode L)) (h : ∀ u ∈ us, R u = Q u) :
    foldTables τ R us = foldTables τ Q us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
      change (R u).append τ (foldTables τ R us) = _
      rw [h u (List.mem_cons_self ..), ih (fun v hv => h v (List.mem_cons_of_mem u hv))]
      rfl

/-- Exact contiguous tilings have precisely the original interval length. -/
theorem Tiles.tableLength_eq {a b : ℕ} {us : List (DyadicNode L)}
    (ht : Tiles a b us) : tableLength us = b - a := by
  induction us generalizing a with
  | nil => change a = b at ht; simp [tableLength, ht]
  | cons u us ih =>
      obtain ⟨ha, ht⟩ := ht
      have hl := ht.le
      have hu : u.hi = u.lo + 2 ^ u.height := by simp [hi, lo, Nat.add_mul]
      change 2 ^ u.height + tableLength us = b - a
      rw [ih ht]
      exact Nat.add_left_cancel (show a + (2 ^ u.height + (b - u.hi)) = a + (b - a) from by
        rw [← Nat.add_assoc, ← ha, ← hu, Nat.add_sub_of_le hl,
          Nat.add_sub_of_le (show u.lo ≤ b from u.lo_lt_hi.le.trans hl)])

/-- The concatenated tile word reads exactly each original address in order. -/
theorem Tiles.tableWord_apply {S : Type} {a b : ℕ} {us : List (DyadicNode L)}
    (ht : Tiles a b us) (hb : b ≤ 2 ^ L) (x : Fin (2 ^ L) → S)
    (i : Fin (tableLength us)) :
    tableWord x us i = x ⟨a + i.val, by have := ht.tableLength_eq; omega⟩ := by
  induction us generalizing a with
  | nil => exact Fin.elim0 i
  | cons u us ih =>
      obtain ⟨ha, ht⟩ := ht
      have hu : u.hi = u.lo + 2 ^ u.height := by simp [hi, lo, Nat.add_mul]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [tableWord, Fin.append_left]
        congr 1
        apply Fin.ext
        simp [localAddress, ha]
      · simp only [tableWord, Fin.append_right]
        rw [ih ht j]
        congr 1
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega

/-- Public casts identify the folded word with the actual original interval. -/
theorem Tiles.tableWord_eq_interval {S : Type} {a b : ℕ}
    {us : List (DyadicNode L)} (ht : Tiles a b us) (hb : b ≤ 2 ^ L)
    (x : Fin (2 ^ L) → S) :
    (fun i => tableWord x us (Fin.cast ht.tableLength_eq.symm i)) =
      intervalWord x a (b - a) (by have := ht.le; omega) := by
  funext i
  rw [ht.tableWord_apply hb]
  rfl

/-- Ordered retained tables yield original-interval paths, with no word-based selection. -/
theorem Tiles.foldTables_valid {S : Type} {letter : S → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) {a b : ℕ} {us : List (DyadicNode L)}
    (ht : Tiles a b us) (hb : b ≤ 2 ^ L) (τ : ℝ) (x : Fin (2 ^ L) → S)
    (R : ∀ u : DyadicNode L, RetainedTable k (2 ^ u.height))
    (hR : ∀ u ∈ us, (R u).Valid τ letter (fun i => x (u.localAddress i))) :
    ((foldTables τ R us).cast ht.tableLength_eq).Valid τ letter
      (intervalWord x a (b - a) (by have := ht.le; omega)) := by
  have h := (MonoidProduct.DyadicNode.foldTables_valid hL τ x R us hR).cast ht.tableLength_eq
  rwa [ht.tableWord_eq_interval hb] at h

end MonoidProduct.DyadicNode
