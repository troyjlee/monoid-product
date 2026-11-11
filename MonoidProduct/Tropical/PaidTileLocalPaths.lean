import MonoidProduct.Tropical.PaidTilePaths

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Tile-local boundary vectors from paid original records -/
namespace MonoidProduct.Tropical.LocalQuery.PaidCanonical
open DyadicNode

/-- Root enumeration is the identity, so decoding a tile's retained records at
its public height produces local boundary vectors without new queries. -/
@[simp] theorem root_localAddress (L : ℕ) (i : Fin (2 ^ L)) :
    (root L).localAddress i = i := by
  apply Fin.ext
  simp [localAddress, root, lo]

variable {S : Type} [Fintype S] [DecidableEq S] {L : ℕ}

/-- Localizing the input at a tile leaves its paid shorter records unchanged. -/
theorem shorter_root_local (letter : S → TMat 4) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) :
    shorter letter (root u.height) (fun i => x (u.localAddress i)) = shorter letter u x := by
  simp [shorter, localAddress, root, lo]

/-- A root product is exactly the linear product of its input word. -/
theorem root_product_local (letter : S → TMat 4) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) :
    (root u.height).product letter (fun i => x (u.localAddress i)) = u.product letter x := by
  rw [(root u.height).product_eq_linProd_localAddress, u.product_eq_linProd_localAddress]
  simp [localAddress, root, lo]

/-- Local leading two-transition decoder correctness on the actual tile word. -/
theorem local_leading_correct {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) (p : Fin (2 ^ u.height + 1) → Fin 4)
    (h : leadingTilePath (root u.height) (shorter letter u x) = some p) :
    p ∈ tpathMono (2 ^ u.height) 0 2 ∧
    tpathWeight letter (fun i => x (u.localAddress i)) p = u.product letter x 0 2 := by
  rw [← shorter_root_local letter u x] at h
  simpa only [root_product_local] using
    leadingTilePath_correct hL (root u.height) (fun i => x (u.localAddress i)) p h

/-- Local trailing two-transition decoder correctness on the actual tile word. -/
theorem local_trailing_correct {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) (p : Fin (2 ^ u.height + 1) → Fin 4)
    (h : trailingTilePath (root u.height) (shorter letter u x) = some p) :
    p ∈ tpathMono (2 ^ u.height) 1 3 ∧
    tpathWeight letter (fun i => x (u.localAddress i)) p = u.product letter x 1 3 := by
  rw [← shorter_root_local letter u x] at h
  simpa only [root_product_local] using
    trailingTilePath_correct hL (root u.height) (fun i => x (u.localAddress i)) p h

/-- Local adjacent decoder correctness on the actual tile word. -/
theorem local_adjacent_correct {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) (e : Fin 3)
    (p : Fin (2 ^ u.height + 1) → Fin 4)
    (h : adjacentTilePath (root u.height) (shorter letter u x) e = some p) :
    p ∈ tpathMono (2 ^ u.height) e.castSucc e.succ ∧
    tpathWeight letter (fun i => x (u.localAddress i)) p =
      u.product letter x e.castSucc e.succ := by
  rw [← shorter_root_local letter u x] at h
  simpa only [root_product_local] using
    adjacentTilePath_correct hL (root u.height) (fun i => x (u.localAddress i)) e p h

/-- Every finite local leading proper entry has a decoded local boundary vector. -/
theorem local_leading_complete {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) (h : u.product letter x 0 2 ≠ ⊥) :
    leadingTilePath (root u.height) (shorter letter u x) ≠ none := by
  rw [← root_product_local letter u x] at h
  simpa only [shorter_root_local] using
    leadingTilePath_complete hL (root u.height) (fun i => x (u.localAddress i)) h

/-- Every finite local trailing proper entry has a decoded local boundary vector. -/
theorem local_trailing_complete {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) (h : u.product letter x 1 3 ≠ ⊥) :
    trailingTilePath (root u.height) (shorter letter u x) ≠ none := by
  rw [← root_product_local letter u x] at h
  simpa only [shorter_root_local] using
    trailingTilePath_complete hL (root u.height) (fun i => x (u.localAddress i)) h

/-- Every finite local adjacent entry has a decoded local boundary vector. -/
theorem local_adjacent_complete {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) (e : Fin 3)
    (h : u.product letter x e.castSucc e.succ ≠ ⊥) :
    adjacentTilePath (root u.height) (shorter letter u x) e ≠ none := by
  rw [← root_product_local letter u x] at h
  simpa only [shorter_root_local] using
    adjacentTilePath_complete hL (root u.height) (fun i => x (u.localAddress i)) e h

/-- Paid local boundary vectors use the same canonical tile transcript; only
public root coordinates change, never the retained transition positions. -/
noncomputable def tileWithLocalPaths (letter : S → TMat 4) (τ : ℝ)
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) :=
  (tile letter τ u x, properTilePaths (root u.height) (shorter letter u x))

open Classical QuantumQueryComplexity in
/-- The complete local proper-path readout costs exactly the two paid shorter
calls, with original tile support and no extra disagreement mask. -/
theorem supported_tileWithLocalPaths {X : Type} [Fintype X] [DecidableEq X]
    {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => tileWithLocalPaths letter τ u (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (2 * WidthThree.fullDualConstant * Real.sqrt (2 ^ u.height)) := by
  apply (supported_tile hL read τ u).ofKer
  intro x y
  constructor
  · intro he
    exact Prod.ext he (congrArg (properTilePaths (root u.height)) (congrArg Prod.fst he))
  · exact fun he => congrArg Prod.fst he

end MonoidProduct.Tropical.LocalQuery.PaidCanonical
