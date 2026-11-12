import MonoidProduct.Tropical.HiddenAtoms.Utri.SmallWidth
import MonoidProduct.Tropical.HiddenAtoms.InterfaceChecks
import MonoidProduct.Tropical.HiddenAtoms.TwoStream

set_option linter.style.header false

/-!
# Regression checks for hidden unitriangular products

On the host `[0, 10)` with atoms `[0, 1)`, `[1, 9)`, `[9, 10)` (payload: the left end):

* `ex_product`: for every letter map, the hidden product is the ordered product of the
  three letters, each atom once, in physical order.
* `ex_product_split`: the product over `[0, 10)` splits at the tick `5`, which is not a
  boundary: the atom `[1, 9)` belongs to the part `[0, 5)` holding its left end, and
  `[5, 9)` holds no left end.

On ordinary arrays (unit atoms, `TwoStream.unitArr`):

* `unit_product_eq`: the hidden product is the ordinary ordered product `linProd`.
* `unit_utri_qQuery_le`: for every width `k ≤ 3`, every finite alphabet of unitriangular
  matrices and every length `n`, the exact full product has bounded-error query
  complexity at most `8192 (1 + 80 · widthThreeConst · √n)`, with no dependence on the
  alphabet.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular.Checks

open Finset MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.HiddenAtoms.InterfaceChecks (ex)
open MonoidProduct.HiddenAtoms.TwoStream (unitArr)

/-! ## The example host -/

section Example

variable {k : ℕ} (L : ℕ × ℕ × ℕ → TMat k)

theorem ex_atom0 : hprod ex L (0, 1) () = L (0, 1, 0) := by
  have h := hprod_atom (A := ex) (x := ()) L (s := 0) (by decide)
  rwa [show ex.stop () 0 = 1 by decide, show ex.locate () 0 = (0, 1, 0) by decide] at h

theorem ex_atom1 : hprod ex L (1, 9) () = L (1, 9, 1) := by
  have h := hprod_atom (A := ex) (x := ()) L (s := 1) (by decide)
  rwa [show ex.stop () 1 = 9 by decide, show ex.locate () 1 = (1, 9, 1) by decide] at h

theorem ex_atom9 : hprod ex L (9, 10) () = L (9, 10, 9) := by
  have h := hprod_atom (A := ex) (x := ()) L (s := 9) (by decide)
  rwa [show ex.stop () 9 = 10 by decide, show ex.locate () 9 = (9, 10, 9) by decide] at h

/-- No left end lies in `[5, 9)`. -/
theorem ex_empty : hprod ex L (5, 9) () = tone k :=
  hprod_eq_tone L fun s hs => by
    have h : s ∈ ({0, 1, 9} : Finset ℕ) := by
      rwa [show ex.starts () = {0, 1, 9} by decide] at hs
    simp only [mem_insert, mem_singleton] at h
    omega

/-- **The hidden product of the example**: three letters, in physical order. -/
theorem ex_product :
    product ex L () = tmul (L (0, 1, 0)) (tmul (L (1, 9, 1)) (L (9, 10, 9))) := by
  unfold product
  rw [hprod_split L (u := (ex.lo, ex.hi)) (t := 1) (by decide) (by decide),
    hprod_split L (u := (1, ex.hi)) (t := 9) (by decide) (by decide)]
  exact congrArg₂ tmul (ex_atom0 L) (congrArg₂ tmul (ex_atom1 L) (ex_atom9 L))

/-- **Splitting inside an atom**: the atom `[1, 9)` goes to the part holding its left end. -/
theorem ex_product_split :
    hprod ex L (0, 5) () = tmul (L (0, 1, 0)) (L (1, 9, 1)) ∧
      hprod ex L (5, 10) () = L (9, 10, 9) := by
  have h15 : hprod ex L (1, 5) () = L (1, 9, 1) := by
    rw [← ex_atom1 L, hprod_split L (u := (1, 9)) (t := 5) (by decide) (by decide)]
    simp only
    rw [ex_empty, tmul_tone]
  constructor
  · rw [hprod_split L (u := (0, 5)) (t := 1) (by decide) (by decide)]
    exact congrArg₂ tmul (ex_atom0 L) h15
  · rw [hprod_split L (u := (5, 10)) (t := 9) (by decide) (by decide)]
    simp only
    rw [ex_empty, tone_tmul, ex_atom9]

end Example

/-! ## Ordinary arrays -/

section Unit

variable {V : Type} {n k : ℕ}

/-- The letter of a unit atom: the matrix of its record, the identity for padding. -/
noncomputable def unitLetter (M : V → TMat k) (w : ℕ × ℕ × Option V) : TMat k :=
  w.2.2.elim (tone k) M

theorem isUtri_unitLetter {M : V → TMat k} (hM : ∀ a, IsUtri (M a)) (w : ℕ × ℕ × Option V) :
    IsUtri (unitLetter M w) := by
  rcases w with ⟨-, -, _ | a⟩
  · exact isUtri_tone
  · exact hM a

/-- **On ordinary arrays the hidden product is the ordered product.** -/
theorem unit_product_eq (M : V → TMat k) (x : Fin n → V) :
    product (unitArr V n) (unitLetter M) x = linProd M n x := by
  have hsub : NeighborOr.subStarts (unitArr V n) x ((unitArr V n).lo, (unitArr V n).hi) =
      range n := by
    ext s
    rw [mem_subStarts, mem_starts, unit_mem_bd, mem_range]
    change (s ≤ n ∧ s < n) ∧ 0 ≤ s ∧ s < n ↔ s < n
    omega
  rw [← lprod_ofFn]
  unfold product hprod atomList
  rw [hsub, sort_range]
  congr 1
  apply List.ext_get (by simp)
  intro i h₁ h₂
  rw [List.length_map, List.length_range] at h₁
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [unit_locate h₁]
  rfl

/-- **Unitriangular products of width at most three on ordinary arrays**: `O(√n)` queries,
uniformly over all finite alphabets of matrices. -/
theorem unit_utri_qQuery_le [Fintype V] [DecidableEq V] (hk : k ≤ 3) (M : V → TMat k)
    (hM : ∀ a, IsUtri (M a)) (n : ℕ) :
    (QuantumQueryComplexity.qQuery (fun x : Fin n → V => linProd M n x) (1 / 3) : ℝ) ≤
      8192 * (1 + 80 * widthThreeConst * Real.sqrt n) := by
  have h := qQueryOn_product_le (utriBound_le_three hk) (by linarith [widthThreeConst_nonneg])
    (unitArr V n) id (by norm_num) (by norm_num) unit_hasStrongInterface (unitLetter M)
    (isUtri_unitLetter hM)
  have hf : product (unitArr V n) (unitLetter M) = fun x => linProd M n x :=
    funext fun x => unit_product_eq M x
  rw [hf] at h
  change _ ≤ 8192 * (1 + 16 * widthThreeConst * (1 + 3 / 2) * 2 *
    Real.sqrt ((n - 0 : ℕ) : ℝ)) at h
  rw [Nat.sub_zero] at h
  convert h using 2
  ring

end Unit

end MonoidProduct.HiddenAtoms.Unitriangular.Checks
