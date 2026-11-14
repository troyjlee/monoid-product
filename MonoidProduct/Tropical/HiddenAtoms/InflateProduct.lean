import MonoidProduct.Tropical.HiddenAtoms.AtomIndex

set_option linter.style.header false

/-!
# Hidden products over inflated partitions

The inflated partition of `mass:inflation` has one atom for each base atom, in the same order,
carrying the derived record `G` of the base atoms around it.  Hence a hidden product over the
inflated partition, with letters depending on the payload only, is the ordered product along
the base atoms.

* `hostList_inflate`: the left ends of the inflated atoms are the images of the base left ends
  under the strictly increasing inflated coordinate.
* `product_inflate`: the hidden product over the inflated partition is the ordered product of
  the letters of the derived records of the base atoms.
* `product_inflate_payWin`: with the payload windows as derived records, it is the ordered
  product, over the indices `j` of the payload word, of the letters of the windows of radius
  `h` around `j` (`idxWindow`).
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition

variable {X P : Type} {A : Partition X P}

/-- A list of matrices along the atoms, indexed by the positions in the sorted list. -/
theorem lprod_map_hostList {k : ℕ} (x : X) (F : ℕ → TMat k) :
    lprod ((hostList A x).map F) =
      lprod (List.ofFn fun j : Fin (hostList A x).length => F (hostList A x)[j]) := by
  exact congrArg lprod (List.ofFn_getElem_eq_map _ _).symm

/-- **The inflated atoms in order** are the images of the base atoms. -/
theorem hostList_inflate {h : ℕ} {Q : Type} (G : (Fin (2 * h + 1) → Option (ℕ × ℕ × P)) → Q)
    {u v : ℕ} (huv : u ≤ v) (z : A.RootFiber h u v) :
    hostList (A.inflate h G u v huv) z = (hostList A z.1).map (A.inflY z.1 h) := by
  have hmono : StrictMono (A.inflY z.1 h) := fun _ _ hbc => inflY_lt h hbc
  have hsort : (hostList A z.1).Pairwise (· < ·) := hostList_sortedLT.pairwise
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact hostList_sortedLT.pairwise.imp le_of_lt
  · exact List.pairwise_map.2 (hsort.imp fun hab => (hmono hab).le)
  · classical
    apply List.perm_of_nodup_nodup_toFinset_eq hostList_sortedLT.nodup
    · exact (hsort.imp ne_of_lt).map _ fun _ _ hab => hmono.injective.ne hab
    · ext y
      simp only [List.mem_toFinset, List.mem_map, mem_hostList, mem_inflate_starts]

/-- **The hidden product over an inflated partition**, for letters depending on the payload only:
the ordered product of the letters of the derived records of the base atoms. -/
theorem product_inflate {h : ℕ} {Q : Type} (G : (Fin (2 * h + 1) → Option (ℕ × ℕ × P)) → Q)
    {u v : ℕ} (huv : u ≤ v) {k : ℕ} (M : Q → TMat k) (z : A.RootFiber h u v) :
    product (A.inflate h G u v huv) (fun w => M w.2.2) z =
      lprod ((hostList A z.1).map fun s => M (G (A.nbrAtom z.1 h s))) := by
  change lprod ((hostList (A.inflate h G u v huv) z).map
      fun s => M ((A.inflate h G u v huv).locate z s).2.2) = _
  rw [hostList_inflate, List.map_map]
  congr 1
  apply List.map_congr_left
  intro s hs
  have hs' : s ∈ A.starts z.1 := mem_hostList.1 hs
  simp only [Function.comp_apply]
  rw [inflate_locate hs' le_rfl (inflY_lt h (lt_nextB (mem_starts.1 hs').2))]

/-- **The hidden product over the window-inflated partition** is the ordered product, over the
indices of the payload word, of the letters of its windows of radius `h`. -/
theorem product_inflate_payWin {h : ℕ} {u v : ℕ} (huv : u ≤ v) {k : ℕ}
    (M : (Fin (2 * h + 1) → Option P) → TMat k) (z : A.RootFiber h u v) :
    product (A.inflate h payWin u v huv) (fun w => M w.2.2) z =
      lprod (List.ofFn fun j : Fin (hostList A z.1).length =>
        M (idxWindow (payWord A z.1) h j)) := by
  rw [product_inflate, lprod_map_hostList]
  congr 2
  funext j
  simp only [Fin.getElem_fin]
  rw [payWin_nbrAtom h j.2]

end MonoidProduct.HiddenAtoms.Unitriangular
