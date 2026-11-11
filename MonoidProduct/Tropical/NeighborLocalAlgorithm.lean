import MonoidProduct.Tropical.NeighborPrimaryHistory
import MonoidProduct.Tropical.NeighborBlockGeometrySampling

set_option linter.style.header false

/-!
# Physical endpoint semantics for the neighbor recursion

The child functions are named by retained literal lattice endpoints. Hidden
block ordinals occur only in the semantic proofs, never in the child selector.
This supplies the semantic bridge in `constant.tex`, `lem:ut-hidden-or`;
constructing a complete paid local algorithm remains a separate obligation.
-/
namespace MonoidProduct.Tropical.NeighborLocalAlgorithm
open PhysicalBlocks NeighborBlockGeometry NeighborPotential NeighborPrimaryHistory

/-- Physical state of an induced host, including the empty host. -/
abbrev State := ℕ × ℕ

/-- The two genuine child states read only the retained block endpoints. -/
def children (host block : State) : State × State :=
  ((host.1, block.1), (block.2, host.2))

/-- Physical length is a well-founded rank, even for empty children. -/
def rank (host : State) : ℕ := host.2 - host.1

/-- Erasing a nonempty contained physical block strictly reduces both ranks. -/
theorem children_smaller (host block : State)
    (hl : host.1 ≤ block.1) (hm : block.1 < block.2) (hr : block.2 ≤ host.2) :
    rank (children host block).1 < rank host ∧
      rank (children host block).2 < rank host := by
  dsimp [rank, children]; omega

variable {n : ℕ} {F : HullFamily n} (C : IntegralCuts F)

/-- An induced original path named by physical endpoints. The definition is
semantic: it does not supply the algorithm with a block-index lookup. -/
def physicalPath (host : State) (v e : ℕ → Prop) : Prop :=
  (∃ i, i < n + 1 ∧ host.1 ≤ C.cut i ∧ C.cut i < host.2 ∧ v i) ∨
  (∃ i, i + 1 < n + 1 ∧ host.1 ≤ C.cut i ∧ C.cut (i + 1) < host.2 ∧ e i)

/-- Integral original cuts are strictly ordered on their actual domain. -/
theorem cut_lt {a b : ℕ} (ha : a ≤ n + 1) (hb : b ≤ n + 1) :
    C.cut a < C.cut b ↔ a < b := by
  constructor
  · intro h
    by_contra hn
    have := C.mono (by omega : b ≤ a) ha
    omega
  · intro h
    have := F.logicalCut_strict h hb
    rw [← C.agrees a ha, ← C.agrees b hb] at this
    exact_mod_cast this

/-- The corresponding weak comparison also uses only original cuts. -/
theorem cut_le {a b : ℕ} (ha : a ≤ n + 1) (hb : b ≤ n + 1) :
    C.cut a ≤ C.cut b ↔ a ≤ b := by
  have := cut_lt C hb ha
  omega

/-- Physical endpoint semantics agrees exactly with the original induced path,
without rebuilding the partition or adding an edge across an erased block. -/
theorem physicalPath_cuts {a b : ℕ} (ha : a ≤ n + 1) (hb : b ≤ n + 1)
    (v e : ℕ → Prop) :
    physicalPath C (C.cut a, C.cut b) v e ↔ pathFlag a b v e := by
  constructor
  · rintro (⟨i, hi, hl, hr, hv⟩ | ⟨i, hi, hl, hr, he⟩)
    · exact Or.inl ⟨i, (cut_le C ha (by omega)).mp hl,
        (cut_lt C (by omega) hb).mp hr, hv⟩
    · exact Or.inr ⟨i, (cut_le C ha (by omega)).mp hl,
        (cut_lt C (by omega) hb).mp hr, he⟩
  · rintro (⟨i, hl, hr, hv⟩ | ⟨i, hl, hr, he⟩)
    · exact Or.inl ⟨i, by omega, (cut_le C ha (by omega)).mpr hl,
        (cut_lt C (by omega) hb).mpr hr, hv⟩
    · exact Or.inr ⟨i, by omega, (cut_le C ha (by omega)).mpr hl,
        (cut_lt C (by omega) hb).mpr hr, he⟩

/-- Empty physical hosts have no unresolved vertex or edge. -/
theorem physicalPath_empty (a : ℕ) (v e : ℕ → Prop) :
    ¬ physicalPath C (a, a) v e := by
  rintro (⟨i, _, hl, hr, _⟩ | ⟨i, hi, hl, hr, _⟩)
  · omega
  · have := C.mono (show i ≤ i + 1 by omega) (by omega : i + 1 ≤ n + 1)
    omega

/-- The endpoint-defined children are precisely the two paths remaining after
the pivot and its incident edges have tested negative. -/
theorem physical_erase {a b p : ℕ} (hap : a ≤ p) (hpb : p < b)
    (hb : b ≤ n + 1) (v e : ℕ → Prop)
    (hv : ¬ v p) (hl : a < p → ¬ e (p - 1)) (hr : p + 1 < b → ¬ e p) :
    physicalPath C (C.cut a, C.cut b) v e ↔
      physicalPath C (children (C.cut a, C.cut b) (C.cut p, C.cut (p + 1))).1 v e ∨
      physicalPath C (children (C.cut a, C.cut b) (C.cut p, C.cut (p + 1))).2 v e := by
  simp only [children]
  rw [physicalPath_cuts C (by omega) hb,
    physicalPath_cuts C (by omega) (by omega), physicalPath_cuts C (by omega) hb]
  exact pathFlag_erase hap hpb hv hl hr

/-- Sharing a retained physical descriptor fixes both child states even when
the two inputs use different hidden ordinal indices for that descriptor. -/
theorem shared_children {m : ℕ} {G : HullFamily m} (D : IntegralCuts G)
    (host : State) (p q : ℕ)
    (h : (C.cut p, C.cut (p + 1)) = (D.cut q, D.cut (q + 1))) :
    children host (C.cut p, C.cut (p + 1)) =
      children host (D.cut q, D.cut (q + 1)) := congrArg (children host) h

/-- The paid descriptor history determines the terminal test and names the
actual endpoint-defined child functions. The descriptor may be shared across
inputs whose hidden original block ordinals differ. -/
theorem descriptor_split {X A : Type} (a b : ℕ) (pivot : X → Fin (n + 1))
    (payload : X → ℕ → A) (descriptor : X → State)
    (V : A → Prop) (E : A → A → Prop) (x : X)
    (ha : a ≤ (pivot x).val) (hp : (pivot x).val < b) (hb : b ≤ n + 1)
    (hd : descriptor x = (C.cut (pivot x), C.cut ((pivot x).val + 1))) :
    physicalPath C (C.cut a, C.cut b) (fun i => V (payload x i))
      (fun i => E (payload x i) (payload x (i + 1))) ↔
      terminal V E (descriptorHistory descriptor a b pivot payload x) ∨
      physicalPath C (children (C.cut a, C.cut b) (descriptor x)).1
        (fun i => V (payload x i)) (fun i => E (payload x i) (payload x (i + 1))) ∨
      physicalPath C (children (C.cut a, C.cut b) (descriptor x)).2
        (fun i => V (payload x i)) (fun i => E (payload x i) (payload x (i + 1))) := by
  rw [descriptor_terminal, hd]
  simp only [children]
  rw [physicalPath_cuts C (by omega) hb,
    physicalPath_cuts C (by omega) (by omega), physicalPath_cuts C (by omega) hb]
  exact path_split a b pivot payload V E x ha hp

end MonoidProduct.Tropical.NeighborLocalAlgorithm
