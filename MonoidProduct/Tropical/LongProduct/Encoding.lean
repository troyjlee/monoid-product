import MonoidProduct.Tropical.LongProduct.Collision
import MonoidProduct.Tropical.LongProduct.WeightedComposition
import QuantumQueryComplexity.OrAnd
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Compiling an OR leaf and a bipartite collision gate

Both children can be reused at every vertex on their own side. The
resource estimates are independent of the input length of the children.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset
open scoped Classical

variable {β : Type} [Fintype β] [DecidableEq β] {d r s m n : ℕ}

/-- A single entry realizes f by the sign of its value. Every letter
is public or reads just one input bit. -/
def Encoded (f : (β → Bool) → Bool) (r m : ℕ) : Prop :=
  ∃ (A : Finset (UTrop r)) (w : Program (β → Bool) r) (a b : Fin r),
    Valid id A w ∧ A.card ≤ 2 * r ∧ w.length = m ∧
    ∀ x, Accepts ((run w x).val a b) (f x = true)

private def mark : UTrop 2 := join (1 : UTrop 1) (1 : UTrop 1) (fun _ _ => 0)

private lemma mark_val : mark.val 0 1 = 0 :=
  join_lr (1 : UTrop 1) (1 : UTrop 1) (fun _ _ => 0) 0 0

private lemma mark_int : Integral mark :=
  integral_join integral_one integral_one fun _ _ => IsInt.zero

private lemma mark_sq : mark * mark = mark := by
  have hdiag (i : Fin 2) : mark.val i i = 0 := mark.isUtri.diag i
  have hlo : mark.val 1 0 = ⊥ := mark.isUtri.below _ _ (by decide)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tmul, Finset.univ_fin2, hdiag, hlo, mark_val]

private def encodeOr (L : List β) : Program (β → Bool) 2 :=
  L.map fun i x => if x i then mark else 1

private lemma run_or (L : List β) (x : β → Bool) :
    run (encodeOr L) x = if ∃ i ∈ L, x i = true then mark else 1 := by
  induction L with
  | nil => simp [run, encodeOr]
  | cons i L ih =>
    change (if x i then mark else 1) * run (encodeOr L) x = _
    rw [ih]
    cases hx : x i <;> by_cases h : ∃ j ∈ L, x j = true <;>
      simp [hx, h, mark_sq, or_and_right, exists_or]

/-- An arbitrary OR leaf uses two states and one matrix per bit. -/
theorem encoded_or : Encoded (orN : (β → Bool) → Bool) 2 (Fintype.card β) := by
  have hne : mark ≠ 1 := by
    intro h
    have he := mark_val
    rw [h] at he
    simp [tone] at he
  refine ⟨{mark, 1}, encodeOr univ.toList, 0, 1, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro l hl x
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      cases hx : x i <;> simp [hx]
    · intro l hl
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      refine Or.inr ⟨i, fun x y => ?_⟩
      simp only [id_eq]
      cases x i <;> cases y i <;> simp [hne, Ne.symm hne]
    · intro M hM
      rcases mem_insert.mp hM with rfl | hM
      · exact mark_int
      · rw [mem_singleton.mp hM]
        exact integral_one
  · simp [hne]
  · simp [encodeOr]
  · intro x
    rw [run_or]
    simp only [mem_toList, mem_univ, true_and, orN, decide_eq_true_eq]
    split_ifs with h
    · simp [Accepts, h, mark_val]
    · simp [Accepts, h, tone]

/-- Vertices are indexed by side and then within their side. -/
abbrev Vertex (d : ℕ) := Fin d ⊕ Fin d

/-- Collision on a bipartite graph. -/
def collision (E : Fin d → Fin d → Prop) (x : Vertex d → Bool) : Bool :=
  decide (∃ i j, E i j ∧ x (.inl i) = true ∧ x (.inr j) = true)

/-- Compose the point and line functions on disjoint input blocks. -/
def gate (E : Fin d → Fin d → Prop) (f g : (β → Bool) → Bool) :=
  composeFunFam (collision E) (Sum.elim (fun _ => f) (fun _ => g))

private lemma lift_slice {A : Finset (UTrop r)} {w : Program (β → Bool) r}
    (h : Valid id A w) (i : Vertex d) :
    Valid id A (w.map fun l (x : Vertex d × β → Bool) => l (slice x i)) := by
  constructor
  · intro l hl x
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    exact h.mem _ hv _
  · intro l hl
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    rcases h.slot _ hv with hc | ⟨j, hj⟩
    · exact Or.inl fun _ _ => hc _ _
    · exact Or.inr ⟨(i, j), fun x y => hj (slice x i) (slice y i)⟩
  · exact h.int

/-- An iteratable compiler. The width recurrence is the sum of the
two child widths plus twice the side size and two endpoints. -/
theorem Encoded.gate {f g : (β → Bool) → Bool} (hf : Encoded f r m) (hg : Encoded g s n)
    (E : Fin d → Fin d → Prop) :
    Encoded (LongProduct.gate E f g) (gateWidth d r s) (d * (m + 2) + d * (n + 2) + 1) := by
  obtain ⟨A, u, a, b, hu, ha, hlu, hp⟩ := hf
  obtain ⟨B, v, c, e, hv, hb, hlv, hq⟩ := hg
  let P (x : Vertex d × β → Bool) (i : Fin d) := f (slice x (.inl i)) = true
  let Q (x : Vertex d × β → Bool) (j : Fin d) := g (slice x (.inr j)) = true
  obtain ⟨F, w, i, j, hw, hF, hl, he⟩ :=
    collision_gate (id : (Vertex d × β → Bool) → Vertex d × β → Bool) E A B hu.int hv.int _ _
      (fun i => lift_slice hu (Sum.inl i)) (fun j => lift_slice hv (Sum.inr j))
      (m := m) (n := n) (by simp [hlu]) (by simp [hlv]) a b c e P Q
      (fun x i => by simpa [P, run, Function.comp_def] using hp (slice x (.inl i)))
      (fun x j => by simpa [Q, run, Function.comp_def] using hq (slice x (.inr j)))
  refine ⟨F, w, i, j, hw, by unfold gateWidth; omega, hl, ?_⟩
  intro x
  unfold LongProduct.gate composeFunFam collision
  rw [decide_eq_true_eq]
  exact he x

end MonoidProduct.Tropical.LongProduct
