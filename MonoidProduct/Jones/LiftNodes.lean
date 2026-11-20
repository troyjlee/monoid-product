/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.LiftGeometry

/-!
# The weighted continuation of a thinned dense host as a certificate system

The recursion of the proof of `jl:lifting` (`square-root-products-and-optimization.tex`), on the
hosts of `NodeDuals`, as a `CertificateInduction.System`, and its nodes from a purified source
sampler.

Fix a word length `N`, a block size `B` and a mask `σ` of the dense base.  A continuation node
(`LNode`) is a node of `Continuation` whose public base is the thinned base on its interval
(nonempty), with eligible starts in the base and interval inside `[0, N - 1]`; a tag tells the
two children of a pair split apart.  `system t` is the system of `jl:lifting` at source level
`t`: targets `r = r_{t+1}`, sources `s = r_t`, volume `U = U_{t+1}`, the weighted public mass `K`,
the weighted promise `Node.Admissible` (`jg:weighted-domain`), and the child relation "fewer
eligible starts", which is well founded.

The public children of a label (`kids`): a nontarget pair `e, f` names the left child
`[lo, en(e)]` and the right child `[st(f), hi]`, and END at `e` names the child `[lo, en(e)]`, each
when its public conditions hold (an eligible pivot, the interval inside the parent, a nonempty
base); terminals name none.  A child with an empty base is omitted: it has neither sources nor
targets (`jg:weighted-promise-use`: "An empty base has empty eligibility … it is omitted").

`exists_node`: from a source sampler at the node's host with positive useful mass and the two
payments of the preparation charge (on negative inputs by `Φ √(K + U) (s+1)^{-ε}`, on positive
inputs by `Φ' √K (s+1)^{-ε}`, times the useful mass), the purified sampler
(`SamplerPurification.exists_purified_vectors`) is a `CertificateInduction.Node`: target counts
add exactly on valid continuations (`pairSplit_targets`, `endChild_targets`), children of valid
labels stay in their promises (`pairSplit_admissible`, `endChild_admissible`), masses, volumes and
sources do not increase, and useful continuations are central (`s_j + 1 ≤ ρ (s + 1)`, from the
source ranks).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.Lifting

open Finset QuantumQueryComplexity MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped MonoidProduct.Infix.QueryGram
open Continuation SourceDetector SamplerBudget DenseHost EligibleFinding SamplerPurification
open CertificateAssembly CertificateInduction EventHierarchy
open scoped BigOperators

variable {k N B : ℕ}

/-- A continuation node of the thinned dense host: its base is the thinned base on its interval
and is nonempty, its eligible starts lie in the base, and its interval lies in `[0, N - 1]`.  The
tag tells the two children of a pair split apart. -/
structure LNode (hB : 0 < B) (σ : Mask (denseBase N) B) where
  /-- The node. -/
  node : Node
  /-- The tag (`true` for a right child). -/
  tag : Bool
  base_eq : node.base = pieceBase hB σ node.lo node.hi
  base_ne : node.base.Nonempty
  elig : node.eligible ⊆ node.base
  lo_le : node.lo ≤ node.hi
  hi_le : node.hi ≤ N - 1

variable {hB : 0 < B} {σ : Mask (denseBase N) B}

/-- A continuation node is a valid node. -/
theorem LNode.valid (ν : LNode hB σ) : ν.node.Valid := by
  refine ⟨ν.lo_le, fun z hz => ?_, ν.elig⟩
  rw [ν.base_eq] at hz
  exact (mem_filter.mp hz).2

/-- The public mass of a continuation node is positive. -/
theorem LNode.mass_pos (ν : LNode hB σ) : 0 < ν.node.mass :=
  Finset.sum_pos (fun z _ => by unfold weight; positivity) ν.base_ne

variable (hB σ) in
/-- **The system of `jl:lifting`** at source level `t` on the thinned dense host. -/
noncomputable def system (t : ℕ) : System (Fin N) (Option (Fin (k + 1))) (LNode hB σ) where
  r ν w := (ν.node.targets w t).card
  s ν w := (ν.node.sources w t).card
  U ν w := (ν.node.outVolume w (t + 1) : ℝ)
  K ν := ν.node.mass
  rel μ ν := μ.node.eligible.card < ν.node.eligible.card
  dom ν w := ν.node.Admissible w t
  K_pos ν := ν.mass_pos
  U_nonneg _ _ _ := Nat.cast_nonneg _
  r_le ν w _ := by
    have := targets_card_le w t ν.node
    exact_mod_cast this.trans (Nat.le_succ _)

/-- The child relation is well founded. -/
theorem system_wf (t : ℕ) : WellFounded (system (k := k) hB σ t).rel :=
  (measure fun ν : LNode hB σ => ν.node.eligible.card).wf

/-! ### Public children -/

/-- The public conditions for the left child of a pair label `e, f`. -/
def LeftOK (ν : LNode hB σ) (e : Hull) : Prop :=
  e.start ∈ ν.node.eligible ∧ ν.node.lo ≤ e.finish ∧ e.finish ≤ ν.node.hi ∧
    (leftBase ν.node.base e).Nonempty

/-- The public conditions for the right child of a pair label `e, f`. -/
def RightOK (ν : LNode hB σ) (e f : Hull) : Prop :=
  e.start ∈ ν.node.eligible ∧ e.start < f.start ∧ ν.node.lo ≤ f.start ∧ f.start ≤ ν.node.hi ∧
    (rightBase ν.node.base f).Nonempty

/-- The left child of a pair label. -/
def leftNode (ν : LNode hB σ) (e f : Hull) (h : LeftOK ν e) : LNode hB σ where
  node := ν.node.leftChild e f
  tag := false
  base_eq := by
    change leftBase ν.node.base e = pieceBase hB σ ν.node.lo e.finish
    rw [ν.base_eq]
    exact leftBase_pieceBase hB σ h.2.2.1
  base_ne := h.2.2.2
  elig := fun z hz => (mem_inter.mp (mem_filter.mp hz).1).2
  lo_le := h.2.1
  hi_le := h.2.2.1.trans ν.hi_le

/-- The right child of a pair label. -/
def rightNode (ν : LNode hB σ) (e f : Hull) (h : RightOK ν e f) : LNode hB σ where
  node := ν.node.rightChild e f
  tag := true
  base_eq := by
    change rightBase ν.node.base f = pieceBase hB σ f.start ν.node.hi
    rw [ν.base_eq]
    exact rightBase_pieceBase hB σ h.2.2.1
  base_ne := h.2.2.2.2
  elig := inter_subset_right
  lo_le := h.2.2.2.1
  hi_le := ν.hi_le

/-- The child of an END label. -/
def endNode (ν : LNode hB σ) (e : Hull) (h : LeftOK ν e) : LNode hB σ where
  node := ν.node.endChild e
  tag := false
  base_eq := by
    change leftBase ν.node.base e = pieceBase hB σ ν.node.lo e.finish
    rw [ν.base_eq]
    exact leftBase_pieceBase hB σ h.2.2.1
  base_ne := h.2.2.2
  elig := fun z hz => (mem_inter.mp (mem_erase.mp hz).2).2
  lo_le := h.2.1
  hi_le := h.2.2.1.trans ν.hi_le

open Classical in
/-- The public children named by a label: both children of a nontarget pair and the child of an
END, each when its public conditions hold; terminals and FAIL name none. -/
noncomputable def kids (ν : LNode hB σ) : SourceLabel → Finset (LNode hB σ)
  | .split e f => (if h : LeftOK ν e then {leftNode ν e f h} else ∅) ∪
      (if h : RightOK ν e f then {rightNode ν e f h} else ∅)
  | .last e => if h : LeftOK ν e then {endNode ν e h} else ∅
  | _ => ∅

open Classical in
/-- Sums over the children of a nontarget pair. -/
theorem sum_kids_split {M : Type*} [AddCommMonoid M] (ν : LNode hB σ) (e f : Hull)
    (g : LNode hB σ → M) :
    ∑ μ ∈ kids ν (.split e f), g μ =
      (if h : LeftOK ν e then g (leftNode ν e f h) else 0) +
        (if h : RightOK ν e f then g (rightNode ν e f h) else 0) := by
  unfold kids
  rw [sum_union]
  · congr 1 <;> split_ifs <;> simp
  · refine disjoint_left.mpr fun μ hL hR => ?_
    have h1 : μ.tag = false := by
      split_ifs at hL with h
      · rw [mem_singleton.mp hL]
        rfl
      · exact absurd hL (notMem_empty _)
    have h2 : μ.tag = true := by
      split_ifs at hR with h
      · rw [mem_singleton.mp hR]
        rfl
      · exact absurd hR (notMem_empty _)
    rw [h1] at h2
    exact Bool.false_ne_true h2

open Classical in
/-- Sums over the child of an END. -/
theorem sum_kids_last {M : Type*} [AddCommMonoid M] (ν : LNode hB σ) (e : Hull)
    (g : LNode hB σ → M) :
    ∑ μ ∈ kids ν (.last e), g μ = if h : LeftOK ν e then g (endNode ν e h) else 0 := by
  by_cases h : LeftOK ν e <;> simp [kids, h]

/-- Membership in the children. -/
theorem mem_kids {ν μ : LNode hB σ} {l : SourceLabel} (hμ : μ ∈ kids ν l) :
    (∃ e f h, l = .split e f ∧ μ = leftNode ν e f h) ∨
      (∃ e f h, l = .split e f ∧ μ = rightNode ν e f h) ∨
        (∃ e h, l = .last e ∧ μ = endNode ν e h) := by
  classical
  cases l with
  | split e f =>
    change μ ∈ (if h : LeftOK ν e then {leftNode ν e f h} else ∅) ∪
      (if h : RightOK ν e f then {rightNode ν e f h} else ∅) at hμ
    rcases mem_union.mp hμ with hL | hR
    · by_cases h : LeftOK ν e
      · rw [dite_eq_left h] at hL
        exact Or.inl ⟨e, f, h, rfl, mem_singleton.mp hL⟩
      · rw [dite_eq_right h] at hL
        exact absurd hL (notMem_empty _)
    · by_cases h : RightOK ν e f
      · rw [dite_eq_left h] at hR
        exact Or.inr (Or.inl ⟨e, f, h, rfl, mem_singleton.mp hR⟩)
      · rw [dite_eq_right h] at hR
        exact absurd hR (notMem_empty _)
  | last e =>
    change μ ∈ (if h : LeftOK ν e then {endNode ν e h} else ∅) at hμ
    by_cases h : LeftOK ν e
    · rw [dite_eq_left h] at hμ
      exact Or.inr (Or.inr ⟨e, h, rfl, mem_singleton.mp hμ⟩)
    · rw [dite_eq_right h] at hμ
      exact absurd hμ (notMem_empty _)
  | empty => exact absurd hμ (notMem_empty _)
  | target e f => exact absurd hμ (notMem_empty _)
  | fail => exact absurd hμ (notMem_empty _)

/-- Children have fewer eligible starts. -/
theorem kids_dec {ν μ : LNode hB σ} {l : SourceLabel} (hμ : μ ∈ kids ν l) :
    μ.node.eligible.card < ν.node.eligible.card := by
  rcases mem_kids hμ with ⟨e, f, h, -, rfl⟩ | ⟨e, f, h, -, rfl⟩ | ⟨e, h, -, rfl⟩
  · exact leftEligible_card_lt _ h.1
  · exact rightEligible_card_lt _ h.1 h.2.1
  · exact endEligible_card_lt _ h.1

/-- Public masses do not increase. -/
theorem kids_mass (ν : LNode hB σ) (l : SourceLabel) :
    ∑ μ ∈ kids ν l, μ.node.mass ≤ ν.node.mass := by
  classical
  have h0 : ∀ x : Node, 0 ≤ x.mass := fun x => sum_nonneg fun z _ => weight_nonneg _
  cases l with
  | split e f =>
    rw [sum_kids_split]
    have hm := pairSplit_mass ν.node e f
    have hL := h0 (ν.node.leftChild e f)
    have hR := h0 (ν.node.rightChild e f)
    split_ifs
    · exact hm
    · change (ν.node.leftChild e f).mass + 0 ≤ _
      linarith
    · change 0 + (ν.node.rightChild e f).mass ≤ _
      linarith
    · linarith [h0 ν.node]
  | last e =>
    rw [sum_kids_last]
    split_ifs
    · exact endChild_mass ν.node e
    · exact h0 ν.node
  | empty => simp [kids, h0 ν.node]
  | target e f => simp [kids, h0 ν.node]
  | fail => simp [kids, h0 ν.node]

/-! ### Valid labels -/

/-- The left child of a valid nontarget pair meets its public conditions. -/
theorem leftOK_of_split {w : Fin N → Option (Fin (k + 1))} {t : ℕ} (ht : 1 ≤ t)
    {ν : LNode hB σ} {e f : Hull} (h : IsPairSplit w t ν.node e f) : LeftOK ν e := by
  obtain ⟨hcon, ha, -⟩ := h
  have hW := within_intervalEvents w t ν.node.lo ν.node.hi e hcon.1
  have hlt := start_lt_finish ht hcon.1
  refine ⟨ha, by omega, hW.2, e.start, mem_filter.mpr ⟨ν.elig ha, hlt⟩⟩

/-- The child of a valid END meets its public conditions. -/
theorem leftOK_of_end {w : Fin N → Option (Fin (k + 1))} {t : ℕ} (ht : 1 ≤ t)
    {ν : LNode hB σ} {e : Hull} (h : IsEnd w t ν.node e) : LeftOK ν e := by
  obtain ⟨he, ha, -⟩ := h
  have hW := within_intervalEvents w t ν.node.lo ν.node.hi e he
  have hlt := start_lt_finish ht he
  refine ⟨ha, by omega, hW.2, e.start, mem_filter.mpr ⟨ν.elig ha, hlt⟩⟩

/-- The right child of a valid nontarget pair meets its public conditions unless its base is
empty. -/
theorem rightOK_of_split {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {ν : LNode hB σ}
    {e f : Hull} (h : IsPairSplit w t ν.node e f) (hne : (rightBase ν.node.base f).Nonempty) :
    RightOK ν e f := by
  obtain ⟨hcon, ha, -⟩ := h
  have hWe := within_intervalEvents w t ν.node.lo ν.node.hi e hcon.1
  have hWf := within_intervalEvents w t ν.node.lo ν.node.hi f hcon.2.1
  have hfv := intervalEvents_valid w t ν.node.lo ν.node.hi f hcon.2.1
  have hlt := hcon.2.2.1
  exact ⟨ha, hlt, by omega, by omega, hne⟩

/-- The left child of a valid nontarget pair meets its public conditions when its base is
nonempty. -/
theorem leftOK_of_split' {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {ν : LNode hB σ}
    {e f : Hull} (h : IsPairSplit w t ν.node e f) (hne : (leftBase ν.node.base e).Nonempty) :
    LeftOK ν e := by
  obtain ⟨hcon, ha, -⟩ := h
  have hW := within_intervalEvents w t ν.node.lo ν.node.hi e hcon.1
  have hv := intervalEvents_valid w t ν.node.lo ν.node.hi e hcon.1
  exact ⟨ha, by omega, hW.2, hne⟩

/-- The child of a valid END meets its public conditions when its base is nonempty. -/
theorem leftOK_of_end' {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {ν : LNode hB σ} {e : Hull}
    (h : IsEnd w t ν.node e) (hne : (leftBase ν.node.base e).Nonempty) : LeftOK ν e := by
  obtain ⟨he, ha, -⟩ := h
  have hW := within_intervalEvents w t ν.node.lo ν.node.hi e he
  have hv := intervalEvents_valid w t ν.node.lo ν.node.hi e he
  exact ⟨ha, by omega, hW.2, hne⟩

/-- A node whose left base is empty has no targets in its left or END child. -/
theorem leftChild_empty {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {ν : LNode hB σ}
    {e f : Hull} (hne : ¬ (leftBase ν.node.base e).Nonempty) :
    (ν.node.leftChild e f).targets w t = ∅ ∧ (ν.node.endChild e).targets w t = ∅ := by
  have he : leftBase ν.node.base e = ∅ := not_nonempty_iff_eq_empty.mp hne
  refine ⟨targets_eq_empty_of_base (fun z hz => (mem_inter.mp (mem_filter.mp hz).1).2) he,
    targets_eq_empty_of_base (fun z hz => (mem_inter.mp (mem_erase.mp hz).2).2) he⟩

/-- An omitted right child has neither sources nor targets. -/
theorem rightChild_empty {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {ν : LNode hB σ}
    {e f : Hull} (hne : ¬ (rightBase ν.node.base f).Nonempty) :
    (ν.node.rightChild e f).sources w t = ∅ ∧ (ν.node.rightChild e f).targets w t = ∅ := by
  have he : (ν.node.rightChild e f).base = ∅ := not_nonempty_iff_eq_empty.mp hne
  have hE : (ν.node.rightChild e f).eligible ⊆ (ν.node.rightChild e f).base := inter_subset_right
  exact ⟨sources_eq_empty_of_base hE he, targets_eq_empty_of_base hE he⟩

/-- On a valid nontarget pair the children's target counts add up to the parent's, children
with an empty base included (they are omitted and have no target). -/
theorem kids_targets_split {w : Fin N → Option (Fin (k + 1))} {t : ℕ} (ν : LNode hB σ)
    {e f : Hull} (hs : (SourceLabel.split e f).Sound w t ν.node) :
    ∑ μ ∈ kids ν (.split e f), (μ.node.targets w t).card = (ν.node.targets w t).card := by
  classical
  rw [sum_kids_split, ← pairSplit_targets ν.valid hs]
  congr 1
  · by_cases hL : (leftBase ν.node.base e).Nonempty
    · rw [dite_eq_left (leftOK_of_split' hs hL)]
      rfl
    · rw [dite_eq_right fun h => hL h.2.2.2, (leftChild_empty (w := w) (t := t) (f := f) hL).1]
      rfl
  · by_cases hR : (rightBase ν.node.base f).Nonempty
    · rw [dite_eq_left (rightOK_of_split hs hR)]
      rfl
    · rw [dite_eq_right fun h => hR h.2.2.2.2,
        (rightChild_empty (w := w) (t := t) (e := e) hR).2]
      rfl

/-- On a valid END the child's target count is the parent's, an omitted child (empty base)
included. -/
theorem kids_targets_last {w : Fin N → Option (Fin (k + 1))} {t : ℕ} (ν : LNode hB σ)
    {e : Hull} (hs : (SourceLabel.last e).Sound w t ν.node) :
    ∑ μ ∈ kids ν (.last e), (μ.node.targets w t).card = (ν.node.targets w t).card := by
  classical
  rw [sum_kids_last, ← congrArg card (endChild_targets ν.valid hs)]
  by_cases hL : (leftBase ν.node.base e).Nonempty
  · rw [dite_eq_left (leftOK_of_end' hs hL)]
    rfl
  · rw [dite_eq_right fun h => hL h.2.2.2,
      (leftChild_empty (w := w) (t := t) (e := e) (f := e) hL).2]
    rfl

/-- On a valid label the children's target counts add up to the parent's. -/
theorem kids_targets {w : Fin N → Option (Fin (k + 1))} {t : ℕ} (ν : LNode hB σ)
    {l : SourceLabel} (hs : l.Sound w t ν.node) (hne : (kids ν l).Nonempty) :
    ∑ μ ∈ kids ν l, (μ.node.targets w t).card = (ν.node.targets w t).card := by
  cases l with
  | split e f => exact kids_targets_split ν hs
  | last e => exact kids_targets_last ν hs
  | empty => exact absurd hne (by simp [kids])
  | target e f => exact absurd hne (by simp [kids])
  | fail => exact absurd hne (by simp [kids])

/-- On a valid label every child of a negative input is negative. -/
theorem kids_targets_zero {w : Fin N → Option (Fin (k + 1))} {t : ℕ}
    (ν : LNode hB σ) {l : SourceLabel} (hs : l.Sound w t ν.node)
    (h0 : (ν.node.targets w t).card = 0) :
    ∀ μ ∈ kids ν l, (μ.node.targets w t).card = 0 := by
  intro μ hμ
  have hsum := kids_targets ν hs ⟨μ, hμ⟩
  rw [h0] at hsum
  exact (sum_eq_zero_iff.mp hsum) μ hμ

/-- A valid label keeps an admissible input in every child's promise. -/
theorem kids_admissible {w : Fin N → Option (Fin (k + 1))} {t : ℕ} (ν : LNode hB σ)
    {l : SourceLabel} (hs : l.Sound w t ν.node) (hA : ν.node.Admissible w t) :
    ∀ μ ∈ kids ν l, μ.node.Admissible w t := by
  intro μ hμ
  rcases mem_kids hμ with ⟨e, f, h, rfl, rfl⟩ | ⟨e, f, h, rfl, rfl⟩ | ⟨e, h, rfl, rfl⟩
  · exact (pairSplit_admissible hA hs).1
  · exact (pairSplit_admissible hA hs).2
  · exact endChild_admissible hA hs

/-- On a valid label the children's volumes add up to at most the parent's. -/
theorem kids_volume {w : Fin N → Option (Fin (k + 1))} {t : ℕ} (ν : LNode hB σ)
    {l : SourceLabel} (hs : l.Sound w t ν.node) :
    ∑ μ ∈ kids ν l, (μ.node.outVolume w (t + 1) : ℝ) ≤ ν.node.outVolume w (t + 1) := by
  classical
  have h0 : ∀ x : Node, (0 : ℝ) ≤ x.outVolume w (t + 1) := fun _ => Nat.cast_nonneg _
  cases l with
  | split e f =>
    rw [sum_kids_split]
    have hv : ((ν.node.leftChild e f).outVolume w (t + 1) : ℝ) +
        (ν.node.rightChild e f).outVolume w (t + 1) ≤ ν.node.outVolume w (t + 1) := by
      exact_mod_cast pairSplit_volume hs (t + 1)
    have hL := h0 (ν.node.leftChild e f)
    have hR := h0 (ν.node.rightChild e f)
    split_ifs
    · exact hv
    · change ((ν.node.leftChild e f).outVolume w (t + 1) : ℝ) + 0 ≤ _
      linarith
    · change 0 + ((ν.node.rightChild e f).outVolume w (t + 1) : ℝ) ≤ _
      linarith
    · simp
  | last e =>
    rw [sum_kids_last]
    split_ifs
    · exact_mod_cast endChild_volume hs (t + 1)
    · exact h0 ν.node
  | empty => simp [kids]
  | target e f => simp [kids]
  | fail => exact absurd hs id

/-- On a valid label the children have no more sources than the parent: `s_j + 1 ≤ s`. -/
theorem kids_sources {w : Fin N → Option (Fin (k + 1))} {t : ℕ} (ν : LNode hB σ)
    {l : SourceLabel} (hs : l.Sound w t ν.node) :
    ∀ μ ∈ kids ν l, (μ.node.sources w t).card + 1 ≤ (ν.node.sources w t).card := by
  intro μ hμ
  rcases mem_kids hμ with ⟨e, f, h, rfl, rfl⟩ | ⟨e, f, h, rfl, rfl⟩ | ⟨e, h, rfl, rfl⟩
  · have := pairSplit_sources ν.valid hs
    change ((ν.node.leftChild e f).sources w t).card + 1 ≤ _
    omega
  · have := pairSplit_sources ν.valid hs
    change ((ν.node.rightChild e f).sources w t).card + 1 ≤ _
    omega
  · exact (endChild_sources ν.valid hs).le

/-- Bounded counts: `s ≤ (m₁/(m₁+1)) (s + 1)` when `s < m₁`. -/
private theorem bounded_le {s m₁ : ℕ} {ρ : ℝ} (hs : s < m₁) (hρ : (m₁ : ℝ) / (m₁ + 1) ≤ ρ) :
    (s : ℝ) ≤ ρ * ((s : ℝ) + 1) := by
  have hm : (s : ℝ) + 1 ≤ m₁ := by exact_mod_cast hs
  have hpos : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
  have h1 : (s : ℝ) ≤ (m₁ : ℝ) / (m₁ + 1) * ((s : ℝ) + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_right hρ (by positivity))

/-- The rank condition of a useful source label: central rank, or fewer than `m₁` sources. -/
def UsefulRank {N : ℕ} (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node) (εc : ℝ) (m₁ : ℕ) :
    SourceLabel → Prop
  | .split e _ => (x.sources w t).card < m₁ ∨ Central w t x εc e
  | .last e => (x.sources w t).card < m₁ ∨ Central w t x εc e
  | _ => True

/-- **Useful continuations are central**: on a valid source label of central rank, or of any
rank when `s < m₁`, every child has `s_j + 1 ≤ ρ (s + 1)`. -/
theorem kids_central {w : Fin N → Option (Fin (k + 1))} {t : ℕ} (ν : LNode hB σ)
    {εc ρ : ℝ} {m₁ : ℕ} (hρ1 : 1 - εc / 2 ≤ ρ) (hρm : (m₁ : ℝ) / (m₁ + 1) ≤ ρ)
    {l : SourceLabel} (hs : l.Sound w t ν.node) (hu : UsefulRank w t ν.node εc m₁ l) :
    ∀ μ ∈ kids ν l, ((μ.node.sources w t).card : ℝ) + 1 ≤ ρ * ((ν.node.sources w t).card + 1) := by
  intro μ hμ
  set s := (ν.node.sources w t).card with hsdef
  have hle := kids_sources ν hs μ hμ
  have hsμ : ((μ.node.sources w t).card : ℝ) + 1 ≤ s := by exact_mod_cast hle
  have hs1 : (1 : ℝ) ≤ s := by
    have : 1 ≤ s := by omega
    exact_mod_cast this
  -- with `ρ ≥ 1` every child is central
  by_cases hρ : 1 ≤ ρ
  · exact hsμ.trans (by nlinarith)
  have hε : 0 ≤ εc := by linarith
  have hsc : (0 : ℝ) ≤ εc * (s - 1) := mul_nonneg hε (by linarith)
  rcases mem_kids hμ with ⟨e, f, h, rfl, rfl⟩ | ⟨e, f, h, rfl, rfl⟩ | ⟨e, h, rfl, rfl⟩
  · rcases hu with hm | ⟨-, hj⟩
    · exact hsμ.trans (bounded_le hm hρm)
    · have hL := leftChild_sources_card ν.valid hs
      have hL' : (((ν.node.leftChild e f).sources w t).card : ℝ) + 1 =
          sourceRank w t ν.node e := by
        exact_mod_cast hL
      change (((ν.node.leftChild e f).sources w t).card : ℝ) + 1 ≤ _
      rw [hL']
      calc (sourceRank w t ν.node e : ℝ) ≤ (1 - εc) * s := hj
        _ ≤ (1 - εc / 2) * (s + 1) := by nlinarith
        _ ≤ ρ * (s + 1) := mul_le_mul_of_nonneg_right hρ1 (by positivity)
  · rcases hu with hm | ⟨hj, -⟩
    · exact hsμ.trans (bounded_le hm hρm)
    · have hR := rightChild_sources_card ν.valid hs
      have hR' : (((ν.node.rightChild e f).sources w t).card : ℝ) + sourceRank w t ν.node e =
          s := by
        exact_mod_cast hR
      change (((ν.node.rightChild e f).sources w t).card : ℝ) + 1 ≤ _
      calc (((ν.node.rightChild e f).sources w t).card : ℝ) + 1
          = s - sourceRank w t ν.node e + 1 := by linarith
        _ ≤ s - εc * s + 1 := by linarith
        _ ≤ (1 - εc / 2) * (s + 1) := by nlinarith
        _ ≤ ρ * (s + 1) := mul_le_mul_of_nonneg_right hρ1 (by positivity)
  · rcases hu with hm | ⟨-, hj⟩
    · exact hsμ.trans (bounded_le hm hρm)
    · rw [sourceRank_of_isEnd hs] at hj
      calc ((ν.node.endChild e).sources w t).card + (1 : ℝ) ≤ s := hsμ
        _ ≤ (1 - εc) * s := hj
        _ ≤ (1 - εc / 2) * (s + 1) := by nlinarith
        _ ≤ ρ * (s + 1) := mul_le_mul_of_nonneg_right hρ1 (by positivity)

/-- A terminal label (no children) valid on two inputs has the same sign on both.  A valid
nontarget pair or END naming no child has only omitted children (empty bases), so neither input
has a target. -/
theorem term_sign {w w' : Fin N → Option (Fin (k + 1))} {t : ℕ} (ν : LNode hB σ)
    {l : SourceLabel} (hk : kids ν l = ∅) (hs : l.Sound w t ν.node)
    (hs' : l.Sound w' t ν.node) :
    ((ν.node.targets w t).card = 0 ↔ (ν.node.targets w' t).card = 0) := by
  have hzero : ∀ {v : Fin N → Option (Fin (k + 1))}, ν.node.sources v t = ∅ →
      (ν.node.targets v t).card = 0 := fun {v} h => by
    have := targets_card_le v t ν.node
    rw [h, card_empty] at this
    omega
  have hpos : ∀ {v : Fin N → Option (Fin (k + 1))} {e f : Hull},
      SourceLabel.Sound v t ν.node (.target e f) → 0 < (ν.node.targets v t).card :=
    fun {v e f} h => card_pos.mpr ⟨pairHull e f,
      (mem_targets_iff v t ν.node _).mpr ⟨e, f, h.1, h.2.2, h.2.1, rfl⟩⟩
  cases l with
  | empty => exact ⟨fun _ => hzero hs', fun _ => hzero hs⟩
  | target e f => exact ⟨fun h => absurd h (hpos hs).ne', fun h => absurd h (hpos hs').ne'⟩
  | split e f =>
    have h0 : ∀ {v : Fin N → Option (Fin (k + 1))}, SourceLabel.Sound v t ν.node (.split e f) →
        (ν.node.targets v t).card = 0 := fun {v} h => by
      rw [← kids_targets_split ν h, hk, sum_empty]
    exact ⟨fun _ => h0 hs', fun _ => h0 hs⟩
  | last e =>
    have h0 : ∀ {v : Fin N → Option (Fin (k + 1))}, SourceLabel.Sound v t ν.node (.last e) →
        (ν.node.targets v t).card = 0 := fun {v} h => by
      rw [← kids_targets_last ν h, hk, sum_empty]
    exact ⟨fun _ => h0 hs', fun _ => h0 hs⟩
  | fail => exact absurd hs id

/-! ### Nodes from the purified sampler -/

/-- A valid label at the host of `ν` is sound at `ν`. -/
theorem sound_node {w : Fin N → Option (Fin (k + 1))} {t : ℕ} (ν : LNode hB σ) {l : SourceLabel}
    (h : l.Sound w t (subHost hB σ ν.node.lo ν.node.hi ν.node.eligible)) : l.Sound w t ν.node := by
  cases l <;> exact h

/-- **A node of the system from a source sampler** at its host, with positive useful mass and the
two payments of its raw charge. -/
theorem exists_node {t : ℕ} (ν : LNode hB σ) {ρ ε Φ Φ' C εc : ℝ} {m₁ : ℕ}
    (hρ1 : 1 - εc / 2 ≤ ρ) (hρm : (m₁ : ℝ) / (m₁ + 1) ≤ ρ)
    (T : SourcePrep k t N (subHost hB σ ν.node.lo ν.node.hi ν.node.eligible))
    (hpos : ∀ w, 0 < eventMass T.P (T.useful εc m₁) w)
    (hneg : ∀ w, ν.node.Admissible w t → (ν.node.targets w t).card = 0 →
      rawCharge T.P T.vload w ≤ C * eventMass T.P (T.useful εc m₁) w *
        (Φ * Real.sqrt (ν.node.mass + ν.node.outVolume w (t + 1))) *
          (((ν.node.sources w t).card : ℝ) + 1) ^ (-ε))
    (hposb : ∀ w, ν.node.Admissible w t → 0 < (ν.node.targets w t).card →
      rawCharge T.P T.vload w ≤ C * eventMass T.P (T.useful εc m₁) w *
        (Φ' * Real.sqrt ν.node.mass) * (((ν.node.sources w t).card : ℝ) + 1) ^ (-ε)) :
    Nonempty (CertificateInduction.Node (system (k := k) hB σ t) ρ ε Φ Φ' C ν) := by
  classical
  choose V hV hVR hVC using fun o => (T.validDual o).exists_gram
  have hvalid : ∀ w, 0 < eventMass T.P T.valid w := fun w =>
    validMass_pos_of_useful T.P (T.useful_valid εc m₁) w (hpos w)
  obtain ⟨d, r, kk, u, v, hnorm, hdiag, hzero, hgram, hu, hv⟩ :=
    exists_purified_vectors T.P T.valid (cost := T.vload) hV hVR
      (fun o side x => (hVC o side x).le.trans (T.validDual_load o x)) hvalid
  -- a label of nonzero state is valid
  have hval : ∀ o x, (r o x) ≠ 0 → T.valid o x = true := by
    intro o x hσ
    by_contra hne
    exact hσ (funext (hzero o x (by simpa using hne)))
  have hsound : ∀ o x, (r o x) ≠ 0 → (T.kind o).Sound x t ν.node := fun o x hσ =>
    sound_node ν (T.sound o x (hval o x hσ))
  -- the purified useful mass
  have huse : ∀ x, (∑ o, if T.useful εc m₁ o x = true then dot (r o x) (r o x) else 0) =
      eventMass T.P (T.useful εc m₁) x / eventMass T.P T.valid x := by
    intro x
    unfold eventMass
    rw [sum_div]
    refine sum_congr rfl fun o _ => ?_
    by_cases hu' : T.useful εc m₁ o x = true
    · have hv' := T.useful_valid εc m₁ o x hu'
      have hd := hdiag o x
      simp only [hu', hv', ↓reduceIte] at hd ⊢
      exact hd
    · simp [hu']
  -- the preparation load
  have hpl : ∀ x, ∑ i, ∑ h, (if 0 < (ν.node.targets x t).card then u x else v x) i h *
      (if 0 < (ν.node.targets x t).card then u x else v x) i h ≤
        rawCharge T.P T.vload x / eventMass T.P T.valid x := by
    intro x
    split_ifs
    · exact hu x
    · exact hv x
  -- the payment from a raw bound
  have hpay : ∀ x (F : ℝ), rawCharge T.P T.vload x ≤ C * eventMass T.P (T.useful εc m₁) x * F →
      ∑ i, ∑ h, (if 0 < (ν.node.targets x t).card then u x else v x) i h *
        (if 0 < (ν.node.targets x t).card then u x else v x) i h ≤
          C * (∑ o, if T.useful εc m₁ o x = true then dot (r o x) (r o x) else 0) * F := by
    intro x F hF
    refine (hpl x).trans ?_
    rw [huse x, div_le_iff₀ (hvalid x)]
    calc rawCharge T.P T.vload x ≤ C * eventMass T.P (T.useful εc m₁) x * F := hF
      _ = C * (eventMass T.P (T.useful εc m₁) x / eventMass T.P T.valid x) * F *
          eventMass T.P T.valid x := by
        field_simp [(hvalid x).ne']
  refine ⟨{ H := Fin kk
            pvec := fun x => if 0 < (ν.node.targets x t).card then u x else v x
            O := T.O
            L := fun o => Fin (d o)
            σ := fun x o => r o x
            kids := fun o => kids ν (T.kind o)
            prep := ?_
            term := ?_
            useful := T.useful εc m₁
            norm := fun x _ => hnorm x
            cons_pos := ?_
            cons_neg := ?_
            dom_kids := ?_
            dec := fun o μ hμ => kids_dec hμ
            mass := fun o => kids_mass ν (T.kind o)
            vol := ?_
            src := ?_
            central := ?_
            pay_neg := ?_
            pay_pos := ?_ }⟩
  · intro x y _ _ hx hy
    change 0 < (ν.node.targets x t).card at hx
    change (ν.node.targets y t).card = 0 at hy
    have hy' : ¬ 0 < (ν.node.targets y t).card := by omega
    unfold filteredSum
    simp only [hx, hy', ↓reduceIte]
    exact hgram x y
  · intro o hk x y _ _ hx hy
    by_contra hboth
    push Not at hboth
    have hsx := hsound o x hboth.1
    have hsy := hsound o y hboth.2
    change 0 < (ν.node.targets x t).card at hx
    change (ν.node.targets y t).card = 0 at hy
    have := (term_sign ν hk hsx hsy).mpr hy
    omega
  · intro o x _ _ hσ hne
    exact kids_targets ν (hsound o x hσ) hne
  · intro o x _ h0 hσ
    exact kids_targets_zero ν (hsound o x hσ) h0
  · intro o x hd hσ
    exact kids_admissible ν (hsound o x hσ) hd
  · intro o x _ hσ
    exact kids_volume ν (hsound o x hσ)
  · intro o x _ hσ μ hμ
    have := kids_sources ν (hsound o x hσ) μ hμ
    change (μ.node.sources x t).card ≤ (ν.node.sources x t).card
    omega
  · intro o x _ hu' hσ μ hμ
    have hs := hsound o x hσ
    have hux : T.useful εc m₁ o x = true := hu'
    unfold SourcePrep.useful at hux
    have hk : UsefulRank x t ν.node εc m₁ (T.kind o) := by
      revert hux
      cases T.kind o with
      | split e f =>
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.2
      | last e =>
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.2
      | empty => intro _; trivial
      | target e f => intro _; trivial
      | fail => intro _; trivial
    exact kids_central ν hρ1 hρm hs hk μ hμ
  · intro x hd h0
    rw [mul_assoc]
    exact hpay x _ (by rw [← mul_assoc]; exact hneg x hd h0)
  · intro x hd hp
    rw [mul_assoc]
    exact hpay x _ (by rw [← mul_assoc]; exact hposb x hd hp)

end MonoidProduct.Jones.Lifting
