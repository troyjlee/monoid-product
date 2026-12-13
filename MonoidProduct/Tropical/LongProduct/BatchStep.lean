import MonoidProduct.Tropical.LongProduct.Promises
import MonoidProduct.Tropical.LongProduct.Recovery
import MonoidProduct.Tropical.LongProduct.Sampling
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# One batch of a vector of numerical maxima

The two primitives are masked tropical thresholds and exact scores on a
fixed small list. Only the latter is called after learning the list.
The cost is independent of the cardinality of the numerical range.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real

variable {I σ X Y α J O P : Type} [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [DecidableEq O] [DecidableEq P]
  [Fintype J] [DecidableEq J] [Nonempty J] [Fintype α] [DecidableEq α]
  {read : X → I → σ} {s L : ℕ} {a b : ℝ}

/-- Convert a determined output back to a dual at constant overhead. -/
lemma output_dual (hr : Function.Injective read) {g : X → O} {f : X → P}
    (ha : 0 ≤ a) (hg : HasDualOn read g a) (he : ∀ x y, g x = g y → f x = f y) :
    HasDualOn read f (3 * a) := by
  apply hasDualOn_of_advPMOn_le (fun _ _ h => congrArg f (hr h))
  apply advPMOn_le
  intro Γ hΓ hq
  exact le_trans (le_advPMOn (fun _ _ h => congrArg g (hr h))
    ⟨hΓ.1, fun x y h => hΓ.2 x y (he x y h)⟩ hq) (advPMOn_le_of_hasDualOn ha hg)

/-- Restrict a known mask to the items above the frozen thresholds. -/
def listAt (Z : X → α → J → Trop) (M : Finset α) (c : J → Trop) (x : X) (j : J) :=
  M.filter fun i => c j < Z x i j

/-- Numerical answers for a fixed family of requested positions. -/
def requested (Z : X → α → J → Trop) (U : J → Finset α) (x : X) (j : J) (i : α) :=
  if i ∈ U j then Z x i j else ⊥

/-- A uniform bound on a vector of masked improvements. -/
def MaskBudget (read : X → I → σ) (Z : X → α → J → Trop) (a : ℝ) : Prop :=
  ∀ (M : Finset α) (c : J → Trop),
    HasDualOn read (fun x j => decide (c j < masked Z M x j)) a

/-- A uniform bound on reading at most s exact item scores per column. -/
def ValueBudget (read : X → I → σ) (Z : X → α → J → Trop) (s : ℕ) (b : ℝ) : Prop :=
  ∀ U : J → Finset α, (∀ j, (U j).card ≤ s) → HasDualOn read (requested Z U) b

/-- Total cost of the deterministic masks in a batch. -/
def maskCost (L s : ℕ) (a : ℝ) := (2 * ((s : ℝ) * L + 1)) ^ 2 * a

variable {Z : X → α → J → Trop}

private lemma local_lists (hL : Fintype.card α ≤ 2 ^ L)
    (ha : 0 ≤ a) (hm : MaskBudget read Z a) (incl : Y → X)
    (M : Finset α) (c : J → Trop) (hs : ∀ y j, (listAt Z M c (incl y) j).card ≤ s) :
    HasDualOn (fun y => read (incl y)) (fun y => listAt Z M c (incl y)) (maskCost L s a) := by
  obtain ⟨n, hn, mask, hd⟩ := separating_masks s hL
  let F (i : Fin n) (y : Y) (j : J) := decide (c j < masked Z (mask i ∩ M) (incl y) j)
  have hh := hasDualOn_family F (fun _ => false) fun i => (hm (mask i ∩ M) c).comap incl
  have he (y : Y) (i : Fin n) (j : J) :
      F i y j = true ↔ ∃ t ∈ mask i, t ∈ listAt Z M c (incl y) j := by
    simp [F, masked, Finset.lt_sup_iff, listAt, and_assoc]
  refine hh.ofKer ?_ |>.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) ha)
  intro y z
  constructor
  · intro h
    funext j
    apply hd.distinguishes (hs y j) (hs z j)
    intro i
    rw [← he, ← he, show F i y j = F i z j from congrFun (congrFun h i) j]
  · intro h
    funext i j
    apply Bool.eq_iff_iff.mpr
    rw [he, he, h]

private lemma update_eq (M : Finset α) (c : J → Trop) (x : X) (j : J)
    (hc : c j ≤ masked Z M x j) :
    masked Z M x j = c j ⊔ univ.sup (requested Z (listAt Z M c x) x j) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    by_cases ht : c j < Z x i j
    · refine le_sup_of_le_right (le_trans ?_ (Finset.le_sup
        (f := requested Z (listAt Z M c x) x j) (mem_univ i)))
      simp [requested, listAt, hi, ht]
    · exact le_sup_of_le_left (le_of_not_gt ht)
  · refine sup_le hc (Finset.sup_le fun i _ => ?_)
    unfold requested
    split
    · exact Finset.le_sup (f := fun i => Z x i j) (mem_filter.mp ‹_›).1
    · exact bot_le

/-- One update on any subdomain where the previous maxima are public
and the lists satisfy the sparsity cap. -/
theorem batch_step (hr : Function.Injective read) (hL : Fintype.card α ≤ 2 ^ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : MaskBudget read Z a) (hv : ValueBudget read Z s b)
    (incl : Y → X) (hinj : Function.Injective incl) (M : Finset α) (c : J → Trop)
    (hc : ∀ y j, c j ≤ masked Z M (incl y) j)
    (hs : ∀ y j, (listAt Z M c (incl y) j).card ≤ s) :
    HasDualOn (fun y => read (incl y)) (fun y => masked Z M (incl y))
      (3 * (maskCost L s a + b)) := by
  let D := fun y => listAt Z M c (incl y)
  let T := fun y => requested Z (D y) (incl y)
  have hl := local_lists hL ha hm incl M c hs
  have he (U : J → Finset α) :
      HasDualOn (fiberRead (fun y => read (incl y)) D U) (fun x => T x.val) b := by
    let U' := if ∀ j, (U j).card ≤ s then U else fun _ => ∅
    have hu : ∀ j, (U' j).card ≤ s := by unfold U'; split_ifs <;> simp_all
    apply ((hv U' hu).comap (fun x : Fiber D U => incl x.val)).ofEq
    intro x
    have hU : D x.val = U := x.property
    have hcap : ∀ j, (U j).card ≤ s := by rw [← hU]; exact hs x.val
    simp [T, U', hcap, hU]
  have hq := hl.descriptorCompose (T := T) he
  apply output_dual (hr.comp hinj) (by unfold maskCost; positivity) hq
  intro x y h
  have hT : T x = T y := congrArg Prod.snd h
  funext j
  rw [update_eq M c _ _ (hc x j), update_eq M c _ _ (hc y j)]
  exact congrArg (fun t : J → α → Trop => c j ⊔ univ.sup (t j)) hT

end MonoidProduct.Tropical.LongProduct
