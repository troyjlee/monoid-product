import MonoidProduct.Tropical.NeighborORRecursion

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Neighbor recursion on reached original-input promises
A retained host is meaningful only on its reached input fiber. Recursion keeps
one original physical oracle but proves child factors only on their own promises.
No query to decide promise membership is introduced. The numerical continuation
obligation is uniform over bounded child vectors, not parent feasibility.
-/
namespace MonoidProduct.Tropical.NeighborORPromised
open QuantumQueryComplexity NeighborORContinuation NeighborORPreparation NeighborORRecursion
open scoped BigOperators
variable {X I S U : Type} [Fintype X] [Fintype I] [DecidableEq S]

open Classical in
/-- Extend vectors by zero outside their promised domain. This is a vector
construction only, not an algorithm computing the promise predicate. -/
noncomputable def extend (valid : X → Prop) (F : Family {x // valid x} I) : Family X I where
  dim := F.dim
  fintypeDim := inferInstance
  vec x i k := if hx : valid x then F.vec ⟨x, hx⟩ i k else 0

open Classical in
/-- Zero extension preserves every filtered inner product inside the promise. -/
theorem extend_cross (valid : X → Prop) (F : Family {x // valid x} I)
    (read : X → I → S) (x y : X) (hx : valid x) (hy : valid y) :
    (extend valid F).cross read x y =
      F.cross (fun z => read z.val) ⟨x, hx⟩ ⟨y, hy⟩ := by
  simp only [Family.cross, extend, dite_eq_left hx, dite_eq_left hy]
  rfl

open Classical in
/-- Zero extension preserves each valid input's load exactly. -/
theorem extend_load (valid : X → Prop) (F : Family {x // valid x} I)
    (x : X) (hx : valid x) : (extend valid F).load x = F.load ⟨x, hx⟩ := by
  simp only [Family.load, extend, dite_eq_left hx]
  rfl

open Classical in
/-- Off-promise vectors have zero load, without claiming Boolean feasibility
against any valid input. -/
theorem extend_load_invalid (valid : X → Prop) (F : Family {x // valid x} I)
    (x : X) (hx : ¬ valid x) : (extend valid F).load x = 0 := by
  simp [Family.load, extend, hx]

open Classical in
/-- A subtype factor gives precisely promised feasibility on the original read. -/
theorem extend_feasible (valid : X → Prop) (F : Family {x // valid x} I)
    (read : X → I → S) (f : X → Bool)
    (hF : F.FeasibleOn (fun z => read z.val) (fun _ => True) (fun z => f z.val)) :
    (extend valid F).FeasibleOn read valid f := by
  intro x y hx hy hfx hfy
  rw [extend_cross valid F read x y hx hy]
  exact hF ⟨x, hx⟩ ⟨y, hy⟩ trivial trivial hfx hfy

variable {R P A : Type} [Fintype R] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A]

open Classical in
/-- Local construction data restricted to a reached original-input promise.
Labels are actual subtype histories. The uniform child-load ledger assumes no
child or parent feasibility and hence can be discharged by numerical estimates.
Finite seed and label types may be different at each recursive state. -/
structure LocalData (read : X → I → S) (valid : U → X → Prop)
    (f : U → X → Bool) (rank : U → ℕ) (profile : U → X → ℝ) (parent : U) where
  /-- Finite normalized public seed law. -/
  weight : R → ℝ
  weight_nonneg : ∀ r, 0 ≤ weight r
  weight_sum : ∑ r, weight r = 1
  /-- Actual history only on the reached parent promise. -/
  label : R → {x // valid parent x} → P × A
  /-- Children depend on the primary label, never the auxiliary result. -/
  branch : R → P → Option (U × U)
  /-- Every named child strictly decreases rank. -/
  smaller : ∀ r p l t, branch r p = some (l, t) →
    rank l < rank parent ∧ rank t < rank parent
  /-- Reached primary fibers satisfy both child promises. -/
  child_valid : ∀ r p l t, branch r p = some (l, t) →
    ∀ x : {x // valid parent x}, (label r x).1 = p → valid l x.val ∧ valid t x.val
  /-- A terminal primary fiber fixes the target Boolean output. -/
  terminal : ∀ r p, branch r p = none →
    ∀ x y, (label r x).1 = p → (label r y).1 = p → f parent x.val = f parent y.val
  /-- The two child targets give exactly the parent on their reached fiber. -/
  decomposition : ∀ r p l t, branch r p = some (l, t) →
    ∀ x, (label r x).1 = p → f parent x.val = (f l x.val || f t x.val)
  /-- Positive weights are shared by equal full histories. -/
  gamma : R → P → A → Fin 2 → ℝ
  gamma_pos : ∀ r p a j, 0 < gamma r p a j
  /-- Actual paid history profile. -/
  prep : R → {x // valid parent x} → ℝ
  history : ∀ r, ExactHistory.HasProfile (fun x => read x.val) (label r) (prep r)
  /-- Saving that pays preparation at each promised input. -/
  saving : {x // valid parent x} → ℝ
  prep_paid : ∀ x, (∑ r, weight r * prep r x) ≤ saving x
  /-- The actual continuation has enough expected saving for every possible
  family of bounded smaller-child vectors. No feasibility is assumed here. -/
  continuation_saved : ∀ child : U → Family X I,
    (∀ u, rank u < rank parent → ∀ x, valid u x → (child u).load x ≤ profile u x) →
    ∀ x : {x // valid parent x},
      (∑ r, weight r * (NeighborORRecursion.branchFamily f parent
        (branch r (label r x).1) (gamma r (label r x).1 (label r x).2) child).load x.val) ≤
        profile parent x.val - saving x

open Classical in
/-- Child vectors pulled back to the parent promise preserve physical addresses. -/
noncomputable def branchFamily {read : X → I → S} {valid : U → X → Prop}
    {f : U → X → Bool} {rank : U → ℕ} {profile : U → X → ℝ} {parent : U}
    (D : LocalData (R := R) (P := P) (A := A) read valid f rank profile parent)
    (child : U → Family X I) (r : R) (h : P × A) : Family {x // valid parent x} I :=
  pullback (NeighborORRecursion.branchFamily f parent (D.branch r h.1)
    (D.gamma r h.1 h.2) child) Subtype.val

open Classical in
/-- Promised child feasibility suffices on a reached full history. No claim
about either child on unrelated original inputs is needed. -/
theorem branchFamily_constraint {read : X → I → S} {valid : U → X → Prop}
    {f : U → X → Bool} {rank : U → ℕ} {profile : U → X → ℝ} {parent : U}
    (D : LocalData (R := R) (P := P) (A := A) read valid f rank profile parent)
    (child : U → Family X I)
    (hchild : ∀ u, rank u < rank parent → (child u).FeasibleOn read (valid u) (f u))
    (r : R) (h : P × A) :
    (branchFamily D child r h).FeasibleOn (fun x => read x.val)
      (fun x => D.label r x = h) (fun x => f parent x.val) := by
  cases hb : D.branch r h.1 with
  | none =>
      intro x y hxv hyv hx hy
      have hh := D.terminal r h.1 hb x y (congrArg Prod.fst hxv) (congrArg Prod.fst hyv)
      simp [hx, hy] at hh
  | some pair =>
      rcases pair with ⟨l, t⟩
      have hs := D.smaller r h.1 l t hb
      have hc : (continuation (f parent) (f l) (D.gamma r h.1 h.2 0)
          (D.gamma r h.1 h.2 1) (child l) (child t)).FeasibleOn read
          (fun z => ∃ hz : valid parent z, D.label r ⟨z, hz⟩ = h) (f parent) := by
        apply continuation_constraint (hγL := D.gamma_pos r h.1 h.2 0)
          (hγR := D.gamma_pos r h.1 h.2 1)
        · rintro z ⟨hz, he⟩
          exact D.decomposition r h.1 l t hb ⟨z, hz⟩ (congrArg Prod.fst he)
        · rintro x y ⟨hxv, he⟩ ⟨hyv, he'⟩ hx hy
          exact hchild l hs.1 x y
            (D.child_valid r h.1 l t hb ⟨x, hxv⟩ (congrArg Prod.fst he)).1
            (D.child_valid r h.1 l t hb ⟨y, hyv⟩ (congrArg Prod.fst he')).1 hx hy
        · rintro x y ⟨hxv, he⟩ ⟨hyv, he'⟩ hx hy
          exact hchild t hs.2 x y
            (D.child_valid r h.1 l t hb ⟨x, hxv⟩ (congrArg Prod.fst he)).2
            (D.child_valid r h.1 l t hb ⟨y, hyv⟩ (congrArg Prod.fst he')).2 hx hy
      intro x y hxv hyv hx hy
      have ht := hc x.val y.val ⟨x.property, hxv⟩ ⟨y.property, hyv⟩ hx hy
      change (NeighborORRecursion.branchFamily f parent (D.branch r h.1)
        (D.gamma r h.1 h.2) child).cross read x.val y.val = 1
      rw [hb]
      exact ht

open Classical in
/-- One promised step constructs subtype preparation and continuation, averages
public seeds, then extends vectors by zero off the parent promise. -/
theorem step {read : X → I → S} {valid : U → X → Prop}
    {f : U → X → Bool} {rank : U → ℕ} {profile : U → X → ℝ} {parent : U}
    (D : LocalData (R := R) (P := P) (A := A) read valid f rank profile parent)
    (child : U → Family X I)
    (hfeas : ∀ u, rank u < rank parent → (child u).FeasibleOn read (valid u) (f u))
    (hload : ∀ u, rank u < rank parent → ∀ x, valid u x →
      (child u).load x ≤ profile u x) :
    ∃ F : Family X I, F.FeasibleOn read (valid parent) (f parent) ∧
      ∀ x, valid parent x → F.load x ≤ profile parent x := by
  let charge (r : R) (x : {x // valid parent x}) := (branchFamily D child r (D.label r x)).load x
  have hex (r : R) := exists_historyPrepared (fun x : {x // valid parent x} => f parent x.val)
    (branchFamily D child r) (D.history r) (branchFamily_constraint D child hfeas r)
    (fun x => le_refl ((branchFamily D child r (D.label r x)).load x))
  choose G hG hGc using hex
  let F := seedMixture G D.weight
  have hf : F.FeasibleOn (fun x => read x.val) (fun _ => True) (fun x => f parent x.val) :=
    seedMixture_constraint G D.weight D.weight_nonneg D.weight_sum _ hG
  refine ⟨extend (valid parent) F, extend_feasible _ F read (f parent) hf, ?_⟩
  intro x hx
  rw [extend_load _ F x hx]
  have hh := seedMixture_load_le G D.weight D.weight_nonneg
    (fun r x => D.prep r x + charge r x) hGc ⟨x, hx⟩
  simp only [mul_add, Finset.sum_add_distrib] at hh
  have hp := D.prep_paid ⟨x, hx⟩
  have hc := D.continuation_saved child hload ⟨x, hx⟩
  change (∑ r, D.weight r * charge r ⟨x, hx⟩) ≤ _ at hc
  exact le_trans hh (by linarith)

open Classical in
/-- Strong induction constructs genuine factors on each state's input promise.
Every state may use different finite seed/primary/auxiliary alphabets. The local
interface contains no feasible parent or assumed recursive child factor. -/
theorem family_exists (read : X → I → S) (valid : U → X → Prop)
    (f : U → X → Bool) (rank : U → ℕ) (profile : U → X → ℝ) (base : U → Prop)
    (hbase : ∀ u, base u → ∃ F : Family X I,
      F.FeasibleOn read (valid u) (f u) ∧ ∀ x, valid u x → F.load x ≤ profile u x)
    (hlocal : ∀ u, ¬ base u → ∃ (R P A : Type) (_ : Fintype R) (_ : Fintype P)
      (_ : DecidableEq P) (_ : Fintype A) (_ : DecidableEq A),
      Nonempty (LocalData (R := R) (P := P) (A := A) read valid f rank profile u)) (u : U) :
    ∃ F : Family X I, F.FeasibleOn read (valid u) (f u) ∧
      ∀ x, valid u x → F.load x ≤ profile u x := by
  have all : ∀ n u, rank u = n → ∃ F : Family X I,
      F.FeasibleOn read (valid u) (f u) ∧ ∀ x, valid u x → F.load x ≤ profile u x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hu
      by_cases hb : base u
      · exact hbase u hb
      · obtain ⟨R, P, A, hR, hP, dP, hA, dA, ⟨D⟩⟩ := hlocal u hb
        let := hR; let := hP; let := dP; let := hA; let := dA
        have hc : ∀ v, ∃ F : Family X I, rank v < rank u →
            F.FeasibleOn read (valid v) (f v) ∧ ∀ x, valid v x → F.load x ≤ profile v x := by
          intro v
          by_cases hv : rank v < rank u
          · obtain ⟨F, hF⟩ := ih (rank v) (by omega) v rfl
            exact ⟨F, fun _ => hF⟩
          · exact ⟨zeroFamily, fun h => (hv h).elim⟩
        choose child hchild using hc
        exact step D child (fun v hv => (hchild v hv).1) (fun v hv => (hchild v hv).2)
  exact all (rank u) u rfl

open Classical in
/-- At an everywhere-valid root, promised induction gives an ordinary Boolean
pointwise dual on the original oracle. Root validity is explicit, not queried. -/
theorem root_profile (read : X → I → S) (valid : U → X → Prop)
    (f : U → X → Bool) (rank : U → ℕ) (profile : U → X → ℝ) (base : U → Prop)
    (hbase : ∀ u, base u → ∃ F : Family X I,
      F.FeasibleOn read (valid u) (f u) ∧ ∀ x, valid u x → F.load x ≤ profile u x)
    (hlocal : ∀ u, ¬ base u → ∃ (R P A : Type) (_ : Fintype R) (_ : Fintype P)
      (_ : DecidableEq P) (_ : Fintype A) (_ : DecidableEq A),
      Nonempty (LocalData (R := R) (P := P) (A := A) read valid f rank profile u))
    (root : U) (hroot : ∀ x, valid root x) :
    ExactHistory.HasProfile read (f root) (profile root) := by
  obtain ⟨F, hF, hload⟩ := family_exists read valid f rank profile base hbase hlocal root
  exact hasProfile_of_family F read (f root)
    (fun x y _ _ hx hy => hF x y (hroot x) (hroot y) hx hy)
    (fun x => hload x (hroot x))

end MonoidProduct.Tropical.NeighborORPromised
