import MonoidProduct.Tropical.NeighborORPreparation
import MonoidProduct.Tropical.ReciprocalWeightBudget

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Conditional hidden-neighbor recursion on the original physical oracle

This is the vector recursion in `constant.tex`, Lemma `ut-hidden-or`.
The local interface consists of exact-history profiles, smaller named children,
exact fiber semantics, positive shared weights, and scalar expected-load ledgers.
It does NOT assume feasible continuation factors or a parent dual. Strong
induction constructs those factors. Local locator/payload implementations and
the verification of the numerical ledger for their actual histories remain
obligations of an application. All states use the original physical oracle;
logical restrictions are represented by state-dependent output functions, so
physical child supports need not be disjoint.
-/
namespace MonoidProduct.Tropical.NeighborORRecursion
open QuantumQueryComplexity NeighborORContinuation NeighborORPreparation
open scoped BigOperators

variable {X I S : Type} [Fintype X] [Fintype I] [DecidableEq S]

/-- Pull child vectors back along the actual input/source map while keeping
physical query indices unchanged. This does not require injective source maps. -/
abbrev pullback {Y : Type} (F : Family Y I) (source : X → Y) : Family X I where
  dim := F.dim
  fintypeDim := F.fintypeDim
  vec x i k := F.vec (source x) i k

/-- Source transport preserves the inputwise load exactly. -/
theorem pullback_load {Y : Type} (F : Family Y I) (source : X → Y) (x : X) :
    (pullback F source).load x = F.load (source x) := rfl

/-- A source map respecting the original read on the promised fiber transports
child feasibility to that fiber. Physical child supports may overlap. -/
theorem pullback_feasible {Y : Type} (F : Family Y I) (source : X → Y)
    (read : X → I → S) (childRead : Y → I → S)
    (valid : X → Prop) (childValid : Y → Prop) (g : Y → Bool)
    (hvalid : ∀ x, valid x → childValid (source x))
    (hread : ∀ x, valid x → ∀ i, read x i = childRead (source x) i)
    (hF : F.FeasibleOn childRead childValid g) :
    (pullback F source).FeasibleOn read valid (fun x => g (source x)) := by
  intro x y hxv hyv hx hy
  have h := hF (source x) (source y) (hvalid x hxv) (hvalid y hyv) hx hy
  unfold Family.cross at h ⊢
  simpa only [pullback, hread x hxv, hread y hyv] using h

/-- The real symmetric single-family filtered inner product can be reversed. -/
theorem cross_comm (F : Family X I) (read : X → I → S) (x y : X) :
    F.cross read x y = F.cross read y x := by
  unfold Family.cross
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : read x i = read y i
  · simp only [h, ite_true]
  · simp only [h, Ne.symm h, ite_false]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _

/-- The standard two-family conversion tags a vector by its output in the first
family and by the opposite output in the second. Equal outputs are orthogonal. -/
noncomputable def toDual (F : Family X I) (read : X → I → S) (f : X → Bool)
    (hF : F.FeasibleOn read (fun _ => True) f) : DualPairOn read (Bool × F.dim) f where
  u x i z := if z.1 = f x then F.vec x i z.2 else 0
  v x i z := if z.1 = !f x then F.vec x i z.2 else 0
  constraint x y := by
    have hxy := hF x y trivial trivial
    have hyx := hF y x trivial trivial
    have hc := cross_comm F read x y
    unfold Family.cross at hxy hyx hc
    cases hx : f x <;> cases hy : f y <;>
      simp_all [Fintype.sum_prod_type]

/-- Neither half of the two-family conversion increases the pointwise load. -/
theorem toDual_profile (F : Family X I) (read : X → I → S) (f : X → Bool)
    (hF : F.FeasibleOn read (fun _ => True) f) {c : X → ℝ}
    (hc : ∀ x, F.load x ≤ c x) : ExactHistory.IsProfile (toDual F read f hF) c := by
  constructor <;> intro x <;> cases hx : f x <;>
    simpa [toDual, Fintype.sum_prod_type, hx, Family.load] using hc x

/-- Oriented feasibility with a pointwise profile gives an ordinary exact
Boolean dual on any shared physical read, with no factor-two loss. -/
theorem hasProfile_of_family (F : Family X I) (read : X → I → S) (f : X → Bool)
    (hF : F.FeasibleOn read (fun _ => True) f) {c : X → ℝ}
    (hc : ∀ x, F.load x ≤ c x) : ExactHistory.HasProfile read f c :=
  ⟨Bool × F.dim, inferInstance, toDual F read f hF, toDual_profile F read f hF hc⟩

open MonoidProduct.ColoredInversion MonoidProduct.ColoredInversion.StochasticWeights

/-- The proved reciprocal scalar estimate bounds the actual shared-query vector
loads. The positive selector is fixed before the auxiliary outcome is sampled;
no independence of the two samples and no disjoint query support is needed. -/
theorem small_continuation_expected_load {Ω : Type} [Fintype Ω]
    {mass erased potential B : ℝ}
    (e : ReciprocalWeightBudget.Erasure mass erased potential) (hB : 0 ≤ B)
    (hq : ∀ j, 1 / 4 ≤ physicalQ e.lengths j)
    (w : Ω → ℝ) (u : Ω → Fin 2 → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hws : ∑ ω, w ω = 1)
    (hu : ∀ ω j, 0 ≤ u ω j ∧ u ω j ≤ 1)
    (hm : ∀ j, expect w (fun ω => u ω j) = physicalF e.lengths e.potentials j)
    (hs : ∀ j, expect w (fun ω => (u ω j) ^ 2) ≤ physicalF e.lengths e.potentials j)
    (f g : X → Bool) (L R : Family X I) (x : X)
    (hL : L.load x ≤ physicalChildProfile B e.lengths e.potentials 0)
    (hR : R.load x ≤ physicalChildProfile B e.lengths e.potentials 1) :
    expect w (fun ω => (continuation f g
      (gamma (physicalQ e.lengths) (u ω) 0)
      (gamma (physicalQ e.lengths) (u ω) 1) L R).load x) ≤
      ReciprocalWeightBudget.budget B mass potential - B * potential / mass / 10 := by
  have hg ω j : 0 ≤ gamma (physicalQ e.lengths) (u ω) j :=
    (gamma_pos (fun j => (physicalQ_pos e.lengths_pos j).le)
      (physicalQ_sum e.lengths_pos) (hu ω) j (physicalQ_pos e.lengths_pos j)).le
  have hb := ReciprocalWeightBudget.small_continuations e hB hq w u hw hws hu hm hs
  cases hx : f x
  · have hpoint ω : (continuation f g
        (gamma (physicalQ e.lengths) (u ω) 0)
        (gamma (physicalQ e.lengths) (u ω) 1) L R).load x ≤
        ReciprocalWeightBudget.budget B mass potential - B * potential / mass / 10 := by
      rw [continuation_negative_load _ _ (hg ω 0) (hg ω 1) _ _ _ hx]
      apply (add_le_add (mul_le_mul_of_nonneg_left hL (hg ω 0))
        (mul_le_mul_of_nonneg_left hR (hg ω 1))).trans
      simpa only [Fin.sum_univ_two] using (hb 0).1 ω
    calc
      _ ≤ ∑ ω, w ω * (ReciprocalWeightBudget.budget B mass potential -
          B * potential / mass / 10) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpoint ω) (hw ω)
      _ = _ := by rw [← Finset.sum_mul, hws, one_mul]
  · cases hgx : g x
    · apply le_trans _ (hb 1).2
      apply Finset.sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ (hw ω)
      dsimp only
      rw [continuation_positive_load _ _ (hg ω 0) (hg ω 1) _ _ _ hx]
      simp only [hgx, Bool.false_eq_true, ite_false]
      exact div_le_div_of_nonneg_right hR (hg ω 1)
    · apply le_trans _ (hb 0).2
      apply Finset.sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ (hw ω)
      dsimp only
      rw [continuation_positive_load _ _ (hg ω 0) (hg ω 1) _ _ _ hx]
      simp only [hgx, ite_true]
      exact div_le_div_of_nonneg_right hL (hg ω 0)

/-- The local expected preparation profile fits the potential saving once the
recursion coefficient is at least ten times the local locator coefficient. -/
theorem preparation_paid {R : Type} [Fintype R] (w : R → ℝ) (c : R → ℝ)
    {mass potential B C : ℝ} (hmass : 0 ≤ mass) (hpot : 0 ≤ potential)
    (hB : 10 * C ≤ B) (hc : (∑ r, w r * c r) ≤ C * (potential / mass)) :
    (∑ r, w r * c r) ≤ B * potential / mass / 10 := by
  have h := mul_le_mul_of_nonneg_right hB (div_nonneg hpot hmass)
  calc
    _ ≤ C * (potential / mass) := hc
    _ ≤ B * (potential / mass) / 10 := by nlinarith
    _ = B * potential / mass / 10 := by ring

variable {U R P A : Type} [Fintype R] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A]

/-- Scalar load of the explicit reciprocal continuation. Child choice uses
only the primary label's left child and the input, never its auxiliary label. -/
noncomputable def branchCharge (f : U → X → Bool) (profile : U → X → ℝ)
    (parent : U) (branch : Option (U × U)) (γ : Fin 2 → ℝ) (x : X) : ℝ :=
  match branch with
  | none => 0
  | some (l, r) => if f parent x then
      if f l x then profile l x / γ 0 else profile r x / γ 1
    else γ 0 * profile l x + γ 1 * profile r x

/-- A local algorithm interface, not a recursive feasibility hypothesis.
`label` is its actual full primary/auxiliary history at each public seed.
`history` is an exact dual for that history. `branch` names genuine child
functions independent of the auxiliary output, or certifies a terminal fiber.
The two scalar ledgers are pointwise expectations, not worst-case seed bounds. -/
structure LocalData (read : X → I → S) (f : U → X → Bool)
    (rank : U → ℕ) (profile : U → X → ℝ) (parent : U) where
  /-- Finite normalized public-seed law. -/
  weight : R → ℝ
  weight_nonneg : ∀ r, 0 ≤ weight r
  weight_sum : ∑ r, weight r = 1
  /-- Exact full label on the original inputs. -/
  label : R → X → P × A
  /-- Only the primary label names the child states. -/
  branch : R → P → Option (U × U)
  /-- Every recursive call strictly decreases the natural host rank. -/
  smaller : ∀ r p l t, branch r p = some (l, t) →
    rank l < rank parent ∧ rank t < rank parent
  /-- Terminal primary histories determine the Boolean output. -/
  terminal : ∀ r p, branch r p = none →
    ∀ x y, (label r x).1 = p → (label r y).1 = p → f parent x = f parent y
  /-- Genuine child OR semantics on each reached primary fiber. -/
  decomposition : ∀ r p l t, branch r p = some (l, t) →
    ∀ x, (label r x).1 = p → f parent x = (f l x || f t x)
  /-- Shared-label reciprocal weights. -/
  gamma : R → P → A → Fin 2 → ℝ
  gamma_pos : ∀ r p a j, 0 < gamma r p a j
  /-- Inputwise exact-history preparation charge. -/
  prep : R → X → ℝ
  history : ∀ r, ExactHistory.HasProfile read (label r) (prep r)
  /-- An inputwise saving, normally `B P/(10 L)`. -/
  saving : X → ℝ
  prep_paid : ∀ x, (∑ r, weight r * prep r x) ≤ saving x
  /-- Scalar continuation estimate from geometry and sampling moments. -/
  continuation_saved : ∀ x,
    (∑ r, weight r * branchCharge f profile parent
      (branch r (label r x).1) (gamma r (label r x).1 (label r x).2) x) ≤
      profile parent x - saving x

/-- Actual continuation vectors constructed from smaller child families.
Terminal histories have the empty workspace. -/
noncomputable def branchFamily (f : U → X → Bool) (parent : U)
    (branch : Option (U × U)) (γ : Fin 2 → ℝ)
    (child : U → Family X I) : Family X I :=
  match branch with
  | none => zeroFamily
  | some (l, r) => continuation (f parent) (f l) (γ 0) (γ 1) (child l) (child r)

/-- On every actual shared history fiber the concrete child sum is feasible. -/
theorem branchFamily_constraint {read : X → I → S} {f : U → X → Bool}
    {rank : U → ℕ} {profile : U → X → ℝ} {parent : U}
    (D : LocalData (R := R) (P := P) (A := A) read f rank profile parent)
    (child : U → Family X I)
    (hchild : ∀ u, rank u < rank parent →
      (child u).FeasibleOn read (fun _ => True) (f u)) (r : R) (h : P × A) :
    (branchFamily f parent (D.branch r h.1) (D.gamma r h.1 h.2) child).FeasibleOn
      read (fun x => D.label r x = h) (f parent) := by
  cases hb : D.branch r h.1 with
  | none =>
      intro x y hxv hyv hx hy
      have hh := D.terminal r h.1 hb x y
        (congrArg Prod.fst hxv) (congrArg Prod.fst hyv)
      simp [hx, hy] at hh
  | some pair =>
      rcases pair with ⟨l, t⟩
      have hlt := D.smaller r h.1 l t hb
      apply continuation_constraint (hγL := D.gamma_pos r h.1 h.2 0)
        (hγR := D.gamma_pos r h.1 h.2 1)
      · intro x hx
        exact D.decomposition r h.1 l t hb x (congrArg Prod.fst hx)
      · intro x y _ _ hx hy
        exact hchild l hlt.1 x y trivial trivial hx hy
      · intro x y _ _ hx hy
        exact hchild t hlt.2 x y trivial trivial hx hy

/-- The actual continuation load is bounded by the explicit scalar expression,
using only the inductively available smaller-child profiles. -/
theorem branchFamily_load_le {read : X → I → S} {f : U → X → Bool}
    {rank : U → ℕ} {profile : U → X → ℝ} {parent : U}
    (D : LocalData (R := R) (P := P) (A := A) read f rank profile parent)
    (child : U → Family X I)
    (hchild : ∀ u, rank u < rank parent → ∀ x, (child u).load x ≤ profile u x)
    (r : R) (h : P × A) (x : X) :
    (branchFamily f parent (D.branch r h.1) (D.gamma r h.1 h.2) child).load x ≤
      branchCharge f profile parent (D.branch r h.1) (D.gamma r h.1 h.2) x := by
  cases hb : D.branch r h.1 with
  | none => simp [branchFamily, branchCharge, zeroFamily_load]
  | some pair =>
      rcases pair with ⟨l, t⟩
      have hl := hchild l (D.smaller r h.1 l t hb).1 x
      have ht := hchild t (D.smaller r h.1 l t hb).2 x
      have hg j := (D.gamma_pos r h.1 h.2 j).le
      cases hx : f parent x
      · rw [branchFamily, continuation_negative_load _ _ (hg 0) (hg 1) _ _ _ hx]
        simpa [branchCharge, hx] using
          add_le_add (mul_le_mul_of_nonneg_left hl (hg 0))
            (mul_le_mul_of_nonneg_left ht (hg 1))
      · rw [branchFamily, continuation_positive_load _ _ (hg 0) (hg 1) _ _ _ hx]
        simp only [branchCharge, hx, ite_true]
        split_ifs
        · exact div_le_div_of_nonneg_right hl (hg 0)
        · exact div_le_div_of_nonneg_right ht (hg 1)

/-- One genuine recursion step constructs preparation plus reciprocal child
vectors at each seed and then takes their normalized orthogonal mixture. -/
theorem step {read : X → I → S} {f : U → X → Bool}
    {rank : U → ℕ} {profile : U → X → ℝ} {parent : U}
    (D : LocalData (R := R) (P := P) (A := A) read f rank profile parent)
    (child : U → Family X I)
    (hfeas : ∀ u, rank u < rank parent →
      (child u).FeasibleOn read (fun _ => True) (f u))
    (hload : ∀ u, rank u < rank parent → ∀ x, (child u).load x ≤ profile u x) :
    ∃ F : Family X I, F.FeasibleOn read (fun _ => True) (f parent) ∧
      ∀ x, F.load x ≤ profile parent x := by
  classical
  let C (r : R) (h : P × A) : Family X I :=
    branchFamily f parent (D.branch r h.1) (D.gamma r h.1 h.2) child
  let charge r x := branchCharge f profile parent
    (D.branch r (D.label r x).1) (D.gamma r (D.label r x).1 (D.label r x).2) x
  have hex r := exists_historyPrepared (f parent) (C r) (D.history r)
    (branchFamily_constraint D child hfeas r)
    (fun x => branchFamily_load_le D child hload r (D.label r x) x)
  choose G hG hGc using hex
  refine ⟨seedMixture G D.weight,
    seedMixture_constraint G D.weight D.weight_nonneg D.weight_sum (f parent) hG, ?_⟩
  intro x
  have hh := seedMixture_load_le G D.weight D.weight_nonneg
    (fun r x => D.prep r x + charge r x) hGc x
  simp only [mul_add, Finset.sum_add_distrib] at hh
  have hpaid := D.prep_paid x
  have hsaved := D.continuation_saved x
  dsimp only [charge] at hh
  linarith

/-- Strong induction constructs all child factors rather than postulating their
existence as a step hypothesis. Only base factors and the local algorithm/data
interface are conditional; the interface contains no parent feasibility claim. -/
theorem family_exists (read : X → I → S) (f : U → X → Bool)
    (rank : U → ℕ) (profile : U → X → ℝ) (base : U → Prop)
    (hbase : ∀ u, base u → ∃ F : Family X I,
      F.FeasibleOn read (fun _ => True) (f u) ∧ ∀ x, F.load x ≤ profile u x)
    (hlocal : ∀ u, ¬ base u →
      Nonempty (LocalData (R := R) (P := P) (A := A) read f rank profile u)) (u : U) :
    ∃ F : Family X I, F.FeasibleOn read (fun _ => True) (f u) ∧
      ∀ x, F.load x ≤ profile u x := by
  classical
  have all : ∀ n u, rank u = n → ∃ F : Family X I,
      F.FeasibleOn read (fun _ => True) (f u) ∧ ∀ x, F.load x ≤ profile u x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hu
      by_cases hb : base u
      · exact hbase u hb
      · obtain ⟨D⟩ := hlocal u hb
        have hc : ∀ v, ∃ F : Family X I, rank v < rank u →
            F.FeasibleOn read (fun _ => True) (f v) ∧ ∀ x, F.load x ≤ profile v x := by
          intro v
          by_cases hv : rank v < rank u
          · obtain ⟨F, hF⟩ := ih (rank v) (by omega) v rfl
            exact ⟨F, fun _ => hF⟩
          · exact ⟨zeroFamily, fun h => (hv h).elim⟩
        choose child hchild using hc
        exact step D child (fun v hv => (hchild v hv).1) (fun v hv => (hchild v hv).2)
  exact all (rank u) u rfl

/-- The recursively constructed oriented factors yield an ordinary pointwise
Boolean dual only after the rank induction has closed. -/
theorem profile_exists (read : X → I → S) (f : U → X → Bool)
    (rank : U → ℕ) (profile : U → X → ℝ) (base : U → Prop)
    (hbase : ∀ u, base u → ∃ F : Family X I,
      F.FeasibleOn read (fun _ => True) (f u) ∧ ∀ x, F.load x ≤ profile u x)
    (hlocal : ∀ u, ¬ base u →
      Nonempty (LocalData (R := R) (P := P) (A := A) read f rank profile u)) (u : U) :
    ExactHistory.HasProfile read (f u) (profile u) := by
  obtain ⟨F, hF, hload⟩ := family_exists read f rank profile base hbase hlocal u
  exact hasProfile_of_family F read (f u) hF hload

end MonoidProduct.Tropical.NeighborORRecursion
