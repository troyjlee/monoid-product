import MonoidProduct.Tropical.Defs
import MonoidProduct.Tropical.ProfileCompose
import MonoidProduct.Tropical.ExactHistoryRandom
import MonoidProduct.Stock.ChanRecordScan
import QuantumQueryComplexity.Quantum.UniformHasDual

set_option linter.style.header false

/-!
# Fixed-arity record optimization with exact factors

`opt:chan` of `square-root-products-and-optimization.tex`, in its clean-cost form and
abstract over the states of the recursion.  On the promise `valid u` of a state `u` of
rank `L`, a decomposition returns a crossing value and at most `256` children, each of
rank at most `L / 128`, and the objective is the maximum of the crossing value and of
the objectives of the children.  If the decomposition has the clean profile `C₂ √L`
and every threshold test `τ < F u` has the clean profile `C₁ √L`, then the objective
has the clean profile `200 (C₁ + C₂) √L` (`hasProfile_optimize`), hence a bounded-error
algorithm with at most `8192 (1 + 200 (C₁ + C₂) √L)` queries (`qQueryOn_optimize_le`).

This is the exact-factor route, not the native coupling argument of the paper's proof:
no bounded-error subroutine, error schedule, Markov cap or first-error union bound
appears.

* **The ideal procedure** (`Problem.run`): call the decomposition; start the incumbent
  at the crossing value; scan the `256` child positions in the order of a public seed;
  test each child against the current incumbent (`⊥` included), and recurse only when
  the child strictly improves the incumbent.  Answers are retained as records (`Rec`);
  the transcript of a recursive call is inlined as one record.
* **One mask per seed** (`Problem.run_spec`): for a fixed seed, the whole recursive run
  is one exact history, composed call by call with `HasProfile.seq` on the fibers of the
  history so far.  Its profile is the sum of the profiles of the calls actually made
  (`Problem.cost`), and it determines the objective, so the output mask
  `HasProfile.output` is applied once, at the root.  The root seed has depth
  `rank root`: ranks strictly decrease, so a state of rank `0` has no children.
* **Average over public seeds** (`HasProfile.average`): a seed of depth `d + 1` is a
  uniform order of the `256` positions and an independent seed of depth `d` for every
  position (`Seed`, `weight`).  The profile is twice the expected cost.
* **Strict-record expectation** (`Problem.expected_cost_le`): the recursive calls of a
  scan are strict records of the random order, whose expected number is at most
  `H₂₅₆ < 6.13` (`Stock.Chan.expected_scanCalls_le`); the sub-seeds are independent of
  the order; and `√(L / 128) ≤ √L / 11`.  Hence the expected cost is at most
  `100 (C₁ + C₂) √L`, by induction on the depth.
-/

namespace MonoidProduct.HiddenAtoms.Chan

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory

/-! ## Public seeds -/

/-- Public seeds: a seed of depth `d + 1` is an order of the `256` child positions and a
seed of depth `d` for every position. -/
def Seed : ℕ → Type
  | 0 => Unit
  | d + 1 => Order (Fin 256) × (Fin 256 → Seed d)

/-- Seeds of every depth form a finite type. -/
instance instFintypeSeed : (d : ℕ) → Fintype (Seed d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d + 1 =>
    let _ := instFintypeSeed d
    inferInstanceAs (Fintype (Order (Fin 256) × (Fin 256 → Seed d)))

/-- The seed law: a uniform order and independent sub-seeds. -/
noncomputable def weight : (d : ℕ) → Seed d → ℝ
  | 0, _ => 1
  | d + 1, (e, s) => Stock.Chan.orderWeight e * ∏ k, weight d (s k)

/-- Seed probabilities are nonnegative. -/
theorem weight_nonneg : ∀ (d : ℕ) (σ : Seed d), 0 ≤ weight d σ
  | 0, _ => zero_le_one
  | d + 1, (e, s) => mul_nonneg (Stock.Chan.orderWeight_nonneg e)
      (Finset.prod_nonneg fun k _ => weight_nonneg d (s k))

/-- Independent sub-seeds have total mass one. -/
theorem sum_prod_weight (d : ℕ) (hd : ∑ σ : Seed d, weight d σ = 1) :
    ∑ s : Fin 256 → Seed d, ∏ j, weight d (s j) = 1 := by
  have h := Fintype.prod_sum (fun (_ : Fin 256) (a : Seed d) => weight d a)
  simp only [hd, Finset.prod_const_one] at h
  exact h.symm

/-- The seed law has total mass one. -/
theorem sum_weight : ∀ d : ℕ, ∑ σ : Seed d, weight d σ = 1
  | 0 => by
    change ∑ _σ : Unit, (1 : ℝ) = 1
    simp
  | d + 1 => by
    have h : ∑ σ : Seed (d + 1), weight (d + 1) σ =
        ∑ e : Order (Fin 256), ∑ s : Fin 256 → Seed d,
          Stock.Chan.orderWeight e * ∏ k, weight d (s k) := Fintype.sum_prod_type _
    rw [h]
    simp_rw [← Finset.mul_sum, sum_prod_weight d (sum_weight d), mul_one]
    exact Stock.Chan.sum_orderWeight

/-- **The marginal of one sub-seed** is the seed law of depth `d`. -/
theorem sum_weight_mul_apply (d : ℕ) (k : Fin 256) (f : Seed d → ℝ) :
    ∑ s : Fin 256 → Seed d, (∏ j, weight d (s j)) * f (s k) = ∑ a, weight d a * f a := by
  have h := Fintype.prod_sum
    (fun (j : Fin 256) (a : Seed d) => if j = k then weight d a * f a else weight d a)
  have hl (s : Fin 256 → Seed d) :
      (∏ j, if j = k then weight d (s j) * f (s j) else weight d (s j)) =
        (∏ j, weight d (s j)) * f (s k) := by
    calc (∏ j, if j = k then weight d (s j) * f (s j) else weight d (s j))
        = ∏ j, weight d (s j) * (if j = k then f (s j) else 1) :=
          Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
      _ = (∏ j, weight d (s j)) * f (s k) := by
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
          simp
  have hr (j : Fin 256) :
      (∑ a, if j = k then weight d a * f a else weight d a) =
        if j = k then ∑ a, weight d a * f a else 1 := by
    split_ifs
    · rfl
    · exact sum_weight d
  calc ∑ s : Fin 256 → Seed d, (∏ j, weight d (s j)) * f (s k)
      = ∑ s : Fin 256 → Seed d,
          ∏ j, (if j = k then weight d (s j) * f (s j) else weight d (s j)) :=
        Finset.sum_congr rfl fun s _ => (hl s).symm
    _ = ∏ j, ∑ a, (if j = k then weight d a * f a else weight d a) := h.symm
    _ = ∑ a, weight d a * f a := by
        simp only [hr, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- A left fold of maxima is at most `t` exactly when all its terms are. -/
theorem foldl_max_le_iff {ι : Type} (g : ι → Trop) (ks : List ι) (m t : Trop) :
    ks.foldl (fun m k => max m (g k)) m ≤ t ↔ m ≤ t ∧ ∀ k ∈ ks, g k ≤ t := by
  induction ks generalizing m with
  | nil => simp
  | cons k ks ih => simp [List.foldl, ih, and_assoc]

/-- A right fold of maxima is at most `t` exactly when all its terms are. -/
theorem foldr_max_le_iff {U : Type} (g : U → Trop) (ws : List U) (c t : Trop) :
    ws.foldr (fun w m => max (g w) m) c ≤ t ↔ c ≤ t ∧ ∀ w ∈ ws, g w ≤ t := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldr_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]
    tauto

/-! ## The ideal procedure -/

/-- Answer records of the ideal procedure: a decomposition answer, a threshold-test bit,
or the inlined transcript of a recursive call (`[]` when no call is made). -/
inductive Rec (U : Type) where
  /-- The decomposition answer: the crossing value and the list of children. -/
  | dec : Trop → List U → Rec U
  /-- A threshold-test answer. -/
  | test : Bool → Rec U
  /-- The transcript of a recursive call. -/
  | sub : List (Rec U) → Rec U

/-- Records are compared classically. -/
noncomputable instance instDecidableEqRec {U : Type} : DecidableEq (Rec U) :=
  Classical.decEq _

/-- The data of a fixed-arity record optimization over states `U` and inputs `X`. -/
structure Problem (X U : Type) where
  /-- The objective of a state. -/
  F : U → X → Trop
  /-- The crossing value of a state. -/
  cross : U → X → Trop
  /-- The children of a state. -/
  children : U → X → List U
  /-- The rank (mass) of a state. -/
  rank : U → ℕ

namespace Problem

variable {X U : Type} (P : Problem X U)

/-- The value of the child at position `k`, and `⊥` past the end of the list. -/
noncomputable def val (ws : List U) (x : X) (k : Fin 256) : Trop :=
  match ws[(k : ℕ)]? with
  | some w => P.F w x
  | none => ⊥

/-- The profile of the threshold test at position `k`; past the end nothing is tested. -/
noncomputable def testCost (C₁ : ℝ) (ws : List U) (k : Fin 256) : ℝ :=
  match ws[(k : ℕ)]? with
  | some w => C₁ * Real.sqrt (P.rank w)
  | none => 0

/-- The record of the recursive call at position `k` under the incumbent `m`: the
transcript of the child when it strictly improves `m`, and `[]` otherwise. -/
noncomputable def subRec (run : Fin 256 → U → X → List (Rec U)) (ws : List U) (x : X)
    (k : Fin 256) (m : Trop) : Rec U :=
  match ws[(k : ℕ)]? with
  | some w => if m < P.F w x then Rec.sub (run k w x) else Rec.sub []
  | none => Rec.sub []

/-- The profile of the recursive call at position `k` under the incumbent `m`. -/
noncomputable def subCost (rc : Fin 256 → U → X → ℝ) (ws : List U) (x : X) (k : Fin 256)
    (m : Trop) : ℝ :=
  match ws[(k : ℕ)]? with
  | some w => if m < P.F w x then rc k w x else 0
  | none => 0

/-- The retained history of the child scan, from the incumbent `m` and the history `h`:
each position adds its test bit and then its recursive-call record. -/
noncomputable def scanTr (run : Fin 256 → U → X → List (Rec U)) (ws : List U) (x : X) :
    List (Fin 256) → Trop → List (Rec U) → List (Rec U)
  | [], _, h => h
  | k :: ks, m, h => scanTr run ws x ks (max m (P.val ws x k))
      (P.subRec run ws x k m :: Rec.test (decide (m < P.val ws x k)) :: h)

/-- The sum of the profiles of the calls made by the child scan. -/
noncomputable def scanCost (C₁ : ℝ) (rc : Fin 256 → U → X → ℝ) (ws : List U) (x : X) :
    List (Fin 256) → Trop → ℝ
  | [], _ => 0
  | k :: ks, m => P.testCost C₁ ws k + P.subCost rc ws x k m +
      scanCost C₁ rc ws x ks (max m (P.val ws x k))

/-- The recursive part of `scanCost`. -/
noncomputable def scanRec (rc : Fin 256 → U → X → ℝ) (ws : List U) (x : X) :
    List (Fin 256) → Trop → ℝ
  | [], _ => 0
  | k :: ks, m => P.subCost rc ws x k m + scanRec rc ws x ks (max m (P.val ws x k))

/-- **The transcript of the ideal procedure** at depth `d`, seed `σ`, state `u`. -/
noncomputable def run : (d : ℕ) → Seed d → U → X → List (Rec U)
  | 0, _, u, x => [Rec.dec (P.cross u x) (P.children u x)]
  | d + 1, (e, s), u, x => P.scanTr (fun k => run d (s k)) (P.children u x) x
      (List.ofFn e.symm) (P.cross u x) [Rec.dec (P.cross u x) (P.children u x)]

/-- **The sum of the profiles of the calls made** by the ideal procedure. -/
noncomputable def cost (C₁ C₂ : ℝ) : (d : ℕ) → Seed d → U → X → ℝ
  | 0, _, u, _ => C₂ * Real.sqrt (P.rank u)
  | d + 1, (e, s), u, x => C₂ * Real.sqrt (P.rank u) +
      P.scanCost C₁ (fun k => cost C₁ C₂ d (s k)) (P.children u x) x (List.ofFn e.symm)
        (P.cross u x)

/-! ## Correctness: the transcript determines the objective -/

/-- A full scan, in any order, computes the objective. -/
theorem foldl_val_eq {u : U} {x : X}
    (hF : P.F u x = (P.children u x).foldr (fun w m => max (P.F w x) m) (P.cross u x))
    (hl : (P.children u x).length ≤ 256) (e : Order (Fin 256)) :
    (List.ofFn e.symm).foldl (fun m k => max m (P.val (P.children u x) x k)) (P.cross u x) =
      P.F u x := by
  rw [hF]
  refine eq_of_forall_ge_iff fun t => ?_
  rw [foldl_max_le_iff, foldr_max_le_iff]
  refine and_congr_right fun _ => ⟨fun h w hw => ?_, fun h k _ => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
    have hk := h ⟨i, by omega⟩ (List.mem_ofFn.2 ⟨e ⟨i, by omega⟩, by simp⟩)
    simpa [val, List.getElem?_eq_getElem hi] using hk
  · unfold val
    cases hk : (P.children u x)[(k : ℕ)]? with
    | none => exact bot_le
    | some w => exact h w (List.mem_of_getElem? hk)

/-- One scan position: equal records give equal incumbents. -/
theorem step_det {run : Fin 256 → U → X → List (Rec U)} {x y : X} {wx wy : List U}
    {k : Fin 256} {mx my : Trop} {hx hy : List (Rec U)}
    (hrun : ∀ w, wx[(k : ℕ)]? = some w → wx = wy → run k w x = run k w y →
      P.F w x = P.F w y)
    (hm : hx = hy → mx = my ∧ wx = wy)
    (heq : P.subRec run wx x k mx :: Rec.test (decide (mx < P.val wx x k)) :: hx =
      P.subRec run wy y k my :: Rec.test (decide (my < P.val wy y k)) :: hy) :
    max mx (P.val wx x k) = max my (P.val wy y k) ∧ wx = wy := by
  simp only [List.cons.injEq, Rec.test.injEq, decide_eq_decide] at heq
  obtain ⟨h1, h2, h3⟩ := heq
  obtain ⟨rfl, rfl⟩ := hm h3
  refine ⟨?_, rfl⟩
  unfold subRec at h1
  unfold val at h2 ⊢
  cases hk : wx[(k : ℕ)]? with
  | none => rfl
  | some w =>
    simp only [hk] at h1 h2 ⊢
    by_cases hb : mx < P.F w x
    · have hb' : mx < P.F w y := h2.1 hb
      simp only [hb, hb', ↓reduceIte, Rec.sub.injEq] at h1
      rw [hrun w hk rfl h1]
    · have hb' : ¬ mx < P.F w y := fun h => hb (h2.2 h)
      rw [max_eq_left (not_lt.1 hb), max_eq_left (not_lt.1 hb')]

/-- The scan history determines the final incumbent. -/
theorem scan_det {run : Fin 256 → U → X → List (Rec U)} {x y : X} {wx wy : List U}
    (hrun : ∀ (k : Fin 256) w, wx[(k : ℕ)]? = some w → wx = wy → run k w x = run k w y →
      P.F w x = P.F w y) :
    ∀ (ks : List (Fin 256)) (mx my : Trop) (hx hy : List (Rec U)),
      (hx = hy → mx = my ∧ wx = wy) →
      P.scanTr run wx x ks mx hx = P.scanTr run wy y ks my hy →
      ks.foldl (fun m k => max m (P.val wx x k)) mx =
        ks.foldl (fun m k => max m (P.val wy y k)) my
  | [], _, _, _, _, hm, h => (hm h).1
  | k :: ks, _, _, _, _, hm, h =>
    scan_det hrun ks _ _ _ _ (fun h' => P.step_det (hrun k) hm h') h

/-! ## The exact history of one seed -/

/-- A step whose calls are given on the fibers through a representative. -/
private theorem seq_fiber {I S Y A O : Type} [Fintype I] [DecidableEq S] [Fintype Y]
    [DecidableEq A] [DecidableEq O] {read : Y → I → S} {f : Y → A} {g : Y → O}
    {c d : Y → ℝ} (hf : HasProfile read f c)
    (hg : ∀ y₀ (Z : Type) [Fintype Z] (e : Z → Y), (∀ z, f (e z) = f y₀) →
      HasProfile (fun z => read (e z)) (fun z => g (e z)) (fun z => d (e z))) :
    HasProfile read (fun y => (f y, g y)) (fun y => c y + d y) := by
  refine hf.seq fun a => ?_
  by_cases ha : ∃ y₀, f y₀ = a
  · obtain ⟨y₀, rfl⟩ := ha
    exact hg y₀ _ Subtype.val fun z => z.2
  · have : IsEmpty {y // f y = a} := ⟨fun z => ha ⟨z.1, z.2⟩⟩
    classical
    exact (HasProfile.const _ _ fun z => isEmptyElim z).mono fun z => isEmptyElim z

open Classical in
/-- **The child scan is one exact history**: from a history `h` that determines the
incumbent and the children, scanning the positions `ks` adds exactly the profiles of the
calls made. -/
theorem scan_hasProfile {I S : Type} [Fintype X] [Fintype I] [DecidableEq S]
    (read : X → I → S) (valid : U → X → Prop) (u : U) (C₁ : ℝ) (good : U → Prop)
    (run : Fin 256 → U → X → List (Rec U)) (rc : Fin 256 → U → X → ℝ)
    (hgood : ∀ x, valid u x → ∀ w ∈ P.children u x, valid w x ∧ good w)
    (htest : ∀ w (τ : Trop), good w → HasProfile (fun x : {x // valid w x} => read x.1)
      (fun x => decide (τ < P.F w x.1)) (fun _ => C₁ * Real.sqrt (P.rank w)))
    (hrun : ∀ k w, good w →
      HasProfile (fun x : {x // valid w x} => read x.1) (fun x => run k w x.1)
        (fun x => rc k w x.1) ∧
      ∀ x y : {x // valid w x}, run k w x.1 = run k w y.1 → P.F w x.1 = P.F w y.1)
    (ks : List (Fin 256)) (h : {x // valid u x} → List (Rec U))
    (m : {x // valid u x} → Trop) (c : {x // valid u x} → ℝ)
    (hh : HasProfile (fun x : {x // valid u x} => read x.1) h c)
    (hdet : ∀ x y, h x = h y → m x = m y ∧ P.children u x.1 = P.children u y.1) :
    HasProfile (fun x : {x // valid u x} => read x.1)
      (fun x => P.scanTr run (P.children u x.1) x.1 ks (m x) (h x))
      (fun x => c x + P.scanCost C₁ rc (P.children u x.1) x.1 ks (m x)) := by
  induction ks generalizing h m c with
  | nil => exact hh.mono fun x => by simp [scanCost]
  | cons k ks ih =>
    have h1 : HasProfile (fun x : {x // valid u x} => read x.1)
        (fun x => (h x, decide (m x < P.val (P.children u x.1) x.1 k)))
        (fun x => c x + P.testCost C₁ (P.children u x.1) k) := by
      refine seq_fiber hh fun y₀ Z _ e he => ?_
      have hfib (z : Z) : m (e z) = m y₀ ∧ P.children u (e z).1 = P.children u y₀.1 :=
        hdet _ _ (he z)
      cases hk : (P.children u y₀.1)[(k : ℕ)]? with
      | none =>
        refine (HasProfile.const _ _ fun z z' => ?_).mono fun z => ?_
        · simp [val, (hfib z).2, (hfib z').2, hk]
        · simp [testCost, (hfib z).2, hk]
      | some w =>
        have hw : w ∈ P.children u y₀.1 := List.mem_of_getElem? hk
        have hv (z : Z) : valid w (e z).1 := (hgood _ (e z).2 w ((hfib z).2 ▸ hw)).1
        refine (((htest w (m y₀) (hgood _ y₀.2 w hw).2).comap
          (fun z : Z => (⟨(e z).1, hv z⟩ : {x // valid w x}))).ofKer
          fun z z' => ?_).mono fun z => ?_
        · simp only [val, (hfib z).1, (hfib z).2, (hfib z').1, (hfib z').2, hk]
        · simp [testCost, (hfib z).2, hk]
    have h2 : HasProfile (fun x : {x // valid u x} => read x.1)
        (fun x => ((h x, decide (m x < P.val (P.children u x.1) x.1 k)),
          P.subRec run (P.children u x.1) x.1 k (m x)))
        (fun x => c x + P.testCost C₁ (P.children u x.1) k +
          P.subCost rc (P.children u x.1) x.1 k (m x)) := by
      refine seq_fiber h1 fun y₀ Z _ e he => ?_
      have hfib (z : Z) : m (e z) = m y₀ ∧ P.children u (e z).1 = P.children u y₀.1 ∧
          (m (e z) < P.val (P.children u (e z).1) (e z).1 k ↔
            m y₀ < P.val (P.children u y₀.1) y₀.1 k) := by
        have hy := he z
        simp only [Prod.mk.injEq, decide_eq_decide] at hy
        exact ⟨(hdet _ _ hy.1).1, (hdet _ _ hy.1).2, hy.2⟩
      cases hk : (P.children u y₀.1)[(k : ℕ)]? with
      | none =>
        refine (HasProfile.const _ _ fun z z' => ?_).mono fun z => ?_
        · simp [subRec, (hfib z).2.1, (hfib z').2.1, hk]
        · simp [subCost, (hfib z).2.1, hk]
      | some w =>
        have hw : w ∈ P.children u y₀.1 := List.mem_of_getElem? hk
        have hv (z : Z) : valid w (e z).1 := (hgood _ (e z).2 w ((hfib z).2.1 ▸ hw)).1
        have hb' (z : Z) : m (e z) < P.F w (e z).1 ↔ m y₀ < P.F w y₀.1 := by
          have h3 := (hfib z).2.2
          simpa only [val, (hfib z).2.1, hk] using h3
        by_cases hb : m y₀ < P.F w y₀.1
        · have hz (z : Z) : m (e z) < P.F w (e z).1 := (hb' z).2 hb
          refine (((hrun k w (hgood _ y₀.2 w hw).2).1.comap
            (fun z : Z => (⟨(e z).1, hv z⟩ : {x // valid w x}))).ofKer
            fun z z' => ?_).mono fun z => ?_
          · simp only [subRec, (hfib z).2.1, (hfib z').2.1, hk, hz z, hz z', ↓reduceIte,
              Rec.sub.injEq]
          · simp [subCost, (hfib z).2.1, hk, hz z]
        · have hz (z : Z) : ¬ m (e z) < P.F w (e z).1 := fun h' => hb ((hb' z).1 h')
          refine (HasProfile.const _ _ fun z z' => ?_).mono fun z => ?_
          · simp [subRec, (hfib z).2.1, (hfib z').2.1, hk, hz z, hz z']
          · simp [subCost, (hfib z).2.1, hk, hz z]
    have h3 := h2.ofKer (g := fun x => P.subRec run (P.children u x.1) x.1 k (m x) ::
        Rec.test (decide (m x < P.val (P.children u x.1) x.1 k)) :: h x) fun x y => by
      simp only [Prod.mk.injEq, List.cons.injEq, Rec.test.injEq]
      tauto
    have hdet' (x y : {x // valid u x})
        (hxy : P.subRec run (P.children u x.1) x.1 k (m x) ::
            Rec.test (decide (m x < P.val (P.children u x.1) x.1 k)) :: h x =
          P.subRec run (P.children u y.1) y.1 k (m y) ::
            Rec.test (decide (m y < P.val (P.children u y.1) y.1 k)) :: h y) :
        max (m x) (P.val (P.children u x.1) x.1 k) =
            max (m y) (P.val (P.children u y.1) y.1 k) ∧
          P.children u x.1 = P.children u y.1 := by
      refine P.step_det (fun w hk hc hr => ?_) (hdet x y) hxy
      have hwx : w ∈ P.children u x.1 := List.mem_of_getElem? hk
      have hwy : w ∈ P.children u y.1 := hc ▸ hwx
      exact (hrun k w (hgood _ x.2 w hwx).2).2 ⟨x.1, (hgood _ x.2 w hwx).1⟩
        ⟨y.1, (hgood _ y.2 w hwy).1⟩ hr
    exact (ih _ (fun x => max (m x) (P.val (P.children u x.1) x.1 k)) _ h3 hdet').mono
      fun x => le_of_eq (by simp only [scanCost]; ring)

open Classical in
/-- **One exact history per seed**: for every seed, the transcript of the ideal procedure
has the profile `cost`, and it determines the objective. -/
theorem run_spec {I S : Type} [Fintype X] [Fintype I] [DecidableEq S] [DecidableEq U]
    (read : X → I → S) (valid : U → X → Prop) (C₁ C₂ : ℝ)
    (hdec : ∀ u x, valid u x →
      P.F u x = (P.children u x).foldr (fun w m => max (P.F w x) m) (P.cross u x))
    (hlen : ∀ u x, valid u x → (P.children u x).length ≤ 256)
    (hchild : ∀ u x, valid u x → ∀ w ∈ P.children u x, valid w x ∧ P.rank w < P.rank u)
    (hdecProfile : ∀ u, HasProfile (fun x : {x // valid u x} => read x.1)
      (fun x => (P.cross u x.1, P.children u x.1)) (fun _ => C₂ * Real.sqrt (P.rank u)))
    (htest : ∀ u (τ : Trop), HasProfile (fun x : {x // valid u x} => read x.1)
      (fun x => decide (τ < P.F u x.1)) (fun _ => C₁ * Real.sqrt (P.rank u))) :
    ∀ (d : ℕ) (u : U), P.rank u ≤ d → ∀ σ : Seed d,
      HasProfile (fun x : {x // valid u x} => read x.1) (fun x => P.run d σ u x.1)
        (fun x => P.cost C₁ C₂ d σ u x.1) ∧
      ∀ x y : {x // valid u x}, P.run d σ u x.1 = P.run d σ u y.1 → P.F u x.1 = P.F u y.1 := by
  intro d
  induction d with
  | zero =>
    intro u hu σ
    have hnil (x : X) (hx : valid u x) : P.children u x = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun w hw => by
        have := (hchild u x hx w hw).2
        omega
    refine ⟨(hdecProfile u).ofKer fun x y => ?_, fun x y hxy => ?_⟩
    · simp [run]
    · simp only [run, List.cons.injEq, Rec.dec.injEq, and_true] at hxy
      rw [hdec u x.1 x.2, hdec u y.1 y.2, hnil x.1 x.2, hnil y.1 y.2]
      exact hxy.1
  | succ d ih =>
    intro u hu σ
    obtain ⟨e, s⟩ := σ
    have h0 : HasProfile (fun x : {x // valid u x} => read x.1)
        (fun x => [Rec.dec (P.cross u x.1) (P.children u x.1)])
        (fun _ => C₂ * Real.sqrt (P.rank u)) :=
      (hdecProfile u).ofKer fun x y => by simp
    have hgood (x : X) (hx : valid u x) (w : U) (hw : w ∈ P.children u x) :
        valid w x ∧ P.rank w ≤ d := by
      have h := hchild u x hx w hw
      exact ⟨h.1, by omega⟩
    refine ⟨P.scan_hasProfile read valid u C₁ (fun w => P.rank w ≤ d)
      (fun k => P.run d (s k)) (fun k => P.cost C₁ C₂ d (s k)) hgood
      (fun w τ _ => htest w τ) (fun k w hw => ih w hw (s k)) (List.ofFn e.symm) _
      (fun x => P.cross u x.1) _ h0 (fun x y hxy => by simpa using hxy), fun x y hxy => ?_⟩
    have hrun (k : Fin 256) (w : U) (hk : (P.children u x.1)[(k : ℕ)]? = some w)
        (hc : P.children u x.1 = P.children u y.1)
        (hr : P.run d (s k) w x.1 = P.run d (s k) w y.1) : P.F w x.1 = P.F w y.1 := by
      have hwx : w ∈ P.children u x.1 := List.mem_of_getElem? hk
      have hwy : w ∈ P.children u y.1 := hc ▸ hwx
      exact (ih w (hgood _ x.2 w hwx).2 (s k)).2 ⟨x.1, (hgood _ x.2 w hwx).1⟩
        ⟨y.1, (hgood _ y.2 w hwy).1⟩ hr
    have hfold := P.scan_det (run := fun k => P.run d (s k)) hrun (List.ofFn e.symm)
      (P.cross u x.1) (P.cross u y.1) [Rec.dec (P.cross u x.1) (P.children u x.1)]
      [Rec.dec (P.cross u y.1) (P.children u y.1)] (fun h => by simpa using h) hxy
    rwa [P.foldl_val_eq (hdec u x.1 x.2) (hlen u x.1 x.2),
      P.foldl_val_eq (hdec u y.1 y.2) (hlen u y.1 y.2)] at hfold

/-! ## The expected cost -/

/-- The scan profile splits into the tests and the recursive calls. -/
theorem scanCost_eq (C₁ : ℝ) (rc : Fin 256 → U → X → ℝ) (ws : List U) (x : X) :
    ∀ (ks : List (Fin 256)) (m : Trop), P.scanCost C₁ rc ws x ks m =
      (ks.map (P.testCost C₁ ws)).sum + P.scanRec rc ws x ks m
  | [], _ => by simp [scanCost, scanRec]
  | k :: ks, m => by
    simp only [scanCost, scanRec, scanCost_eq C₁ rc ws x ks, List.map_cons, List.sum_cons]
    ring

/-- The recursive part of a scan is linear in the profiles of the children. -/
theorem sum_mul_scanRec {R : Type} [Fintype R] (q : R → ℝ) (rcs : R → Fin 256 → U → X → ℝ)
    (ws : List U) (x : X) : ∀ (ks : List (Fin 256)) (m : Trop),
    ∑ r, q r * P.scanRec (rcs r) ws x ks m =
      P.scanRec (fun k w x' => ∑ r, q r * rcs r k w x') ws x ks m
  | [], _ => by simp [scanRec]
  | k :: ks, m => by
    simp only [scanRec, mul_add, Finset.sum_add_distrib, sum_mul_scanRec q rcs ws x ks]
    congr 1
    unfold subCost
    cases ws[(k : ℕ)]? with
    | none => simp
    | some w => by_cases h : m < P.F w x <;> simp [h]

/-- The recursive part of a scan is monotone in the profiles of the actual children. -/
theorem scanRec_mono {rc rc' : Fin 256 → U → X → ℝ} {ws : List U} {x : X}
    (h : ∀ (k : Fin 256) w, ws[(k : ℕ)]? = some w → rc k w x ≤ rc' k w x) :
    ∀ (ks : List (Fin 256)) (m : Trop), P.scanRec rc ws x ks m ≤ P.scanRec rc' ws x ks m
  | [], _ => le_rfl
  | k :: ks, m => by
    simp only [scanRec]
    refine add_le_add ?_ (scanRec_mono h ks _)
    unfold subCost
    cases hk : ws[(k : ℕ)]? with
    | none => exact le_rfl
    | some w => by_cases hm : m < P.F w x <;> simp [hm, h k w hk]

/-- With a constant child profile, the recursive part counts the recursive calls. -/
theorem scanRec_const (B : ℝ) (ws : List U) (x : X) : ∀ (ks : List (Fin 256)) (m : Trop),
    P.scanRec (fun _ _ _ => B) ws x ks m = B * Stock.Chan.scanCalls (P.val ws x) ks m
  | [], _ => by simp [scanRec, Stock.Chan.scanCalls]
  | k :: ks, m => by
    have ih := scanRec_const B ws x ks
    cases hk : ws[(k : ℕ)]? with
    | none =>
      have hv : P.val ws x k = ⊥ := by simp [val, hk]
      simp [scanRec, Stock.Chan.scanCalls, subCost, hk, hv, ih]
    | some w =>
      have hv : P.val ws x k = P.F w x := by simp [val, hk]
      by_cases h : m < P.F w x
      · simp [scanRec, Stock.Chan.scanCalls, subCost, hk, hv, h, ih, max_eq_right h.le]
        ring
      · simp [scanRec, Stock.Chan.scanCalls, subCost, hk, hv, h, ih,
          max_eq_left (not_lt.1 h)]

/-- **The expected cost** of the ideal procedure under the seed law is at most
`100 (C₁ + C₂) √L`. -/
theorem expected_cost_le (valid : U → X → Prop) {C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (hchild : ∀ u x, valid u x → ∀ w ∈ P.children u x,
      valid w x ∧ 128 * P.rank w ≤ P.rank u) :
    ∀ (d : ℕ) (u : U) (x : X), valid u x →
      ∑ σ : Seed d, weight d σ * P.cost C₁ C₂ d σ u x ≤
        100 * (C₁ + C₂) * Real.sqrt (P.rank u)
  | 0, u, _, _ => by
    change ∑ _σ : Unit, (1 : ℝ) * (C₂ * Real.sqrt (P.rank u)) ≤ _
    have := Real.sqrt_nonneg (P.rank u)
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    nlinarith
  | d + 1, u, x, hx => by
    have hL0 : 0 ≤ Real.sqrt (P.rank u) := Real.sqrt_nonneg _
    have hK0 : 0 ≤ 100 * (C₁ + C₂) := mul_nonneg (by norm_num) (add_nonneg h₁ h₂)
    have hsq (w : U) (hw : w ∈ P.children u x) :
        11 * Real.sqrt (P.rank w) ≤ Real.sqrt (P.rank u) := by
      have h128 := (hchild u x hx w hw).2
      have hc : (121 : ℝ) * P.rank w ≤ P.rank u := by
        exact_mod_cast (by omega : 121 * P.rank w ≤ P.rank u)
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      linarith
    have hE (w : U) (hw : w ∈ P.children u x) :
        ∑ a : Seed d, weight d a * P.cost C₁ C₂ d a w x ≤
          100 * (C₁ + C₂) * Real.sqrt (P.rank u) / 11 := by
      have h := expected_cost_le valid h₁ h₂ hchild d w x (hchild u x hx w hw).1
      have := mul_le_mul_of_nonneg_left (hsq w hw) hK0
      linarith
    have htests (e : Order (Fin 256)) :
        ((List.ofFn e.symm).map (P.testCost C₁ (P.children u x))).sum ≤
          256 * (C₁ * Real.sqrt (P.rank u) / 11) := by
      have h := List.sum_le_length_nsmul ((List.ofFn e.symm).map (P.testCost C₁ (P.children u x)))
        (C₁ * Real.sqrt (P.rank u) / 11) (by
          intro t ht
          obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht
          unfold testCost
          cases hk : (P.children u x)[(k : ℕ)]? with
          | none => exact div_nonneg (mul_nonneg h₁ hL0) (by norm_num)
          | some w =>
            have := mul_le_mul_of_nonneg_left (hsq w (List.mem_of_getElem? hk)) h₁
            dsimp only
            linarith)
      have hc : Fintype.card (Fin 256) • (C₁ * Real.sqrt (P.rank u) / 11) =
          256 * (C₁ * Real.sqrt (P.rank u) / 11) := by
        rw [Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      rw [List.length_map, List.length_ofFn] at h
      exact h.trans hc.le
    have hper (e : Order (Fin 256)) :
        ∑ s : Fin 256 → Seed d, (∏ j, weight d (s j)) * P.cost C₁ C₂ (d + 1) (e, s) u x ≤
          C₂ * Real.sqrt (P.rank u) + 256 * (C₁ * Real.sqrt (P.rank u) / 11) +
            100 * (C₁ + C₂) * Real.sqrt (P.rank u) / 11 *
              Stock.Chan.scanCalls (P.val (P.children u x) x) (List.ofFn e.symm)
                (P.cross u x) := by
      have hlin : ∑ s : Fin 256 → Seed d, (∏ j, weight d (s j)) *
            P.scanRec (fun k => P.cost C₁ C₂ d (s k)) (P.children u x) x (List.ofFn e.symm)
              (P.cross u x) =
          P.scanRec (fun _ w x' => ∑ a, weight d a * P.cost C₁ C₂ d a w x') (P.children u x) x
            (List.ofFn e.symm) (P.cross u x) := by
        rw [P.sum_mul_scanRec (fun s : Fin 256 → Seed d => ∏ j, weight d (s j))
          (fun s k => P.cost C₁ C₂ d (s k))]
        congr 1
        funext k w x'
        exact sum_weight_mul_apply d k (fun a => P.cost C₁ C₂ d a w x')
      have hmono := P.scanRec_mono
        (rc := fun _ w x' => ∑ a, weight d a * P.cost C₁ C₂ d a w x')
        (rc' := fun _ _ _ => 100 * (C₁ + C₂) * Real.sqrt (P.rank u) / 11)
        (fun k w hk => hE w (List.mem_of_getElem? hk)) (List.ofFn e.symm) (P.cross u x)
      rw [scanRec_const] at hmono
      calc ∑ s : Fin 256 → Seed d, (∏ j, weight d (s j)) * P.cost C₁ C₂ (d + 1) (e, s) u x
          = (C₂ * Real.sqrt (P.rank u) +
                ((List.ofFn e.symm).map (P.testCost C₁ (P.children u x))).sum) *
              ∑ s : Fin 256 → Seed d, ∏ j, weight d (s j) +
            ∑ s : Fin 256 → Seed d, (∏ j, weight d (s j)) *
              P.scanRec (fun k => P.cost C₁ C₂ d (s k)) (P.children u x) x
                (List.ofFn e.symm) (P.cross u x) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [cost, scanCost_eq]
            ring
        _ ≤ _ := by
            rw [sum_prod_weight d (sum_weight d), mul_one, hlin]
            linarith [htests e]
    have hsum : ∑ σ : Seed (d + 1), weight (d + 1) σ * P.cost C₁ C₂ (d + 1) σ u x =
        ∑ e : Order (Fin 256), Stock.Chan.orderWeight e *
          ∑ s : Fin 256 → Seed d, (∏ j, weight d (s j)) * P.cost C₁ C₂ (d + 1) (e, s) u x := by
      have h : ∑ σ : Seed (d + 1), weight (d + 1) σ * P.cost C₁ C₂ (d + 1) σ u x =
          ∑ e : Order (Fin 256), ∑ s : Fin 256 → Seed d,
            weight (d + 1) (e, s) * P.cost C₁ C₂ (d + 1) (e, s) u x :=
        Fintype.sum_prod_type _
      rw [h]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by simp only [weight]; ring
    have hcalls := Stock.Chan.expected_scanCalls_le (P.val (P.children u x) x) (P.cross u x)
    have hH : Stock.Chan.expectedCost Stock.Chan.orderWeight (fun e : Order (Fin 256) =>
        Stock.Chan.scanCalls (P.val (P.children u x) x) (List.ofFn e.symm) (P.cross u x)) ≤
          613 / 100 := by
      refine hcalls.trans ?_
      rw [Fintype.card_fin]
      exact Stock.Chan.branchingHarmonic_256_lt.le
    unfold Stock.Chan.expectedCost at hH
    have hB : 0 ≤ 100 * (C₁ + C₂) * Real.sqrt (P.rank u) / 11 :=
      div_nonneg (mul_nonneg hK0 hL0) (by norm_num)
    rw [hsum]
    calc ∑ e : Order (Fin 256), Stock.Chan.orderWeight e *
          ∑ s : Fin 256 → Seed d, (∏ j, weight d (s j)) * P.cost C₁ C₂ (d + 1) (e, s) u x
        ≤ ∑ e : Order (Fin 256), Stock.Chan.orderWeight e *
            (C₂ * Real.sqrt (P.rank u) + 256 * (C₁ * Real.sqrt (P.rank u) / 11) +
              100 * (C₁ + C₂) * Real.sqrt (P.rank u) / 11 *
                Stock.Chan.scanCalls (P.val (P.children u x) x) (List.ofFn e.symm)
                  (P.cross u x)) :=
          Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (hper e) (Stock.Chan.orderWeight_nonneg e)
      _ = (C₂ * Real.sqrt (P.rank u) + 256 * (C₁ * Real.sqrt (P.rank u) / 11)) *
            ∑ e : Order (Fin 256), Stock.Chan.orderWeight e +
          100 * (C₁ + C₂) * Real.sqrt (P.rank u) / 11 *
            ∑ e : Order (Fin 256), Stock.Chan.orderWeight e *
              Stock.Chan.scanCalls (P.val (P.children u x) x) (List.ofFn e.symm)
                (P.cross u x) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ (C₂ * Real.sqrt (P.rank u) + 256 * (C₁ * Real.sqrt (P.rank u) / 11)) * 1 +
          100 * (C₁ + C₂) * Real.sqrt (P.rank u) / 11 * (613 / 100) := by
          rw [Stock.Chan.sum_orderWeight]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hH hB) _
      _ ≤ 100 * (C₁ + C₂) * Real.sqrt (P.rank u) := by
          nlinarith [mul_nonneg h₁ hL0, mul_nonneg h₂ hL0]

end Problem

/-! ## The optimization theorem -/

open Classical in
/-- **`opt:chan`, clean-cost form.**  If the decomposition of every state of rank `L`
has the clean profile `C₂ √L`, every threshold test `τ < F u` has the clean profile
`C₁ √L`, and each state has at most `256` children of rank at most `L / 128`, then the
objective at an everywhere-valid root has the clean profile `200 (C₁ + C₂) √L`. -/
theorem hasProfile_optimize {X I S U : Type} [Fintype X] [Fintype I] [DecidableEq S]
    [DecidableEq U]
    (read : X → I → S) (valid : U → X → Prop) (rank : U → ℕ) (F : U → X → Trop)
    (cross : U → X → Trop) (children : U → X → List U) (C₁ C₂ : ℝ) (h₁ : 0 ≤ C₁)
    (h₂ : 0 ≤ C₂)
    (hdec : ∀ u x, valid u x →
      F u x = (children u x).foldr (fun w m => max (F w x) m) (cross u x))
    (hlen : ∀ u x, valid u x → (children u x).length ≤ 256)
    (hchild : ∀ u x, valid u x → ∀ w ∈ children u x,
      valid w x ∧ rank w < rank u ∧ 128 * rank w ≤ rank u)
    (hdecProfile : ∀ u, HasProfile (fun x : {x // valid u x} => read x.1)
      (fun x => (cross u x.1, children u x.1)) (fun _ => C₂ * Real.sqrt (rank u)))
    (htest : ∀ u (τ : Trop), HasProfile (fun x : {x // valid u x} => read x.1)
      (fun x => decide (τ < F u x.1)) (fun _ => C₁ * Real.sqrt (rank u)))
    (root : U) (hroot : ∀ x, valid root x) :
    HasProfile read (F root) (fun _ => 200 * (C₁ + C₂) * Real.sqrt (rank root)) := by
  let P : Problem X U := ⟨F, cross, children, rank⟩
  have hspec := P.run_spec read valid C₁ C₂ hdec hlen
    (fun u x hx w hw => ⟨(hchild u x hx w hw).1, (hchild u x hx w hw).2.1⟩) hdecProfile
    htest (rank root) root le_rfl
  have hseed (σ : Seed (rank root)) : HasProfile (fun x : {x // valid root x} => read x.1)
      (fun x => F root x.1) (fun x => 2 * P.cost C₁ C₂ (rank root) σ root x.1) :=
    (hspec σ).1.output _ (hspec σ).2
  have havg := HasProfile.average (weight (rank root)) (weight_nonneg _) (sum_weight _) _ hseed
  refine (havg.mono (d := fun _ => 200 * (C₁ + C₂) * Real.sqrt (rank root))
    fun x => ?_).comap fun x : X => (⟨x, hroot x⟩ : {x // valid root x})
  have h := P.expected_cost_le valid h₁ h₂
    (fun u x hx w hw => ⟨(hchild u x hx w hw).1, (hchild u x hx w hw).2.2⟩) (rank root) root
    x.1 x.2
  calc ∑ σ, weight (rank root) σ * (2 * P.cost C₁ C₂ (rank root) σ root x.1)
      = 2 * ∑ σ, weight (rank root) σ * P.cost C₁ C₂ (rank root) σ root x.1 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => by ring
    _ ≤ 200 * (C₁ + C₂) * Real.sqrt (rank root) := by
        change _ ≤ 100 * (C₁ + C₂) * Real.sqrt (P.rank root) at h
        linarith

open Classical in
/-- **The native corollary**: a bounded-error algorithm for the objective with at most
`8192 (1 + 200 (C₁ + C₂) √L)` queries, by uniform extraction from the clean profile. -/
theorem qQueryOn_optimize_le {X I S U : Type} [Fintype X] [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [DecidableEq U]
    (read : X → I → S) (valid : U → X → Prop) (rank : U → ℕ) (F : U → X → Trop)
    (cross : U → X → Trop) (children : U → X → List U) (C₁ C₂ : ℝ) (h₁ : 0 ≤ C₁)
    (h₂ : 0 ≤ C₂)
    (hdec : ∀ u x, valid u x →
      F u x = (children u x).foldr (fun w m => max (F w x) m) (cross u x))
    (hlen : ∀ u x, valid u x → (children u x).length ≤ 256)
    (hchild : ∀ u x, valid u x → ∀ w ∈ children u x,
      valid w x ∧ rank w < rank u ∧ 128 * rank w ≤ rank u)
    (hdecProfile : ∀ u, HasProfile (fun x : {x // valid u x} => read x.1)
      (fun x => (cross u x.1, children u x.1)) (fun _ => C₂ * Real.sqrt (rank u)))
    (htest : ∀ u (τ : Trop), HasProfile (fun x : {x // valid u x} => read x.1)
      (fun x => decide (τ < F u x.1)) (fun _ => C₁ * Real.sqrt (rank u)))
    (root : U) (hroot : ∀ x, valid root x) :
    (qQueryOn read (F root) (1 / 3) : ℝ) ≤
      8192 * (1 + 200 * (C₁ + C₂) * Real.sqrt (rank root)) := by
  have h := hasProfile_optimize read valid rank F cross children C₁ C₂ h₁ h₂ hdec hlen hchild
    hdecProfile htest root hroot
  exact qQueryOn_third_le_of_hasDualOn_uniform (h.hasDualOn fun _ => le_rfl)
    (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg h₁ h₂)) (Real.sqrt_nonneg _))

end MonoidProduct.HiddenAtoms.Chan
