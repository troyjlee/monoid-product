/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.CupDerivative

/-!
# Products of inflated diagrams

`inflateCups x a b` is the square form of the rectangular composite `A_a x B_b` of
`square-root-products-and-optimization.tex` (`jg:events-section`): it inserts an upper cup at
`a, a+1` and a lower cup at `b, b+1` around a diagram `x` on two fewer strands.

* `inflateCups_mul_inflateCups`: when the two middle cups coincide they close one internal
  loop, which is discarded, and every other middle endpoint is matched column by column, so
  `(A_a x B_c)(A_c y B_z) = A_a (x y) B_z`.  The proof maps paths of the actual three-row stack
  in both directions; no rectangular composition calculus is assumed.
* `inflateCups_mul_inflateCups_bridge`: the general inflation multiplication law
  `(A_a x B_b)(A_c y B_z) = A_a (x · B_b A_c · y) B_z`, where the bridge `B_b A_c` is the
  concrete `cupDerivativeBridge b c` of `jg:bridge-formula`.  It follows from the coincident
  case and the two-factor formula `oneCup_mul_factorization`.
* `prod_oneCup_eq_inflateCups`: `jg:derivative-factorization` for every nonempty list of
  one-cup diagrams, with the bridges of consecutive middle cups (`bridgeWord`).
* `inflateCupsMulHom c`: inflation at coincident positions `c, c` is multiplicative.
-/

namespace MonoidProduct.Jones.Diagram

open CupIndex

variable {n : ℕ}

/-! ### The three-row stack of two inflated diagrams -/

/-- A surviving column never lands on the left endpoint of the inserted cup. -/
private theorem columnSkip_ne_left (a : Fin (n + 1)) (i : Fin n) :
    columnSkip a i ≠ columnLeft a :=
  fun h => (skipVal_avoids a.val i.val).1 (congrArg Fin.val h)

/-- A surviving column never lands on the right endpoint of the inserted cup. -/
private theorem columnSkip_ne_right (a : Fin (n + 1)) (i : Fin n) :
    columnSkip a i ≠ columnRight a :=
  fun h => (skipVal_avoids a.val i.val).2 (congrArg Fin.val h)

/-- Recover an old column from an enlarged one; `none` at the two inserted columns. -/
private def columnUnskip (a : Fin (n + 1)) (j : Fin (n + 2)) : Option (Fin n) :=
  if h : j.val = a.val ∨ j.val = a.val + 1 then none
  else some ⟨unskipVal a.val j.val, by
    have ha := a.isLt
    have hj := j.isLt
    unfold unskipVal
    split_ifs <;> omega⟩

private theorem columnUnskip_skip (a : Fin (n + 1)) (i : Fin n) :
    columnUnskip a (columnSkip a i) = some i := by
  have h := skipVal_avoids a.val i.val
  unfold columnUnskip
  split_ifs with h'
  · change skipVal a.val i.val = a.val ∨ skipVal a.val i.val = a.val + 1 at h'
    omega
  · exact congrArg some (Fin.ext (unskipVal_skipVal a.val i.val))

private theorem columnUnskip_left (a : Fin (n + 1)) : columnUnskip a (columnLeft a) = none := by
  unfold columnUnskip
  split_ifs with h
  · rfl
  · exact absurd (Or.inl rfl) h

private theorem columnUnskip_right (a : Fin (n + 1)) :
    columnUnskip a (columnRight a) = none := by
  unfold columnUnskip
  split_ifs with h
  · rfl
  · exact absurd (Or.inr rfl) h

/-- The six cup vertices (top `a, a+1`, middle `c, c+1`, bottom `z, z+1`) of the enlarged
stack project to `none`; every other vertex projects to its old position. -/
private def stackProj (a c z : Fin (n + 1)) : StackVertex (n + 2) → Option (StackVertex n)
  | .top j => (columnUnskip a j).map .top
  | .middle j => (columnUnskip c j).map .middle
  | .bottom j => (columnUnskip z j).map .bottom

/-- Embed the small stack into the enlarged stack, skipping the inserted cup columns. -/
private def stackEmb (a c z : Fin (n + 1)) : StackVertex n → StackVertex (n + 2)
  | .top i => .top (columnSkip a i)
  | .middle i => .middle (columnSkip c i)
  | .bottom i => .bottom (columnSkip z i)

private theorem stackProj_emb (a c z : Fin (n + 1)) (s : StackVertex n) :
    stackProj a c z (stackEmb a c z s) = some s := by
  cases s <;> simp [stackProj, stackEmb, columnUnskip_skip]

private theorem firstBoundary_inflation (a c z : Fin (n + 1)) (u : Endpoint n) :
    firstBoundary (inflationEndpoint a c u) = stackEmb a c z (firstBoundary u) := by
  cases u <;> rfl

private theorem secondBoundary_inflation (a c z : Fin (n + 1)) (u : Endpoint n) :
    secondBoundary (inflationEndpoint c z u) = stackEmb a c z (secondBoundary u) := by
  cases u <;> rfl

private theorem outerBoundary_inflation (a c z : Fin (n + 1)) (u : Endpoint n) :
    outerBoundary (inflationEndpoint a z u) = stackEmb a c z (outerBoundary u) := by
  cases u <;> rfl

/-- The four endpoints of the two inserted cups. -/
private def IsInflatedCup (a b : Fin (n + 1)) (U : Endpoint (n + 2)) : Prop :=
  U = .inl (columnLeft a) ∨ U = .inl (columnRight a) ∨
    U = .inr (columnLeft b) ∨ U = .inr (columnRight b)

private theorem endpoint_cases (a b : Fin (n + 1)) (U : Endpoint (n + 2)) :
    IsInflatedCup a b U ∨ ∃ u, U = inflationEndpoint a b u := by
  cases U with
  | inl j =>
    rcases column_cases a j with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr ⟨.inl i, rfl⟩
  | inr j =>
    rcases column_cases b j with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr ⟨.inr i, rfl⟩

private theorem not_isInflatedCup (a b : Fin (n + 1)) (u : Endpoint n) :
    ¬IsInflatedCup a b (inflationEndpoint a b u) := by
  cases u with
  | inl i =>
    rintro (h | h | h | h)
    · exact columnSkip_ne_left a i (Sum.inl.inj h)
    · exact columnSkip_ne_right a i (Sum.inl.inj h)
    · exact Sum.inl_ne_inr h
    · exact Sum.inl_ne_inr h
  | inr i =>
    rintro (h | h | h | h)
    · exact Sum.inr_ne_inl h
    · exact Sum.inr_ne_inl h
    · exact columnSkip_ne_left b i (Sum.inr.inj h)
    · exact columnSkip_ne_right b i (Sum.inr.inj h)

/-- The partner of an inserted cup endpoint is again an inserted cup endpoint. -/
private theorem isInflatedCup_of_paired (x : Diagram n) (a b : Fin (n + 1))
    {U V : Endpoint (n + 2)} (h : (x.inflateCups a b).Paired U V) (hU : IsInflatedCup a b U) :
    IsInflatedCup a b V := by
  have hup := x.inflateCups_upper_cup a b
  have hlo := x.inflateCups_lower_cup a b
  have huniq : ∀ {P Q Q' : Endpoint (n + 2)}, (x.inflateCups a b).Paired P Q →
      (x.inflateCups a b).Paired P Q' → Q = Q' :=
    fun h₁ h₂ => (x.inflateCups a b).paired_trans_eq ((x.inflateCups a b).paired_symm h₁) h₂
  rcases hU with rfl | rfl | rfl | rfl
  · rw [huniq h hup]
    exact Or.inr (Or.inl rfl)
  · rw [huniq h ((x.inflateCups a b).paired_symm hup)]
    exact Or.inl rfl
  · rw [huniq h hlo]
    exact Or.inr (Or.inr (Or.inr rfl))
  · rw [huniq h ((x.inflateCups a b).paired_symm hlo)]
    exact Or.inr (Or.inr (Or.inl rfl))

/-- A string of an inflated diagram is either one of the two inserted cups or an old string. -/
private theorem inflateCups_paired_cases (x : Diagram n) (a b : Fin (n + 1))
    {U V : Endpoint (n + 2)} (h : (x.inflateCups a b).Paired U V) :
    (IsInflatedCup a b U ∧ IsInflatedCup a b V) ∨
      ∃ u v, U = inflationEndpoint a b u ∧ V = inflationEndpoint a b v ∧ x.Paired u v := by
  rcases endpoint_cases a b U with hU | ⟨u, rfl⟩
  · exact Or.inl ⟨hU, isInflatedCup_of_paired x a b h hU⟩
  rcases endpoint_cases a b V with hV | ⟨v, rfl⟩
  · exact absurd (isInflatedCup_of_paired x a b ((x.inflateCups a b).paired_symm h) hV)
      (not_isInflatedCup a b u)
  · exact Or.inr ⟨u, v, rfl, rfl, (inflateCups_paired_iff x a b u v).1 h⟩

private theorem stackProj_first_cup (a c z : Fin (n + 1)) {U : Endpoint (n + 2)}
    (hU : IsInflatedCup a c U) : stackProj a c z (firstBoundary U) = none := by
  rcases hU with rfl | rfl | rfl | rfl <;>
    simp [firstBoundary, stackProj, columnUnskip_left, columnUnskip_right]

private theorem stackProj_second_cup (a c z : Fin (n + 1)) {U : Endpoint (n + 2)}
    (hU : IsInflatedCup c z U) : stackProj a c z (secondBoundary U) = none := by
  rcases hU with rfl | rfl | rfl | rfl <;>
    simp [secondBoundary, stackProj, columnUnskip_left, columnUnskip_right]

/-- Two enlarged vertices are related when both are cup vertices, or both project to small
vertices that are connected in the small stack. -/
private def ProjRel (x y : Diagram n) (a c z : Fin (n + 1)) (p q : StackVertex (n + 2)) :
    Prop :=
  (stackProj a c z p = none ∧ stackProj a c z q = none) ∨
    ∃ s t, stackProj a c z p = some s ∧ stackProj a c z q = some t ∧ StackConnected x y s t

private theorem projRel_equivalence (x y : Diagram n) (a c z : Fin (n + 1)) :
    Equivalence (ProjRel x y a c z) := by
  refine ⟨fun p => ?_, fun h => ?_, fun h₁ h₂ => ?_⟩
  · rcases hp : stackProj a c z p with _ | s
    · exact Or.inl ⟨hp, hp⟩
    · exact Or.inr ⟨s, s, hp, hp, .refl _⟩
  · rcases h with ⟨h₁, h₂⟩ | ⟨s, t, h₁, h₂, hst⟩
    · exact Or.inl ⟨h₂, h₁⟩
    · exact Or.inr ⟨t, s, h₂, h₁, .symm _ _ hst⟩
  · rcases h₁ with ⟨hp, hq⟩ | ⟨s, t, hp, hq, hst⟩ <;>
      rcases h₂ with ⟨hq', hr⟩ | ⟨t', r, hq', hr, htr⟩
    · exact Or.inl ⟨hp, hr⟩
    · exact nomatch hq.symm.trans hq'
    · exact nomatch hq.symm.trans hq'
    · obtain rfl : t = t' := Option.some.inj (hq.symm.trans hq')
      exact Or.inr ⟨s, r, hp, hr, .trans _ _ _ hst htr⟩

private theorem projRel_edge (x y : Diagram n) (a c z : Fin (n + 1))
    {p q : StackVertex (n + 2)} (h : StackEdge (x.inflateCups a c) (y.inflateCups c z) p q) :
    ProjRel x y a c z p q := by
  cases h with
  | first U V h =>
    rcases inflateCups_paired_cases x a c h with ⟨hU, hV⟩ | ⟨u, v, rfl, rfl, huv⟩
    · exact Or.inl ⟨stackProj_first_cup a c z hU, stackProj_first_cup a c z hV⟩
    · refine Or.inr ⟨firstBoundary u, firstBoundary v, ?_, ?_, .rel _ _ (.first u v huv)⟩
      · rw [firstBoundary_inflation a c z, stackProj_emb]
      · rw [firstBoundary_inflation a c z, stackProj_emb]
  | second U V h =>
    rcases inflateCups_paired_cases y c z h with ⟨hU, hV⟩ | ⟨u, v, rfl, rfl, huv⟩
    · exact Or.inl ⟨stackProj_second_cup a c z hU, stackProj_second_cup a c z hV⟩
    · refine Or.inr ⟨secondBoundary u, secondBoundary v, ?_, ?_, .rel _ _ (.second u v huv)⟩
      · rw [secondBoundary_inflation a c z, stackProj_emb]
      · rw [secondBoundary_inflation a c z, stackProj_emb]

/-- Paths of the enlarged stack project to paths of the small stack. -/
private theorem projRel_of_stackConnected (x y : Diagram n) (a c z : Fin (n + 1))
    {p q : StackVertex (n + 2)}
    (h : StackConnected (x.inflateCups a c) (y.inflateCups c z) p q) :
    ProjRel x y a c z p q := by
  induction h with
  | rel _ _ h => exact projRel_edge x y a c z h
  | refl => exact (projRel_equivalence x y a c z).refl _
  | symm _ _ _ ih => exact (projRel_equivalence x y a c z).symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact (projRel_equivalence x y a c z).trans ih₁ ih₂

/-- Every string of the small stack is a string of the enlarged stack. -/
private theorem stackEmb_edge {x y : Diagram n} (a c z : Fin (n + 1)) {s t : StackVertex n}
    (h : StackEdge x y s t) :
    StackEdge (x.inflateCups a c) (y.inflateCups c z) (stackEmb a c z s) (stackEmb a c z t) := by
  cases h with
  | first u v h =>
    rw [← firstBoundary_inflation, ← firstBoundary_inflation]
    exact .first _ _ ((inflateCups_paired_iff x a c u v).2 h)
  | second u v h =>
    rw [← secondBoundary_inflation, ← secondBoundary_inflation]
    exact .second _ _ ((inflateCups_paired_iff y c z u v).2 h)

/-- Paths of the small stack lift to paths of the enlarged stack. -/
private theorem stackEmb_path {x y : Diagram n} (a c z : Fin (n + 1)) {s t : StackVertex n}
    (h : StackConnected x y s t) :
    StackConnected (x.inflateCups a c) (y.inflateCups c z)
      (stackEmb a c z s) (stackEmb a c z t) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (stackEmb_edge a c z h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The enlarged stack connects two surviving outer endpoints exactly when the small stack
connects the corresponding old endpoints. -/
private theorem stacked_inflateCups_iff (x y : Diagram n) (a c z : Fin (n + 1))
    (u v : Endpoint n) :
    Stacked (x.inflateCups a c) (y.inflateCups c z) (inflationEndpoint a z u)
      (inflationEndpoint a z v) ↔ Stacked x y u v := by
  unfold Stacked
  rw [outerBoundary_inflation a c z, outerBoundary_inflation a c z]
  constructor
  · intro h
    rcases projRel_of_stackConnected x y a c z h with ⟨h₁, -⟩ | ⟨s, t, h₁, h₂, hst⟩
    · rw [stackProj_emb] at h₁
      exact nomatch h₁
    · rw [stackProj_emb] at h₁ h₂
      obtain rfl := Option.some.inj h₁
      obtain rfl := Option.some.inj h₂
      exact hst
  · exact stackEmb_path a c z

/-! ### Products -/

/-- **Coincident middle cups**: `(A_a x B_c)(A_c y B_z) = A_a (x y) B_z`. -/
theorem inflateCups_mul_inflateCups (x y : Diagram n) (a c z : Fin (n + 1)) :
    x.inflateCups a c * y.inflateCups c z = (x * y).inflateCups a z := by
  have ha := paired_upper_mul (x.inflateCups a c) (y.inflateCups c z)
    (x.inflateCups_upper_cup a c)
  have hb := paired_lower_mul (x.inflateCups a c) (y.inflateCups c z)
    (y.inflateCups_lower_cup c z)
  refine (inflateCups_deflateCups _ a z ha hb).symm.trans
    (congrArg (fun d : Diagram n => d.inflateCups a z) (eq_of_connected_iff fun u v => ?_))
  have hinj : Function.Injective (inflationEndpoint a z) :=
    (columnSkip_injective a).sumMap (columnSkip_injective z)
  calc _ ↔ (x.inflateCups a c * y.inflateCups c z).Connected (inflationEndpoint a z u)
        (inflationEndpoint a z v) := by
        unfold Connected
        rw [deflateCups_paired_iff, hinj.eq_iff]
    _ ↔ Stacked (x.inflateCups a c) (y.inflateCups c z) (inflationEndpoint a z u)
        (inflationEndpoint a z v) := stack_connected_iff _ _ _ _
    _ ↔ Stacked x y u v := stacked_inflateCups_iff x y a c z u v
    _ ↔ (x * y).Connected u v := (stack_connected_iff x y u v).symm

/-- An outer one-cup diagram on the right moves the lower cup. -/
theorem inflateCups_mul_oneCup (x : Diagram n) (a b z : Fin (n + 1)) :
    x.inflateCups a b * oneCup b z = x.inflateCups a z := by
  rw [oneCup, inflateCups_mul_inflateCups, ← one_eq_identity, mul_one]

/-- An outer one-cup diagram on the left moves the upper cup. -/
theorem oneCup_mul_inflateCups (y : Diagram n) (a c z : Fin (n + 1)) :
    oneCup a c * y.inflateCups c z = y.inflateCups a z := by
  rw [oneCup, inflateCups_mul_inflateCups, ← one_eq_identity, one_mul]

/-- **The inflation multiplication law** (`jg:cup-bridge` in the square model):
`(A_a x B_b)(A_c y B_z) = A_a (x · B_b A_c · y) B_z`. -/
theorem inflateCups_mul_inflateCups_bridge (x y : Diagram n) (a b c z : Fin (n + 1)) :
    x.inflateCups a b * y.inflateCups c z =
      (x * cupDerivativeBridge b c * y).inflateCups a z := by
  rw [← inflateCups_mul_oneCup x a a b, ← oneCup_mul_inflateCups y c z z, ← mul_assoc,
    mul_assoc (x.inflateCups a a), oneCup_mul_factorization, inflateCups_mul_inflateCups,
    inflateCups_mul_inflateCups]

/-- Inflation at coincident positions `c, c` as a multiplicative map. -/
def inflateCupsMulHom (c : Fin (n + 1)) : Diagram n →ₙ* Diagram (n + 2) where
  toFun x := x.inflateCups c c
  map_mul' x y := (inflateCups_mul_inflateCups x y c c c).symm

@[simp] theorem inflateCupsMulHom_apply (c : Fin (n + 1)) (x : Diagram n) :
    inflateCupsMulHom c x = x.inflateCups c c := rfl

/-- The bridges `B_{b_j} A_{a_{j+1}}` of consecutive one-cup diagrams `D_{a_j, b_j}`,
multiplied in order; the empty product for a list of length at most one. -/
noncomputable def bridgeWord : List (Fin (n + 1) × Fin (n + 1)) → Diagram n
  | [] => 1
  | [_] => 1
  | p :: q :: l => cupDerivativeBridge p.2 q.1 * bridgeWord (q :: l)

/-- **`jg:derivative-factorization`**: a nonempty product of one-cup diagrams is the
product of its consecutive bridges between the first upper cup and the last lower cup. -/
theorem prod_oneCup_eq_inflateCups (p : Fin (n + 1) × Fin (n + 1))
    (l : List (Fin (n + 1) × Fin (n + 1))) :
    ((p :: l).map fun q => oneCup q.1 q.2).prod =
      (bridgeWord (p :: l)).inflateCups p.1 ((p :: l).getLast (List.cons_ne_nil p l)).2 := by
  induction l generalizing p with
  | nil =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, bridgeWord,
      List.getLast_singleton]
    rfl
  | cons q l ih =>
    rw [List.map_cons, List.prod_cons, ih q, List.getLast_cons (List.cons_ne_nil q l),
      bridgeWord, oneCup, inflateCups_mul_inflateCups_bridge, ← one_eq_identity, one_mul]

end MonoidProduct.Jones.Diagram
