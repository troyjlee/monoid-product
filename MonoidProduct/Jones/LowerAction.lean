/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.PatternTransport
import MonoidProduct.Jones.RankReach
import MonoidProduct.Jones.RankLayers

/-!
# The partial-constant Jones action (`jt:action`)

`square-root-products-and-optimization.tex`, Section `jt:actions-section`.  For a rank `p`, the
lower link patterns of the rank-`p` diagrams form a finite set `Q_p` (`LowerPattern n p`).  For a
pattern `s` choose a rank-`p` diagram `d` with lower pattern `s`; if `d * x` still has rank `p`,
the action of `x` sends `s` to the lower pattern of `d * x`, and otherwise it is undefined.  The
result does not depend on the choice of `d` (`lowerPattern_mul_congr`, `lowerAction_apply`).

* `PT Q`: partial transformations of `Q` under chronological composition,
  `(f * g) q = (f q).bind g`; finite, with decidable equality, for a finite state set.
* `lowerAction p x : LowerPattern n p → Option (LowerPattern n p)`, chronological
  (`lowerAction_one`, `lowerAction_mul`), and `lowerActionHom : Diagram n →* PT (LowerPattern n p)`.
* **`jt:action`**: every diagram of rank below `p` acts as the empty map
  (`lowerAction_eq_none_of_rank_lt`); every rank-`p` diagram acts as a nonempty partial constant
  whose value is its own lower pattern (`lowerAction_eq_some_of_rank_eq`,
  `exists_lowerAction_eq_some`), so every member of `I_p` acts with image size at most one
  (`lowerAction_image_subsingleton`); and, for `p ≡ n (mod 2)`, the action is empty exactly when
  the rank is below `p` (`lowerAction_eq_none_iff`).  Nonemptiness for `rank x ≥ p` uses
  `exists_rank_mul_rank_eq` in place of the manuscript's explicit lower pattern.
* `RankLayers.rankLoss_eq_decide_lowerAction`: the rank-loss predicate of the rank ladder is the
  emptiness of the action of the product.
-/

namespace MonoidProduct.Jones

/-- Partial transformations of `Q`, composed chronologically: `(f * g) q = (f q).bind g`. -/
def PT (Q : Type*) : Type _ := Q → Option Q

namespace PT

variable {Q : Type*}

/-- Chronological composition: first `f`, then `g`; undefined stays undefined. -/
instance : Monoid (PT Q) where
  mul f g := fun q => (f q).bind g
  one := some
  mul_assoc f g h := funext fun q => Option.bind_assoc (f q) g h
  one_mul _ := rfl
  mul_one f := funext fun q => by
    change (f q).bind some = f q
    cases f q <;> rfl

theorem mul_apply (f g : PT Q) (q : Q) : (f * g) q = (f q).bind g := rfl

theorem one_apply (q : Q) : (1 : PT Q) q = some q := rfl

/-- A finite state set has finitely many partial transformations. -/
instance [Fintype Q] [DecidableEq Q] : Fintype (PT Q) := inferInstanceAs (Fintype (Q → Option Q))

/-- Equality of partial transformations of a finite state set is decidable. -/
instance [Fintype Q] [DecidableEq Q] : DecidableEq (PT Q) :=
  inferInstanceAs (DecidableEq (Q → Option Q))

end PT

namespace Diagram

variable {n p : ℕ}

/-- **The lower link patterns of rank `p`** (`Q_p`): the lower patterns of the rank-`p`
diagrams. -/
def LowerPattern (n p : ℕ) : Type :=
  {s : Fin n → Option (Fin n) // ∃ d : Diagram n, d.rank = p ∧ d.lowerPattern = s}

open Classical in
noncomputable instance : Fintype (LowerPattern n p) :=
  inferInstanceAs (Fintype {s : Fin n → Option (Fin n) //
    ∃ d : Diagram n, d.rank = p ∧ d.lowerPattern = s})

instance : DecidableEq (LowerPattern n p) :=
  inferInstanceAs (DecidableEq {s : Fin n → Option (Fin n) //
    ∃ d : Diagram n, d.rank = p ∧ d.lowerPattern = s})

/-- The lower pattern of a rank-`p` diagram, as an element of `Q_p`. -/
def toLowerPattern (d : Diagram n) (h : d.rank = p) : LowerPattern n p :=
  ⟨d.lowerPattern, d, h, rfl⟩

/-- A chosen rank-`p` diagram with the given lower pattern. -/
noncomputable def LowerPattern.rep (s : LowerPattern n p) : Diagram n := s.2.choose

theorem LowerPattern.rank_rep (s : LowerPattern n p) : s.rep.rank = p := s.2.choose_spec.1

theorem LowerPattern.lowerPattern_rep (s : LowerPattern n p) : s.rep.lowerPattern = s.1 :=
  s.2.choose_spec.2

theorem toLowerPattern_rep (s : LowerPattern n p) : toLowerPattern s.rep s.rank_rep = s :=
  Subtype.ext s.lowerPattern_rep

/-- **The partial-constant action** `φ_p(x)`. -/
noncomputable def lowerAction (p : ℕ) (x : Diagram n) (s : LowerPattern n p) :
    Option (LowerPattern n p) :=
  if h : (s.rep * x).rank = p then some (toLowerPattern (s.rep * x) h) else none

/-- **The action does not depend on the representative**: any rank-`p` diagram with the given
lower pattern computes it. -/
theorem lowerAction_apply {d : Diagram n} (hd : d.rank = p) (x : Diagram n) :
    lowerAction p x (toLowerPattern d hd) =
      if h : (d * x).rank = p then some (toLowerPattern (d * x) h) else none := by
  have hl : (toLowerPattern d hd).rep.lowerPattern = d.lowerPattern :=
    (toLowerPattern d hd).lowerPattern_rep
  have hr := rank_mul_congr hl x
  have hp := lowerPattern_mul_congr hl x
  unfold lowerAction
  by_cases h : (d * x).rank = p
  · rw [dite_eq_left (hr.trans h), dite_eq_left h]
    exact congrArg some (Subtype.ext hp)
  · rw [dite_eq_right (fun h' => h (hr.symm.trans h')), dite_eq_right h]

/-- The identity acts as the identity. -/
theorem lowerAction_one (p : ℕ) (s : LowerPattern n p) : lowerAction p 1 s = some s := by
  rw [← toLowerPattern_rep s, lowerAction_apply, mul_one, dite_eq_left s.rank_rep]

/-- **The action is chronological**: `φ_p(x y) = φ_p(x) φ_p(y)`. -/
theorem lowerAction_mul (p : ℕ) (x y : Diagram n) (s : LowerPattern n p) :
    lowerAction p (x * y) s = (lowerAction p x s).bind (lowerAction p y) := by
  rw [← toLowerPattern_rep s, lowerAction_apply, lowerAction_apply]
  by_cases h : (s.rep * x).rank = p
  · rw [dite_eq_left h]
    change _ = lowerAction p y (toLowerPattern (s.rep * x) h)
    rw [lowerAction_apply, mul_assoc]
  · have hlt : (s.rep * x).rank < p :=
      lt_of_le_of_ne ((rank_mul_le_left _ _).trans s.rank_rep.le) h
    have hne : (s.rep * (x * y)).rank ≠ p := by
      rw [← mul_assoc]
      exact ((rank_mul_le_left _ _).trans_lt hlt).ne
    rw [dite_eq_right h, dite_eq_right hne]
    rfl

/-- `φ_p` as a monoid homomorphism into the partial transformations of `Q_p`. -/
noncomputable def lowerActionHom (n p : ℕ) : Diagram n →* PT (LowerPattern n p) where
  toFun := lowerAction p
  map_one' := funext (lowerAction_one p)
  map_mul' x y := funext (lowerAction_mul p x y)

/-- **`jt:action`, low rank**: a diagram of rank below `p` acts as the empty map. -/
theorem lowerAction_eq_none_of_rank_lt {x : Diagram n} (hx : x.rank < p)
    (s : LowerPattern n p) : lowerAction p x s = none := by
  have hne : (s.rep * x).rank ≠ p := ((rank_mul_le_right _ _).trans_lt hx).ne
  unfold lowerAction
  rw [dite_eq_right hne]

/-- **`jt:action`, rank `p`**: a rank-`p` diagram sends every pattern where it is defined to its
own lower pattern. -/
theorem lowerAction_eq_some_of_rank_eq {x : Diagram n} (hx : x.rank = p) {s q : LowerPattern n p}
    (h : lowerAction p x s = some q) : q = toLowerPattern x hx := by
  unfold lowerAction at h
  split_ifs at h with hr
  rw [← Option.some.inj h]
  exact Subtype.ext (lowerPattern_mul_of_rank_eq (hr.trans hx.symm))

/-- **A diagram of rank `p` keeps some rank-`p` diagram at rank `p`**; together with the previous
lemma, every rank-`p` diagram acts as a nonempty partial constant. -/
theorem exists_lowerAction_eq_some {x : Diagram n} (hx : x.rank = p) :
    ∃ s, lowerAction p x s = some (toLowerPattern x hx) := by
  obtain ⟨d, hd, hdx⟩ :=
    exists_rank_mul_rank_eq (x := x) hx.ge (by rw [← hx]; exact rank_mod_two x)
  refine ⟨toLowerPattern d hd, ?_⟩
  rw [lowerAction_apply, dite_eq_left hdx]
  exact congrArg some (Subtype.ext (lowerPattern_mul_of_rank_eq (hdx.trans hx.symm)))

/-- **Every member of `I_p` acts with image size at most one.** -/
theorem lowerAction_image_subsingleton {x : Diagram n} (hx : x.rank ≤ p)
    {s s' q q' : LowerPattern n p} (h : lowerAction p x s = some q)
    (h' : lowerAction p x s' = some q') : q = q' := by
  rcases hx.lt_or_eq with hlt | heq
  · rw [lowerAction_eq_none_of_rank_lt hlt] at h
    exact absurd h (Option.some_ne_none q).symm
  · rw [lowerAction_eq_some_of_rank_eq heq h, lowerAction_eq_some_of_rank_eq heq h']

/-- For `p ≤ rank x` of the parity of `n`, the action of `x` is not empty. -/
theorem exists_lowerAction_isSome {x : Diagram n} (hp : p ≤ x.rank) (hpar : p % 2 = n % 2) :
    ∃ s, (lowerAction p x s).isSome := by
  obtain ⟨d, hd, hdx⟩ := exists_rank_mul_rank_eq hp hpar
  refine ⟨toLowerPattern d hd, ?_⟩
  rw [lowerAction_apply, dite_eq_left hdx]
  rfl

/-- **`jt:action`, emptiness**: for `p` of the parity of `n`, the action of `x` is empty exactly
when `x` has rank below `p`. -/
theorem lowerAction_eq_none_iff {x : Diagram n} (hpar : p % 2 = n % 2) :
    (∀ s, lowerAction p x s = none) ↔ x.rank < p := by
  constructor
  · intro h
    by_contra hge
    obtain ⟨s, hs⟩ := exists_lowerAction_isSome (not_lt.mp hge) hpar
    rw [h s] at hs
    exact Bool.false_ne_true hs
  · exact lowerAction_eq_none_of_rank_lt

end Diagram

namespace RankLayers

open Diagram

/-- **The rank-loss predicate of the rank ladder is the emptiness of the action** of the
product, for thresholds of the parity of `w`. -/
theorem rankLoss_eq_decide_lowerAction {w : ℕ} {S : Type}
    (letter : S → Diagram w) {p : ℕ} (hpar : p % 2 = w % 2) (n : ℕ) (x : Fin n → S) :
    rankLoss letter p n x =
      decide (∀ s, lowerAction p (MonoidProduct.wordProd letter x) s = none) := by
  unfold rankLoss
  exact decide_eq_decide.2 (lowerAction_eq_none_iff hpar).symm

end RankLayers

end MonoidProduct.Jones
