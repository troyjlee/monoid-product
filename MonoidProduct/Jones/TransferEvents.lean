/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.MinimalCollect
import MonoidProduct.Jones.LowerAction

/-!
# Children of an ideal-event pivot and the contextual identity

`square-root-products-and-optimization.tex`, proof of `jt:transfer`.

**Event counts of the children.**  "If the pivot is the `j`th original minimal interval, the left
child contains at most `j-1` original events and the right child at most `m-j`.  Restriction
creates no new minimal event.  Overlapping events which disappear only strengthen these
inequalities."  The ideal is the zero set of a monoid with zero `Z` (the Rees quotient), and the
events of a word are its minimal zero intervals (`QuotientSearch.Minimal`).

* `minimal_window`: the minimal intervals of a window `[lo, lo + len)` of a host are exactly the
  minimal intervals of the host inside the window, shifted.
* `eventCount x`: the number of events; `eventRank x a`: the number of events starting at or
  before `a`.
* **`eventCount_left_le`** and **`eventCount_right_le`**: for a pivot event `[a, b)` of rank `j`,
  the window `[0, a)` has at most `j - 1` events and the window `[b, N)` at most `m - j`.  The
  proof uses only that the left events end by `a` and the right events start at `b > a`.

**The contextual identity `jt:contextual-and`.**  Partial transformations compose chronologically
(`PT`).  `inCtx f s T` is `[f(s) is defined and lies in T]`.  For a partial constant `p` with value
`q` (every defined value of `p` is `q`), **`inCtx_mul_mul`**:
`[(u p w)(s) ∈ T] = [u(s) ∈ dom p] ∧ [w(q) ∈ T]`.  `ctxDom p` is the domain of `p` and `ctxVal p`
its value (`none` exactly when `p` is the empty map); `inCtx_mul_mul_none` treats the empty map.
`wordProd_split` writes a host product as prefix, hull and suffix.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.Transfer

open QuotientSearch

section Events

variable {S Z : Type} [Fintype S] [DecidableEq S]
  [MonoidWithZero Z] [Fintype Z] [DecidableEq Z] [Nontrivial Z]
  {zl : S → Z} {n : ℕ}

/-- The product of a subwindow of a window is the product of the shifted window of the host. -/
theorem product_window {x : Fin n → S} {lo len : ℕ} (h : lo + len ≤ n) {c d : ℕ} (hcd : c ≤ d)
    (hd : d ≤ len) :
    product zl (fun t => x (winEmb lo len h t)) ⟨c, d⟩ = product zl x ⟨lo + c, lo + d⟩ :=
  winProd_winEmb zl x h hcd hd

/-- **The minimal intervals of a window** are the minimal intervals of the host inside it. -/
theorem minimal_window {x : Fin n → S} {lo len : ℕ} (h : lo + len ≤ n) {a b : ℕ}
    (hb : b ≤ len) :
    Minimal zl (fun t => x (winEmb lo len h t)) a b ↔ Minimal zl x (lo + a) (lo + b) := by
  constructor
  · intro hm
    have hab := hm.lt
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [← product_window h hab.le hb]
      exact hm.zero
    · rw [show lo + a + 1 = lo + (a + 1) by omega, ← product_window h (by omega) hb]
      exact hm.deleteLeft
    · rw [show lo + b - 1 = lo + (b - 1) by omega, ← product_window h (by omega) (by omega)]
      exact hm.deleteRight
  · intro hm
    have hab : a < b := by
      have := hm.lt
      omega
    refine ⟨hab, ?_, ?_, ?_⟩
    · rw [product_window h hab.le hb]
      exact hm.zero
    · rw [product_window h (by omega) hb, show lo + (a + 1) = lo + a + 1 by omega]
      exact hm.deleteLeft
    · rw [product_window h (by omega) (by omega), show lo + (b - 1) = lo + b - 1 by omega]
      exact hm.deleteRight

/-- The number of events (minimal zero intervals) of a word. -/
noncomputable def eventCount (zl : S → Z) (x : Fin n → S) : ℕ := (minimalSet zl x 0).card

/-- The event rank of a start `a`: the number of events starting at or before `a`. -/
noncomputable def eventRank (zl : S → Z) (x : Fin n → S) (a : ℕ) : ℕ :=
  ((minimalSet zl x 0).filter fun e => e.1.val ≤ a).card

/-- The events of a window are at most the events of the host inside the window. -/
theorem eventCount_window_le {x : Fin n → S} {lo len : ℕ} (h : lo + len ≤ n) :
    eventCount zl (fun t => x (winEmb lo len h t)) ≤
      ((minimalSet zl x 0).filter fun e => lo ≤ e.1.val ∧ e.2.val ≤ lo + len).card := by
  unfold eventCount
  refine Finset.card_le_card_of_injOn
    (fun e : BoundaryPair len => ((⟨lo + e.1.val, by have := e.1.isLt; omega⟩ : Fin (n + 1)),
      (⟨lo + e.2.val, by have := e.2.isLt; omega⟩ : Fin (n + 1)))) ?_ ?_
  · intro e he
    obtain ⟨_, hm⟩ := mem_minimalSet.mp (Finset.mem_coe.mp he)
    have hb : e.2.val ≤ len := by
      have := e.2.isLt
      omega
    rw [Finset.mem_coe, Finset.mem_filter, mem_minimalSet]
    exact ⟨⟨Nat.zero_le _, (minimal_window h hb).mp hm⟩, Nat.le_add_right _ _,
      Nat.add_le_add_left hb lo⟩
  · intro e₁ _ e₂ _ heq
    simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The pivot event as a boundary pair. -/
private def pivotPair {a b : ℕ} (hab : a < b) (hb : b ≤ n) : BoundaryPair n :=
  (⟨a, by omega⟩, ⟨b, by omega⟩)

private theorem pivotPair_mem {x : Fin n → S} {a b : ℕ} (hm : Minimal zl x a b) (hb : b ≤ n) :
    pivotPair hm.lt hb ∈ minimalSet zl x 0 :=
  mem_minimalSet.mpr ⟨Nat.zero_le _, hm⟩

/-- **The left child of a pivot**: the window before a pivot event of rank `j` has at most
`j - 1` events. -/
theorem eventCount_left_le {x : Fin n → S} {a b : ℕ} (hm : Minimal zl x a b) (hb : b ≤ n)
    (h : 0 + a ≤ n) :
    eventCount zl (fun t => x (winEmb 0 a h t)) + 1 ≤ eventRank zl x a := by
  refine (Nat.add_le_add_right (eventCount_window_le h) 1).trans ?_
  have hp : pivotPair hm.lt hb ∈ (minimalSet zl x 0).filter fun e => e.1.val ≤ a :=
    Finset.mem_filter.mpr ⟨pivotPair_mem hm hb, le_rfl⟩
  unfold eventRank
  rw [← Finset.card_erase_add_one hp]
  refine Nat.add_le_add_right (Finset.card_le_card fun e he => ?_) 1
  obtain ⟨hmem, -, he2⟩ := Finset.mem_filter.mp he
  obtain ⟨-, hme⟩ := mem_minimalSet.mp hmem
  have hlt := hme.lt
  have hab := hm.lt
  refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_filter.mpr ⟨hmem, by omega⟩⟩
  have : e.2.val = b := by rw [heq]; rfl
  omega

/-- **The right child of a pivot**: the window after a pivot event of rank `j` has at most
`m - j` events. -/
theorem eventCount_right_le {x : Fin n → S} {a b : ℕ} (hm : Minimal zl x a b)
    (h : b + (n - b) ≤ n) :
    eventCount zl (fun t => x (winEmb b (n - b) h t)) + eventRank zl x a ≤ eventCount zl x := by
  refine (Nat.add_le_add_right (eventCount_window_le h) _).trans ?_
  have hab := hm.lt
  unfold eventRank eventCount
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun e he => ?_
    rcases Finset.mem_union.mp he with he | he
    · exact (Finset.mem_filter.mp he).1
    · exact (Finset.mem_filter.mp he).1
  · refine Finset.disjoint_left.mpr fun e he he' => ?_
    have h1 := (Finset.mem_filter.mp he).2.1
    have h2 := (Finset.mem_filter.mp he').2
    omega

/-- A word with an event has a positive event count. -/
theorem eventCount_pos {x : Fin n → S} {a b : ℕ} (hm : Minimal zl x a b) (hb : b ≤ n) :
    0 < eventCount zl x :=
  Finset.card_pos.mpr ⟨_, pivotPair_mem hm hb⟩

/-- The rank of a pivot event is at most the event count. -/
theorem eventRank_le (x : Fin n → S) (a : ℕ) : eventRank zl x a ≤ eventCount zl x :=
  Finset.card_le_card (Finset.filter_subset _ _)

end Events

section Action

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- `[f(s) is defined and lies in T]`. -/
def inCtx (f : PT Q) (s : Q) (T : Finset Q) : Bool :=
  match f s with
  | some q => decide (q ∈ T)
  | none => false

/-- The domain of a partial transformation. -/
def ctxDom (f : PT Q) : Finset Q := Finset.univ.filter fun t => (f t).isSome

open Classical in
/-- The value of a partial constant: some defined value of `f`, and `none` for the empty map. -/
noncomputable def ctxVal (f : PT Q) : Option Q :=
  if h : ∃ v, ∃ t, f t = some v then some h.choose else none

theorem inCtx_one (s : Q) (T : Finset Q) : inCtx 1 s T = decide (s ∈ T) := rfl

/-- `ctxVal` is `none` exactly for the empty map. -/
theorem ctxVal_eq_none {f : PT Q} : ctxVal f = none ↔ ∀ t, f t = none := by
  unfold ctxVal
  split_ifs with h
  · simp only [false_iff, not_forall]
    obtain ⟨v, t, ht⟩ := h
    exact ⟨t, by rw [ht]; exact Option.some_ne_none v⟩
  · simp only [true_iff]
    intro t
    by_contra ht
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp ht
    exact h ⟨v, t, hv⟩

/-- With image size at most one, every defined value is the value `ctxVal`. -/
theorem eq_of_ctxVal {f : PT Q} {q : Q}
    (h1 : ∀ t t' v v', f t = some v → f t' = some v' → v = v') (hq : ctxVal f = some q)
    (t : Q) (v : Q) (ht : f t = some v) : v = q := by
  unfold ctxVal at hq
  split_ifs at hq with h
  cases hq
  obtain ⟨t', ht'⟩ := h.choose_spec
  exact h1 t t' v _ ht ht'

/-- **The contextual identity `jt:contextual-and`**: for a partial constant `p` with value `q`,
`[(u p w)(s) ∈ T] = [u(s) ∈ dom p] ∧ [w(q) ∈ T]`. -/
theorem inCtx_mul_mul {u p w : PT Q} {q : Q} (hp : ∀ t v, p t = some v → v = q) (s : Q)
    (T : Finset Q) : inCtx (u * p * w) s T = (inCtx u s (ctxDom p) && inCtx w q T) := by
  have hmul : (u * p * w) s = ((u s).bind p).bind w := rfl
  unfold inCtx
  rw [hmul]
  cases hu : u s with
  | none => rfl
  | some t =>
    have hb : (some t).bind p = p t := rfl
    rw [hb]
    cases hpt : p t with
    | none =>
      have ht : t ∉ ctxDom p := by simp [ctxDom, hpt]
      have hb' : (none : Option Q).bind w = none := rfl
      rw [hb']
      simp [ht]
    | some v =>
      obtain rfl := hp t v hpt
      have ht : t ∈ ctxDom p := by simp [ctxDom, hpt]
      have hb' : (some v).bind w = w v := rfl
      rw [hb']
      simp [ht]

/-- Through the empty map nothing is defined. -/
theorem inCtx_mul_mul_none {u p w : PT Q} (hp : ∀ t, p t = none) (s : Q) (T : Finset Q) :
    inCtx (u * p * w) s T = false := by
  have hmul : (u * p * w) s = ((u s).bind p).bind w := rfl
  unfold inCtx
  rw [hmul]
  cases hu : u s with
  | none => rfl
  | some t =>
    have hb : (some t).bind p = p t := rfl
    rw [hb, hp t]
    rfl

end Action

section Split

variable {S M : Type} [Fintype S] [DecidableEq S] [Monoid M] [Fintype M] [DecidableEq M]

/-- A host product is the product of the prefix, the hull `[a, b)` and the suffix. -/
theorem wordProd_split (letter : S → M) {L a b : ℕ} (hab : a ≤ b) (hb : b ≤ L)
    (x : Fin L → S) (h₁ : 0 + a ≤ L) (h₂ : b + (L - b) ≤ L) :
    wordProd letter x = wordProd letter (fun t => x (winEmb 0 a h₁ t)) *
      winProd letter x a b * wordProd letter (fun t => x (winEmb b (L - b) h₂ t)) := by
  rw [wordProd_winEmb, wordProd_winEmb, wordProd_eq_winProd, Nat.zero_add,
    Nat.add_sub_cancel' hb]
  unfold winProd
  rw [rangeProd_split _ (Nat.zero_le a) hab, rangeProd_split _ (Nat.zero_le b) hb]

end Split

end MonoidProduct.Jones.Transfer
