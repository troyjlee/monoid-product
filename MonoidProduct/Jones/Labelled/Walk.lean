/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.AlternatingMatching
import Mathlib.Algebra.Star.Basic

/-!
# Labelled alternating walks

A finite graph with two involutions: `s` pairs the endpoints of strings and `t` glues
endpoints; the fixed points of `t` are external. Every string carries a label `ℓ a` in a
monoid, read from its endpoint `a` towards `s a`. A walk starts at `a`, follows the string to
`s a`, and, unless `s a` is external, glues to `t (s a)` and continues; it records the ordered
product of the labels it reads. The walk never backtracks, so each string contributes exactly
its label in the direction of travel (an edge followed by its reverse would contribute
`ℓ a * ℓ (s a)`, which need not be `1`).

* `Path s t ℓ a w c` and `Walk s t ℓ a w b` (a path ending at an external vertex). Walks are
  deterministic (`Walk.unique`). In a finite graph with fixed-point-free `s`, every external
  vertex starts a walk (`exists_walk`), and it ends at a different external vertex
  (`Walk.ne`). `Walk.word` is the word of the walk from a vertex.
* `Walk.reverse`: if labels satisfy `ℓ (s a) = star (ℓ a)`, the walk from `b` back to the
  external start `a` reads `star w`.
* `Path.rel`: a walk stays in one class of any equivalence relation containing both kinds of
  edges.
* `Walk.map`: walks are preserved by injective maps commuting with both involutions.
* `Walk.contract`: if the gluing `t` is the union of two gluings `t₁` and `t₂`, a walk of the
  graph in which every `t₁`-walk is contracted to a single string, labelled by its word, is a
  walk of the original graph with the same word.
-/

namespace MonoidProduct.Jones.Labelled

open Function

variable {α β S : Type*} [Monoid S]

/-- `Path s t ℓ a w c`: from `a`, follow strings and gluings alternately, ending with the
string that arrives at `c`; every intermediate gluing point is internal, and `w` is the ordered
product of the labels read. -/
inductive Path (s t : α → α) (ℓ : α → S) : α → S → α → Prop
  | one (a : α) : Path s t ℓ a (ℓ a) (s a)
  | cons (a : α) {w : S} {c : α} (h : t (s a) ≠ s a) (tail : Path s t ℓ (t (s a)) w c) :
      Path s t ℓ a (ℓ a * w) c

/-- A walk is a path whose final string ends at an external vertex. -/
def Walk (s t : α → α) (ℓ : α → S) (a : α) (w : S) (b : α) : Prop :=
  Path s t ℓ a w b ∧ t b = b

variable {s t : α → α} {ℓ : α → S}

theorem Walk.last {a : α} (h : t (s a) = s a) : Walk s t ℓ a (ℓ a) (s a) :=
  ⟨.one a, h⟩

theorem Walk.cons {a b : α} {w : S} (h : t (s a) ≠ s a) (hw : Walk s t ℓ (t (s a)) w b) :
    Walk s t ℓ a (ℓ a * w) b :=
  ⟨.cons a h hw.1, hw.2⟩

theorem Walk.target_fixed {a b : α} {w : S} (h : Walk s t ℓ a w b) : t b = b := h.2

/-- One step of a walk: either the first string ends at an external vertex, or the walk
continues from the gluing partner of its end. -/
theorem walk_iff {a b : α} {w : S} :
    Walk s t ℓ a w b ↔ (t (s a) = s a ∧ w = ℓ a ∧ b = s a) ∨
      (t (s a) ≠ s a ∧ ∃ w', Walk s t ℓ (t (s a)) w' b ∧ w = ℓ a * w') := by
  constructor
  · rintro ⟨hp, hb⟩
    cases hp with
    | one => exact Or.inl ⟨hb, rfl, rfl⟩
    | cons _ h tail => exact Or.inr ⟨h, _, ⟨tail, hb⟩, rfl⟩
  · rintro (⟨h, rfl, rfl⟩ | ⟨h, w', hw, rfl⟩)
    · exact Walk.last h
    · exact hw.cons h

/-- **Walks are deterministic.** -/
theorem Walk.unique {a b b' : α} {w w' : S} (h : Walk s t ℓ a w b)
    (h' : Walk s t ℓ a w' b') : w = w' ∧ b = b' := by
  obtain ⟨hp, hb⟩ := h
  induction hp generalizing w' b' with
  | one a =>
    rcases walk_iff.1 h' with ⟨-, rfl, rfl⟩ | ⟨hne, -⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd hb hne
  | cons a hne _ ih =>
    rcases walk_iff.1 h' with ⟨heq, -⟩ | ⟨-, w'', hw'', rfl⟩
    · exact absurd heq hne
    · obtain ⟨rfl, rfl⟩ := ih hw'' hb
      exact ⟨rfl, rfl⟩

/-- The walk along the orbit of `f = s ∘ t` from an external vertex `x`, up to the first
`t`-fixed point `f^[j] x` with `j ≥ 1`. -/
private theorem walk_of_first_fixed {f : α → α} (hf : ∀ y, f y = s (t y)) {x : α}
    (hx : t x = x) {j : ℕ} (hj1 : 1 ≤ j) (hjfix : t (f^[j] x) = f^[j] x)
    (hjmin : ∀ i, 1 ≤ i → i < j → t (f^[i] x) ≠ f^[i] x) :
    ∃ w, Walk s t ℓ x w (f^[j] x) := by
  have hstep : ∀ i, s (t (f^[i] x)) = f^[i + 1] x := fun i => by
    rw [iterate_succ_apply', hf]
  have hbuild : ∀ m i, i + m + 1 = j → ∃ w, Walk s t ℓ (t (f^[i] x)) w (f^[j] x) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      obtain rfl : j = i + 1 := by omega
      rw [← hstep] at hjfix ⊢
      exact ⟨_, Walk.last hjfix⟩
    | succ m ih =>
      intro i hi
      obtain ⟨w, hw⟩ := ih (i + 1) (by omega)
      rw [← hstep] at hw
      exact ⟨_, Walk.cons (by rw [hstep]; exact hjmin (i + 1) (by omega) (by omega)) hw⟩
  obtain ⟨w, hw⟩ := hbuild (j - 1) 0 (by omega)
  rw [iterate_zero_apply, hx] at hw
  exact ⟨w, hw⟩

/-- The walk from an external vertex `x` exists and ends away from `x`, given that the
minimal period of `x` under `f = s ∘ t` is even. -/
private theorem exists_walk_ne_aux [Finite α] (hs : Involutive s) (ht : Involutive t)
    {f : α → α} (hf : ∀ y, f y = s (t y)) {x : α} (hx : t x = x) {k : ℕ}
    (hk : minimalPeriod f x = k + k) : ∃ w b, Walk s t ℓ x w b ∧ b ≠ x := by
  classical
  have hinj : Injective f := fun a b hab =>
    ht.injective (hs.injective (by rwa [hf, hf] at hab))
  have hp : 0 < minimalPeriod f x :=
    minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts x)
  have hkpos : 0 < k := by omega
  have hback : ∀ z, f (t (f z)) = t z := fun z => by rw [hf, hf, ht, hs]
  have hrefl : ∀ n y, f^[n] (t (f^[n] y)) = t y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [iterate_succ_apply' f n y, iterate_succ_apply f n, hback, ih]
  have hfixk : t (f^[k] x) = f^[k] x := by
    apply hinj.iterate k
    rw [hrefl k x, hx, ← iterate_add_apply, ← hk, iterate_minimalPeriod]
  have hP : ∃ j, 1 ≤ j ∧ t (f^[j] x) = f^[j] x := ⟨k, hkpos, hfixk⟩
  obtain ⟨hj1, hjfix⟩ := Nat.find_spec hP
  have hjk : Nat.find hP ≤ k := Nat.find_min' hP ⟨hkpos, hfixk⟩
  have hjmin : ∀ i, 1 ≤ i → i < Nat.find hP → t (f^[i] x) ≠ f^[i] x :=
    fun i hi1 hi h => Nat.find_min hP hi ⟨hi1, h⟩
  obtain ⟨w, hw⟩ := walk_of_first_fixed (ℓ := ℓ) hf hx hj1 hjfix hjmin
  refine ⟨w, _, hw, fun heq => ?_⟩
  have hle := IsPeriodicPt.minimalPeriod_le (by omega : 0 < Nat.find hP) heq
  omega

private theorem exists_walk_ne [Finite α] (hs : Involutive s) (ht : Involutive t)
    (hfree : ∀ a, s a ≠ a) {x : α} (hx : t x = x) : ∃ w b, Walk s t ℓ x w b ∧ b ≠ x := by
  obtain ⟨k, hk⟩ := AlternatingMatching.period_even s t hs ht hfree x hx
  exact exists_walk_ne_aux hs ht (f := AlternatingMatching.step s t) (fun _ => rfl) hx hk

/-- **Every external vertex starts a walk** in a finite graph whose string involution has no
fixed points. -/
theorem exists_walk [Finite α] (hs : Involutive s) (ht : Involutive t)
    (hfree : ∀ a, s a ≠ a) (ℓ : α → S) {x : α} (hx : t x = x) :
    ∃ w b, Walk s t ℓ x w b := by
  obtain ⟨w, b, h, -⟩ := exists_walk_ne (ℓ := ℓ) hs ht hfree hx
  exact ⟨w, b, h⟩

/-- A walk from an external vertex ends at a different external vertex. -/
theorem Walk.ne [Finite α] (hs : Involutive s) (ht : Involutive t) (hfree : ∀ a, s a ≠ a)
    {a b : α} {w : S} (hx : t a = a) (h : Walk s t ℓ a w b) : b ≠ a := by
  obtain ⟨_, _, h', hne⟩ := exists_walk_ne (ℓ := ℓ) hs ht hfree hx
  rw [(Walk.unique h h').2]
  exact hne

/-- Appending one more string after a gluing at an internal endpoint. -/
private theorem Path.snoc {a c : α} {w : S} (h : Path s t ℓ a w c) (hc : t c ≠ c) :
    Path s t ℓ a (w * ℓ (t c)) (s (t c)) := by
  induction h with
  | one a => exact .cons a hc (.one _)
  | cons a h _ ih =>
    rw [mul_assoc]
    exact .cons a h (ih hc)

/-- Reversal of a path. -/
private theorem Path.reverse [StarMul S] (hs : Involutive s) (ht : Involutive t)
    (hℓ : ∀ a, ℓ (s a) = star (ℓ a)) {a c : α} {w : S} (h : Path s t ℓ a w c) :
    Path s t ℓ c (star w) a := by
  induction h with
  | one a =>
    have := Path.one (s := s) (t := t) (ℓ := ℓ) (s a)
    rwa [hℓ, hs] at this
  | cons a h _ ih =>
    have hne : t (t (s a)) ≠ t (s a) := by
      rw [ht]
      exact Ne.symm h
    have := ih.snoc hne
    rwa [ht, hs, hℓ, ← star_mul] at this

/-- **Reversal**: with labels `ℓ (s a) = star (ℓ a)`, the walk from the end of a walk back to
its external start reads the involuted word. -/
theorem Walk.reverse [StarMul S] (hs : Involutive s) (ht : Involutive t)
    (hℓ : ∀ a, ℓ (s a) = star (ℓ a)) {a b : α} {w : S} (hx : t a = a)
    (h : Walk s t ℓ a w b) : Walk s t ℓ b (star w) a := by
  exact ⟨h.1.reverse hs ht hℓ, hx⟩

/-- A path stays inside one class of an equivalence relation containing every string and
every gluing. -/
theorem Path.rel {r : α → α → Prop} (hr : Equivalence r) (hs : ∀ a, r a (s a))
    (ht : ∀ a, r a (t a)) {a c : α} {w : S} (h : Path s t ℓ a w c) : r a c := by
  induction h with
  | one a => exact hs a
  | cons a _ _ ih => exact hr.trans (hr.trans (hs a) (ht (s a))) ih

/-- Transport of paths along an injective map commuting with both involutions. -/
private theorem Path.map {s' t' : β → β} {ℓ' : β → S} {φ : β → α} (hφ : Injective φ)
    (hs : ∀ b, φ (s' b) = s (φ b)) (ht : ∀ b, φ (t' b) = t (φ b))
    (hℓ : ∀ b, ℓ (φ b) = ℓ' b) {b c : β} {w : S} (h : Path s' t' ℓ' b w c) :
    Path s t ℓ (φ b) w (φ c) := by
  induction h with
  | one b =>
    have := Path.one (s := s) (t := t) (ℓ := ℓ) (φ b)
    rwa [hℓ, ← hs] at this
  | cons b h _ ih =>
    have hne : t (s (φ b)) ≠ s (φ b) := by
      rw [← hs, ← ht]
      exact fun h' => h (hφ h')
    rw [ht, hs] at ih
    rw [← hℓ]
    exact .cons (φ b) hne ih

/-- **Transport**: an injective map commuting with strings and gluings, and preserving labels,
maps walks to walks. -/
theorem Walk.map {s' t' : β → β} {ℓ' : β → S} {φ : β → α} (hφ : Injective φ)
    (hs : ∀ b, φ (s' b) = s (φ b)) (ht : ∀ b, φ (t' b) = t (φ b))
    (hℓ : ∀ b, ℓ (φ b) = ℓ' b) {b c : β} {w : S} (h : Walk s' t' ℓ' b w c) :
    Walk s t ℓ (φ b) w (φ c) := by
  exact ⟨h.1.map hφ hs ht hℓ, by rw [← ht, h.2]⟩

/-- A `(s, t₁)`-path ending at a `t₁`-fixed vertex `c` is the start of an `(s, t)`-walk: it is
one if `c` is also `t₂`-fixed, and otherwise it continues into the walk from `t₂ c`. -/
private theorem Path.contract_aux {t₁ t₂ : α → α} (ht₁ : ∀ a, t₁ a ≠ a → t a = t₁ a)
    (ht₂ : ∀ a, t₁ a = a → t a = t₂ a) {a c : α} {w : S} (h : Path s t₁ ℓ a w c)
    (hc : t₁ c = c) :
    (t₂ c = c → Walk s t ℓ a w c) ∧
      ∀ {w₂ : S} {e : α}, t₂ c ≠ c → Walk s t ℓ (t₂ c) w₂ e → Walk s t ℓ a (w * w₂) e := by
  induction h with
  | one a =>
    have hta : t (s a) = t₂ (s a) := ht₂ _ hc
    refine ⟨fun h₂ => Walk.last (hta.trans h₂), fun h₂ hw => ?_⟩
    rw [← hta] at h₂ hw
    exact Walk.cons h₂ hw
  | cons a h _ ih =>
    have hta : t (s a) = t₁ (s a) := ht₁ _ h
    have hne : t (s a) ≠ s a := by
      rw [hta]
      exact h
    obtain ⟨ih₁, ih₂⟩ := ih hc
    refine ⟨fun h₂ => ?_, fun h₂ hw => ?_⟩
    · have := ih₁ h₂
      rw [← hta] at this
      exact Walk.cons hne this
    · have := ih₂ h₂ hw
      rw [← hta] at this
      rw [mul_assoc]
      exact Walk.cons hne this

/-- **Contraction**. Suppose the gluing `t` agrees with `t₁` off the fixed points of `t₁` and
with `t₂` on them. Let `ι` embed a graph `(s', t', ℓ')` so that `t'` is `t₂` and every string
`b → s' b` with label `ℓ' b` is the `(s, t₁)`-walk from `ι b`. Then every walk of the
contracted graph is a walk of `(s, t, ℓ)` with the same word. -/
theorem Walk.contract {t₁ t₂ : α → α} (ht₁ : ∀ a, t₁ a ≠ a → t a = t₁ a)
    (ht₂ : ∀ a, t₁ a = a → t a = t₂ a) {s' t' : β → β} {ℓ' : β → S} {ι : β → α}
    (hι : Injective ι) (hglue : ∀ b, ι (t' b) = t₂ (ι b))
    (hstring : ∀ b, Walk s t₁ ℓ (ι b) (ℓ' b) (ι (s' b))) {b c : β} {w : S}
    (h : Walk s' t' ℓ' b w c) : Walk s t ℓ (ι b) w (ι c) := by
  obtain ⟨hp, hc⟩ := h
  induction hp with
  | one b =>
    obtain ⟨hpath, hfix⟩ := hstring b
    refine (Path.contract_aux ht₁ ht₂ hpath hfix).1 ?_
    rw [← hglue, hc]
  | cons b hne _ ih =>
    obtain ⟨hpath, hfix⟩ := hstring b
    refine (Path.contract_aux ht₁ ht₂ hpath hfix).2 ?_ ?_
    · rw [← hglue]
      exact fun h' => hne (hι h')
    · rw [← hglue]
      exact ih hc

open Classical in
/-- The word read by the walk from `a` (`1` if there is none). -/
noncomputable def Walk.word (s t : α → α) (ℓ : α → S) (a : α) : S :=
  if h : ∃ p : S × α, Walk s t ℓ a p.1 p.2 then (Classical.choose h).1 else 1

theorem Walk.word_eq {a b : α} {w : S} (h : Walk s t ℓ a w b) : Walk.word s t ℓ a = w := by
  have hex : ∃ p : S × α, Walk s t ℓ a p.1 p.2 := ⟨(w, b), h⟩
  rw [Walk.word, dite_eq_left hex]
  exact (Walk.unique (Classical.choose_spec hex) h).1

end MonoidProduct.Jones.Labelled
