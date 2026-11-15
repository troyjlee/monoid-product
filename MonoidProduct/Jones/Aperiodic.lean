/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.CupBridgeSeparated
import MonoidProduct.Width.SmallClauses

/-!
# Determination by cups, aperiodicity and distant hook commutation

* `eq_of_cups_subset`: a diagram is determined by its cups and its rank.  If every upper and
  every lower cup of `d` is a cup of `e` and `rank d ≤ rank e`, then the through endpoints of
  `d` and `e` coincide, both through matchings are order preserving (`through_order`), and so
  `d = e`.
* `eq_of_mul_eq_of_rank_le`: if `e g = g = g e` and `rank e ≤ rank g`, then `e = g`: the cups
  of `e` survive in `g` on both sides.  For an idempotent `e` this says that the maximal
  subgroup at `e` is trivial.
* `isAperiodicMonoid`: **every Jones monoid `J_n` is aperiodic**, the easy inclusion of
  `jg:auinger`.  A nontrivial subgroup with identity `e` would contain `g ≠ e` with
  `e g = g = g e` and `g h = e`, hence `rank e ≤ rank g`.
* `hook_mul_hook_comm`: **distant hooks commute**, `h_a h_b = h_b h_a` for `|a - b| ≥ 2`
  (`jg:diagrams`): following paths in the stacked graph, both products have the upper and
  lower cups at `a, a+1` and `b, b+1` and a vertical through string in every other column,
  so they have the same strings.
* `nontrivial`: `J_n` has more than one element for `n ≥ 2`.
-/

namespace MonoidProduct.Jones.Diagram

variable {n : ℕ}

/-- Two diagrams sharing one partner of every endpoint are equal. -/
private theorem eq_of_forall_exists_paired {d e : Diagram n}
    (h : ∀ u : Endpoint n, ∃ v, d.Paired u v ∧ e.Paired u v) : d = e := by
  apply Diagram.ext
  funext x
  obtain ⟨u, rfl⟩ := boundary_surjective x
  obtain ⟨v, hd, he⟩ := h u
  exact hd.trans he.symm

/-- If every string of `d` is a string of `e`, then `d = e`. -/
private theorem eq_of_paired_imp {d e : Diagram n}
    (h : ∀ u v : Endpoint n, d.Paired u v → e.Paired u v) : d = e := by
  apply eq_of_forall_exists_paired
  intro u
  obtain ⟨v, hv⟩ := boundary_surjective (d.mate (boundary u))
  exact ⟨v, hv.symm, h u v hv.symm⟩

/-- An endpoint has only one partner. -/
private theorem paired_unique (d : Diagram n) {u v w : Endpoint n}
    (hv : d.Paired u v) (hw : d.Paired u w) : v = w :=
  boundary_injective (hv.symm.trans hw)

/-- If the upper cups of `d` are cups of `e`, every upper through endpoint of `e` is an
upper through endpoint of `d`. -/
private theorem upperThrough_subset_of_cups {d e : Diagram n}
    (hu : ∀ i j : Fin n, d.Paired (.inl i) (.inl j) → e.Paired (.inl i) (.inl j)) :
    e.upperThrough ⊆ d.upperThrough := by
  intro i hi
  obtain ⟨v, hv⟩ := boundary_surjective (d.mate (upper i))
  cases v with
  | inl j =>
    have hp := hu i j hv.symm
    change e.mate (upper i) = upper j at hp
    have hge := (Finset.mem_filter.mp hi).2
    rw [hp] at hge
    have hj := j.isLt
    simp only [upper_val] at hge
    omega
  | inr j => exact d.mem_upperThrough_of_paired hv.symm

/-- If the lower cups of `d` are cups of `e`, every lower through endpoint of `e` is a
lower through endpoint of `d`. -/
private theorem lowerThrough_subset_of_cups {d e : Diagram n}
    (hl : ∀ i j : Fin n, d.Paired (.inr i) (.inr j) → e.Paired (.inr i) (.inr j)) :
    e.lowerThrough ⊆ d.lowerThrough := by
  intro j hj
  obtain ⟨v, hv⟩ := boundary_surjective (d.mate (lower j))
  cases v with
  | inl i => exact d.mem_lowerThrough_of_paired (d.paired_symm hv.symm)
  | inr i =>
    have hp := hl j i hv.symm
    change e.mate (lower j) = lower i at hp
    have hlt := (Finset.mem_filter.mp hj).2
    rw [hp] at hlt
    have hi := lower_ge i
    omega

/-- The `m`-th upper through endpoint, in left-to-right order, is joined to the `m`-th lower
through endpoint: the through matching is the unique order isomorphism. -/
private theorem paired_orderEmbOfFin (d : Diagram n) {S T : Finset (Fin n)}
    (hS : d.upperThrough = S) (hT : d.lowerThrough = T) {k : ℕ} (hk : S.card = k)
    (hk' : T.card = k) (m : Fin k) :
    d.Paired (.inl (S.orderEmbOfFin hk m)) (.inr (T.orderEmbOfFin hk' m)) := by
  subst hS hT
  have hf := Finset.orderEmbOfFin_unique hk'
    (f := fun m => d.throughTarget (d.upperThrough.orderEmbOfFin hk m)
      (Finset.orderEmbOfFin_mem _ _ m))
    (fun m => d.mem_lowerThrough_of_paired (d.mate_upper_throughTarget _ _))
    (fun m m' hm => d.through_order (d.mate_upper_throughTarget _ _)
      (d.mate_upper_throughTarget _ _) ((d.upperThrough.orderEmbOfFin hk).strictMono hm))
  rw [← congrFun hf m]
  exact d.mate_upper_throughTarget _ _

/-- **A diagram is determined by its cups and its rank.** -/
theorem eq_of_cups_subset {d e : Diagram n}
    (hu : ∀ i j : Fin n, d.Paired (.inl i) (.inl j) → e.Paired (.inl i) (.inl j))
    (hl : ∀ i j : Fin n, d.Paired (.inr i) (.inr j) → e.Paired (.inr i) (.inr j))
    (hr : d.rank ≤ e.rank) : d = e := by
  have hS : e.upperThrough = d.upperThrough :=
    Finset.eq_of_subset_of_card_le (upperThrough_subset_of_cups hu) hr
  have hT : e.lowerThrough = d.lowerThrough :=
    Finset.eq_of_subset_of_card_le (lowerThrough_subset_of_cups hl)
      (by rw [lowerThrough_card_eq_rank, lowerThrough_card_eq_rank]; exact hr)
  have hthrough (i j : Fin n) (h : d.Paired (.inl i) (.inr j)) :
      e.Paired (.inl i) (.inr j) := by
    have hk : d.upperThrough.card = d.rank := rfl
    have hk' := d.lowerThrough_card_eq_rank
    obtain ⟨m, hm⟩ : i ∈ Set.range (d.upperThrough.orderEmbOfFin hk) := by
      rw [Finset.range_orderEmbOfFin]
      exact d.mem_upperThrough_of_paired h
    have hd := d.paired_orderEmbOfFin rfl rfl hk hk' m
    have he := e.paired_orderEmbOfFin hS hT hk hk' m
    rw [hm] at hd he
    rwa [d.paired_unique h hd]
  apply eq_of_paired_imp
  rintro (i | i) (j | j) h
  · exact hu i j h
  · exact hthrough i j h
  · exact e.paired_symm (hthrough j i (d.paired_symm h))
  · exact hl i j h

/-- If `e g = g = g e` and `rank e ≤ rank g`, then `e = g`. -/
theorem eq_of_mul_eq_of_rank_le {e g : Diagram n} (hl : e * g = g) (hr : g * e = g)
    (hrank : e.rank ≤ g.rank) : e = g := by
  apply eq_of_cups_subset _ _ hrank
  · intro i j h
    rw [← hl]
    exact paired_upper_mul e g h
  · intro i j h
    rw [← hr]
    exact paired_lower_mul g e h

/-- **Every Jones monoid is aperiodic.** -/
instance isAperiodicMonoid (n : ℕ) : IsAperiodicMonoid (Diagram n) := by
  rw [isAperiodicMonoid_iff_not_hasNontrivialSubgroup]
  rintro ⟨S, e, ⟨-, -, hid, hinv⟩, g, hg, hne⟩
  obtain ⟨h, -, hgh, -⟩ := hinv g hg
  have hrank : e.rank ≤ g.rank := by
    rw [← hgh]
    exact rank_mul_le_left g h
  exact hne (eq_of_mul_eq_of_rank_le (hid g hg).1 (hid g hg).2 hrank).symm

/-- A hook is vertical away from its two cup columns. -/
private theorem hook_vertical {a : ℕ} (ha : a + 2 ≤ n) (i : Fin n) (h₀ : i.val ≠ a)
    (h₁ : i.val ≠ a + 1) : (hook n a ha).Paired (.inl i) (.inr i) :=
  (cupBlock_through_iff ha i i).2 ⟨rfl, by omega⟩

/-- An upper cup of the second factor between two vertical strings of the first factor is an
upper cup of the product. -/
private theorem paired_upper_mul_of_vertical (d e : Diagram n) {i j : Fin n}
    (hi : d.Paired (.inl i) (.inr i)) (hj : d.Paired (.inl j) (.inr j))
    (h : e.Paired (.inl i) (.inl j)) : (d * e).Paired (.inl i) (.inl j) := by
  have hs : Stacked d e (.inl i) (.inl j) :=
    .trans _ _ _ (.rel _ _ (.first _ _ hi))
      (.trans _ _ _ (.rel _ _ (.second _ _ h)) (.rel _ _ (.first _ _ (d.paired_symm hj))))
  exact ((stack_connected_iff d e _ _).2 hs).resolve_left (e.paired_ne h)

/-- A lower cup of the first factor between two vertical strings of the second factor is a
lower cup of the product. -/
private theorem paired_lower_mul_of_vertical (d e : Diagram n) {i j : Fin n}
    (hi : e.Paired (.inl i) (.inr i)) (hj : e.Paired (.inl j) (.inr j))
    (h : d.Paired (.inr i) (.inr j)) : (d * e).Paired (.inr i) (.inr j) := by
  have hs : Stacked d e (.inr i) (.inr j) :=
    .trans _ _ _ (.rel _ _ (.second _ _ (e.paired_symm hi)))
      (.trans _ _ _ (.rel _ _ (.first _ _ h)) (.rel _ _ (.second _ _ hj)))
  exact ((stack_connected_iff d e _ _).2 hs).resolve_left (d.paired_ne h)

/-- Every string of a product of two distant hooks: the four cups at `a, a+1` and `b, b+1`,
and vertical strings in all other columns. -/
private theorem hook_mul_hook_paired {a b : ℕ} (ha : a + 2 ≤ n) (hb : b + 2 ≤ n)
    (hab : a + 2 ≤ b ∨ b + 2 ≤ a) :
    (hook n a ha * hook n b hb).Paired (.inl ⟨a, by omega⟩) (.inl ⟨a + 1, by omega⟩) ∧
    (hook n a ha * hook n b hb).Paired (.inl ⟨b, by omega⟩) (.inl ⟨b + 1, by omega⟩) ∧
    (hook n a ha * hook n b hb).Paired (.inr ⟨a, by omega⟩) (.inr ⟨a + 1, by omega⟩) ∧
    (hook n a ha * hook n b hb).Paired (.inr ⟨b, by omega⟩) (.inr ⟨b + 1, by omega⟩) ∧
    ∀ i : Fin n, i.val ≠ a → i.val ≠ a + 1 → i.val ≠ b → i.val ≠ b + 1 →
      (hook n a ha * hook n b hb).Paired (.inl i) (.inr i) := by
  refine ⟨paired_upper_mul _ _ (hook_upper_cup ha), ?_, ?_,
    paired_lower_mul _ _ (hook_lower_cup hb), ?_⟩
  · exact paired_upper_mul_of_vertical _ _
      (hook_vertical ha _ (by change b ≠ a; omega) (by change b ≠ a + 1; omega))
      (hook_vertical ha _ (by change b + 1 ≠ a; omega) (by change b + 1 ≠ a + 1; omega))
      (hook_upper_cup hb)
  · exact paired_lower_mul_of_vertical _ _
      (hook_vertical hb _ (by change a ≠ b; omega) (by change a ≠ b + 1; omega))
      (hook_vertical hb _ (by change a + 1 ≠ b; omega) (by change a + 1 ≠ b + 1; omega))
      (hook_lower_cup ha)
  · intro i h₀ h₁ h₂ h₃
    exact ((stack_connected_iff _ _ _ _).2 (stacked_through _ _ (hook_vertical ha i h₀ h₁)
      (hook_vertical hb i h₂ h₃))).resolve_left (by intro h; cases h)

/-- **Distant hooks commute.** -/
theorem hook_mul_hook_comm {a b : ℕ} (ha : a + 2 ≤ n) (hb : b + 2 ≤ n)
    (hab : a + 2 ≤ b ∨ b + 2 ≤ a) :
    hook n a ha * hook n b hb = hook n b hb * hook n a ha := by
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := hook_mul_hook_paired ha hb hab
  obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := hook_mul_hook_paired hb ha hab.symm
  apply eq_of_forall_exists_paired
  rintro (⟨i, hi⟩ | ⟨i, hi⟩)
  · by_cases h₀ : i = a
    · subst h₀
      exact ⟨_, p₁, q₂⟩
    by_cases h₁ : i = a + 1
    · subst h₁
      exact ⟨_, paired_symm _ p₁, paired_symm _ q₂⟩
    by_cases h₂ : i = b
    · subst h₂
      exact ⟨_, p₂, q₁⟩
    by_cases h₃ : i = b + 1
    · subst h₃
      exact ⟨_, paired_symm _ p₂, paired_symm _ q₁⟩
    exact ⟨_, p₅ ⟨i, hi⟩ h₀ h₁ h₂ h₃, q₅ ⟨i, hi⟩ h₂ h₃ h₀ h₁⟩
  · by_cases h₀ : i = a
    · subst h₀
      exact ⟨_, p₃, q₄⟩
    by_cases h₁ : i = a + 1
    · subst h₁
      exact ⟨_, paired_symm _ p₃, paired_symm _ q₄⟩
    by_cases h₂ : i = b
    · subst h₂
      exact ⟨_, p₄, q₃⟩
    by_cases h₃ : i = b + 1
    · subst h₃
      exact ⟨_, paired_symm _ p₄, paired_symm _ q₃⟩
    exact ⟨_, paired_symm _ (p₅ ⟨i, hi⟩ h₀ h₁ h₂ h₃), paired_symm _ (q₅ ⟨i, hi⟩ h₂ h₃ h₀ h₁)⟩

/-- `J_n` is nontrivial for `n ≥ 2`. -/
theorem nontrivial (hn : 2 ≤ n) : Nontrivial (Diagram n) :=
  ⟨⟨hook n 0 (by omega), 1, hook_ne_one _⟩⟩

end MonoidProduct.Jones.Diagram
