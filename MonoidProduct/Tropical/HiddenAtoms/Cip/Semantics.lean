import MonoidProduct.Tropical.HiddenAtoms.Cip.Defs

set_option linter.style.header false

/-!
# Hidden colored inversion: semantics

The order-free facts behind `hid:cip` of `square-root-products-and-optimization.tex`.

* Summaries: `good_summ_iff` (a summary is good exactly for a compatible
  interval), `summ_split` (summaries of adjacent whole-atom pieces combine),
  `summ_single`, `summ_empty`.
* Compatibility is inherited by whole-atom subintervals (`compat_mono`); one atom is
  compatible (`compat_single`); a compatible interval has no inversion
  (`not_inv_of_compat`).
* The radius end `rad b x s` is the largest boundary `e ≤ b` with `[s, e)`
  compatible (`rad_spec`, `le_rad`); when `rad < b` the next atom breaks
  compatibility (`not_compat_rad`); a smaller right end clips it (`rad_cap`); it is
  nondecreasing in `s` (`rad_mono`).
* The band end `bandL a v x` is the least boundary `w ≥ a` with `[w, v)`
  compatible (`bandL_spec`, `bandL_le`); when `a < bandL` the previous atom breaks
  compatibility (`not_compat_bandL`).
* The guards (`right_guard_cases`, `left_guard_cases`) and the band outcome: a
  terminal outcome is the answer (`classify_term`); an erasure names a band
  containing the atom (`classify_erase`), its left guard is blue above a red value
  of the band (`left_guard_blue`), and the exact erasure identity
  `cip u = cip (a, w) || cip (v, b)` holds (`cip_split`, `hid:erasureidentity`).
* `cip_congr`: the target is a function of the located atoms of the ticks.
-/

namespace MonoidProduct.HiddenAtoms.Cip

open Finset MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.HiddenAtoms.NeighborOr (State valid rank subStarts qLen pivot mem_subStarts)
open MonoidProduct.ColoredInversion (CRecord)

variable {X P : Type} {A : Partition X P} {rec : ℕ × ℕ × P → CRecord ℝ} {x : X}

/-! ## Whole-atom intervals and records -/

private theorem subStarts_sub {p q p' q' : ℕ} (hp : p ≤ p') (hq : q' ≤ q) :
    subStarts A x (p', q') ⊆ subStarts A x (p, q) := fun s hs => by
  obtain ⟨h0, h1, h2⟩ := mem_subStarts.1 hs
  exact mem_subStarts.2 ⟨h0, hp.trans h1, h2.trans_le hq⟩

private theorem subStarts_union {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) :
    subStarts A x (p, r) = subStarts A x (p, q) ∪ subStarts A x (q, r) := by
  ext s
  simp only [mem_union, mem_subStarts]
  constructor
  · rintro ⟨hs, h1, h2⟩
    rcases lt_or_ge s q with h | h
    · exact Or.inl ⟨hs, h1, h⟩
    · exact Or.inr ⟨hs, h, h2⟩
  · rintro (⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩)
    · exact ⟨hs, h1, h2.trans_le hqr⟩
    · exact ⟨hs, hpq.trans h1, h2⟩

private theorem subStarts_single {s : ℕ} (hs : s ∈ A.bd x) (hsh : s < A.hi) :
    subStarts A x (s, A.stop x s) = {s} := by
  ext b
  simp only [mem_subStarts, mem_singleton]
  constructor
  · rintro ⟨⟨hb, -⟩, h1, h2⟩
    by_contra hne
    exact not_mem_of_lt_of_lt (p := s) hb (by rw [start_of_mem hs]; omega) h2
  · rintro rfl
    exact ⟨⟨hs, hsh⟩, le_rfl, lt_stop hsh⟩

private theorem not_mem_subStarts_self {p s : ℕ} : s ∉ subStarts A x (p, p) := fun hs => by
  obtain ⟨-, h1, h2⟩ := mem_subStarts.1 hs
  exact absurd h1 (not_le.2 h2)

private theorem red_ne_blue {r : CRecord ℝ} {α β : ℝ} (h1 : r = .red α) (h2 : r = .blue β) :
    False := by
  rw [h1] at h2
  cases h2

private theorem negRed_eq {r : CRecord ℝ} {a : ℝ} (h : negRed r = (a : Trop)) :
    r = .red (-a) := by
  cases r with
  | idle => exact absurd h WithBot.bot_ne_coe
  | red α => rw [← WithBot.coe_eq_coe.1 h, neg_neg]
  | blue β => exact absurd h WithBot.bot_ne_coe

private theorem blueVal_eq {r : CRecord ℝ} {b : ℝ} (h : blueVal r = (b : Trop)) :
    r = .blue b := by
  cases r with
  | idle => exact absurd h WithBot.bot_ne_coe
  | red α => exact absurd h WithBot.bot_ne_coe
  | blue β => rw [WithBot.coe_eq_coe.1 h]

private theorem exists_coe_of_le {t : Trop} {a : ℝ} (h : (a : Trop) ≤ t) :
    ∃ c : ℝ, t = c ∧ a ≤ c := by
  induction t using WithBot.recBotCoe with
  | bot => exact absurd h (not_le.2 (WithBot.bot_lt_coe a))
  | coe c => exact ⟨c, rfl, WithBot.coe_le_coe.1 h⟩

private theorem exists_of_sup_eq_coe {S : Finset ℕ} {f : ℕ → Trop} {a : ℝ}
    (h : S.sup f = (a : Trop)) : ∃ s ∈ S, f s = (a : Trop) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sup_empty] at h
    exact absurd h WithBot.bot_ne_coe
  · obtain ⟨s, hs, hfs⟩ := Finset.exists_mem_eq_sup S hne f
    exact ⟨s, hs, hfs.symm.trans h⟩

private theorem le_summ_fst {p q t : ℕ} (ht : t ∈ subStarts A x (p, q)) {α : ℝ}
    (h : rec (A.locate x t) = .red α) : ((-α : ℝ) : Trop) ≤ (summ A rec x p q).1 := by
  have h' : negRed (rec (A.locate x t)) ≤ (summ A rec x p q).1 :=
    Finset.le_sup (f := fun s => negRed (rec (A.locate x s))) ht
  rw [h] at h'
  exact h'

private theorem le_summ_snd {p q t : ℕ} (ht : t ∈ subStarts A x (p, q)) {β : ℝ}
    (h : rec (A.locate x t) = .blue β) : (β : Trop) ≤ (summ A rec x p q).2 := by
  have h' : blueVal (rec (A.locate x t)) ≤ (summ A rec x p q).2 :=
    Finset.le_sup (f := fun s => blueVal (rec (A.locate x s))) ht
  rw [h] at h'
  exact h'

/-! ## Summaries -/

theorem summ_empty (p : ℕ) : summ A rec x p p = (⊥, ⊥) := by
  simp only [summ, Chan.maxG, Prod.mk.injEq, Finset.sup_eq_bot_iff]
  exact ⟨fun _ hs => absurd hs not_mem_subStarts_self,
    fun _ hs => absurd hs not_mem_subStarts_self⟩

theorem good_summ_iff (p q : ℕ) :
    Good (summ A rec x p q) ↔ Compat A rec x p q := by
  constructor
  · intro hg t ht t' ht' α β h1 h2
    obtain ⟨c, hc, hαc⟩ := exists_coe_of_le (le_summ_fst ht h1)
    obtain ⟨d, hd, hβd⟩ := exists_coe_of_le (le_summ_snd ht' h2)
    have := hg c d hc hd
    linarith
  · intro hc a b ha hb
    simp only [summ, Chan.maxG] at ha hb
    obtain ⟨t, ht, hta⟩ := exists_of_sup_eq_coe ha
    obtain ⟨t', ht', htb⟩ := exists_of_sup_eq_coe hb
    have := hc t ht t' ht' (-a) b (negRed_eq hta) (blueVal_eq htb)
    linarith

theorem summ_split {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) :
    summ A rec x p r = comb (summ A rec x p q) (summ A rec x q r) := by
  simp only [summ, comb, Chan.maxG, subStarts_union hpq hqr, Finset.sup_union]

theorem summ_single {s : ℕ} (hs : s ∈ A.bd x) (hsh : s < A.hi) :
    summ A rec x s (A.stop x s) = single rec (A.locate x s) := by
  simp only [summ, single, Chan.maxG, subStarts_single hs hsh, Finset.sup_singleton]

/-! ## Compatibility and inversions -/

theorem compat_mono {p q p' q' : ℕ} (h : Compat A rec x p q) (hp : p ≤ p') (hq : q' ≤ q) :
    Compat A rec x p' q' := fun s hs s' hs' α β h1 h2 =>
  h s (subStarts_sub hp hq hs) s' (subStarts_sub hp hq hs') α β h1 h2

theorem compat_empty (p : ℕ) : Compat A rec x p p := fun _ hs =>
  absurd hs not_mem_subStarts_self

theorem compat_single {s : ℕ} (hs : s ∈ A.bd x) (hsh : s < A.hi) :
    Compat A rec x s (A.stop x s) := by
  intro t ht t' ht' α β h1 h2
  rw [subStarts_single hs hsh, mem_singleton] at ht ht'
  rw [ht] at h1
  rw [ht'] at h2
  exact (red_ne_blue h1 h2).elim

theorem not_inv_of_compat {p q : ℕ} (h : Compat A rec x p q) : ¬ Inv A rec x p q := by
  rintro ⟨s, hs, s', hs', -, α, β, h1, h2, hlt⟩
  exact absurd (h s hs s' hs' α β h1 h2) (not_le.2 hlt)

theorem inv_mono {p q p' q' : ℕ} (h : Inv A rec x p q) (hp : p' ≤ p) (hq : q ≤ q') :
    Inv A rec x p' q' := by
  obtain ⟨s, hs, s', hs', hss', hrest⟩ := h
  exact ⟨s, subStarts_sub hp hq hs, s', subStarts_sub hp hq hs', hss', hrest⟩

/-! ## Radii -/

theorem rad_spec {s b : ℕ} (hs : s ∈ A.bd x) (hb : b ∈ A.bd x) (hsb : s < b) :
    s < rad A rec b x s ∧ rad A rec b x s ≤ b ∧ rad A rec b x s ∈ A.bd x ∧
      Compat A rec x s (rad A rec b x s) := by
  classical
  have hsh : s < A.hi := hsb.trans_le (le_hi_of_mem hb)
  obtain ⟨e, he, heq⟩ := exists_mem_eq_sup
    ((A.bd x).filter fun e => s < e ∧ e ≤ b ∧ Compat A rec x s e)
    ⟨A.stop x s, mem_filter.2 ⟨(stop_mem hsh).1, lt_stop hsh, stop_le hb hsb,
      compat_single hs hsh⟩⟩ id
  have hr : rad A rec b x s = e := heq
  obtain ⟨he0, he1, he2, he3⟩ := mem_filter.1 he
  rw [hr]
  exact ⟨he1, he2, he0, he3⟩

theorem le_rad {s b e : ℕ} (he : e ∈ A.bd x) (hse : s < e) (heb : e ≤ b)
    (hc : Compat A rec x s e) : e ≤ rad A rec b x s := by
  classical
  exact le_sup (f := id) (mem_filter.2 ⟨he, hse, heb, hc⟩)

theorem stop_le_rad {s b : ℕ} (hs : s ∈ A.bd x) (hb : b ∈ A.bd x) (hsb : s < b) :
    A.stop x s ≤ rad A rec b x s := by
  have hsh : s < A.hi := hsb.trans_le (le_hi_of_mem hb)
  exact le_rad (stop_mem hsh).1 (lt_stop hsh) (stop_le hb hsb) (compat_single hs hsh)

theorem not_compat_rad {s b : ℕ} (hs : s ∈ A.bd x) (hb : b ∈ A.bd x) (hsb : s < b)
    (hlt : rad A rec b x s < b) : ¬ Compat A rec x s (A.stop x (rad A rec b x s)) := by
  intro hc
  obtain ⟨hsr, -, -, -⟩ := rad_spec (rec := rec) hs hb hsb
  have hrh := hlt.trans_le (le_hi_of_mem hb)
  exact absurd (le_rad (stop_mem hrh).1 (hsr.trans (lt_stop hrh)) (stop_le hb hlt) hc)
    (not_le.2 (lt_stop hrh))

theorem rad_cap {s w b : ℕ} (hs : s ∈ A.bd x) (hw : w ∈ A.bd x) (hb : b ∈ A.bd x) (hsw : s < w)
    (hwb : w ≤ b) : rad A rec w x s = min (rad A rec b x s) w := by
  obtain ⟨hb1, -, hb3, hb4⟩ := rad_spec (rec := rec) hs hb (hsw.trans_le hwb)
  obtain ⟨hw1, hw2, hw3, hw4⟩ := rad_spec (rec := rec) hs hw hsw
  rcases le_total (rad A rec b x s) w with h | h
  · rw [min_eq_left h]
    exact le_antisymm (le_rad hw3 hw1 (hw2.trans hwb) hw4) (le_rad hb3 hb1 h hb4)
  · rw [min_eq_right h]
    exact le_antisymm hw2 (le_rad hw hsw le_rfl (compat_mono hb4 le_rfl h))

theorem rad_mono {s s' b : ℕ} (hs : s ∈ A.bd x) (hs' : s' ∈ A.bd x) (hb : b ∈ A.bd x)
    (hss' : s ≤ s') (hs'b : s' < b) : rad A rec b x s ≤ rad A rec b x s' := by
  obtain ⟨-, h2, h3, h4⟩ := rad_spec (rec := rec) hs hb (hss'.trans_lt hs'b)
  obtain ⟨h1', -, -, -⟩ := rad_spec (rec := rec) hs' hb hs'b
  rcases le_or_gt (rad A rec b x s) s' with h | h
  · exact h.trans h1'.le
  · exact le_rad h3 h h2 (compat_mono h4 hss' le_rfl)

/-! ## Bands -/

theorem bandL_spec {a v : ℕ} (hv : v ∈ A.bd x) (hav : a ≤ v) :
    a ≤ bandL A rec a v x ∧ bandL A rec a v x ≤ v ∧ bandL A rec a v x ∈ A.bd x ∧
      Compat A rec x (bandL A rec a v x) v := by
  classical
  have hm : bandL A rec a v x ∈
      insert v ((A.bd x).filter fun w => a ≤ w ∧ w < v ∧ Compat A rec x w v) :=
    min'_mem _ _
  rcases mem_insert.1 hm with h | h
  · rw [h]
    exact ⟨hav, le_rfl, hv, compat_empty v⟩
  · obtain ⟨h0, h1, h2, h3⟩ := mem_filter.1 h
    exact ⟨h1, h2.le, h0, h3⟩

theorem bandL_le {a v w : ℕ} (hw : w ∈ A.bd x) (haw : a ≤ w) (hwv : w ≤ v)
    (hc : Compat A rec x w v) : bandL A rec a v x ≤ w := by
  classical
  rcases hwv.lt_or_eq with h | h
  · exact min'_le _ _ (mem_insert_of_mem (mem_filter.2 ⟨hw, haw, h, hc⟩))
  · subst h
    exact min'_le _ _ (mem_insert_self _ _)

/-- The atom ending at a boundary `w` above a boundary `a`: it starts at
`start (w - 1) ≥ a`, ends at `w`, and every boundary below `w` is at most its start. -/
private theorem lguard {a w : ℕ} (ha : a ∈ A.bd x) (hw : w ∈ A.bd x) (haw : a < w) :
    A.start x (w - 1) ∈ A.bd x ∧ A.start x (w - 1) < A.hi ∧ a ≤ A.start x (w - 1) ∧
      A.start x (w - 1) < w ∧ A.stop x (A.start x (w - 1)) = w ∧
      A.locate x (A.start x (w - 1)) = A.locate x (w - 1) ∧
      ∀ t ∈ A.bd x, t < w → t ≤ A.start x (w - 1) := by
  have hlo : A.lo ≤ w - 1 := by have := lo_le_of_mem ha; omega
  have hwh : w - 1 < A.hi := by have := le_hi_of_mem hw; omega
  have hgw : A.start x (w - 1) < w := by
    have := start_le_self (A := A) (x := x) (p := w - 1); omega
  refine ⟨start_mem hlo, hgw.trans_le (le_hi_of_mem hw), le_start ha (by omega), hgw, ?_,
    NeighborOr.locate_start' hlo hwh, fun t ht htw => le_start ht (by omega)⟩
  rw [stop_start hwh]
  exact stop_eq_of hw (by omega) fun c _ hc => by omega

theorem not_compat_bandL {a v : ℕ} (ha : a ∈ A.bd x) (hv : v ∈ A.bd x) (hav : a ≤ v)
    (hlt : a < bandL A rec a v x) :
    ¬ Compat A rec x (A.start x (bandL A rec a v x - 1)) v := by
  intro hc
  obtain ⟨-, hwv, hwb, -⟩ := bandL_spec (rec := rec) hv hav
  obtain ⟨hgb, -, hag, hgw, -, -, -⟩ := lguard ha hwb hlt
  exact absurd (bandL_le hgb hag (hgw.le.trans hwv) hc) (not_le.2 hgw)

/-! ## Guards -/

/-- **The right guard**: when `v = rad b x s < b`, the atom starting at `v` is blue
above a red value of `[s, v)` (an inversion), or red below a blue value of
`[s, v)`. -/
theorem right_guard_cases {s b : ℕ} (hs : s ∈ A.bd x) (hb : b ∈ A.bd x) (hsb : s < b)
    (hlt : rad A rec b x s < b) :
    (∃ s' ∈ subStarts A x (s, rad A rec b x s), ∃ α β : ℝ, rec (A.locate x s') = .red α ∧
      rec (A.locate x (rad A rec b x s)) = .blue β ∧ α < β) ∨
    (∃ α : ℝ, rec (A.locate x (rad A rec b x s)) = .red α ∧
      ∃ s' ∈ subStarts A x (s, rad A rec b x s), ∃ β : ℝ, rec (A.locate x s') = .blue β ∧
        α < β) := by
  obtain ⟨hsg, -, hgb, hgc⟩ := rad_spec (rec := rec) hs hb hsb
  have hgh : rad A rec b x s < A.hi := hlt.trans_le (le_hi_of_mem hb)
  have hsplit : subStarts A x (s, A.stop x (rad A rec b x s)) =
      subStarts A x (s, rad A rec b x s) ∪ {rad A rec b x s} := by
    rw [subStarts_union hsg.le (lt_stop hgh).le, subStarts_single hgb hgh]
  by_contra hno
  refine not_compat_rad hs hb hsb hlt fun t ht t' ht' α β h1 h2 => ?_
  by_contra hlt'
  have hαβ : α < β := not_le.1 hlt'
  rw [hsplit, mem_union, mem_singleton] at ht ht'
  rcases ht with ht | rfl <;> rcases ht' with ht' | rfl
  · exact hlt' (hgc t ht t' ht' α β h1 h2)
  · exact hno (Or.inl ⟨t, ht, α, β, h1, h2, hαβ⟩)
  · exact hno (Or.inr ⟨α, h1, t', ht', β, h2, hαβ⟩)
  · exact red_ne_blue h1 h2

/-- **The left guard**: when `a < w = bandL a v x`, the atom ending at `w` is red
below a blue value of `[w, v)` (an inversion), or blue above a red value of
`[w, v)`. -/
theorem left_guard_cases {a v : ℕ} (ha : a ∈ A.bd x) (hv : v ∈ A.bd x) (hav : a ≤ v)
    (hlt : a < bandL A rec a v x) :
    (∃ α : ℝ, rec (A.locate x (A.start x (bandL A rec a v x - 1))) = .red α ∧
      ∃ s' ∈ subStarts A x (bandL A rec a v x, v), ∃ β : ℝ, rec (A.locate x s') = .blue β ∧
        α < β) ∨
    (∃ β : ℝ, rec (A.locate x (A.start x (bandL A rec a v x - 1))) = .blue β ∧
      ∃ s' ∈ subStarts A x (bandL A rec a v x, v), ∃ α : ℝ, rec (A.locate x s') = .red α ∧
        α < β) := by
  obtain ⟨-, hwv, hwb, hwc⟩ := bandL_spec (rec := rec) hv hav
  obtain ⟨hgb, hgh, -, hgw, hstop, -, -⟩ := lguard ha hwb hlt
  have hone : subStarts A x (A.start x (bandL A rec a v x - 1), bandL A rec a v x) =
      {A.start x (bandL A rec a v x - 1)} := by
    have h := subStarts_single (x := x) hgb hgh
    rwa [hstop] at h
  have hsplit : subStarts A x (A.start x (bandL A rec a v x - 1), v) =
      {A.start x (bandL A rec a v x - 1)} ∪ subStarts A x (bandL A rec a v x, v) := by
    rw [subStarts_union hgw.le hwv, hone]
  by_contra hno
  refine not_compat_bandL ha hv hav hlt fun t ht t' ht' α β h1 h2 => ?_
  by_contra hlt'
  have hαβ : α < β := not_le.1 hlt'
  rw [hsplit, mem_union, mem_singleton] at ht ht'
  rcases ht with rfl | ht <;> rcases ht' with rfl | ht'
  · exact red_ne_blue h1 h2
  · exact hno (Or.inl ⟨α, h1, t', ht', β, h2, hαβ⟩)
  · exact hno (Or.inr ⟨β, h2, t, ht, α, h1, hαβ⟩)
  · exact hlt' (hwc t ht t' ht' α β h1 h2)

/-! ## The band outcome -/

private theorem classify_term_cases {u : State} {s : ℕ} {b : Bool}
    (h : classify A rec u x s = .term b) :
    (b = true ∧ rad A rec u.2 x s < u.2 ∧
        isBlue (rec (A.locate x (rad A rec u.2 x s))) = true) ∨
      (b = true ∧ u.1 < bandL A rec u.1 (rad A rec u.2 x s) x ∧
        isRed (rec (A.locate x (bandL A rec u.1 (rad A rec u.2 x s) x - 1))) = true) ∨
      (b = false ∧ u.1 = bandL A rec u.1 (rad A rec u.2 x s) x ∧ rad A rec u.2 x s = u.2) := by
  unfold classify classifyOf rout lout at h
  generalize rad A rec u.2 x s = v at h ⊢
  generalize bandL A rec u.1 v x = w at h ⊢
  by_cases h1 : v < u.2 <;> by_cases h2 : u.1 < w <;>
    simp only [h1, h2, ↓reduceIte, true_and, false_and] at h ⊢ <;>
    split_ifs at h <;> simp_all

private theorem classify_erase_cases {u : State} {s w v : ℕ}
    (h : classify A rec u x s = .erase w v) :
    v = rad A rec u.2 x s ∧ w = bandL A rec u.1 v x ∧
      ¬ (v < u.2 ∧ isBlue (rec (A.locate x v)) = true) ∧
      ¬ (u.1 < w ∧ isRed (rec (A.locate x (w - 1))) = true) ∧ ¬ (u.1 = w ∧ v = u.2) := by
  unfold classify classifyOf rout lout at h
  generalize hv : rad A rec u.2 x s = v' at h ⊢
  generalize hw : bandL A rec u.1 v' x = w' at h ⊢
  by_cases h1 : v' < u.2 <;> by_cases h2 : u.1 < w' <;>
    simp only [h1, h2, ↓reduceIte] at h <;> split_ifs at h <;> simp_all

/-- **A terminal outcome is the answer.** -/
theorem classify_term {u : State} (hu : valid A u x) {s : ℕ} (hs : s ∈ subStarts A x u)
    {b : Bool} (h : classify A rec u x s = .term b) : cip A rec u x = b := by
  obtain ⟨⟨hsb, -⟩, hs1, hs2⟩ := mem_subStarts.1 hs
  obtain ⟨hsv, hvu, hvb, -⟩ := rad_spec (rec := rec) hsb hu.2.2 hs2
  have hav : u.1 ≤ rad A rec u.2 x s := hs1.trans hsv.le
  rcases classify_term_cases h with ⟨rfl, hlt, hblue⟩ | ⟨rfl, hlt, hred⟩ | ⟨rfl, h1, h2⟩
  · simp only [cip, decide_eq_true_eq]
    rcases right_guard_cases hsb hu.2.2 hs2 hlt with ⟨t, ht, α, β, h1, h2, hαβ⟩ | ⟨α, h1, -⟩
    · obtain ⟨ht0, ht1, ht2⟩ := mem_subStarts.1 ht
      exact ⟨t, mem_subStarts.2 ⟨ht0, hs1.trans ht1, ht2.trans hlt⟩, rad A rec u.2 x s,
        mem_subStarts.2 ⟨⟨hvb, hlt.trans_le (le_hi_of_mem hu.2.2)⟩, hav, hlt⟩, ht2,
        α, β, h1, h2, hαβ⟩
    · rw [h1] at hblue
      exact absurd hblue Bool.false_ne_true
  · simp only [cip, decide_eq_true_eq]
    obtain ⟨-, hwv, hwb, -⟩ := bandL_spec (rec := rec) hvb hav
    obtain ⟨hgb, hgh, hug, hgw, -, hgl, -⟩ := lguard hu.2.1 hwb hlt
    rcases left_guard_cases hu.2.1 hvb hav hlt with ⟨α, h1, t, ht, β, h2, hαβ⟩ | ⟨β, h1, -⟩
    · obtain ⟨ht0, ht1, ht2⟩ := mem_subStarts.1 ht
      exact ⟨_, mem_subStarts.2 ⟨⟨hgb, hgh⟩, hug, hgw.trans_le (hwv.trans hvu)⟩, t,
        mem_subStarts.2 ⟨ht0, hug.trans (hgw.le.trans ht1), ht2.trans_le hvu⟩,
        hgw.trans_le ht1, α, β, h1, h2, hαβ⟩
    · rw [← hgl, h1] at hred
      exact absurd hred Bool.false_ne_true
  · simp only [cip, decide_eq_false_iff_not]
    obtain ⟨-, -, -, hwc⟩ := bandL_spec (rec := rec) hvb hav
    exact not_inv_of_compat (compat_mono hwc h1.ge h2.ge)

/-- **An erasure names a guarded band containing the atom.** -/
theorem classify_erase {u : State} (hu : valid A u x) {s : ℕ} (hs : s ∈ subStarts A x u)
    {w v : ℕ} (h : classify A rec u x s = .erase w v) :
    v = rad A rec u.2 x s ∧ w = bandL A rec u.1 v x ∧ u.1 ≤ w ∧ w ≤ s ∧ A.stop x s ≤ v ∧
      v ≤ u.2 ∧ w ∈ A.bd x ∧ v ∈ A.bd x ∧ (u.1 < w ∨ v < u.2) ∧ Compat A rec x w v := by
  obtain ⟨hv, hw, -, -, hnt⟩ := classify_erase_cases h
  obtain ⟨⟨hsb, -⟩, hs1, hs2⟩ := mem_subStarts.1 hs
  obtain ⟨hsv, hvu, hvb, hvc⟩ := rad_spec (rec := rec) hsb hu.2.2 hs2
  subst hv hw
  obtain ⟨huw, -, hwb, hwc⟩ := bandL_spec (rec := rec) hvb (hs1.trans hsv.le)
  refine ⟨rfl, rfl, huw, bandL_le hsb hs1 hsv.le hvc, stop_le_rad hsb hu.2.2 hs2, hvu, hwb,
    hvb, ?_, hwc⟩
  omega

/-- **The left guard of an erased band** is blue above a red value of the band. -/
theorem left_guard_blue {u : State} (hu : valid A u x) {s : ℕ} (hs : s ∈ subStarts A x u)
    {w v : ℕ} (h : classify A rec u x s = .erase w v) (hw : u.1 < w) :
    ∃ β : ℝ, rec (A.locate x (A.start x (w - 1))) = .blue β ∧
      ∃ s' ∈ subStarts A x (w, v), ∃ α : ℝ, rec (A.locate x s') = .red α ∧ α < β := by
  obtain ⟨hv, hw', -, hnr, -⟩ := classify_erase_cases h
  obtain ⟨⟨hsb, -⟩, hs1, hs2⟩ := mem_subStarts.1 hs
  obtain ⟨hsv, -, hvb, -⟩ := rad_spec (rec := rec) hsb hu.2.2 hs2
  subst hv hw'
  obtain ⟨-, -, hwb, -⟩ := bandL_spec (rec := rec) hvb (hs1.trans hsv.le)
  obtain ⟨-, -, -, -, -, hgl, -⟩ := lguard hu.2.1 hwb hw
  rcases left_guard_cases hu.2.1 hvb (hs1.trans hsv.le) hw with ⟨α, h1, -⟩ | h'
  · exact absurd ⟨hw, by rw [← hgl, h1]; rfl⟩ hnr
  · exact h'

/-- **The right guard of an erased band** is red below a blue value of the band. -/
theorem right_guard_red {u : State} (hu : valid A u x) {s : ℕ} (hs : s ∈ subStarts A x u)
    {w v : ℕ} (h : classify A rec u x s = .erase w v) (hv : v < u.2) :
    ∃ α : ℝ, rec (A.locate x v) = .red α ∧
      ∃ s' ∈ subStarts A x (w, v), ∃ β : ℝ, rec (A.locate x s') = .blue β ∧ α < β := by
  obtain ⟨-, -, -, hws, -, -, -, -, -, -⟩ := classify_erase hu hs h
  obtain ⟨hv', -, hnb, -, -⟩ := classify_erase_cases h
  obtain ⟨⟨hsb, -⟩, -, hs2⟩ := mem_subStarts.1 hs
  subst hv'
  rcases right_guard_cases hsb hu.2.2 hs2 hv with ⟨-, -, -, β, -, h2, -⟩ |
    ⟨α, h1, t, ht, β, h2, hαβ⟩
  · exact absurd ⟨hv, by rw [h2]; rfl⟩ hnb
  · exact ⟨α, h1, t, subStarts_sub hws le_rfl ht, β, h2, hαβ⟩

/-- **The exact erasure identity** (`hid:erasureidentity`). -/
theorem cip_split {u : State} (hu : valid A u x) {s : ℕ} (hs : s ∈ subStarts A x u)
    {w v : ℕ} (h : classify A rec u x s = .erase w v) :
    cip A rec u x = (cip A rec (u.1, w) x || cip A rec (v, u.2) x) := by
  obtain ⟨-, -, huw, hws, hsv, hvu, hwb, hvb, -, hc⟩ := classify_erase hu hs h
  obtain ⟨⟨-, hsh⟩, -, -⟩ := mem_subStarts.1 hs
  have hwv : w ≤ v := hws.trans ((lt_stop hsh).le.trans hsv)
  rw [Bool.eq_iff_iff, Bool.or_eq_true]
  simp only [cip, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, t', ht', htt, α, β, h1, h2, hαβ⟩
    by_contra hno
    rw [not_or] at hno
    obtain ⟨hL, hR⟩ := hno
    obtain ⟨⟨htb, hth⟩, ht1, ht2⟩ := mem_subStarts.1 ht
    obtain ⟨⟨htb', hth'⟩, ht1', ht2'⟩ := mem_subStarts.1 ht'
    dsimp only at ht1 ht2 ht1' ht2'
    have hS : ∀ {r : ℕ}, r ∈ A.bd x → r < A.hi → w ≤ r → r < v → r ∈ subStarts A x (w, v) :=
      fun hr hrh h1 h2 => mem_subStarts.2 ⟨⟨hr, hrh⟩, h1, h2⟩
    -- A red atom left of the band sits below the blue left guard.
    have hLf : t < w → ∃ βL α0 : ℝ, ∃ s0 ∈ subStarts A x (w, v),
        rec (A.locate x s0) = .red α0 ∧ α0 < βL ∧ βL ≤ α := by
      intro htw
      obtain ⟨βL, hgL, s0, hs0, α0, hs0r, hlt⟩ := left_guard_blue hu hs h (by omega)
      obtain ⟨hgb, hgh, hug, hgw, -, -, hle⟩ := lguard hu.2.1 hwb (by omega : u.1 < w)
      have htg : t < A.start x (w - 1) := by
        rcases (hle t htb htw).lt_or_eq with h' | h'
        · exact h'
        · rw [h'] at h1
          exact (red_ne_blue h1 hgL).elim
      refine ⟨βL, α0, s0, hs0, hs0r, hlt, not_lt.1 fun hlt' =>
        hL ⟨t, ?_, _, ?_, htg, α, βL, h1, hgL, hlt'⟩⟩
      · exact mem_subStarts.2 ⟨⟨htb, hth⟩, ht1, htw⟩
      · exact mem_subStarts.2 ⟨⟨hgb, hgh⟩, hug, hgw⟩
    -- A blue atom right of the band sits above the red right guard.
    have hRf : v ≤ t' → ∃ αR β0 : ℝ, ∃ s1 ∈ subStarts A x (w, v),
        rec (A.locate x s1) = .blue β0 ∧ αR < β0 ∧ β ≤ αR := by
      intro hvt
      obtain ⟨αR, hvR, s1, hs1, β0, hs1b, hlt⟩ := right_guard_red hu hs h (by omega)
      have hvt' : v < t' := by
        rcases hvt.lt_or_eq with h' | h'
        · exact h'
        · rw [← h'] at h2
          exact (red_ne_blue hvR h2).elim
      refine ⟨αR, β0, s1, hs1, hs1b, hlt, not_lt.1 fun hlt' =>
        hR ⟨v, ?_, t', ?_, hvt', αR, β, hvR, h2, hlt'⟩⟩
      · exact mem_subStarts.2 ⟨⟨hvb, by omega⟩, le_rfl, by omega⟩
      · exact mem_subStarts.2 ⟨⟨htb', hth'⟩, hvt, ht2'⟩
    rcases lt_or_ge t w with htw | htw <;> rcases lt_or_ge t' v with htv | htv
    · rcases lt_or_ge t' w with htw' | htw'
      · exact hL ⟨t, mem_subStarts.2 ⟨⟨htb, hth⟩, ht1, htw⟩, t',
          mem_subStarts.2 ⟨⟨htb', hth'⟩, by omega, htw'⟩, htt, α, β, h1, h2, hαβ⟩
      · obtain ⟨βL, α0, s0, hs0, hs0r, hlt, hle⟩ := hLf htw
        have := hc s0 hs0 t' (hS htb' hth' htw' htv) α0 β hs0r h2
        linarith
    · obtain ⟨βL, α0, s0, hs0, hs0r, hlt, hle⟩ := hLf htw
      obtain ⟨αR, β0, s1, hs1, hs1b, hlt', hle'⟩ := hRf htv
      have := hc s0 hs0 s1 hs1 α0 β0 hs0r hs1b
      linarith
    · have := hc t (hS htb hth htw (by omega)) t' (hS htb' hth' (by omega) htv) α β h1 h2
      linarith
    · rcases lt_or_ge t v with htv' | htv'
      · obtain ⟨αR, β0, s1, hs1, hs1b, hlt', hle'⟩ := hRf htv
        have := hc t (hS htb hth htw htv') s1 hs1 α β0 h1 hs1b
        linarith
      · exact hR ⟨t, mem_subStarts.2 ⟨⟨htb, hth⟩, htv', ht2⟩, t',
          mem_subStarts.2 ⟨⟨htb', hth'⟩, by omega, ht2'⟩, htt, α, β, h1, h2, hαβ⟩
  · rintro (h' | h')
    · exact inv_mono h' le_rfl (hwv.trans hvu)
    · exact inv_mono h' (huw.trans hwv) le_rfl

/-- **The target is a function of the located atoms of the ticks of the subhost.** -/
theorem cip_congr {u : State} {y : X} (hx : valid A u x) (hy : valid A u y)
    (h : ∀ p, u.1 ≤ p → p < u.2 → A.locate x p = A.locate y p) :
    cip A rec u x = cip A rec u y := by
  have hmem : ∀ {x y : X}, (∀ p, u.1 ≤ p → p < u.2 → A.locate x p = A.locate y p) →
      ∀ s ∈ subStarts A x (u.1, u.2),
        s ∈ subStarts A y (u.1, u.2) ∧ A.locate y s = A.locate x s := by
    intro x y h s hs
    obtain ⟨⟨hsb, hsh⟩, hs1, hs2⟩ := mem_subStarts.1 hs
    have hl := h s hs1 hs2
    have hstart : A.start y s = s := by
      have h' : A.start x s = A.start y s := congrArg Prod.fst hl
      rw [← h', start_of_mem hsb]
    have hsb' : s ∈ A.bd y := hstart ▸ start_mem (lo_le_of_mem hsb)
    exact ⟨mem_subStarts.2 ⟨⟨hsb', hsh⟩, hs1, hs2⟩, hl.symm⟩
  have key : ∀ {x y : X}, valid A u x → valid A u y →
      (∀ p, u.1 ≤ p → p < u.2 → A.locate x p = A.locate y p) →
      Inv A rec x u.1 u.2 → Inv A rec y u.1 u.2 := by
    rintro x y - - h ⟨s, hs, s', hs', hss', α, β, h1, h2, hαβ⟩
    obtain ⟨hs0, hl⟩ := hmem h s hs
    obtain ⟨hs0', hl'⟩ := hmem h s' hs'
    exact ⟨s, hs0, s', hs0', hss', α, β, by rw [hl]; exact h1, by rw [hl']; exact h2, hαβ⟩
  rw [Bool.eq_iff_iff]
  simp only [cip, decide_eq_true_eq]
  exact ⟨key hx hy h, key hy hx fun p h1 h2 => (h p h1 h2).symm⟩

end MonoidProduct.HiddenAtoms.Cip
