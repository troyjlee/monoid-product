/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.EventHierarchy
import MonoidProduct.Dyck.FixedHeight.CarrierThinning

/-!
# Outgoing volumes of event families

Source: `jones.tex`, `lem:volumes`.  For a closed physical interval `J = [A, B]` and an event
family, the outgoing span of a member `e` is `d_J(e) = en(succ e) - st(e)`, using the successor's
*end*, or `B - st(e)` for the last member.  The level volume `V(J, E)` sums the spans of the
members with eligible starts, and `U_t = ∑_{q < t} V_q`.

The successor's end is written as a minimum (`outEnd`): the least end of a later member, capped
by `B`.  In a strictly ordered family inside `[A, B]` it is exactly the successor's end
(`outEnd_of_consecutive`), and `B` for the last member (`outEnd_of_last`).

* `levelVolume_le`, `volume_le`: `V_q ≤ (q + 1) (B - A)` when at most `q` members cross any cut,
  hence `2 U_t ≤ t (t + 1) (B - A)`.
* `outSpan_window_le`: an event's outgoing span never increases under interval restriction.
* `volume_children_le`: if eligible addresses are assigned to at most one of several restricted
  children, the children's volumes sum to at most the parent's, even when the children overlap.
* `volume_average`: after independent public thinning that keeps each eligible address with
  probability `1/D`, the expected volume is the volume divided by `D`.
-/

namespace MonoidProduct.Jones.Volumes

open Finset EventHierarchy MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning

/-- All members of `S` lie in the closed physical interval `[A, B]`. -/
def Within (S : Finset Hull) (A B : ℕ) : Prop := ∀ e ∈ S, A ≤ e.start ∧ e.finish ≤ B

/-- The members of `S` contained in `[A, B]`: a computable form of `EventHierarchy.restrict`. -/
def window (S : Finset Hull) (A B : ℕ) : Finset Hull :=
  S.filter fun e => A ≤ e.start ∧ e.finish ≤ B

theorem window_eq_restrict (S : Finset Hull) (A B : ℕ) : window S A B = restrict S A B := by
  ext e
  simp [window, EventHierarchy.restrict]

theorem within_window (S : Finset Hull) (A B : ℕ) : Within (window S A B) A B := by
  exact fun _ he => (mem_filter.mp he).2

theorem window_subset (S : Finset Hull) (A B : ℕ) : window S A B ⊆ S := by
  exact filter_subset _ _

/-- Restricting twice is restricting to the smaller interval. -/
theorem window_window {S : Finset Hull} {A B A' B' : ℕ} (hA : A ≤ A') (hB : B' ≤ B) :
    window (window S A B) A' B' = window S A' B' := by
  ext e
  simp only [window, mem_filter]
  constructor
  · rintro ⟨⟨he, -, -⟩, h₁, h₂⟩
    exact ⟨he, h₁, h₂⟩
  · rintro ⟨he, h₁, h₂⟩
    exact ⟨⟨he, hA.trans h₁, h₂.trans hB⟩, h₁, h₂⟩

/-- A family already inside `[A, B]` is unchanged by restriction to `[A, B]`. -/
theorem window_eq_self {S : Finset Hull} {A B : ℕ} (hW : Within S A B) : window S A B = S := by
  exact filter_true_of_mem hW

/-- The outgoing endpoint of `e`: the least end of a later member of `S` (one with a larger
start), or `B` if that is smaller or there is no later member. -/
def outEnd (S : Finset Hull) (B : ℕ) (e : Hull) : ℕ :=
  (S.filter fun g => e.start < g.start).fold min B Hull.finish

/-- The outgoing span `d_J(e)` of `e` in the family `S` of an interval with right end `B`. -/
def outSpan (S : Finset Hull) (B : ℕ) (e : Hull) : ℕ := outEnd S B e - e.start

/-- `V(J, E)`: the sum of the outgoing spans of the members with eligible starts. -/
def levelVolume (S : Finset Hull) (B : ℕ) (E : Finset ℕ) : ℕ :=
  ∑ e ∈ eligibleSources S E, outSpan S B e

/-- `U_t(J, E) = ∑_{q < t} V_q(J, E)` for the level families `lev q` restricted to `J = [A, B]`. -/
def volume (lev : ℕ → Finset Hull) (t A B : ℕ) (E : Finset ℕ) : ℕ :=
  ∑ q ∈ range t, levelVolume (window (lev q) A B) B E

/-- The contribution of one start address to `U_t(J, ·)`. -/
def addressVolume (lev : ℕ → Finset Hull) (t A B z : ℕ) : ℕ :=
  ∑ q ∈ range t, ∑ e ∈ (window (lev q) A B).filter (fun e => e.start = z),
    outSpan (window (lev q) A B) B e

/-! ### The outgoing endpoint -/

theorem outEnd_le (S : Finset Hull) (B : ℕ) (e : Hull) : outEnd S B e ≤ B := by
  exact (fold_min_le _).mpr (Or.inl le_rfl)

theorem outEnd_le_finish {S : Finset Hull} {B : ℕ} {e g : Hull} (hg : g ∈ S)
    (hlt : e.start < g.start) : outEnd S B e ≤ g.finish := by
  exact (fold_min_le _).mpr (Or.inr ⟨g, mem_filter.mpr ⟨hg, hlt⟩, le_rfl⟩)

/-- In a strictly ordered family, the outgoing endpoint is the successor's end. -/
theorem outEnd_of_consecutive {S : Finset Hull} {B : ℕ} {e f : Hull} (horder : StrictlyOrdered S)
    (hB : f.finish ≤ B) (h : Consecutive S e f) : outEnd S B e = f.finish := by
  obtain ⟨-, hf, hef, hleast⟩ := h
  refine le_antisymm (outEnd_le_finish hf hef) ((le_fold_min _).mpr ⟨hB, ?_⟩)
  intro g hg
  obtain ⟨hgS, hlt⟩ := mem_filter.mp hg
  rcases (hleast g hgS hlt).lt_or_eq with hfg | hfg
  · exact (horder.2 f hf g hgS hfg).le
  · rw [horder.1 f hf g hgS hfg]

/-- The last member's outgoing endpoint is the right end of the interval. -/
theorem outEnd_of_last {S : Finset Hull} {B : ℕ} {e : Hull} (h : ∀ g ∈ S, g.start ≤ e.start) :
    outEnd S B e = B := by
  refine le_antisymm (outEnd_le S B e) ((le_fold_min _).mpr ⟨le_rfl, ?_⟩)
  intro g hg
  obtain ⟨hgS, hlt⟩ := mem_filter.mp hg
  exact absurd (h g hgS) (not_le.mpr hlt)

/-- Outgoing spans of members with starts before `B` are positive. -/
theorem start_lt_outEnd {S : Finset Hull} {B : ℕ} {e : Hull} (horder : StrictlyOrdered S)
    (hvalid : ∀ g ∈ S, g.start ≤ g.finish) (he : e ∈ S) (heB : e.start < B) :
    e.start < outEnd S B e := by
  refine (lt_fold_min _).mpr ⟨heB, ?_⟩
  intro g hg
  obtain ⟨hgS, hlt⟩ := mem_filter.mp hg
  exact (hvalid e he).trans_lt (horder.2 e he g hgS hlt)

/-- **Restriction never increases an outgoing endpoint.**  If the old successor is lost, it ends
beyond the new right end, which then bounds the new endpoint. -/
theorem outEnd_window_le (S : Finset Hull) {A B A' B' : ℕ} (hA : A ≤ A') (hB : B' ≤ B) {e : Hull}
    (he : A' ≤ e.start) : outEnd (window S A' B') B' e ≤ outEnd (window S A B) B e := by
  refine (le_fold_min _).mpr ⟨(outEnd_le _ _ _).trans hB, ?_⟩
  intro g hg
  obtain ⟨hgS, hlt⟩ := mem_filter.mp hg
  by_cases hgB' : g.finish ≤ B'
  · have hg' : g ∈ window (window S A B) A' B' := mem_filter.mpr ⟨hgS, he.trans hlt.le, hgB'⟩
    rw [window_window hA hB] at hg'
    exact outEnd_le_finish hg' hlt
  · exact (outEnd_le _ _ _).trans (le_of_not_ge hgB')

/-- **Restriction never increases an outgoing span** (`lem:volumes`). -/
theorem outSpan_window_le (S : Finset Hull) {A B A' B' : ℕ} (hA : A ≤ A') (hB : B' ≤ B) {e : Hull}
    (he : A' ≤ e.start) : outSpan (window S A' B') B' e ≤ outSpan (window S A B) B e := by
  exact Nat.sub_le_sub_right (outEnd_window_le S hA hB he) _

/-! ### The linear bound -/

/-- A subfamily of a strictly ordered family is strictly ordered. -/
private theorem strictlyOrdered_mono {S T : Finset Hull} (hTS : T ⊆ S) (h : StrictlyOrdered S) :
    StrictlyOrdered T :=
  ⟨fun e he f hf => h.1 e (hTS he) f (hTS hf), fun e he f hf => h.2 e (hTS he) f (hTS hf)⟩

/-- The total length of the members is the number of members crossing each cut, summed. -/
theorem sum_length_eq {S : Finset Hull} {A B : ℕ} (hW : Within S A B)
    (hvalid : ∀ e ∈ S, e.start ≤ e.finish) :
    ∑ e ∈ S, (e.finish - e.start) =
      ∑ m ∈ Ico A B, (S.filter fun e => e.start ≤ m ∧ m < e.finish).card := by
  have hlen : ∀ e ∈ S, e.finish - e.start =
      ((Ico A B).filter fun m => e.start ≤ m ∧ m < e.finish).card := by
    intro e he
    have hIco : ((Ico A B).filter fun m => e.start ≤ m ∧ m < e.finish) =
        Ico e.start e.finish := by
      have h₁ := hW e he
      have h₂ := hvalid e he
      ext m
      simp only [mem_filter, mem_Ico]
      omega
    rw [hIco, Nat.card_Ico]
  rw [sum_congr rfl hlen]
  simp only [card_filter]
  exact sum_comm

/-- Telescoping: successive starts sum to at most `B - A`, plus the lengths of the successors. -/
theorem sum_outSpan_le {S : Finset Hull} {A B : ℕ} (horder : StrictlyOrdered S)
    (hvalid : ∀ e ∈ S, e.start ≤ e.finish) (hW : Within S A B) :
    ∑ e ∈ S, outSpan S B e ≤ (B - A) + ∑ e ∈ S, (e.finish - e.start) := by
  have key : ∀ s, s ⊆ S → ∀ g ∈ s, (∀ x ∈ s, g.start ≤ x.start) →
      ∑ e ∈ s, outSpan s B e + g.finish ≤ B + ∑ e ∈ s, (e.finish - e.start) := by
    intro s
    refine Finset.induction_on_min_value Hull.start s (by simp) ?_
    intro a s ha hmin ih hsub g hg hgmin
    have haS : a ∈ S := hsub (mem_insert_self a s)
    have hsS : s ⊆ S := (subset_insert a s).trans hsub
    have hlt : ∀ x ∈ s, a.start < x.start := fun x hx =>
      (hmin x hx).lt_of_ne fun h => ha (horder.1 a haS x (hsS hx) h ▸ hx)
    have hga : g = a := by
      rcases mem_insert.mp hg with rfl | hgs
      · rfl
      · exact absurd (hgmin a (mem_insert_self a s)) (not_le.mpr (hlt g hgs))
    subst hga
    have hspan : ∀ x ∈ s, outSpan (insert g s) B x = outSpan s B x := by
      intro x hx
      simp [outSpan, outEnd, filter_insert, not_lt.mpr (hmin x hx)]
    have hspan' : ∑ x ∈ s, outSpan (insert g s) B x = ∑ x ∈ s, outSpan s B x :=
      sum_congr rfl hspan
    rw [sum_insert ha, sum_insert ha, hspan']
    have h₁ := hW g haS
    have h₂ := hvalid g haS
    rcases s.eq_empty_or_nonempty with rfl | hne
    · have h₃ : outSpan (insert g ∅) B g ≤ B - g.start :=
        Nat.sub_le_sub_right (outEnd_le _ _ _) _
      simp only [sum_empty]
      omega
    · obtain ⟨f, hf, hfmin⟩ := s.exists_min_image Hull.start hne
      have h₃ := ih hsS f hf hfmin
      have h₄ : outSpan (insert g s) B g ≤ f.finish - g.start :=
        Nat.sub_le_sub_right (outEnd_le_finish (mem_insert_of_mem hf) (hlt f hf)) _
      have h₅ := hvalid f (hsS hf)
      have h₆ := hlt f hf
      omega
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨g, hg, hgmin⟩ := S.exists_min_image Hull.start hne
    have h₁ := key S Subset.rfl g hg hgmin
    have h₂ := hW g hg
    have h₃ := hvalid g hg
    omega

/-- `V ≤ (q + 1) (B - A)` when at most `q` members cross any cut. -/
theorem levelVolume_le {S : Finset Hull} {A B q : ℕ} (horder : StrictlyOrdered S)
    (hvalid : ∀ e ∈ S, e.start ≤ e.finish) (hW : Within S A B)
    (hcross : ∀ m, (S.filter fun e => e.start ≤ m ∧ m < e.finish).card ≤ q) (E : Finset ℕ) :
    levelVolume S B E ≤ (q + 1) * (B - A) := by
  have h₁ : levelVolume S B E ≤ ∑ e ∈ S, outSpan S B e :=
    sum_le_sum_of_subset (filter_subset _ _)
  have h₂ := sum_outSpan_le horder hvalid hW
  rw [sum_length_eq hW hvalid] at h₂
  have h₃ : ∑ m ∈ Ico A B, (S.filter fun e => e.start ≤ m ∧ m < e.finish).card ≤
      ∑ _m ∈ Ico A B, q :=
    sum_le_sum fun m _ => hcross m
  rw [sum_const, Nat.card_Ico, smul_eq_mul] at h₃
  calc levelVolume S B E ≤ (B - A) + (B - A) * q :=
        h₁.trans (h₂.trans (Nat.add_le_add_left h₃ _))
    _ = (q + 1) * (B - A) := by ring

/-- **`U_t ≤ C_t L`** (`lem:volumes`) with `C_t = t (t + 1) / 2`, for strictly ordered valid
levels in which at most `q` level-`q` members cross any cut. -/
theorem volume_le {lev : ℕ → Finset Hull} (horder : ∀ q, StrictlyOrdered (lev q))
    (hvalid : ∀ q, ∀ e ∈ lev q, e.start ≤ e.finish)
    (hcross : ∀ q m, ((lev q).filter fun e => e.start ≤ m ∧ m < e.finish).card ≤ q)
    (t A B : ℕ) (E : Finset ℕ) :
    2 * volume lev t A B E ≤ t * (t + 1) * (B - A) := by
  have hlev : ∀ q ∈ range t, levelVolume (window (lev q) A B) B E ≤ (q + 1) * (B - A) := by
    intro q _
    have hsub := window_subset (lev q) A B
    refine levelVolume_le (strictlyOrdered_mono hsub (horder q))
      (fun e he => hvalid q e (hsub he)) (within_window _ _ _) (fun m => ?_) E
    exact (card_le_card (filter_subset_filter _ hsub)).trans (hcross q m)
  have gauss : ∀ n, 2 * ∑ q ∈ range n, (q + 1) * (B - A) = n * (n + 1) * (B - A) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; ring
  calc 2 * volume lev t A B E ≤ 2 * ∑ q ∈ range t, (q + 1) * (B - A) :=
        Nat.mul_le_mul_left 2 (sum_le_sum hlev)
    _ = t * (t + 1) * (B - A) := gauss t

/-! ### Address form, restriction and thinning -/

/-- The volume is the sum of the address contributions over the eligible addresses. -/
theorem volume_eq_sum_address (lev : ℕ → Finset Hull) (t A B : ℕ) (E : Finset ℕ) :
    volume lev t A B E = ∑ z ∈ E, addressVolume lev t A B z := by
  simp only [addressVolume]
  rw [sum_comm (s := E), volume]
  refine sum_congr rfl fun q _ => ?_
  rw [levelVolume, eligibleSources, sum_fiberwise_eq_sum_filter]

/-- An address contributes no more to a restricted child than to its parent. -/
theorem addressVolume_window_le (lev : ℕ → Finset Hull) (t : ℕ) {A B A' B' : ℕ} (hA : A ≤ A')
    (hB : B' ≤ B) (z : ℕ) : addressVolume lev t A' B' z ≤ addressVolume lev t A B z := by
  unfold addressVolume
  refine sum_le_sum fun q _ => ?_
  have hsub : window (lev q) A' B' ⊆ window (lev q) A B := by
    rw [← window_window hA hB]
    exact window_subset _ _ _
  calc ∑ e ∈ (window (lev q) A' B').filter (fun e => e.start = z),
        outSpan (window (lev q) A' B') B' e
      ≤ ∑ e ∈ (window (lev q) A' B').filter (fun e => e.start = z),
          outSpan (window (lev q) A B) B e := by
        refine sum_le_sum fun e he => outSpan_window_le _ hA hB ?_
        exact (within_window _ _ _ e (filter_subset _ _ he)).1
    _ ≤ _ := sum_le_sum_of_subset (filter_subset_filter _ hsub)

/-- **Coefficientwise subadditivity** (`lem:volumes`): if each eligible address is assigned to at
most one of several restricted children, their volumes sum to at most the parent's.  The
physical children may overlap. -/
theorem volume_children_le {ι : Type*} (lev : ℕ → Finset Hull) (t A B : ℕ) (E : Finset ℕ)
    (I : Finset ι) (lo hi : ι → ℕ) (Ech : ι → Finset ℕ) (hlo : ∀ j ∈ I, A ≤ lo j)
    (hhi : ∀ j ∈ I, hi j ≤ B) (hdisj : (I : Set ι).PairwiseDisjoint Ech)
    (hsub : ∀ j ∈ I, Ech j ⊆ E) :
    ∑ j ∈ I, volume lev t (lo j) (hi j) (Ech j) ≤ volume lev t A B E := by
  classical
  simp only [volume_eq_sum_address lev t]
  calc ∑ j ∈ I, ∑ z ∈ Ech j, addressVolume lev t (lo j) (hi j) z
      ≤ ∑ j ∈ I, ∑ z ∈ Ech j, addressVolume lev t A B z :=
        sum_le_sum fun j hj => sum_le_sum fun z _ =>
          addressVolume_window_le lev t (hlo j hj) (hhi j hj) z
    _ = ∑ z ∈ I.biUnion Ech, addressVolume lev t A B z := (sum_biUnion hdisj).symm
    _ ≤ ∑ z ∈ E, addressVolume lev t A B z := sum_le_sum_of_subset (biUnion_subset.mpr hsub)

/-- Two children with disjoint eligibility. -/
theorem volume_two_children_le (lev : ℕ → Finset Hull) (t : ℕ) {A B A₁ B₁ A₂ B₂ : ℕ}
    {E E₁ E₂ : Finset ℕ} (h₁A : A ≤ A₁) (h₁B : B₁ ≤ B) (h₂A : A ≤ A₂) (h₂B : B₂ ≤ B)
    (hE₁ : E₁ ⊆ E) (hE₂ : E₂ ⊆ E) (hdisj : Disjoint E₁ E₂) :
    volume lev t A₁ B₁ E₁ + volume lev t A₂ B₂ E₂ ≤ volume lev t A B E := by
  simp only [volume_eq_sum_address lev t]
  calc ∑ z ∈ E₁, addressVolume lev t A₁ B₁ z + ∑ z ∈ E₂, addressVolume lev t A₂ B₂ z
      ≤ ∑ z ∈ E₁, addressVolume lev t A B z + ∑ z ∈ E₂, addressVolume lev t A B z :=
        add_le_add (sum_le_sum fun z _ => addressVolume_window_le lev t h₁A h₁B z)
          (sum_le_sum fun z _ => addressVolume_window_le lev t h₂A h₂B z)
    _ = ∑ z ∈ E₁ ∪ E₂, addressVolume lev t A B z := (sum_union hdisj).symm
    _ ≤ _ := sum_le_sum_of_subset (union_subset hE₁ hE₂)

/-- One restricted child. -/
theorem volume_mono (lev : ℕ → Finset Hull) (t : ℕ) {A B A' B' : ℕ} {E E' : Finset ℕ}
    (hA : A ≤ A') (hB : B' ≤ B) (hE : E' ⊆ E) :
    volume lev t A' B' E' ≤ volume lev t A B E := by
  simp only [volume_eq_sum_address lev t]
  exact (sum_le_sum fun z _ => addressVolume_window_le lev t hA hB z).trans
    (sum_le_sum_of_subset hE)

/-- **Thinning** (`lem:volumes`): if each eligible address is kept by the fresh public mask with
probability `1/D`, the expected volume is the volume divided by `D`.  This is linearity of
expectation; nothing is conditioned on isolation. -/
theorem volume_average {P : Finset ℕ} {D : ℕ} (hD : 0 < D) (lev : ℕ → Finset Hull) (t A B : ℕ)
    {E : Finset ℕ} (hEP : E ⊆ P) :
    stratifiedAverage (fun σ : Mask P D => (volume lev t A B (E ∩ selectedCarrier P hD σ) : ℝ)) =
      (volume lev t A B E : ℝ) / D := by
  simp only [volume_eq_sum_address lev t A B, Nat.cast_sum]
  exact selected_sum_average hD hEP _

end MonoidProduct.Jones.Volumes
