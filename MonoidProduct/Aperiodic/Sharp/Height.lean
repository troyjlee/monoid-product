import MonoidProduct.Aperiodic.Sharp.Layer
import MonoidProduct.Tropical.Block.RootClosure

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Height descent

A rank certificate on the selected nonabsorbing classes bounds the number
of simultaneous layer removals. Rees quotients preserve strict comparisons
and regularity for every class that survives.
-/

namespace MonoidProduct.Sharp

open BlockTriangular QuantumQueryComplexity

variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M]
  {I : ReesIdeal M} {P : M → Prop} {d : ℕ}

/-- A certificate for at most `d` selected nonsink classes in a chain. -/
def Ranked (P : M → Prop) (d : ℕ) : Prop :=
  ∃ f : M → ℕ, ∀ a, P a → ¬Sink a → f a < d ∧
    ∀ b, P b → twoIdeal a ⊂ twoIdeal b → f b < f a

/-- A nonsink generating a minimal nonzero ideal, or the sink itself. -/
def Bottom (b : M) : Prop :=
  ∀ a, twoIdeal a ⊆ twoIdeal b → ¬Sink a → twoIdeal a = twoIdeal b

/-- A bottom element can only descend to a bottom element. -/
theorem Bottom.down {x y : M} (hy : Bottom y) (h : twoIdeal x ⊆ twoIdeal y) :
    Bottom x := by
  intro a ha hn
  exact Finset.Subset.antisymm ha (h.trans (hy a (ha.trans h) hn).symm.subset)

/-- Existence of a minimal nonzero class below every nonsink. -/
theorem exists_bottom (a : M) (ha : ¬Sink a) :
    ∃ b, Bottom b ∧ ¬Sink b ∧ twoIdeal b ⊆ twoIdeal a := by
  classical
  let L := (twoIdeal a).filter (fun b => ¬Sink b)
  obtain ⟨b, hb, hm⟩ := Finset.exists_min_image L (fun b => (twoIdeal b).card)
    ⟨a, Finset.mem_filter.mpr ⟨self_mem_twoIdeal _, ha⟩⟩
  obtain ⟨hb',hn⟩ := Finset.mem_filter.mp hb
  have hba := twoIdeal_subset_of_mem hb'
  refine ⟨b, ?_, hn, hba⟩
  intro c hc hnc
  exact Finset.eq_of_subset_of_card_le hc (hm c
    (Finset.mem_filter.mpr ⟨mem_twoIdeal_iff_subset.mpr (hc.trans hba), hnc⟩))

/-- Every finite monoid has a bottom element. -/
theorem bottom_nonempty (M : Type) [Monoid M] [Fintype M] [DecidableEq M]
    [IsAperiodicMonoid M] :
    ∃ b : M, Bottom b := by
  by_cases h : Sink (1 : M)
  · exact ⟨1, fun a ha _ => congrArg twoIdeal (h.eq_of_le ha)⟩
  obtain ⟨b, hb, -⟩ := exists_bottom 1 h
  exact ⟨b, hb⟩

open Classical in
/-- Simultaneously collapse the minimal layer of a nonterminal monoid. -/
noncomputable def bottomIdeal (h : ¬Bottom (1 : M)) : ReesIdeal M where
  carrier := Finset.univ.filter Bottom
  mul_mem p _ ha q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Bottom.down (Finset.mem_filter.mp ha).2
      ((twoIdeal_mul_subset_left _ _).trans (twoIdeal_mul_subset_right _ _))⟩
  carrier_nonempty := by
    obtain ⟨x, hx⟩ := bottom_nonempty M
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  one_notMem h1 := h (Finset.mem_filter.mp h1).2

/-- The bottom ideal consists precisely of the bottom elements. -/
@[simp] theorem mem_bottom {h : ¬Bottom (1 : M)} {b : M} :
    b ∈ (bottomIdeal h).carrier ↔ Bottom b := by
  classical
  simp [bottomIdeal]

open ReesQuot

/-- The zero of a Rees quotient is absorbing. -/
theorem sink_zero (I : ReesIdeal M) : Sink (zero : ReesQuot I) :=
  fun y => ⟨ReesQuot.zero_mul y, ReesQuot.mul_zero y⟩

/-- A Rees projection preserves absorbing elements. -/
theorem sink_proj {a : M} (ha : Sink a) (I : ReesIdeal M) : Sink (proj I a) := by
  intro y
  obtain ⟨x, rfl⟩ := proj_surjective I y
  rw [← proj_mul, ← proj_mul, (ha x).1, (ha x).2]
  exact ⟨rfl, rfl⟩

/-- Principal ideal inclusion is preserved by a Rees projection. -/
theorem proj_le {a b : M} (h : twoIdeal a ⊆ twoIdeal b) (I : ReesIdeal M) :
    twoIdeal (proj I a) ⊆ twoIdeal (proj I b) := by
  obtain ⟨l,r,he⟩ := mem_twoIdeal.mp (mem_twoIdeal_iff_subset.mpr h)
  exact mem_twoIdeal_iff_subset.mp (mem_twoIdeal.mpr
    ⟨proj I l, proj I r, by rw [← proj_mul, ← proj_mul, he]⟩)

/-- A nonzero comparison in the quotient lifts to the original monoid. -/
theorem of_proj_le {a b : M} (h : twoIdeal (proj I a) ⊆ twoIdeal (proj I b))
    (ha : proj I a ≠ zero) : twoIdeal a ⊆ twoIdeal b := by
  obtain ⟨l,r,he⟩ := mem_twoIdeal.mp (mem_twoIdeal_iff_subset.mpr h)
  obtain ⟨p,rfl⟩ := proj_surjective I l
  obtain ⟨q,rfl⟩ := proj_surjective I r
  rw [← proj_mul, ← proj_mul] at he
  exact mem_twoIdeal_iff_subset.mp (mem_twoIdeal.mpr
    ⟨p, q, ((proj_eq_iff_of_ne_zero ha).mp he.symm).symm⟩)

/-- Strict principal ideal inclusion lifts when the smaller class survives. -/
theorem of_proj_lt {a b : M} (h : twoIdeal (proj I a) ⊂ twoIdeal (proj I b))
    (ha : proj I a ≠ zero) : twoIdeal a ⊂ twoIdeal b :=
  ⟨of_proj_le h.1 ha, fun e => h.2 (proj_le e I)⟩

/-- Transport ranks to a Rees quotient, saving a level if every surviving class
has a strictly smaller selected nonsink class. -/
theorem rank_quot {T : ReesQuot I → Prop} (hr : Ranked P d)
    (hp : ∀ a, proj I a ≠ zero → T (proj I a) → P a)
    {k e : ℕ} (hle : d ≤ e + k)
    (hdrop : ∀ a, proj I a ≠ zero → P a →
      k = 0 ∨ (k = 1 ∧ ∃ b, P b ∧ ¬Sink b ∧ twoIdeal b ⊂ twoIdeal a)) :
    Ranked T e := by
  obtain ⟨f, hf⟩ := hr
  refine ⟨fun a => f a.lift, ?_⟩
  intro x hx hn
  obtain ⟨a, rfl⟩ := proj_surjective I x
  have ha : proj I a ≠ zero := fun h => hn (h.symm ▸ sink_zero I)
  have hpa := hp a ha hx
  obtain ⟨hfa, hs⟩ := hf a hpa (fun hh => hn (sink_proj hh I))
  simp only [lift_proj ha]
  constructor
  · rcases hdrop a ha hpa with h | ⟨h, b, hb, hbn, hba⟩
    · omega
    obtain ⟨hh,hh'⟩ := hf b hb hbn
    have := hh' a hpa hba
    omega
  · intro y hy hlt
    obtain ⟨b, rfl⟩ := proj_surjective I y
    have hb : proj I b ≠ zero := by
      intro h
      have h' := hlt.1
      rw [h] at h'
      exact ha ((sink_zero I).eq_of_le h')
    rw [lift_proj hb]
    exact hs b (hp b hb hy) (of_proj_lt hlt ha)

/-- Removing every minimal nonsink class saves one level of the rank bound. -/
theorem rank_bottom {h : ¬Bottom (1 : M)} {T : ReesQuot (bottomIdeal h) → Prop}
    (hr : Ranked P (d + 1)) (hb : ∀ b, Bottom b → ¬Sink b → P b)
    (hp : ∀ a, proj (bottomIdeal h) a ≠ zero → T (proj (bottomIdeal h) a) → P a) :
    Ranked T d := by
  refine rank_quot hr hp (k := 1) le_rfl ?_
  intro a ha _
  have hna : ¬Bottom a := fun h => ha (proj_of_mem (mem_bottom.mpr h))
  obtain ⟨b, hb', hbn, hba⟩ := exists_bottom a
    (fun hs => ha ((sink_proj hs _).unique (sink_zero _)))
  exact Or.inr ⟨rfl, b, hb b hb' hbn, hbn, hba, fun he => hna (hb'.down he)⟩

/-- Any monoid with at most `d` nonzero classes in every chain has a
square-root product family with coefficient at most `10^(16*d)`. -/
theorem height (hr : Ranked (fun _ : M => True) d) :
    DiagonalRootFamily M ((10^16)^d) := by
  induction d generalizing M with
  | zero =>
    obtain ⟨f, hf⟩ := hr
    have hs (a : M) : Sink a := by
      by_contra ha
      exact Nat.not_lt_zero _ (hf a trivial ha).1
    intro S _ _ l n
    exact (hasDual_const fun x y => (hs _).unique (hs _)).mono (by positivity)
  | succ d ih =>
    by_cases h : Bottom (1 : M)
    · have hm : MinimalLayer (M := M) (fun _ => True) := fun b _ =>
        h.down (by rw [twoIdeal_one]; exact Finset.subset_univ _)
      exact (layer_all hm).mono (by
        calc
          (10:ℝ)^15 ≤ (10:ℝ)^16 := by norm_num
          _ ≤ _ := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _))
    · have hB : Ranked (fun _ : ReesQuot (bottomIdeal h) => True) d :=
        rank_bottom hr (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      rw [pow_succ']
      exact layer (fun _ ha => mem_bottom.mp ha) (ih hB) (one_le_pow₀ (by norm_num))

/-- An unconditional exponential bound in the carrier size. -/
theorem height_card (M : Type) [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M] :
    DiagonalRootFamily M ((10^16)^(Fintype.card M)) := by
  refine height ⟨jLevel, fun a _ _ => ⟨?_, fun _ _ h => jLevel_lt_of_ssubset h⟩⟩
  have := jLevel_add_card_le a
  have : 0 < (twoIdeal a).card := Finset.card_pos.mpr ⟨a, self_mem_twoIdeal _⟩
  omega

end MonoidProduct.Sharp
