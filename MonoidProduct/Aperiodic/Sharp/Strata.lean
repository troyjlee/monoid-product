import MonoidProduct.Aperiodic.Sharp.Height
import MonoidProduct.Aperiodic.CubeRoot.MatrixRank

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Classes above the dimension cutoff

`Large t a` selects the regular classes of cardinality at least `(t+1)^2`.
The largest ideal avoiding these classes is `freeIdeal t M`. If it is
proper, every surviving nonsink class contains a large class below it.
-/

namespace MonoidProduct.Sharp
open ReesQuot BlockTriangular

variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M]
  {I : ReesIdeal M} {t d : ℕ}

/-- A regular class large enough to support a matrix factor of degree greater than `t`. -/
def Large (t : ℕ) (a : M) : Prop := IsRegularClass a ∧ (t + 1) ^ 2 ≤ (jClass M a).card

/-- The ideal of elements above no large regular class. -/
noncomputable def freeIdeal (t : ℕ) (M : Type) [Monoid M] [Fintype M] [DecidableEq M] :
    Finset M := by
  classical
  exact Finset.univ.filter (fun a => ∀ b ∈ twoIdeal a, ¬Large t b)

/-- Membership excludes large regular classes throughout the principal ideal. -/
@[simp] theorem mem_free {a : M} :
    a ∈ freeIdeal t M ↔ ∀ b ∈ twoIdeal a, ¬Large t b := by
  classical
  simp [freeIdeal]

/-- The elements above no large regular class form a two-sided ideal. -/
theorem free_mul (p : M) {a : M} (ha : a ∈ freeIdeal t M) (q : M) :
    p * a * q ∈ freeIdeal t M :=
  mem_free.mpr fun b hb => mem_free.mp ha b
    ((twoIdeal_mul_subset_right _ _) ((twoIdeal_mul_subset_left _ _) hb))

/-- A Green class is contained in its principal two-sided ideal. -/
theorem jClass_sub (a : M) : jClass M a ⊆ twoIdeal a :=
  fun _ hb => mem_twoIdeal_iff_subset.mpr (mem_jClass.mp hb).subset

/-- An absorbing element has a singleton class, below every positive threshold. -/
theorem large_not_sink {a : M} (ht : 0 < t) (ha : Large t a) : ¬Sink a := by
  intro hs
  have hc : jClass M a ⊆ {a} :=
    fun b hb => Finset.mem_singleton.mpr (hs.eq_of_le (mem_jClass.mp hb).subset)
  have h := ha.2.trans (Finset.card_le_card hc)
  rw [Finset.card_singleton] at h
  nlinarith

/-- Aperiodicity forces the class of the identity to be a singleton. -/
theorem one_small (M : Type) [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M]
    (ht : 0 < t) : ¬Large t (1 : M) := by
  intro h
  have he : jClass M (1 : M) ⊆ {1} := by
    intro a ha
    exact Finset.mem_singleton.mpr (one_mem_twoIdeal_iff.mp
      ((mem_jClass.mp ha).symm.subset (self_mem_twoIdeal _)))
  have h' := h.2.trans (Finset.card_le_card he)
  rw [Finset.card_singleton] at h'
  nlinarith

/-- A strict step up the principal ideals adds at least the new class. -/
theorem gap {a b : M} (h : twoIdeal a ⊂ twoIdeal b) :
    (twoIdeal a).card + (jClass M b).card ≤ (twoIdeal b).card := by
  have hd : Disjoint (twoIdeal a) (jClass M b) := by
    refine Finset.disjoint_left.mpr fun c hc hc' => h.2 ?_
    exact (mem_jClass.mp hc').symm.subset.trans (twoIdeal_subset_of_mem hc)
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset h.1 (jClass_sub b))

/-- The initial large-class height bound obtained from the carrier alone. -/
theorem rank_size (hN : Fintype.card M ≤ d * (t + 1) ^ 2) :
    Ranked (Large t : M → Prop) d := by
  let q := (t + 1) ^ 2
  have hq : 0 < q := by unfold q; positivity
  refine ⟨fun a => (Fintype.card M - (twoIdeal a).card) / q, fun a ha _ => ⟨?_, ?_⟩⟩
  · have h1 : 0 < (twoIdeal a).card := Finset.card_pos.mpr ⟨a, self_mem_twoIdeal _⟩
    have h2 := Finset.card_le_univ (twoIdeal a)
    exact (Nat.div_lt_iff_lt_mul hq).mpr (by change Fintype.card M ≤ d * q at hN; omega)
  · intro b hb hab
    have hg := gap hab
    have hc := Finset.card_le_univ (twoIdeal b)
    have hj : q ≤ (jClass M b).card := hb.2
    dsimp only
    apply (Nat.le_div_iff_mul_le hq).mpr
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self (Fintype.card M - (twoIdeal b).card) q
    omega

/-- Matrix rank controls the number of regular classes even after a cutoff change. -/
theorem rank_matrix (ρ : M →* Matrix (Fin d) (Fin d) ℚ) (hρ : Function.Injective ρ) :
    Ranked (Large t : M → Prop) (d + 1) :=
  ⟨regHeight, fun _ ha _ => ⟨Nat.lt_succ_of_le
    (regHeight_le_deg hρ (isVonNeumannRegular_of_isRegularClass ha.1)),
    fun _ hb hab => regHeight_lt_of_ssubset hab hb.1⟩⟩

/-- Elements of the same Green class still agree in class after projection. -/
theorem proj_eq_ideal {a b : M} (he : twoIdeal a = twoIdeal b) (I : ReesIdeal M) :
    twoIdeal (proj I a) = twoIdeal (proj I b) :=
  Finset.Subset.antisymm (proj_le he.subset I) (proj_le he.symm.subset I)

/-- A class surviving a Rees quotient retains its size and regularity. -/
theorem proj_large_iff {a : M} (ha : proj I a ≠ zero) :
    Large t (proj I a) ↔ Large t a := by
  have hne (b : M) (hb : twoIdeal b = twoIdeal a) : proj I b ≠ zero :=
    fun h => ha ((sink_zero I).eq_of_le
      ((proj_eq_ideal hb I).symm.trans (congrArg twoIdeal h)).subset)
  have hlift (b : M) (hb : twoIdeal (proj I b) = twoIdeal (proj I a)) :
      proj I b ≠ zero := fun h => ha ((sink_zero I).eq_of_le
        (hb.symm.trans (congrArg twoIdeal h)).subset)
  have he (b : M) (hb : twoIdeal (proj I b) = twoIdeal (proj I a)) :
      twoIdeal b = twoIdeal a :=
    Finset.Subset.antisymm (of_proj_le hb.subset (hlift b hb)) (of_proj_le hb.symm.subset ha)
  have hcard : (jClass (ReesQuot I) (proj I a)).card = (jClass M a).card := by
    have hs : jClass (ReesQuot I) (proj I a) = (jClass M a).image (proj I) := by
      ext b
      obtain ⟨c, rfl⟩ := proj_surjective I b
      rw [mem_jClass, Finset.mem_image]
      exact ⟨fun h => ⟨c, mem_jClass.mpr (he c h), rfl⟩,
        fun ⟨x, hx, e⟩ => e ▸ proj_eq_ideal (mem_jClass.mp hx) I⟩
    rw [hs, Finset.card_image_of_injOn]
    exact fun b hb c _ => (proj_eq_iff_of_ne_zero (hne b (mem_jClass.mp hb))).mp
  rw [Large, Large, hcard, isRegularClass_iff_exists_idem, isRegularClass_iff_exists_idem]
  apply and_congr_left'
  constructor
  · rintro ⟨b, hb, hi⟩
    obtain ⟨e, rfl⟩ := proj_surjective I b
    refine ⟨e, he e hb, ?_⟩
    exact ((proj_eq_iff_of_ne_zero (hlift e hb)).mp
      (by rw [proj_mul]; exact hi.eq.symm : proj I e = proj I (e * e))).symm
  · rintro ⟨e, he', hi⟩
    exact ⟨proj I e, proj_eq_ideal he' I, by
      change proj I e * proj I e = proj I e
      rw [← proj_mul, hi.eq]⟩

/-- No surviving nonsink element has lost all its large descendants. -/
def Covered (t : ℕ) (M : Type) [Monoid M] [Fintype M] [DecidableEq M] : Prop :=
  ∀ a : M, ¬Sink a → ∃ b ∈ twoIdeal a, Large t b

/-- After removing the free ideal every surviving element lies above a large class. -/
theorem covered_quot (hI : I.carrier = freeIdeal t M) :
    Covered t (ReesQuot I) := by
  intro a ha
  obtain ⟨x,rfl⟩ := proj_surjective I a
  have hx : x ∉ freeIdeal t M :=
    fun h => ha ((proj_of_mem (I := I) (hI.symm ▸ h)).symm ▸ sink_zero I)
  rw [mem_free] at hx
  push Not at hx
  obtain ⟨b,hb,hL⟩ := hx
  have hb' : proj I b ≠ zero := fun he => mem_free.mp
    (hI ▸ proj_eq_zero_iff.mp he : b ∈ freeIdeal t M) b (self_mem_twoIdeal _) hL
  exact ⟨proj I b, mem_twoIdeal_iff_subset.mpr (proj_le (twoIdeal_subset_of_mem hb) I),
    (proj_large_iff hb').mpr hL⟩

/-- If every nonsink element lies above a large class, the minimal ones are large. -/
theorem Covered.bottom (hc : Covered t M) (ht : 0 < t)
    (a : M) (hb : Bottom a) (hn : ¬Sink a) : Large t a := by
  obtain ⟨b, he, hL⟩ := hc a hn
  have h := hb b (twoIdeal_subset_of_mem he) (large_not_sink ht hL)
  obtain ⟨⟨c, ec, hc'⟩, hcard⟩ := hL
  refine ⟨⟨c, ec.trans h, hc'⟩, ?_⟩
  rwa [show jClass M a = jClass M b from by ext; rw [mem_jClass,mem_jClass,h]]

end MonoidProduct.Sharp
