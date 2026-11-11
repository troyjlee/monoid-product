import MonoidProduct.Tropical.WidthParametricPayloadValidation
import MonoidProduct.Tropical.PaidFinalValidation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Arbitrary-width final suffixes retain the original two gaps and hull-child
records. Their support and charge include the entire original suffix. -/
namespace MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal
open DyadicNode Tropical.ExactHistory WidthParametricPayload
open WidthParametricPayload.Validation
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L k : ℕ} (H : SmallerOutput S k)

/-- Actual retained suffix transcript and capped matrix, with both gaps kept. -/
noncomputable def payload (letter : S → TMat (k + 4)) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (hu : 0 < u.height) (x : Fin (2 ^ L) → S) :=
  let p := Validation.payload H letter τ a u hu x
  let t := gap H letter τ u.hi (2 ^ L) x
  ((p, t), joinTiles τ p.2 t.2)

/-- Ordered original records include the prefix, both hull children and tail. -/
noncomputable def records (letter : S → TMat (k + 4)) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (hu : 0 < u.height) (x : Fin (2 ^ L) → S) : List (PackedTile H L) :=
  (PaidCanonical.Context.finalTiles a u hu).map (fun v => packedTile H letter τ v x)

open Classical in
/-- The entire final transcript costs `36 C sqrt(suffix length)` on the original
suffix, with no current-width oracle or free final-tail assumption. -/
theorem supported_payload {letter : S → TMat (k + 4)} (hL : ∀ b, IsPure (letter b))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (a : ℕ)
    (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo) :
    HasSupportedDual read (fun x => payload H letter τ a u h (read x))
      (window L a (2 ^ L) : Set (Fin (2 ^ L)))
      (36 * H.coefficient * Real.sqrt ((2 ^ L - a : ℕ) : ℝ)) := by
  classical
  have hC := H.nonneg
  have hu := u.hi_le_length
  have hl := u.lo_lt_hi
  have hp := (Validation.supported_payload H hL read τ a u h ha).support_mono
    (show (window L a u.hi : Set (Fin (2 ^ L))) ⊆ window L a (2 ^ L) from by
      intro j hj
      have hj' := mem_window.mp hj
      exact mem_window.mpr ⟨hj'.1, hj'.2.trans_le hu⟩)
  have ht := (supported_gap H hL read τ u.hi (2 ^ L) le_rfl).support_mono
    (show (window L u.hi (2 ^ L) : Set (Fin (2 ^ L))) ⊆ window L a (2 ^ L) from by
      intro j hj
      have hj' := mem_window.mp hj
      exact mem_window.mpr ⟨(ha.trans hl.le).trans hj'.1, hj'.2⟩)
  have hall := hp.pair ht
  have hout := @HasSupportedDual.ofKer _ S X _ _ _ _ _ _ _ _
    instDecidableEqProd _ _ _ (fun x => payload H letter τ a u h (read x)) _ _ hall (by
    intro x y
    constructor
    · intro he
      apply Prod.ext he
      change joinTiles τ _ _ = joinTiles τ _ _
      exact congrArg₂ (joinTiles τ) (congrArg (fun z => z.1.2) he)
        (congrArg (fun z => z.2.2) he)
    · exact fun he => congrArg Prod.fst he)
  apply hout.cost_mono
  have hlen : 2 ^ u.height ≤ 2 ^ L - a := by
    have he : u.hi = u.lo + 2 ^ u.height := by simp [DyadicNode.hi, DyadicNode.lo]; ring
    omega
  have h1 := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ).mpr
    (Nat.sub_le_sub_right (hl.le.trans hu) a))
  have h2 := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ).mpr
    (Nat.sub_le_sub_left (ha.trans hl.le) (2 ^ L)))
  have h3 := Real.sqrt_le_sqrt
    (show (2 : ℝ) ^ u.height ≤ ((2 ^ L - a : ℕ) : ℝ) by exact_mod_cast hlen)
  nlinarith [mul_le_mul_of_nonneg_left h1 hC,
    mul_le_mul_of_nonneg_left h2 hC, mul_le_mul_of_nonneg_left h3 hC]

/-- Total final validation checks predecessor, current hull, and both actual gaps. -/
noncomputable def validate (letter : S → TMat (k + 4)) (τ : ℝ)
    (p : Option (DyadicNode L)) (u : DyadicNode L) (x : Fin (2 ^ L) → S) :
    Option (List (PackedTile H L) × Option (TMat (k + 4))) := by
  classical
  exact if h : Geometry p u then
    if predecessorTest letter τ p x = true ∧ minimalTest letter τ u x = true ∧
        (gap H letter τ (cut p) u.lo x).2 ≠ none ∧
        (gap H letter τ u.hi (2 ^ L) x).2 ≠ none then
      some (records H letter τ (cut p) u h.1 x,
        (payload H letter τ (cut p) u h.1 x).2)
    else none
  else none

/-- Final semantic validity includes absence of any intrinsic hull in the tail. -/
def Valid (letter : S → TMat (k + 4)) (τ : ℝ) (p : Option (DyadicNode L))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) : Prop :=
  Validation.Valid letter τ p u x ∧
    ¬ ∃ v, MinimalSaturated letter x τ v ∧ v.positions ⊆ window L u.hi (2 ^ L)

/-- Arbitrary claimed final labels are accepted exactly when all four checks hold. -/
theorem validate_ne_none_iff {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) : validate H letter τ p u x ≠ none ↔ Valid letter τ p u x := by
  classical
  have hp : predecessorTest letter τ p x = true ↔
      ∀ v, p = some v → MinimalSaturated letter x τ v := by
    cases p <;> simp [predecessorTest, minimalTest_exact hL]
  by_cases hg : Geometry p u
  · simp only [validate, dite_eq_left hg]
    simp only [gap, ne_eq, validatedGap_eq_none hL]
    simp [hp, minimalTest_exact hL, Valid, Validation.Valid, hg, and_assoc]
  · simp [validate, Valid, Validation.Valid, hg]

/-- Every query lies in the predecessor or original final suffix. -/
def support (p : Option (DyadicNode L)) : Set (Fin (2 ^ L)) :=
  p.elim ∅ (fun v => (v.positions : Set (Fin (2 ^ L)))) ∪ window L (cut p) (2 ^ L)

/-- Total final charge pays both minimality tests and one final rejection mask. -/
noncomputable def cost (p : Option (DyadicNode L)) (u : DyadicNode L) : ℝ := by
  classical
  exact if Geometry p u then 2 * (predecessorCost H p +
    6 * saturationConstant H * Real.sqrt (2 ^ u.height) +
    36 * H.coefficient * Real.sqrt ((2 ^ L - cut p : ℕ) : ℝ)) else 0

open Classical in
/-- Total final validation has an actual clean factorization on original support. -/
theorem supported_validate {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L) :
    HasSupportedDual read (fun x => validate H letter τ p u (read x)) (support p) (cost H p u) := by
  classical
  by_cases hg : Geometry p u
  · have hp : HasSupportedDual read (fun x => predecessorTest letter τ p (read x))
        (support p) (predecessorCost H p) := by
      cases p with
      | none => exact HasSupportedProfile.const read _ (fun _ _ => rfl) (fun _ => support none)
      | some v => exact (supported_minimalTest H hL read τ v).support_mono Set.subset_union_left
    have hu := (supported_minimalTest H hL read τ u).support_mono
      (show (u.positions : Set (Fin (2 ^ L))) ⊆ support p from by
        intro j hj
        have hj' := mem_positions_iff.mp hj
        exact Or.inr (mem_window.mpr ⟨hg.2.trans hj'.1, hj'.2.trans_le u.hi_le_length⟩))
    have hpay := (supported_payload H hL read τ (cut p) u hg.1 hg.2).support_mono
      (show (window L (cut p) (2 ^ L) : Set (Fin (2 ^ L))) ⊆ support p from Set.subset_union_right)
    have ho := ((hp.pair hu).pair hpay).output (fun x => validate H letter τ p u (read x)) (by
      intro x y he
      have hp' := congrArg (fun z => z.1.1) he
      have hu' := congrArg (fun z => z.1.2) he
      have hd := congrArg Prod.snd he
      have hg' := congrArg (fun z => z.1.1.1.1) hd
      have ht' := congrArg (fun z => z.1.2) hd
      change gap H letter τ (cut p) u.lo (read x) = gap H letter τ (cut p) u.lo (read y) at hg'
      change gap H letter τ u.hi (2 ^ L) (read x) =
        gap H letter τ u.hi (2 ^ L) (read y) at ht'
      have hr : records H letter τ (cut p) u hg.1 (read x) =
          records H letter τ (cut p) u hg.1 (read y) := by
        have hl := congrArg (fun z => z.1.1.1.2.1.1) hd
        have hright := congrArg (fun z => z.1.1.1.2.1.2) hd
        simp only [records, PaidCanonical.Context.finalTiles, PaidCanonical.Context.tiles,
          List.map_append,
          List.map_cons]
        have hgp := congrArg Prod.fst hg'
        have htp := congrArg Prod.fst ht'
        change (gap H letter τ (cut p) u.lo (read x)).1 ++
            packedTile H letter τ (u.left hg.1) (read x) ::
            packedTile H letter τ (u.right hg.1) (read x) ::
            (gap H letter τ u.hi (2 ^ L) (read x)).1 = _
        unfold packedTile
        dsimp only [payload, Validation.payload, hull] at hl hright
        rw [hgp, htp, hl, hright]
        rfl
      dsimp only at hp' hu' hd
      simp only [validate, dite_eq_left hg, hp', hu', hg', ht', hr,
        congrArg Prod.snd hd])
    simpa only [cost, ite_eq_left hg] using ho
  · rw [cost, ite_eq_right hg]
    exact HasSupportedProfile.const read _ (fun x y => by simp [validate, hg]) (fun _ => support p)

open PaidPhysicalPayload PaidBlockLocator
/-- The complete final validator costs `336 C sqrt(own mass)`, including the
predecessor, both gaps and the explicit final output mask. -/
theorem cost_le (P : DyadicNode L → Prop) (h : 0 < hullCount P) :
    cost H (predecessor P h (hullCount P - 1)) (physicalHull P h (hullCount P - 1)) ≤
      336 * H.coefficient * Real.sqrt ((physicalFamily P h).mass (hullCount P - 1)) := by
  have hp := predecessorCost_le H P h (show hullCount P - 1 < hullCount P by omega)
  have hh := (physicalFamily P h).own_hull_length_le_two_mass le_rfl
  rw [physicalFamily_hullLength] at hh
  have hd := (physicalFamily P h).mass_pos le_rfl
  have hr := sqrt_le_two_sqrt hd.le hh
  have hs := PaidCanonical.Context.FinalMass.suffix_length_le P h
  rw [← predecessor_cut P h (by omega)] at hs
  have hsr := sqrt_le_two_sqrt hd.le hs
  have hc := H.nonneg
  by_cases hg : Geometry (predecessor P h (hullCount P - 1)) (physicalHull P h (hullCount P - 1))
  · simp only [cost, ite_eq_left hg, saturationConstant]
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hr
    nlinarith [mul_le_mul_of_nonneg_left hr hc, mul_le_mul_of_nonneg_left hsr hc]
  · simp only [cost, ite_eq_right hg]
    positivity

open Classical in
/-- Fixed genuine final labels have the total rich validator at `336 C sqrt(D)`
on their original predecessor-plus-suffix support. -/
theorem supported_validate_ownMass {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (P : DyadicNode L → Prop) (hp : 0 < hullCount P) :
    HasSupportedDual read
      (fun x => validate H letter τ (predecessor P hp (hullCount P - 1))
        (physicalHull P hp (hullCount P - 1)) (read x))
      (support (predecessor P hp (hullCount P - 1)))
      (336 * H.coefficient * Real.sqrt ((physicalFamily P hp).mass (hullCount P - 1))) :=
  (supported_validate H hL read τ _ _).cost_mono (cost_le H P hp)

/-- An actual globally last intrinsic hull supplies all final validation clauses,
including the final-tail exclusion, directly from its semantic lastness. -/
theorem intrinsic_valid_of_last {letter : S → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (τ : ℝ) (x : Fin (2 ^ L) → S)
    (h : 0 < hullCount (Saturated letter x τ)) (u : DyadicNode L)
    (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) u) :
    Valid letter τ (predecessor (Saturated letter x τ) h
      (hullCount (Saturated letter x τ) - 1)) u x := by
  have he := knownLast_eq_physical_last h hq
  refine ⟨?_, ?_⟩
  · rw [he]
    exact Validation.intrinsic_valid hL τ x h (by omega)
  · rintro ⟨v, hv, hw⟩
    have hb := (positions_subset_window_iff v u.hi (2 ^ L)).mp hw
    have hvfull : v.positions ⊆ window L 0 (2 ^ L) :=
      (positions_subset_window_iff v 0 (2 ^ L)).mpr ⟨Nat.zero_le _, hb.2⟩
    have hend := hq.2.2 v hv hvfull
    have hlt := v.lo_lt_hi
    omega

/-- True discovered last labels imply final-tail freedom and every validation
clause, without an extra hull-free-tail promise. -/
theorem intrinsic_valid {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → S) (h : 0 < hullCount (Saturated letter x τ))
    (u : DyadicNode L) (hq : PaidRightContext.discover letter τ x = some u) :
    Valid letter τ (predecessor (Saturated letter x τ) h
      (hullCount (Saturated letter x τ) - 1)) u x := by
  have he := knownLast_eq_physical_last h (PaidRightContext.discover_sound hL τ x hq)
  refine ⟨?_, PaidRightContext.tail_hullFree hL τ x hq⟩
  rw [he]
  exact Validation.intrinsic_valid hL τ x h (by omega)

/-- On valid claims, the retained matrix is the capped original full suffix,
including paths crossing either gap and the current hull. -/
theorem payload_exact {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (hv : Valid letter τ p u x) :
    (payload H letter τ (cut p) u hv.1.1.1 x).2 =
      some (CappedProduct.cap τ (intervalProduct letter x (cut p) (2 ^ L)
        (hv.1.1.2.trans (u.lo_lt_hi.le.trans u.hi_le_length)) le_rfl)) := by
  simp only [payload]
  rw [Validation.payload_exact H hL τ _ _ hv.1.1.1 hv.1.1.2 x hv.1.2.2.2 hv.1.2.2.1,
    gap_exact H hL τ _ _ u.hi_le_length le_rfl x hv.2]
  change some (CappedProduct.cap τ (tmul (CappedProduct.cap τ _) (CappedProduct.cap τ _))) = _
  have hM : IsUtri (intervalProduct letter x (cut p) u.hi
      (hv.1.1.2.trans u.lo_lt_hi.le) u.hi_le_length) :=
    isUtri_linProd (fun s => (hL s).toIsUtri) _ _
  have hN : IsUtri (intervalProduct letter x u.hi (2 ^ L) u.hi_le_length le_rfl) :=
    isUtri_linProd (fun s => (hL s).toIsUtri) _ _
  rw [← CappedProduct.cap_tmul τ hM hN]
  rw [intervalProduct_split letter x (cut p) u.hi (2 ^ L)
    (hv.1.1.2.trans u.lo_lt_hi.le) u.hi_le_length le_rfl]

/-- Accepted validation retains the actual ordered original records and exact
suffix matrix. The two intrinsic gap conditions are proved by acceptance. -/
theorem validate_exact {letter : S → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (p : Option (DyadicNode L)) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (hv : Valid letter τ p u x) :
    validate H letter τ p u x = some (records H letter τ (cut p) u hv.1.1.1 x,
      some (CappedProduct.cap τ (intervalProduct letter x (cut p) (2 ^ L)
        (hv.1.1.2.trans (u.lo_lt_hi.le.trans u.hi_le_length)) le_rfl))) := by
  have hn := (validate_ne_none_iff H hL τ p u x).mpr hv
  simp only [validate, dite_eq_left hv.1.1] at hn ⊢
  split
  · rw [payload_exact H hL τ p u x hv]
  · simp_all

/-- The public left sentinel is the predecessor of a single final block. -/
theorem single_predecessor (P : DyadicNode L → Prop) (h : 0 < hullCount P)
    (hone : hullCount P = 1) : predecessor P h (hullCount P - 1) = none := by
  simp [predecessor, hone]

end MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal
