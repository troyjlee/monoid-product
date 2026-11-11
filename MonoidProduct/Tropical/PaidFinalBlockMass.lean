import MonoidProduct.Tropical.PaidContextTables
import MonoidProduct.Tropical.PaidValidationMass

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Original final-block tables charged to their own logical mass. Discovery of
last-hull labels remains a separate paid operation. -/
namespace MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass
open QuantumQueryComplexity DyadicNode Tropical.ExactHistory
open PaidBlockLocator PaidPhysicalPayload
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L : ℕ}

open Classical in
/-- The rich hull transcript has support only on the original hull and costs
four shorter-product constants times its own square-root length. -/
theorem supported_hull_local {letter : S → TMat 4} (hL : ∀ b, IsPure (letter b))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L) (h : 0 < u.height) :
    HasSupportedDual read (fun x => Context.hull letter τ u (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (4 * WidthThree.fullDualConstant * Real.sqrt (2 ^ u.height)) := by
  classical
  have hp := PaidCanonical.supported_hull hL read τ u h
  have hh := hp.ofKer (g := fun x => hull letter τ u (read x)) (by
    intro x y
    simp only [hull, dite_eq_left h, PaidCanonical.hull, packedTile]
    constructor
    · intro he
      apply Prod.ext
      · have hl := congrArg (fun p => p.1.1) he
        have hr := congrArg (fun p => p.1.2) he
        dsimp only at hl hr ⊢
        rw [hl, hr]
      · exact congrArg (fun p => p.2) he
    · intro he
      have hl := congrArg (fun p : Record L => p.1[0]?) he
      have hr := congrArg (fun p : Record L => p.1[1]?) he
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hl hr
      exact Prod.ext (Prod.ext hl hr) (congrArg (fun p : Record L => p.2) he))
  exact hh

open Classical in
/-- All final-block records and every decoded path are supported on the
original suffix. The cost uses the suffix length, not the root length. -/
theorem supported_finalWithTable_local {letter : S → TMat 4}
    (hL : ∀ b, IsPure (letter b)) (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (a : ℕ) (u : DyadicNode L) (h : 0 < u.height) (ha : a ≤ u.lo) :
    HasSupportedDual read (fun x => finalWithTable letter τ a u h ha (read x))
      (window L a (2 ^ L) : Set (Fin (2 ^ L)))
      (36 * WidthThree.fullDualConstant * Real.sqrt ((2 ^ L - a : ℕ) : ℝ)) := by
  classical
  have hK := WidthThree.fullDualConstant_nonneg
  have hu := u.hi_le_length
  have hl := u.lo_lt_hi
  have hs : (u.positions : Set (Fin (2 ^ L))) ⊆ window L a (2 ^ L) := by
    intro j hj
    have hj' := mem_positions_iff.mp hj
    exact mem_window.mpr ⟨ha.trans hj'.1, hj'.2.trans_le hu⟩
  have hgsub : (window L a u.lo : Set (Fin (2 ^ L))) ⊆ window L a (2 ^ L) := by
    intro j hj
    have hj' := mem_window.mp hj
    exact mem_window.mpr ⟨hj'.1, hj'.2.trans_le (hl.le.trans hu)⟩
  have htsub : (window L u.hi (2 ^ L) : Set (Fin (2 ^ L))) ⊆ window L a (2 ^ L) := by
    intro j hj
    have hj' := mem_window.mp hj
    exact mem_window.mpr ⟨(ha.trans hl.le).trans hj'.1, hj'.2⟩
  have hg := ((supported_gap hL read τ a u.lo (hl.le.trans hu)).support_mono hgsub).cost_mono
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (Nat.cast_le.mpr (Nat.sub_le_sub_right (hl.le.trans hu) a))) (by positivity))
  have ht := ((supported_gap hL read τ u.hi (2 ^ L) le_rfl).support_mono htsub).cost_mono
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (Nat.cast_le.mpr (Nat.sub_le_sub_left (ha.trans hl.le) (2 ^ L)))) (by positivity))
  have hlen : 2 ^ u.height ≤ 2 ^ L - a := by
    have he : u.hi = u.lo + 2 ^ u.height := by simp [DyadicNode.hi, DyadicNode.lo]; ring
    omega
  have hc := ((supported_hull_local hL read τ u h).support_mono hs).cost_mono
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (show (2 : ℝ) ^ u.height ≤ ((2 ^ L - a : ℕ) : ℝ) by exact_mod_cast hlen))
      (by positivity))
  have hp := hc.pair ht
  have hp' := @HasSupportedDual.ofKer _ S X _ _ _ _ _ _ _ _
    instDecidableEqProd _ _ _ (fun x => payload letter τ (some u) (read x)) _ _ hp (by
    intro x y
    constructor
    · intro he
      exact congrArg (fun p : Record L × Record L =>
        some (p, joinTiles τ p.1.2 p.2.2)) he
    · intro he
      exact congrArg Prod.fst (Option.some.inj he))
  have hall := hg.pair hp'
  have hh := @HasSupportedDual.ofKer _ S X _ _ _ _ _ _ _ _
    instDecidableEqProd _ _ _ (fun x => finalWithTable letter τ a u h ha (read x)) _ _ hall (by
    intro x y
    constructor
    · intro he
      exact Prod.ext he (finalTable_determined letter τ a u h ha (read x) (read y)
        (congrArg Prod.fst he) (congrArg Prod.snd he))
    · exact fun he => congrArg Prod.fst he)
  apply hh.cost_mono
  ring_nf
  exact le_rfl

/-- The actual final represented suffix occupies at most twice its own
logical mass, including when the entire word is a single block. -/
theorem suffix_length_le (P : DyadicNode L → Prop) (h : 0 < hullCount P) :
    ((2 ^ L - source (physicalBoundary P h (hullCount P - 1)) : ℕ) : ℝ) ≤
      2 * (physicalFamily P h).mass (hullCount P - 1) := by
  have hb := (physicalFamily P h).payload_length_le_two_mass (i := hullCount P - 1) le_rfl
  rw [(physicalFamily P h).physicalCut_last, physicalFamily_N,
    ← source_physicalBoundary P h (show hullCount P - 1 ≤ hullCount P by omega)] at hb
  have hs := source_le_hull P h (show hullCount P - 1 < hullCount P by omega)
  have hn := (physicalHull P h (hullCount P - 1)).lo_lt_hi.le.trans
    (physicalHull P h (hullCount P - 1)).hi_le_length
  rw [Nat.cast_sub (hs.trans hn)]
  exact hb

open Classical in
/-- On genuine fixed-label fibers, the complete canonical final-block table
has its own `72 C₃ sqrt(D)` profile and original physical suffix support.
The hypotheses identify retained labels; they do not make discovery free. -/
theorem supported_intrinsic_finalWithTable {letter : S → TMat 4}
    (hL : ∀ b, IsPure (letter b)) (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (a : ℕ) (u : DyadicNode L) (hu : 0 < u.height) (ha : a ≤ u.lo)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (hs : ∀ x, source (physicalBoundary (Saturated letter (read x) τ) (h x)
      (hullCount (Saturated letter (read x) τ) - 1)) = a) :
    HasSupportedProfile read (fun x => finalWithTable letter τ a u hu ha (read x))
      (fun _ => (window L a (2 ^ L) : Set (Fin (2 ^ L))))
      (fun x => 72 * WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass
          (hullCount (Saturated letter (read x) τ) - 1))) := by
  classical
  apply (supported_finalWithTable_local hL read τ a u hu ha).supportedProfile.mono ?_
    (fun _ => Set.Subset.refl _)
  intro x
  have hb := suffix_length_le (Saturated letter (read x) τ) (h x)
  rw [hs x] at hb
  have hd := (physicalFamily (Saturated letter (read x) τ) (h x)).mass_pos le_rfl
  have hr := sqrt_le_two_sqrt hd.le hb
  have hc := WidthThree.fullDualConstant_nonneg
  nlinarith [mul_le_mul_of_nonneg_left hr hc]

/-- A genuine last-hull label and its actual predecessor source validate the
complete original suffix table, without a separately promised hull-free gap. -/
theorem intrinsic_finalTable_valid {letter : S → TMat 4} (hL : ∀ b, IsPure (letter b))
    (τ : ℝ) (x : Fin (2 ^ L) → S) (h : 0 < hullCount (Saturated letter x τ))
    (u : DyadicNode L) (hu : 0 < u.height)
    (hq : PaidRightContext.discover letter τ x = some u)
    (ha : source (physicalBoundary (Saturated letter x τ) h
      (hullCount (Saturated letter x τ) - 1)) ≤ u.lo) :
    (finalTable letter τ _ u hu ha x).Valid τ letter
      (intervalWord x (source (physicalBoundary (Saturated letter x τ) h
        (hullCount (Saturated letter x τ) - 1)))
        (2 ^ L - source (physicalBoundary (Saturated letter x τ) h
          (hullCount (Saturated letter x τ) - 1)))
        (by have := u.lo_lt_hi; have := u.hi_le_length; omega)) := by
  apply finalTable_valid hL τ _ u hu ha x hq
  have he := knownLast_eq_physical_last h (PaidRightContext.discover_sound hL τ x hq)
  rw [he]
  exact source_gap_hullFree _ h (by omega)

/-- A true discovered final label supplies its nonleaf and source-order proofs
and a valid complete final table. No additional geometric promise is needed. -/
theorem intrinsic_finalTable_correct {letter : S → TMat 4}
    (hL : ∀ b, IsPure (letter b)) (τ : ℝ) (x : Fin (2 ^ L) → S)
    (h : 0 < hullCount (Saturated letter x τ)) (u : DyadicNode L)
    (hq : PaidRightContext.discover letter τ x = some u) :
    ∃ (hu : 0 < u.height)
      (ha : source (physicalBoundary (Saturated letter x τ) h
        (hullCount (Saturated letter x τ) - 1)) ≤ u.lo),
      (finalTable letter τ _ u hu ha x).Valid τ letter
        (intervalWord x (source (physicalBoundary (Saturated letter x τ) h
          (hullCount (Saturated letter x τ) - 1)))
          (2 ^ L - source (physicalBoundary (Saturated letter x τ) h
            (hullCount (Saturated letter x τ) - 1)))
          (by have := u.lo_lt_hi; have := u.hi_le_length; omega)) := by
  have hd := PaidRightContext.discover_sound hL τ x hq
  obtain ⟨_, hu, _, _⟩ := (minimalSaturated_iff_children hL x τ u).mp hd.1
  have he := knownLast_eq_physical_last h hd
  have ha : source (physicalBoundary (Saturated letter x τ) h
      (hullCount (Saturated letter x τ) - 1)) ≤ u.lo := by
    rw [he]
    exact source_le_hull _ h (by omega)
  exact ⟨hu, ha, intrinsic_finalTable_valid hL τ x h u hu hq ha⟩

/-- With exactly one intrinsic hull, the final represented source is the
left sentinel, so the original final suffix is the entire padded word. -/
theorem single_source (P : DyadicNode L → Prop) (h : 0 < hullCount P)
    (hone : hullCount P = 1) :
    source (physicalBoundary P h (hullCount P - 1)) = 0 := by
  simp only [hone, Nat.sub_self]
  rfl

/-- The single represented block has the full word's logical mass. Thus the
own-mass profile includes the single-block boundary case without an exception. -/
theorem single_mass (P : DyadicNode L → Prop) (h : 0 < hullCount P)
    (hone : hullCount P = 1) :
    (physicalFamily P h).mass (hullCount P - 1) = ((2 ^ L : ℕ) : ℝ) := by
  have he : hullCount P - 1 = 0 := by omega
  unfold PhysicalBlocks.HullFamily.mass
  rw [(physicalFamily P h).logicalCut_last,
    (congrArg (physicalFamily P h).logicalCut he).trans
      (physicalFamily P h).logicalCut_zero, sub_zero, physicalFamily_N]

end MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass
