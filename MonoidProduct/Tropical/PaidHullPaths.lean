import MonoidProduct.Tropical.PaidCanonicalPayload

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Original positive paths read from paid child records

The readout uses only retained canonical shorter records. It does not select
an optimal path by inspecting the original word, and makes no global earliest
four-state tie-breaking claim.
-/

namespace MonoidProduct.Tropical.LocalQuery.PaidCanonical

open DyadicNode

/-- Three original transition addresses and their uncapped real weights. -/
structure Triple (n : ℕ) where
  /-- Original position of the first transition. -/
  first : Fin n
  /-- Original position of the second transition. -/
  middle : Fin n
  /-- Original position of the third transition. -/
  last : Fin n
  /-- Raw weight of the first transition. -/
  a : ℝ
  /-- Raw weight of the second transition. -/
  b : ℝ
  /-- Raw weight of the third transition. -/
  c : ℝ

/-- The explicit boundary-state path with jumps at the three retained positions. -/
def Triple.path {n : ℕ} (r : Triple n) (q : Fin (n + 1)) : Fin 4 :=
  if q.val ≤ r.first.val then 0 else if q.val ≤ r.middle.val then 1
  else if q.val ≤ r.last.val then 2 else 3

/-- Authenticity includes strict chronology and all three raw letter weights. -/
def Triple.Authentic {S : Type} {n : ℕ} (r : Triple n)
    (letter : S → TMat 4) (x : Fin n → S) : Prop :=
  r.first < r.middle ∧ r.middle < r.last ∧
    letter (x r.first) 0 1 = (r.a : Trop) ∧
    letter (x r.middle) 1 2 = (r.b : Trop) ∧
    letter (x r.last) 2 3 = (r.c : Trop)

private theorem triple_steps {n : ℕ} (r : Triple n)
    (h₁ : r.first < r.middle) (h₂ : r.middle < r.last) :
    (r.path r.first.castSucc = 0 ∧ r.path r.first.succ = 1) ∧
    (r.path r.middle.castSucc = 1 ∧ r.path r.middle.succ = 2) ∧
    (r.path r.last.castSucc = 2 ∧ r.path r.last.succ = 3) := by
  have h₁' : r.first.val < r.middle.val := h₁
  have h₂' : r.middle.val < r.last.val := h₂
  have ha : r.first.val + 1 ≤ r.middle.val := h₁
  have hb : r.middle.val + 1 ≤ r.last.val := h₂
  have hc : ¬ r.middle.val ≤ r.first.val := by omega
  have hd : ¬ r.middle.val + 1 ≤ r.first.val := by omega
  have he : ¬ r.last.val ≤ r.first.val := by omega
  have hf : ¬ r.last.val ≤ r.middle.val := by omega
  have hg : ¬ r.last.val + 1 ≤ r.first.val := by omega
  have hh : ¬ r.last.val + 1 ≤ r.middle.val := by omega
  simp [Triple.path, ha, hb, hc, hd, he, hf, hg, hh]

private theorem triple_stay {n : ℕ} (r : Triple n) (q : Fin n)
    (h₁ : q ≠ r.first) (h₂ : q ≠ r.middle) (h₃ : q ≠ r.last) :
    r.path q.castSucc = r.path q.succ := by
  have : q.val ≠ r.first.val := fun h => h₁ (Fin.ext h)
  have : q.val ≠ r.middle.val := fun h => h₂ (Fin.ext h)
  have : q.val ≠ r.last.val := fun h => h₃ (Fin.ext h)
  simp only [Triple.path, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

/-- Strictly ordered retained addresses give a genuine nearest-neighbor path. -/
theorem Triple.path_mem {n : ℕ} (r : Triple n)
    (h₁ : r.first < r.middle) (h₂ : r.middle < r.last) :
    r.path ∈ tpathPure n 0 3 := by
  have hs := triple_steps r h₁ h₂
  have hsteps (q : Fin n) : r.path q.castSucc ≤ r.path q.succ ∧
      (r.path q.succ).val ≤ (r.path q.castSucc).val + 1 := by
    by_cases hq₁ : q = r.first
    · subst q; rw [hs.1.1, hs.1.2]; decide
    by_cases hq₂ : q = r.middle
    · subst q; rw [hs.2.1.1, hs.2.1.2]; decide
    by_cases hq₃ : q = r.last
    · subst q; rw [hs.2.2.1, hs.2.2.2]; decide
    rw [triple_stay r q hq₁ hq₂ hq₃]
    exact ⟨le_rfl, Nat.le_succ _⟩
  refine Finset.mem_filter.mpr ⟨mem_tpathMono.mpr ⟨?_, ?_, fun q => (hsteps q).1⟩,
    fun q => (hsteps q).2⟩
  · simp [Triple.path]
  · simp [Triple.path, not_le_of_gt r.first.isLt, not_le_of_gt r.middle.isLt,
      not_le_of_gt r.last.isLt]

/-- The constructed path uses precisely the three original retained addresses. -/
theorem Triple.path_strict {n : ℕ} (r : Triple n)
    (h₁ : r.first < r.middle) (h₂ : r.middle < r.last) :
    tpathStrict r.path = {r.first, r.middle, r.last} := by
  have hs := triple_steps r h₁ h₂
  ext q
  simp only [tpathStrict, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  by_cases hq₁ : q = r.first
  · subst q; simp [hs.1.1, hs.1.2]
  by_cases hq₂ : q = r.middle
  · subst q; simp [hs.2.1.1, hs.2.1.2]
  by_cases hq₃ : q = r.last
  · subst q; simp [hs.2.2.1, hs.2.2.2]
  simp [triple_stay r q hq₁ hq₂ hq₃, hq₁, hq₂, hq₃]

/-- The explicit original path has exactly the sum of the retained raw weights. -/
theorem Triple.path_weight {S : Type} [Fintype S] [DecidableEq S] {n : ℕ}
    (r : Triple n) {letter : S → TMat 4} (hL : ∀ a, IsUtri (letter a))
    (x : Fin n → S) (hr : r.Authentic letter x) :
    tpathWeight letter x r.path = ((r.a + r.b + r.c : ℝ) : Trop) := by
  have hs := triple_steps r hr.1 hr.2.1
  have h₁₃ := lt_trans hr.1 hr.2.1
  have ht (q : Fin n) : letter (x q) (r.path q.castSucc) (r.path q.succ) =
      (if q = r.first then letter (x r.first) 0 1 else 0) +
      (if q = r.middle then letter (x r.middle) 1 2 else 0) +
      (if q = r.last then letter (x r.last) 2 3 else 0) := by
    by_cases hq₁ : q = r.first
    · subst q; rw [hs.1.1, hs.1.2]; simp [ne_of_lt hr.1, ne_of_lt h₁₃]
    by_cases hq₂ : q = r.middle
    · subst q; rw [hs.2.1.1, hs.2.1.2]; simp [ne_of_gt hr.1, ne_of_lt hr.2.1]
    by_cases hq₃ : q = r.last
    · subst q; rw [hs.2.2.1, hs.2.2.2]; simp [ne_of_gt hr.2.1, ne_of_gt h₁₃]
    rw [triple_stay r q hq₁ hq₂ hq₃, (hL _).diag]
    simp [hq₁, hq₂, hq₃]
  simp only [tpathWeight, ht, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2]
  rfl

variable {S : Type} [Fintype S] [DecidableEq S] {L : ℕ}

/-- A proposed triple is decoded from either the one-plus-two or two-plus-one
canonical child records. This predicate has no original-word argument. -/
def Encodes (u : DyadicNode L) (h : 0 < u.height)
    (left : ShortRecord (2 ^ (u.left h).height) × ShortRecord (2 ^ (u.left h).height))
    (right : ShortRecord (2 ^ (u.right h).height) × ShortRecord (2 ^ (u.right h).height))
    (r : Triple (2 ^ L)) : Prop :=
  (∃ i j k,
    r.first = (u.left h).localAddress i ∧
    r.middle = (u.right h).localAddress j ∧ r.last = (u.right h).localAddress k ∧
    left.1.2.1.1 = finiteMaxRecord r.a i ∧
    right.2.2.2 = (WidthThree.pairScore j k r.b r.c : WithBot WidthThree.PairScore)) ∨
  (∃ i j k,
    r.first = (u.left h).localAddress i ∧ r.middle = (u.left h).localAddress j ∧
    r.last = (u.right h).localAddress k ∧
    left.1.2.2 = (WidthThree.pairScore i j r.a r.b : WithBot WidthThree.PairScore) ∧
    right.2.2.1.2 = finiteMaxRecord r.c k)

/-- A deterministic mathematical readout of the paid child records, choosing
only among encoded positive triples. No input word is an argument. -/
noncomputable def positiveReadout (τ : ℝ) (u : DyadicNode L) (h : 0 < u.height)
    (left : ShortRecord (2 ^ (u.left h).height) × ShortRecord (2 ^ (u.left h).height))
    (right : ShortRecord (2 ^ (u.right h).height) × ShortRecord (2 ^ (u.right h).height)) :
    Option (Triple (2 ^ L)) := by
  classical
  exact if hex : ∃ r, Encodes u h left right r ∧ τ < r.a + r.b + r.c
    then some (Classical.choose hex) else none

/-- Every returned triple satisfies the record-only decoding and threshold tests. -/
theorem positiveReadout_spec (τ : ℝ) (u : DyadicNode L) (h : 0 < u.height)
    (left : ShortRecord (2 ^ (u.left h).height) × ShortRecord (2 ^ (u.left h).height))
    (right : ShortRecord (2 ^ (u.right h).height) × ShortRecord (2 ^ (u.right h).height))
    (r : Triple (2 ^ L)) (hr : positiveReadout τ u h left right = some r) :
    Encodes u h left right r ∧ τ < r.a + r.b + r.c := by
  classical
  unfold positiveReadout at hr
  split_ifs at hr with hex
  · cases Option.some.inj hr
    exact Classical.choose_spec hex

private theorem child_address_lt (u : DyadicNode L) (h : 0 < u.height)
    (i : Fin (2 ^ (u.left h).height)) (j : Fin (2 ^ (u.right h).height)) :
    (u.left h).localAddress i < (u.right h).localAddress j := by
  have hi := mem_positions_iff.mp (show (u.left h).localAddress i ∈ (u.left h).positions from
    by rw [← Finset.mem_coe, ← (u.left h).range_localAddress]; exact Set.mem_range_self i)
  have hj := mem_positions_iff.mp (show (u.right h).localAddress j ∈ (u.right h).positions from
    by rw [← Finset.mem_coe, ← (u.right h).range_localAddress]; exact Set.mem_range_self j)
  have he := child_endpoint_eq u h
  change ((u.left h).localAddress i).val < ((u.right h).localAddress j).val
  omega

/-- Decoding paid records gives strictly ordered authentic original transitions. -/
theorem encodes_authentic (letter : S → TMat 4) (u : DyadicNode L)
    (h : 0 < u.height) (x : Fin (2 ^ L) → S) (r : Triple (2 ^ L))
    (hr : Encodes u h (shorter letter (u.left h) x) (shorter letter (u.right h) x) r) :
    r.Authentic letter x := by
  rcases hr with ⟨i, j, k, hi, hj, hk, hs, hp⟩ | ⟨i, j, k, hi, hj, hk, hp, hs⟩
  · have ha := (canonicalMaxRecord_eq_iff
      (fun a => leadingPrincipal (letter a) 0 1)
      (fun q => x ((u.left h).localAddress q)) i r.a).mp hs
    have hb := trailing_pair_authentic letter (u.right h) x j k r.b r.c hp
    exact ⟨hi ▸ hj ▸ child_address_lt u h i j, hj ▸ hk ▸ hb.1,
      hi ▸ ha.1, hj ▸ hb.2.1, hk ▸ hb.2.2⟩
  · have ha := leading_pair_authentic letter (u.left h) x i j r.a r.b hp
    have hb := (canonicalMaxRecord_eq_iff
      (fun a => trailingPrincipal (letter a) 1 2)
      (fun q => x ((u.right h).localAddress q)) k r.c).mp hs
    exact ⟨hi ▸ hj ▸ ha.1, hj ▸ hk ▸ child_address_lt u h j k,
      hi ▸ ha.2.1, hj ▸ ha.2.2, hk ▸ hb.1⟩

/-- A successful paid readout is an actual positive original four-state path,
with exactly the three retained strict positions and uncapped raw weight sum. -/
theorem positiveReadout_path {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (u : DyadicNode L) (h : 0 < u.height) (x : Fin (2 ^ L) → S)
    (r : Triple (2 ^ L))
    (hr : positiveReadout τ u h (shorter letter (u.left h) x)
      (shorter letter (u.right h) x) = some r) :
    r.Authentic letter x ∧ r.path ∈ tpathPure (2 ^ L) 0 3 ∧
    tpathStrict r.path = {r.first, r.middle, r.last} ∧
    tpathWeight letter x r.path = ((r.a + r.b + r.c : ℝ) : Trop) ∧
    (τ : Trop) < tpathWeight letter x r.path := by
  have hs := positiveReadout_spec τ u h _ _ r hr
  have ha := encodes_authentic letter u h x r hs.1
  have hw := r.path_weight (fun a => (hL a).toIsUtri) x ha
  exact ⟨ha, r.path_mem ha.1 ha.2.1, r.path_strict ha.1 ha.2.1, hw,
    hw ▸ WithBot.coe_lt_coe.mpr hs.2⟩

/-- The leading retained single record has the actual child `(0,1)` value. -/
theorem leading_single_value {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) :
    maxRecordValue (shorter letter u x).1.2.1.1 = u.product letter x 0 1 := by
  rw [u.product_eq_linProd_localAddress,
    linProd_apply_adjacent (fun a => (hL a).toIsUtri) (by decide)]
  exact maxRecordValue_canonicalMaxRecord _ _

/-- The trailing retained single record has the actual child `(2,3)` value. -/
theorem trailing_single_value {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) :
    maxRecordValue (shorter letter u x).2.2.1.2 = u.product letter x 2 3 := by
  rw [u.product_eq_linProd_localAddress,
    linProd_apply_adjacent (fun a => (hL a).toIsUtri) (by decide)]
  exact maxRecordValue_canonicalMaxRecord _ _

/-- The leading retained pair record has the actual child `(0,2)` value. -/
theorem leading_pair_value {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) :
    WidthThree.pairRecordValue (shorter letter u x).1.2.2 = u.product letter x 0 2 := by
  rw [u.product_eq_linProd_localAddress]
  have hv := WidthThree.canonicalWidthThree_top_record_value
    (fun a => (hL a).leadingPrincipal) (fun i => x (u.localAddress i))
  change _ = linProd (fun a => leadingPrincipal (letter a)) _ _ 0 2 at hv
  rw [← leadingPrincipal_linProd (fun a => (hL a).toIsUtri)] at hv
  exact hv

/-- The trailing retained pair record has the actual child `(1,3)` value. -/
theorem trailing_pair_value {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) :
    WidthThree.pairRecordValue (shorter letter u x).2.2.2 = u.product letter x 1 3 := by
  rw [u.product_eq_linProd_localAddress]
  have hv := WidthThree.canonicalWidthThree_top_record_value
    (fun a => (hL a).trailingPrincipal) (fun i => x (u.localAddress i))
  change _ = linProd (fun a => trailingPrincipal (letter a)) _ _ 0 2 at hv
  rw [← trailingPrincipal_linProd (fun a => (hL a).toIsUtri)] at hv
  exact hv

private theorem maxRecord_finite {m : ℕ} (r : MaxRecord m)
    (h : maxRecordValue r ≠ ⊥) : ∃ i v, r = finiteMaxRecord v i := by
  cases r using WithBot.recBotCoe with
  | bot => exact (h rfl).elim
  | coe p => exact ⟨OrderDual.ofDual (ofLex p).2, (ofLex p).1, rfl⟩

/-- The readout succeeds exactly when its paid records encode a positive triple. -/
theorem positiveReadout_ne_none_iff (τ : ℝ) (u : DyadicNode L) (h : 0 < u.height)
    (left : ShortRecord (2 ^ (u.left h).height) × ShortRecord (2 ^ (u.left h).height))
    (right : ShortRecord (2 ^ (u.right h).height) × ShortRecord (2 ^ (u.right h).height)) :
    positiveReadout τ u h left right ≠ none ↔
      ∃ r, Encodes u h left right r ∧ τ < r.a + r.b + r.c := by
  classical
  unfold positiveReadout
  split_ifs <;> simp_all

/-- A positive one-plus-two child cross is decoded into three original addresses. -/
theorem encodes_of_cross_one {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (u : DyadicNode L) (h : 0 < u.height) (x : Fin (2 ^ L) → S)
    (hc : (τ : Trop) < (u.left h).product letter x 0 1 +
      (u.right h).product letter x 1 3) :
    ∃ r, Encodes u h (shorter letter (u.left h) x) (shorter letter (u.right h) x) r ∧
      τ < r.a + r.b + r.c := by
  rw [← leading_single_value hL, ← trailing_pair_value hL] at hc
  have hsingle : maxRecordValue (shorter letter (u.left h) x).1.2.1.1 ≠ ⊥ := by
    intro hh; simp [hh] at hc
  have hpair : (shorter letter (u.right h) x).2.2.2 ≠ ⊥ := by
    intro hh; rw [hh] at hc; simp [WidthThree.pairRecordValue] at hc
  obtain ⟨i, a, hi⟩ := maxRecord_finite _ hsingle
  obtain ⟨j, k, b, c, _, _, _, hp⟩ := WidthThree.canonicalPairRecord_attained
    (fun q => trailingPrincipal (letter (x ((u.right h).localAddress q))) 0 1)
    (fun q => trailingPrincipal (letter (x ((u.right h).localAddress q))) 1 2) hpair
  let r : Triple (2 ^ L) := ⟨(u.left h).localAddress i, (u.right h).localAddress j,
    (u.right h).localAddress k, a, b, c⟩
  refine ⟨r, Or.inl ⟨i, j, k, rfl, rfl, rfl, hi, hp⟩, ?_⟩
  change τ < a + b + c
  change _ < maxRecordValue _ + WidthThree.pairRecordValue
    (WidthThree.canonicalPairRecord _ _) at hc
  rw [hi, hp] at hc
  change (τ : Trop) < ((a + (b + c) : ℝ) : Trop) at hc
  simpa only [← add_assoc] using WithBot.coe_lt_coe.mp hc

/-- A positive two-plus-one child cross is decoded into three original addresses. -/
theorem encodes_of_cross_two {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (u : DyadicNode L) (h : 0 < u.height) (x : Fin (2 ^ L) → S)
    (hc : (τ : Trop) < (u.left h).product letter x 0 2 +
      (u.right h).product letter x 2 3) :
    ∃ r, Encodes u h (shorter letter (u.left h) x) (shorter letter (u.right h) x) r ∧
      τ < r.a + r.b + r.c := by
  rw [← leading_pair_value hL, ← trailing_single_value hL] at hc
  have hsingle : maxRecordValue (shorter letter (u.right h) x).2.2.1.2 ≠ ⊥ := by
    intro hh; simp [hh] at hc
  have hpair : (shorter letter (u.left h) x).1.2.2 ≠ ⊥ := by
    intro hh; rw [hh] at hc; simp [WidthThree.pairRecordValue] at hc
  obtain ⟨k, c, hk⟩ := maxRecord_finite _ hsingle
  obtain ⟨i, j, a, b, _, _, _, hp⟩ := WidthThree.canonicalPairRecord_attained
    (fun q => leadingPrincipal (letter (x ((u.left h).localAddress q))) 0 1)
    (fun q => leadingPrincipal (letter (x ((u.left h).localAddress q))) 1 2) hpair
  let r : Triple (2 ^ L) := ⟨(u.left h).localAddress i, (u.left h).localAddress j,
    (u.right h).localAddress k, a, b, c⟩
  refine ⟨r, Or.inr ⟨i, j, k, rfl, rfl, rfl, hp, hk⟩, ?_⟩
  change τ < a + b + c
  change _ < WidthThree.pairRecordValue (WidthThree.canonicalPairRecord _ _) +
    maxRecordValue _ at hc
  rw [hk, hp] at hc
  exact WithBot.coe_lt_coe.mp hc

/-- On a genuinely minimal hull, every positive top value produces a positive
original path by readout of the two paid canonical child records alone. -/
theorem positiveReadout_complete {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (u : DyadicNode L) (h : 0 < u.height) (x : Fin (2 ^ L) → S)
    (hu : MinimalSaturated letter x τ u) (hp : (τ : Trop) < u.product letter x 0 3) :
    positiveReadout τ u h (shorter letter (u.left h) x)
      (shorter letter (u.right h) x) ≠ none := by
  apply (positiveReadout_ne_none_iff τ u h _ _).mpr
  have hc := (minimalSaturated_top_gt_iff_cross hL x τ u hu h).mp hp
  rw [Finset.lt_sup_iff] at hc
  obtain ⟨t, ht, hc⟩ := hc
  have ht' := Finset.mem_Ioo.mp ht
  have htval : t.val = 1 ∨ t.val = 2 := by
    have hlow : 0 < t.val := ht'.1
    have hhigh : t.val < 3 := ht'.2
    omega
  rcases htval with ht | ht
  · have he : t = 1 := Fin.ext ht
    subst t
    exact encodes_of_cross_one hL τ u h x hc
  · have he : t = 2 := Fin.ext ht
    subst t
    exact encodes_of_cross_two hL τ u h x hc

/-- The paid hull payload augmented by its word-independent positive-path readout. -/
noncomputable def hullWithPath (letter : S → TMat 4) (τ : ℝ) (u : DyadicNode L)
    (h : 0 < u.height) (x : Fin (2 ^ L) → S) :=
  (hull letter τ u h x, positiveReadout τ u h
    (shorter letter (u.left h) x) (shorter letter (u.right h) x))

open Classical QuantumQueryComplexity in
/-- Retaining the decoded positive original path costs no additional queries
or output-disagreement mask: it is a readout of the paid child transcript. -/
theorem supported_hullWithPath {X : Type} [Fintype X] [DecidableEq X]
    {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L) (h : 0 < u.height) :
    HasSupportedDual read (fun x => hullWithPath letter τ u h (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (4 * WidthThree.fullDualConstant * Real.sqrt (2 ^ u.height)) := by
  apply (supported_hull hL read τ u h).ofKer
  intro x y
  constructor
  · intro he
    apply Prod.ext he
    have hl := congrArg (fun p => p.1.1.1) he
    have hr := congrArg (fun p => p.1.2.1) he
    change shorter letter (u.left h) (read x) = shorter letter (u.left h) (read y) at hl
    change shorter letter (u.right h) (read x) = shorter letter (u.right h) (read y) at hr
    change positiveReadout τ u h _ _ = positiveReadout τ u h _ _
    rw [hl, hr]
  · exact fun he => congrArg Prod.fst he

end MonoidProduct.Tropical.LocalQuery.PaidCanonical
