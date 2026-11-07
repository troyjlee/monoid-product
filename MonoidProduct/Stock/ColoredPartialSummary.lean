import MonoidProduct.Stock.ColoredSummary
import MonoidProduct.Stock.ColoredExtremaAmplified

/-! Exact optional caches and concrete amplified partial-summary preparations. -/

namespace MonoidProduct.ColoredInversion
open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

/-- Optional minimum-red and maximum-blue physical candidates. -/
abbrev PSSummary (n : ℕ) (V : Type) := Option (Fin n × V) × Option (Fin n × V)
/-- The cache for an empty set. -/
def psEmpty : PSSummary n V := (none, none)

variable {n : ℕ} {V : Type} [LinearOrder V]
/-- Every present candidate is an authentic record in the cached set. -/
def PSHonest (x : CWord n V) (S : Finset (Fin n)) (s : PSSummary n V) : Prop :=
  (∀ i a, s.1 = some (i,a) → i ∈ S ∧ x i = .red a) ∧
  (∀ i a, s.2 = some (i,a) → i ∈ S ∧ x i = .blue a)
/-- An honest cache that attains the red minimum and blue maximum when present. -/
def PSExact (x : CWord n V) (S : Finset (Fin n)) (s : PSSummary n V) : Prop :=
  PSHonest x S s ∧
  (∀ i ∈ S, ∀ a, x i = .red a → ∃ j b, s.1 = some (j,b) ∧ b ≤ a) ∧
  (∀ i ∈ S, ∀ a, x i = .blue a → ∃ j b, s.2 = some (j,b) ∧ a ≤ b)
/-- Choose the smaller of two optional red candidates. -/
def psMin (a b : Option (Fin n × V)) : Option (Fin n × V) :=
  match a,b with
  | none,b => b
  | a,none => a
  | some a,some b => if a.2 ≤ b.2 then some a else some b
/-- Choose the larger of two optional blue candidates. -/
def psMax (a b : Option (Fin n × V)) : Option (Fin n × V) :=
  match a,b with
  | none,b => b
  | a,none => a
  | some a,some b => if b.2 ≤ a.2 then some a else some b
/-- Merge two caches using no queries. -/
def psMerge (a b : PSSummary n V) : PSSummary n V :=
  (psMin a.1 b.1, psMax a.2 b.2)

private theorem psMin_mem (a b : Option (Fin n × V)) : psMin a b = a ∨ psMin a b = b := by
  cases a <;> cases b <;> simp only [psMin]; all_goals first | tauto | (split <;> simp)
private theorem psMax_mem (a b : Option (Fin n × V)) : psMax a b = a ∨ psMax a b = b := by
  cases a <;> cases b <;> simp only [psMax]; all_goals first | tauto | (split <;> simp)
private theorem psMin_le_left {a b : Option (Fin n × V)} {i v} (h : a = some (i,v)) :
    ∃ j w, psMin a b = some (j,w) ∧ w ≤ v := by
  subst a; cases b with
  | none => exact ⟨i,v,rfl,le_rfl⟩
  | some b =>
    simp only [psMin]
    split
    · exact ⟨i,v,rfl,le_rfl⟩
    · exact ⟨b.1,b.2,rfl,le_of_not_ge ‹_›⟩
private theorem psMin_le_right {a b : Option (Fin n × V)} {i v} (h : b = some (i,v)) :
    ∃ j w, psMin a b = some (j,w) ∧ w ≤ v := by
  subst b; cases a with
  | none => exact ⟨i,v,rfl,le_rfl⟩
  | some a =>
    simp only [psMin]
    split
    · exact ⟨a.1,a.2,rfl,‹_›⟩
    · exact ⟨i,v,rfl,le_rfl⟩
private theorem psMax_le_left {a b : Option (Fin n × V)} {i v} (h : a = some (i,v)) :
    ∃ j w, psMax a b = some (j,w) ∧ v ≤ w := by
  subst a; cases b with
  | none => exact ⟨i,v,rfl,le_rfl⟩
  | some b =>
    simp only [psMax]
    split
    · exact ⟨i,v,rfl,le_rfl⟩
    · exact ⟨b.1,b.2,rfl,le_of_not_ge ‹_›⟩
private theorem psMax_le_right {a b : Option (Fin n × V)} {i v} (h : b = some (i,v)) :
    ∃ j w, psMax a b = some (j,w) ∧ v ≤ w := by
  subst b; cases a with
  | none => exact ⟨i,v,rfl,le_rfl⟩
  | some a =>
    simp only [psMax]
    split
    · exact ⟨a.1,a.2,rfl,‹_›⟩
    · exact ⟨i,v,rfl,le_rfl⟩

/-- Merging honest caches preserves authenticity on their union. -/
theorem psMerge_honest {x : CWord n V} {S T} {a b : PSSummary n V}
    (ha : PSHonest x S a) (hb : PSHonest x T b) : PSHonest x (S ∪ T) (psMerge a b) := by
  constructor
  · intro i v h
    rcases psMin_mem a.1 b.1 with he | he
    · obtain ⟨hi,hx⟩ := ha.1 i v (he.symm.trans h); exact ⟨Finset.mem_union_left _ hi,hx⟩
    · obtain ⟨hi,hx⟩ := hb.1 i v (he.symm.trans h); exact ⟨Finset.mem_union_right _ hi,hx⟩
  · intro i v h
    rcases psMax_mem a.2 b.2 with he | he
    · obtain ⟨hi,hx⟩ := ha.2 i v (he.symm.trans h); exact ⟨Finset.mem_union_left _ hi,hx⟩
    · obtain ⟨hi,hx⟩ := hb.2 i v (he.symm.trans h); exact ⟨Finset.mem_union_right _ hi,hx⟩
/-- Merging exact caches computes exact extrema on the union. -/
theorem psMerge_exact {x : CWord n V} {S T} {a b : PSSummary n V}
    (ha : PSExact x S a) (hb : PSExact x T b) : PSExact x (S ∪ T) (psMerge a b) := by
  refine ⟨psMerge_honest ha.1 hb.1, ?_, ?_⟩
  · intro i hi v hv
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨j,w,hw,hle⟩ := ha.2.1 i hi v hv
      obtain ⟨k,z,hz,hzw⟩ := psMin_le_left (b := b.1) hw
      exact ⟨k,z,hz,hzw.trans hle⟩
    · obtain ⟨j,w,hw,hle⟩ := hb.2.1 i hi v hv
      obtain ⟨k,z,hz,hzw⟩ := psMin_le_right (a := a.1) hw
      exact ⟨k,z,hz,hzw.trans hle⟩
  · intro i hi v hv
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨j,w,hw,hle⟩ := ha.2.2 i hi v hv
      obtain ⟨k,z,hz,hzw⟩ := psMax_le_left (b := b.2) hw
      exact ⟨k,z,hz,hle.trans hzw⟩
    · obtain ⟨j,w,hw,hle⟩ := hb.2.2 i hi v hv
      obtain ⟨k,z,hz,hzw⟩ := psMax_le_right (a := a.2) hw
      exact ⟨k,z,hz,hle.trans hzw⟩
/-- The empty cache is exact on the empty set. -/
theorem psEmpty_exact (x : CWord n V) : PSExact x ∅ psEmpty := by
  simp [PSExact, PSHonest, psEmpty]
/-- Test the cached authentic red-below-blue certificate. -/
def psIncompatible (s : PSSummary n V) : Bool :=
  match s.1,s.2 with
  | some (_,a),some (_,b) => decide (a < b)
  | _,_ => false
/-- A positive honest cache always certifies incompatibility. -/
theorem psIncompatible_sound {x : CWord n V} {S} {s : PSSummary n V}
    (hs : PSHonest x S s) (h : psIncompatible s = true) : ¬Compatible x S := by
  rcases s with ⟨a,b⟩; cases a with
  | none => simp [psIncompatible] at h
  | some a => cases b with
    | none => simp [psIncompatible] at h
    | some b =>
      obtain ⟨hi,hx⟩ := hs.1 a.1 a.2 rfl
      obtain ⟨hj,hy⟩ := hs.2 b.1 b.2 rfl
      exact fun hc => (not_lt_of_ge (hc _ hi _ hj _ _ hx hy)) (of_decide_eq_true h)
/-- Exact caches decide incompatibility in both directions. -/
theorem psIncompatible_iff_not_compatible {x : CWord n V} {S} {s : PSSummary n V}
    (hs : PSExact x S s) : psIncompatible s = true ↔ ¬Compatible x S := by
  refine ⟨psIncompatible_sound hs.1, ?_⟩
  intro hc
  unfold Compatible at hc
  push_neg at hc
  obtain ⟨i,hi,j,hj,a,b,ha,hb,hab⟩ := hc
  obtain ⟨k,c,hk,hca⟩ := hs.2.1 i hi a ha
  obtain ⟨l,d,hl,hbd⟩ := hs.2.2 j hj b hb
  simp only [psIncompatible,hk,hl,decide_eq_true_eq]
  exact hca.trans_lt (hab.trans_le hbd)



/-- Discard wrong-colored extremum records and retain physical coordinates. -/
def psOfRecords {I : Type} (e : I → Fin n) (s : SummaryData I V) : PSSummary n V :=
  ((match s.1.2 with | .red a => some (e s.1.1,a) | _ => none),
   (match s.2.2 with | .blue b => some (e s.2.1,b) | _ => none))

variable [Fintype V]
/-- Two independent depth-amplified, physically verified extrema searches. -/
noncomputable def psRaw {I : Type} [Fintype I] [DecidableEq I] [LinearOrder I] [Nonempty I]
    (depth : ℕ) : Preparation I (CRecord V) (SummaryData I V) :=
  (authenticMaximumAtDepth (fun _ => redMinimumScore) depth).bind fun a =>
    (authenticMaximumAtDepth (fun _ => blueMaximumScore) depth).relabel fun b => (a,b)
/-- The exact product law of the two extrema runs. -/
theorem psRaw_prob {I : Type} [Fintype I] [DecidableEq I] [LinearOrder I] [Nonempty I]
    (depth : ℕ) (x : I → CRecord V) (a b : I × CRecord V) :
    (psRaw depth).prob x (a,b) =
    (authenticMaximumAtDepth (fun _ => redMinimumScore) depth).prob x a *
    (authenticMaximumAtDepth (fun _ => blueMaximumScore) depth).prob x b := by
  classical
  simp [psRaw, bind_prob, relabel_prob, Prod.mk.injEq, Finset.mul_sum, ite_and]
/-- Every raw summary consists of authentic full records. -/
theorem psRaw_verified {I : Type} [Fintype I] [DecidableEq I] [LinearOrder I] [Nonempty I]
    (depth : ℕ) (x : I → CRecord V) (s : SummaryData I V)
    (hs : 0 < (psRaw depth).prob x s) : x s.1.1 = s.1.2 ∧ x s.2.1 = s.2.2 := by
  rw [psRaw_prob] at hs
  have h₁ := (authenticMaximumAtDepth (fun (_ : I) => redMinimumScore (V := V)) depth).prob_nonneg x s.1
  have h₂ := (authenticMaximumAtDepth (fun (_ : I) => blueMaximumScore (V := V)) depth).prob_nonneg x s.2
  exact ⟨authenticMaximumAtDepth_verified _ depth x s.1 (by nlinarith),
    authenticMaximumAtDepth_verified _ depth x s.2 (by nlinarith)⟩
/-- The raw summary is exact except with twice the depth error. -/
theorem psRaw_success {I : Type} [Fintype I] [DecidableEq I] [LinearOrder I] [Nonempty I]
    (depth : ℕ) (x : I → CRecord V) :
    1 - 2 * (1/8 : ℝ)^(depth+1) ≤ (psRaw depth).prob x (exactSummary x) := by
  rw [exactSummary, psRaw_prob]
  have h₁ := authenticMaximumAtDepth_correct (fun (_ : I) => redMinimumScore (V := V)) depth x
  have h₂ := authenticMaximumAtDepth_correct (fun (_ : I) => blueMaximumScore (V := V)) depth x
  have hn := (authenticMaximumAtDepth (fun (_ : I) => redMinimumScore (V := V)) depth).prob_nonneg x
    (extremumRecord (fun _ => redMinimumScore) x)
  have he : (1/8 : ℝ)^(depth+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hm := mul_le_mul h₁ h₂ (sub_nonneg.mpr he) hn
  nlinarith [sq_nonneg ((1/8 : ℝ)^(depth+1))]
/-- The two independent extrema runs satisfy a linear-depth square-root cap. -/
theorem psRaw_cost {I : Type} [Fintype I] [DecidableEq I] [LinearOrder I] [Nonempty I]
    (depth : ℕ) (x : I → CRecord V) :
    (psRaw depth).cost x ≤ 16 * (depth+1) * (49 * uniformExtractionConstant+1) *
      Real.sqrt (Fintype.card I) := by
  classical
  rw [psRaw, bind_cost]
  have h₁ := authenticMaximumAtDepth_cost (fun (_ : I) => redMinimumScore (V := V)) depth x
  have h₂ := authenticMaximumAtDepth_cost (fun (_ : I) => blueMaximumScore (V := V)) depth x
  change _ + (∑ o, (authenticMaximumAtDepth (fun _ => redMinimumScore) depth).prob x o *
    (authenticMaximumAtDepth (fun _ => blueMaximumScore) depth).cost x) ≤ _
  rw [← Finset.sum_mul, sum_prob, one_mul]
  push_cast at h₁ h₂
  linarith
/-- The canonical exact cache on an arbitrary finite physical set. -/
noncomputable def psExactSummary (x : CWord n V) (S : Finset (Fin n)) : PSSummary n V := by
  classical
  exact if h : S.Nonempty then
    letI : Nonempty S := ⟨⟨h.choose,h.choose_spec⟩⟩
    psOfRecords Subtype.val (exactSummary (x ∘ Subtype.val : S → CRecord V))
  else psEmpty
/-- Actual zero-query empty handling and pulled-back amplified extrema preparation. -/
noncomputable def psSummaryOnSet (S : Finset (Fin n)) (depth : ℕ) :
    Preparation (Fin n) (CRecord V) (PSSummary n V) := by
  classical
  exact if h : S.Nonempty then
    letI : Nonempty S := ⟨⟨h.choose,h.choose_spec⟩⟩
    ((psRaw (I := S) depth).relabel (psOfRecords Subtype.val)).pullback Subtype.val
  else pure psEmpty



/-- Discarding wrong colors preserves authenticity on the physical set. -/
theorem psOfRecords_honest (x : CWord n V) (S : Finset (Fin n))
    (s : SummaryData S V) (h₁ : x s.1.1 = s.1.2) (h₂ : x s.2.1 = s.2.2) :
    PSHonest x S (psOfRecords Subtype.val s) := by
  rcases s with ⟨⟨i,u⟩,⟨j,v⟩⟩
  constructor
  · intro k a h
    cases u <;> simp [psOfRecords] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨i.property,h₁⟩
  · intro k a h
    cases v <;> simp [psOfRecords] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨j.property,h₂⟩
/-- The canonical partial cache attains all extrema on its physical set. -/
theorem psExactSummary_exact (x : CWord n V) (S : Finset (Fin n)) :
    PSExact x S (psExactSummary x S) := by
  classical
  unfold psExactSummary
  split_ifs with h
  · letI : Nonempty S := ⟨⟨h.choose,h.choose_spec⟩⟩
    refine ⟨psOfRecords_honest x S _ (by rfl) (by rfl), ?_, ?_⟩
    · intro i hi a ha
      obtain ⟨j,b,hj,hba⟩ := exact_red_le (x ∘ Subtype.val : S → CRecord V) (i := ⟨i,hi⟩) ha
      refine ⟨j.val,b,?_,hba⟩
      simp [psOfRecords,exactSummary,hj]
    · intro i hi a ha
      obtain ⟨j,b,hj,hab⟩ := le_exact_blue (x ∘ Subtype.val : S → CRecord V) (i := ⟨i,hi⟩) ha
      refine ⟨j.val,b,?_,hab⟩
      simp [psOfRecords,exactSummary,hj]
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    subst S
    exact psEmpty_exact x
/-- Every positive-probability partial cache is authentic, including error branches. -/
theorem psSummaryOnSet_honest (S : Finset (Fin n)) (depth : ℕ) (x : CWord n V)
    (s : PSSummary n V) (hs : 0 < (psSummaryOnSet S depth).prob x s) : PSHonest x S s := by
  classical
  unfold psSummaryOnSet at hs
  split_ifs at hs with h
  · letI : Nonempty S := ⟨⟨h.choose,h.choose_spec⟩⟩
    rw [pullback_prob,relabel_prob] at hs
    obtain ⟨o,_,ho⟩ := (Finset.sum_pos_iff_of_nonneg (fun o _ => by
      split_ifs; exact (psRaw depth).prob_nonneg _ o; rfl)).mp hs
    split_ifs at ho with he
    · subst s
      have hv := psRaw_verified depth (x ∘ Subtype.val : S → CRecord V) o ho
      exact psOfRecords_honest x S o hv.1 hv.2
    · linarith
  · rw [pure_prob] at hs
    split_ifs at hs with he
    · subst s
      simp [PSHonest,psEmpty]
    · linarith
/-- The exact canonical cache has geometric depth-dependent error. -/
theorem psSummaryOnSet_success (S : Finset (Fin n)) (depth : ℕ) (x : CWord n V) :
    1 - 2 * (1/8 : ℝ)^(depth+1) ≤
      (psSummaryOnSet S depth).prob x (psExactSummary x S) := by
  classical
  unfold psSummaryOnSet psExactSummary
  split_ifs with h
  · letI : Nonempty S := ⟨⟨h.choose,h.choose_spec⟩⟩
    rw [pullback_prob,relabel_prob]
    apply (psRaw_success depth (x ∘ Subtype.val : S → CRecord V)).trans
    have hp := Finset.single_le_sum (s := Finset.univ)
      (a := exactSummary (x ∘ Subtype.val : S → CRecord V))
      (f := fun o : SummaryData S V => if psOfRecords Subtype.val o =
        psOfRecords Subtype.val (exactSummary (x ∘ Subtype.val : S → CRecord V))
        then (psRaw depth).prob (x ∘ Subtype.val) o else 0)
      (fun o _ => by split_ifs; exact (psRaw depth).prob_nonneg _ o; rfl)
      (Finset.mem_univ _)
    simpa using hp
  · rw [pure_prob]
    simp only [ite_true]
    have : 0 ≤ (1/8 : ℝ)^(depth+1) := by positivity
    linarith
/-- The actual partial cache has the certified linear-depth square-root query cap. -/
theorem psSummaryOnSet_cost (S : Finset (Fin n)) (depth : ℕ) (x : CWord n V) :
    (psSummaryOnSet S depth).cost x ≤
      16 * (depth+1) * (49 * uniformExtractionConstant+1) * Real.sqrt S.card := by
  classical
  unfold psSummaryOnSet
  split_ifs with h
  · letI : Nonempty S := ⟨⟨h.choose,h.choose_spec⟩⟩
    have hc := psRaw_cost depth (x ∘ Subtype.val : S → CRecord V)
    simpa only [pullback_cost, relabel, Fintype.card_coe] using hc
  · change 0 ≤ _
    unfold uniformExtractionConstant
    positivity

end MonoidProduct.ColoredInversion
