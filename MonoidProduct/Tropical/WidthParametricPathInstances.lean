import MonoidProduct.Tropical.WidthParametricPathTablesPaid

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Canonical three-state records decode full original boundary paths -/
namespace MonoidProduct.Tropical.LocalQuery.WidthParametricPayload
open CappedProduct PaidCanonical WidthThree

/-- One original transition, with diagonal stays everywhere else. -/
def recordJump {d n : ℕ} (i : Fin n) (s t : Fin d) (q : Fin (n + 1)) : Fin d :=
  if q.val ≤ i.val then s else t

/-- A retained transition position gives the prescribed monotone boundary path. -/
theorem recordJump_mem {d n : ℕ} (i : Fin n) (s t : Fin d) (hst : s ≤ t) :
    recordJump i s t ∈ tpathMono n s t := by
  apply mem_tpathMono.mpr
  refine ⟨by simp [recordJump], by simp [recordJump, not_le_of_gt i.isLt], ?_⟩
  intro q
  simp only [recordJump, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | exact le_rfl | exact hst | omega

/-- The weight uses only the retained transition and the unit diagonal. -/
theorem recordJump_weight {S : Type} [Fintype S] [DecidableEq S]
    {d n : ℕ} {letter : S → TMat d} (hL : ∀ a, IsUtri (letter a))
    (x : Fin n → S) (i : Fin n) (s t : Fin d) :
    tpathWeight letter x (recordJump i s t) = letter (x i) s t := by
  have ht (q : Fin n) :
      letter (x q) (recordJump i s t q.castSucc) (recordJump i s t q.succ) =
        if q = i then letter (x i) s t else 0 := by
    by_cases he : q = i
    · subst q; simp [recordJump]
    · have hne : q.val ≠ i.val := fun h => he (Fin.ext h)
      have hs : recordJump i s t q.castSucc = recordJump i s t q.succ := by
        simp only [recordJump, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
      rw [hs, (hL _).diag, ite_eq_right he]
  simp only [tpathWeight, ht]
  simp

/-- Decode an adjacent maximum; missing records have an irrelevant constant default. -/
def adjacentBoundary {d n : ℕ} (r : MaxRecord n) (s t : Fin d) :
    Fin (n + 1) → Fin d :=
  ((singleAddress r).map (fun i => recordJump i s t)).getD (fun _ => s)

/-- The adjacent decoder attains every finite adjacent product entry. -/
theorem adjacentBoundary_valid {S : Type} [Fintype S] [DecidableEq S]
    {d n : ℕ} {letter : S → TMat d} (hL : ∀ a, IsUtri (letter a))
    (x : Fin n → S) (s t : Fin d) (hst : t.val = s.val + 1)
    (hn : linProd letter n x s t ≠ ⊥) :
    adjacentBoundary (canonicalMaxRecord (fun a => letter a s t) x) s t ∈
      tpathMono n s t ∧
    tpathWeight letter x
      (adjacentBoundary (canonicalMaxRecord (fun a => letter a s t) x) s t) =
        linProd letter n x s t := by
  have hv : maxRecordValue (canonicalMaxRecord (fun a => letter a s t) x) =
      linProd letter n x s t := by
    rw [linProd_apply_adjacent hL hst]
    exact maxRecordValue_canonicalMaxRecord _ _
  generalize hr : canonicalMaxRecord (fun a => letter a s t) x = r at hv ⊢
  cases r using WithBot.recBotCoe with
  | bot => exact (hn hv.symm).elim
  | coe z =>
    let i := OrderDual.ofDual (ofLex z).2
    let a := (ofLex z).1
    have hf : (z : MaxRecord n) = finiteMaxRecord a i := rfl
    have ha := (canonicalMaxRecord_eq_iff (fun a => letter a s t) x i a).mp
      (hr.trans hf)
    simp only [hf, adjacentBoundary, singleAddress_finite, Option.map_some,
      Option.getD_some]
    refine ⟨recordJump_mem _ _ _ (by change s.val ≤ t.val; omega), ?_⟩
    rw [recordJump_weight hL, ha.1]
    exact hv

/-- Decode the two retained original positions in a canonical top record. -/
noncomputable def pairBoundary {n : ℕ} (r : WithBot PairScore) :
    Fin (n + 1) → Fin 3 :=
  ((pairAddresses n r).map (fun p => widthThreePairPath p.1 p.2)).getD (fun _ => 0)

/-- Every finite canonical top entry has its genuine two-transition path. -/
theorem pairBoundary_valid {S : Type} [Fintype S] [DecidableEq S]
    {n : ℕ} {letter : S → TMat 3} (hL : ∀ a, IsPure (letter a))
    (x : Fin n → S) (hn : linProd letter n x 0 2 ≠ ⊥) :
    pairBoundary (canonicalWidthThree letter x).2.2 ∈ tpathMono n 0 2 ∧
    tpathWeight letter x (pairBoundary (canonicalWidthThree letter x).2.2) =
      linProd letter n x 0 2 := by
  have hr : (canonicalWidthThree letter x).2.2 ≠ ⊥ := by
    intro h
    apply hn
    change (canonicalWidthThree letter x).1 0 2 = ⊥
    rw [← canonicalWidthThree_top_record_value hL x, h]
    rfl
  have hc := pairAddresses_complete
    (fun i => letter (x i) 0 1) (fun i => letter (x i) 1 2) hr
  cases hp : pairAddresses n (canonicalWidthThree letter x).2.2 with
  | none => exact (hc hp).elim
  | some p =>
    obtain ⟨a, b, he⟩ := pairAddresses_spec _ p hp
    have hs := canonicalWidthThree_top_record_path hL x p.1 p.2 a b he
    simp only [pairBoundary, hp, Option.map_some, Option.getD_some]
    exact ⟨(Finset.mem_filter.mp hs.2.1).1, hs.2.2.2.1⟩

/-- Full matrix and original boundary paths decoded solely from retained records. -/
noncomputable def threeTable {n : ℕ}
    (r : TMat 3 × ((MaxRecord n × MaxRecord n) × WithBot PairScore)) : FullTable 3 n where
  matrix := r.1
  path s t := if s = 0 ∧ t = 1 then adjacentBoundary r.2.1.1 s t
    else if s = 1 ∧ t = 2 then adjacentBoundary r.2.1.2 s t
    else if s = 0 ∧ t = 2 then pairBoundary r.2.2 else fun _ => s

/-- All finite entries, including the diagonal and empty word, have correct paths. -/
theorem threeTable_valid {S : Type} [Fintype S] [DecidableEq S]
    {n : ℕ} {letter : S → TMat 3} (hL : ∀ a, IsPure (letter a))
    (x : Fin n → S) : (threeTable (canonicalWidthThree letter x)).Valid letter x := by
  refine ⟨rfl, ?_⟩
  intro s t hn
  change linProd letter n x s t ≠ ⊥ at hn
  have hu := isUtri_linProd (fun a => (hL a).toIsUtri) n x
  have hst : s ≤ t := le_of_not_gt (fun h => hn (hu.below s t h))
  by_cases he : s = t
  · subst t
    have hm : (fun _ : Fin (n + 1) => s) ∈ tpathMono n s s :=
      mem_tpathMono.mpr ⟨rfl, rfl, fun _ => le_rfl⟩
    have hw : tpathWeight letter x (fun _ => s) = linProd letter n x s s := by
      simp [tpathWeight, fun a => (hL a).toIsUtri.diag s, hu.diag]
    fin_cases s <;> simpa [threeTable, canonicalWidthThree] using And.intro hm hw
  · have hval : s.val ≤ t.val := hst
    fin_cases s <;> fin_cases t <;> try { norm_num at hval } <;> try contradiction
    · simpa [threeTable, canonicalWidthThree, widthThreeRecords] using
        adjacentBoundary_valid (fun a => (hL a).toIsUtri) x (0 : Fin 3) 1 rfl hn
    · simpa [threeTable, canonicalWidthThree] using pairBoundary_valid hL x hn
    · simpa [threeTable, canonicalWidthThree, widthThreeRecords] using
        adjacentBoundary_valid (fun a => (hL a).toIsUtri) x (1 : Fin 3) 2 rfl hn

/-- The actual canonical three-state output supplies the previous-width path interface,
for every word length, without reading the word during decoding. -/
noncomputable def canonicalThreePathReadout {S : Type} [Fintype S] [DecidableEq S] :
    PathReadout (canonicalThree (S := S)) where
  decode := threeTable
  valid := fun hL x => threeTable_valid hL x

end MonoidProduct.Tropical.LocalQuery.WidthParametricPayload
