import MonoidProduct.Tropical.PaidHullPaths

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Original two-transition paths decoded from paid tile records -/
namespace MonoidProduct.Tropical.LocalQuery.PaidCanonical

open DyadicNode

/-- Decode the two local transition addresses from a finite canonical pair
record. The decoder has no access to the word. -/
noncomputable def pairAddresses (m : ℕ) (r : WithBot WidthThree.PairScore) :
    Option (Fin m × Fin m) := by
  classical
  exact if h : ∃ p : Fin m × Fin m, ∃ a b : ℝ,
      r = (WidthThree.pairScore p.1 p.2 a b : WithBot WidthThree.PairScore)
    then some (Classical.choose h) else none

/-- Every successful address decoder is justified by the supplied record alone. -/
theorem pairAddresses_spec {m : ℕ} (r : WithBot WidthThree.PairScore)
    (p : Fin m × Fin m) (h : pairAddresses m r = some p) :
    ∃ a b : ℝ, r = (WidthThree.pairScore p.1 p.2 a b : WithBot WidthThree.PairScore) := by
  classical
  unfold pairAddresses at h
  split_ifs at h with he
  · cases Option.some.inj h
    exact Classical.choose_spec he

/-- Finite authentic canonical pair records always decode successfully. -/
theorem pairAddresses_complete {m : ℕ} (a b : Fin m → Trop)
    (h : WidthThree.canonicalPairRecord a b ≠ ⊥) :
    pairAddresses m (WidthThree.canonicalPairRecord a b) ≠ none := by
  classical
  obtain ⟨i, j, u, v, _, _, _, hr⟩ := WidthThree.canonicalPairRecord_attained a b h
  unfold pairAddresses
  have he : ∃ p : Fin m × Fin m, ∃ u v : ℝ,
      WidthThree.canonicalPairRecord a b =
        (WidthThree.pairScore p.1 p.2 u v : WithBot WidthThree.PairScore) :=
    ⟨(i, j), u, v, hr⟩
  simp only [dite_eq_left he, ne_eq, reduceCtorEq, not_false_eq_true]

/-- Lift the decoded original positions to a four-state path from zero to two. -/
def leadingPairPath {n : ℕ} (i j : Fin n) (q : Fin (n + 1)) : Fin 4 :=
  (widthThreePairPath i j q).castSucc

/-- Lifting the two-transition path preserves its actual endpoints and monotonicity. -/
theorem leadingPairPath_mem {n : ℕ} {i j : Fin n} (hij : i < j) :
    leadingPairPath i j ∈ tpathMono n 0 2 := by
  have hm := mem_tpathMono.mp (Finset.mem_filter.mp (widthThreePairPath_mem hij)).1
  apply mem_tpathMono.mpr
  refine ⟨?_, ?_, ?_⟩
  · unfold leadingPairPath
    rw [hm.1]
    rfl
  · unfold leadingPairPath
    rw [hm.2.1]
    rfl
  · intro q
    exact hm.2.2 q

/-- The decoded four-state path uses exactly its two original transition addresses. -/
theorem leadingPairPath_strict {n : ℕ} {i j : Fin n} (hij : i < j) :
    tpathStrict (leadingPairPath i j) = {i, j} := by
  simpa only [tpathStrict, leadingPairPath, Fin.castSucc_lt_castSucc_iff] using
    tpathStrict_widthThreePairPath hij

/-- The original lifted path has the sum of its two raw original transition weights. -/
theorem leadingPairPath_weight {S : Type} [Fintype S] [DecidableEq S]
    {n : ℕ} {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (x : Fin n → S) {i j : Fin n} (hij : i < j) :
    tpathWeight letter x (leadingPairPath i j) = letter (x i) 0 1 + letter (x j) 1 2 := by
  exact tpathWeight_widthThreePairPath
    (fun a => (hL a).leadingPrincipal.toIsUtri) x hij

variable {S : Type} [Fintype S] [DecidableEq S] {L : ℕ}

/-- Decode a paid leading proper-entry record to an explicit path on the entire
original word. All other positions are diagonal stays. No word is an argument. -/
noncomputable def leadingTilePath (u : DyadicNode L)
    (r : ShortRecord (2 ^ u.height) × ShortRecord (2 ^ u.height)) :
    Option (Fin (2 ^ L + 1) → Fin 4) :=
  (pairAddresses (2 ^ u.height) r.1.2.2).map
    (fun p => leadingPairPath (u.localAddress p.1) (u.localAddress p.2))

/-- A successfully decoded paid proper-entry path is authentic on the full
original word and realizes the tile's exact `(0,2)` entry. -/
theorem leadingTilePath_correct {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) (p : Fin (2 ^ L + 1) → Fin 4)
    (h : leadingTilePath u (shorter letter u x) = some p) :
    p ∈ tpathMono (2 ^ L) 0 2 ∧
    tpathWeight letter x p = u.product letter x 0 2 := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨a, b, hr⟩ := pairAddresses_spec _ q hq
  have ha := leading_pair_authentic letter u x q.1 q.2 a b hr
  refine ⟨leadingPairPath_mem ha.1, ?_⟩
  rw [leadingPairPath_weight hL x ha.1, ha.2.1, ha.2.2,
    ← leading_pair_value hL, hr]
  rfl

/-- Every nonmissing leading proper tile entry has a records-only original path. -/
theorem leadingTilePath_complete {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) (h : u.product letter x 0 2 ≠ ⊥) :
    leadingTilePath u (shorter letter u x) ≠ none := by
  have hr : (shorter letter u x).1.2.2 ≠ ⊥ := by
    intro he
    apply h
    rw [← leading_pair_value hL, he]
    rfl
  have hc := pairAddresses_complete
    (fun q => leadingPrincipal (letter (x (u.localAddress q))) 0 1)
    (fun q => leadingPrincipal (letter (x (u.localAddress q))) 1 2) hr
  intro he
  cases hp : pairAddresses (2 ^ u.height) (shorter letter u x).1.2.2 with
  | none => exact hc hp
  | some p => simp [leadingTilePath, hp] at he

/-- Retain an actual decoded proper path alongside the paid tile transcript. -/
noncomputable def tileWithLeadingPath (letter : S → TMat 4) (τ : ℝ)
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) :=
  (tile letter τ u x, leadingTilePath u (shorter letter u x))

open Classical QuantumQueryComplexity in
/-- Decoding and retaining the original proper path adds neither queries nor
an output-disagreement mask: the same paid shorter transcript suffices. -/
theorem supported_tileWithLeadingPath {X : Type} [Fintype X] [DecidableEq X]
    {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => tileWithLeadingPath letter τ u (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (2 * WidthThree.fullDualConstant * Real.sqrt (2 ^ u.height)) := by
  apply (supported_tile hL read τ u).ofKer
  intro x y
  constructor
  · intro he
    exact Prod.ext he (congrArg (leadingTilePath u) (congrArg Prod.fst he))
  · exact fun he => congrArg Prod.fst he

/-- Lift the decoded original positions to a four-state path from one to three. -/
def trailingPairPath {n : ℕ} (i j : Fin n) (q : Fin (n + 1)) : Fin 4 :=
  (widthThreePairPath i j q).succ

/-- Lifting the two-transition path preserves its actual endpoints and monotonicity. -/
theorem trailingPairPath_mem {n : ℕ} {i j : Fin n} (hij : i < j) :
    trailingPairPath i j ∈ tpathMono n 1 3 := by
  have hm := mem_tpathMono.mp (Finset.mem_filter.mp (widthThreePairPath_mem hij)).1
  apply mem_tpathMono.mpr
  refine ⟨?_, ?_, ?_⟩
  · unfold trailingPairPath
    rw [hm.1]
    rfl
  · unfold trailingPairPath
    rw [hm.2.1]
    rfl
  · intro q
    exact Fin.succ_le_succ_iff.mpr (hm.2.2 q)

/-- The decoded four-state path uses exactly its two original transition addresses. -/
theorem trailingPairPath_strict {n : ℕ} {i j : Fin n} (hij : i < j) :
    tpathStrict (trailingPairPath i j) = {i, j} := by
  simpa only [tpathStrict, trailingPairPath, Fin.succ_lt_succ_iff] using
    tpathStrict_widthThreePairPath hij

/-- The original lifted path has the sum of its two raw original transition weights. -/
theorem trailingPairPath_weight {S : Type} [Fintype S] [DecidableEq S]
    {n : ℕ} {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (x : Fin n → S) {i j : Fin n} (hij : i < j) :
    tpathWeight letter x (trailingPairPath i j) = letter (x i) 1 2 + letter (x j) 2 3 := by
  exact tpathWeight_widthThreePairPath
    (fun a => (hL a).trailingPrincipal.toIsUtri) x hij

variable {S : Type} [Fintype S] [DecidableEq S] {L : ℕ}

/-- Decode a paid trailing proper-entry record to an explicit path on the entire
original word. All other positions are diagonal stays. No word is an argument. -/
noncomputable def trailingTilePath (u : DyadicNode L)
    (r : ShortRecord (2 ^ u.height) × ShortRecord (2 ^ u.height)) :
    Option (Fin (2 ^ L + 1) → Fin 4) :=
  (pairAddresses (2 ^ u.height) r.2.2.2).map
    (fun p => trailingPairPath (u.localAddress p.1) (u.localAddress p.2))

/-- A successfully decoded paid proper-entry path is authentic on the full
original word and realizes the tile's exact `(1,3)` entry. -/
theorem trailingTilePath_correct {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) (p : Fin (2 ^ L + 1) → Fin 4)
    (h : trailingTilePath u (shorter letter u x) = some p) :
    p ∈ tpathMono (2 ^ L) 1 3 ∧
    tpathWeight letter x p = u.product letter x 1 3 := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨a, b, hr⟩ := pairAddresses_spec _ q hq
  have ha := trailing_pair_authentic letter u x q.1 q.2 a b hr
  refine ⟨trailingPairPath_mem ha.1, ?_⟩
  rw [trailingPairPath_weight hL x ha.1, ha.2.1, ha.2.2,
    ← trailing_pair_value hL, hr]
  rfl

/-- Every nonmissing trailing proper tile entry has a records-only original path. -/
theorem trailingTilePath_complete {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) (h : u.product letter x 1 3 ≠ ⊥) :
    trailingTilePath u (shorter letter u x) ≠ none := by
  have hr : (shorter letter u x).2.2.2 ≠ ⊥ := by
    intro he
    apply h
    rw [← trailing_pair_value hL, he]
    rfl
  have hc := pairAddresses_complete
    (fun q => trailingPrincipal (letter (x (u.localAddress q))) 0 1)
    (fun q => trailingPrincipal (letter (x (u.localAddress q))) 1 2) hr
  intro he
  cases hp : pairAddresses (2 ^ u.height) (shorter letter u x).2.2.2 with
  | none => exact hc hp
  | some p => simp [trailingTilePath, hp] at he


/-- The boundary vector with one strict jump at a retained original address. -/
def singlePath {n : ℕ} (i : Fin n) (s t : Fin 4) (q : Fin (n + 1)) : Fin 4 :=
  if q.val ≤ i.val then s else t

/-- A single retained jump gives a nondecreasing path with its prescribed endpoints. -/
theorem singlePath_mem {n : ℕ} (i : Fin n) (s t : Fin 4) (hst : s ≤ t) :
    singlePath i s t ∈ tpathMono n s t := by
  apply mem_tpathMono.mpr
  refine ⟨by simp [singlePath], by simp [singlePath, not_le_of_gt i.isLt], ?_⟩
  intro q
  simp only [singlePath, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | exact le_rfl | exact hst | omega

/-- The one-jump path uses only its retained original transition weight. -/
theorem singlePath_weight {n : ℕ} {letter : S → TMat 4}
    (hL : ∀ a, IsUtri (letter a)) (x : Fin n → S) (i : Fin n) (s t : Fin 4) :
    tpathWeight letter x (singlePath i s t) = letter (x i) s t := by
  have ht (q : Fin n) :
      letter (x q) (singlePath i s t q.castSucc) (singlePath i s t q.succ) =
        if q = i then letter (x i) s t else 0 := by
    by_cases he : q = i
    · subst q
      simp [singlePath]
    · have hne : q.val ≠ i.val := fun h => he (Fin.ext h)
      have hs : singlePath i s t q.castSucc = singlePath i s t q.succ := by
        simp only [singlePath, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
      rw [hs, (hL _).diag, ite_eq_right he]
  simp only [tpathWeight, ht]
  simp

/-- Decode a finite maximum record to its retained local transition position. -/
def singleAddress {m : ℕ} (r : MaxRecord m) : Option (Fin m) :=
  r.map (fun p => OrderDual.ofDual (ofLex p).2)

/-- The single-position decoder reads the original position encoded by the record. -/
@[simp] theorem singleAddress_finite {m : ℕ} (a : ℝ) (i : Fin m) :
    singleAddress (finiteMaxRecord a i) = some i := rfl

/-- The three adjacent entry records extracted from the two paid principal records. -/
def adjacentRecord {m : ℕ} (r : ShortRecord m × ShortRecord m) (e : Fin 3) :
    MaxRecord m := if e = 0 then r.1.2.1.1 else if e = 1 then r.1.2.1.2 else r.2.2.1.2

/-- The extracted adjacent record is exactly the canonical original tile maximum. -/
theorem adjacentRecord_shorter (letter : S → TMat 4) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (e : Fin 3) :
    adjacentRecord (shorter letter u x) e =
      canonicalMaxRecord (fun a => letter a e.castSucc e.succ)
        (fun q => x (u.localAddress q)) := by
  fin_cases e <;> rfl

/-- Decode any of the three adjacent paid entries into an original one-jump path. -/
def adjacentTilePath (u : DyadicNode L)
    (r : ShortRecord (2 ^ u.height) × ShortRecord (2 ^ u.height)) (e : Fin 3) :
    Option (Fin (2 ^ L + 1) → Fin 4) :=
  (singleAddress (adjacentRecord r e)).map
    (fun i => singlePath (u.localAddress i) e.castSucc e.succ)

/-- Successful adjacent decoding yields a genuine original path realizing the
exact proper tile entry, using only the paid canonical single record. -/
theorem adjacentTilePath_correct {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) (e : Fin 3)
    (p : Fin (2 ^ L + 1) → Fin 4)
    (h : adjacentTilePath u (shorter letter u x) e = some p) :
    p ∈ tpathMono (2 ^ L) e.castSucc e.succ ∧
    tpathWeight letter x p = u.product letter x e.castSucc e.succ := by
  unfold adjacentTilePath at h
  rw [adjacentRecord_shorter] at h
  generalize hr : canonicalMaxRecord (fun a => letter a e.castSucc e.succ)
    (fun q => x (u.localAddress q)) = r at h
  cases r using WithBot.recBotCoe with
  | bot => cases h
  | coe z =>
    let i := OrderDual.ofDual (ofLex z).2
    let a := (ofLex z).1
    have hf : (z : MaxRecord (2 ^ u.height)) = finiteMaxRecord a i := rfl
    rw [hf, singleAddress_finite] at h
    have hp : singlePath (u.localAddress i) e.castSucc e.succ = p := Option.some.inj h
    subst p
    have ha := (canonicalMaxRecord_eq_iff (fun a => letter a e.castSucc e.succ)
      (fun q => x (u.localAddress q)) i a).mp (hr.trans hf)
    refine ⟨singlePath_mem _ _ _ (by exact Nat.le_succ _), ?_⟩
    rw [singlePath_weight (fun a => (hL a).toIsUtri), ha.1,
      u.product_eq_linProd_localAddress,
      linProd_apply_adjacent (fun a => (hL a).toIsUtri) (by rfl),
      ← maxRecordValue_canonicalMaxRecord (fun a => letter a e.castSucc e.succ)
        (fun q => x (u.localAddress q)), hr, hf]
    rfl

/-- Every finite adjacent tile entry is decoded to an original one-jump path. -/
theorem adjacentTilePath_complete {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) (e : Fin 3)
    (h : u.product letter x e.castSucc e.succ ≠ ⊥) :
    adjacentTilePath u (shorter letter u x) e ≠ none := by
  have hv : maxRecordValue (adjacentRecord (shorter letter u x) e) =
      u.product letter x e.castSucc e.succ := by
    rw [adjacentRecord_shorter, u.product_eq_linProd_localAddress,
      linProd_apply_adjacent (fun a => (hL a).toIsUtri) (by rfl)]
    exact maxRecordValue_canonicalMaxRecord _ _
  unfold adjacentTilePath
  generalize hr : adjacentRecord (shorter letter u x) e = r at hv ⊢
  cases r using WithBot.recBotCoe with
  | bot => exact (h hv.symm).elim
  | coe z => intro he; cases he

/-- Word-independent original-path readout for all five strictly upper proper
entries: the three adjacent entries and the two two-transition entries. -/
noncomputable def properTilePaths (u : DyadicNode L)
    (r : ShortRecord (2 ^ u.height) × ShortRecord (2 ^ u.height)) :=
  ((fun e => adjacentTilePath u r e), leadingTilePath u r, trailingTilePath u r)

/-- The full paid tile output retaining all five original proper-entry paths. -/
noncomputable def tileWithProperPaths (letter : S → TMat 4) (τ : ℝ)
    (u : DyadicNode L) (x : Fin (2 ^ L) → S) :=
  (tile letter τ u x, properTilePaths u (shorter letter u x))

open Classical QuantumQueryComplexity in
/-- Retaining all five explicit proper-entry paths uses the already paid tile
cost, with no extra query and no output-disagreement postprocessing mask. -/
theorem supported_tileWithProperPaths {X : Type} [Fintype X] [DecidableEq X]
    {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => tileWithProperPaths letter τ u (read x))
      (u.positions : Set (Fin (2 ^ L)))
      (2 * WidthThree.fullDualConstant * Real.sqrt (2 ^ u.height)) := by
  apply (supported_tile hL read τ u).ofKer
  intro x y
  constructor
  · intro he
    exact Prod.ext he (congrArg (properTilePaths u) (congrArg Prod.fst he))
  · exact fun he => congrArg Prod.fst he

/-- Every ordered gap tile retains its five decoded original proper paths.
The order and original labels come from the already paid canonical gap transcript. -/
noncomputable def gapWithProperPaths (letter : S → TMat 4) (τ : ℝ) (a b : ℕ)
    (x : Fin (2 ^ L) → S) :=
  (gap letter τ a b x,
    (gap letter τ a b x).1.map (fun p => properTilePaths p.1 p.2.1))

open Classical QuantumQueryComplexity in
/-- Retaining all original proper paths on every ordered gap tile preserves
the paid gap cost `16 fullDualConstant sqrt(b-a)` and its original support.
This is a tile transcript, not yet an assembled whole-gap top witness. -/
theorem supported_gapWithProperPaths {X : Type} [Fintype X] [DecidableEq X]
    {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (a b : ℕ) (hb : b ≤ 2 ^ L) :
    HasSupportedDual read (fun x => gapWithProperPaths letter τ a b (read x))
      (window L a b : Set (Fin (2 ^ L)))
      (16 * WidthThree.fullDualConstant * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  apply (supported_gap hL read τ a b hb).ofKer
  intro x y
  constructor
  · intro he
    apply Prod.ext he
    change (gap letter τ a b (read x)).1.map _ = (gap letter τ a b (read y)).1.map _
    rw [he]
  · exact fun he => congrArg Prod.fst he

end MonoidProduct.Tropical.LocalQuery.PaidCanonical
