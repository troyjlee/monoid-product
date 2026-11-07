import MonoidProduct.Infix.VerifiedSearchAlphabet

/-!
# Indexed physical-alphabet simulation

A known index-dependent predicate is evaluated between a physical query and
its uncomputation. This extends the existing AlphabetSimulation construction
without changing the two-query overhead, including excluded-position masks.
-/
set_option synthInstance.maxSize 100000
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
namespace MonoidProduct.Infix.VerifiedSearch.Indexed
open QuantumQueryComplexity Matrix
open scoped Matrix
variable {ι σ τ W : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
  [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype W] [DecidableEq W]
/-! ## The middle step: writing `lift` into the `τ`-register -/

/-- Controlled on the `σ`-answer register holding `some s`, perform the
`τ`-transposition `⊥ ↔ some (lift i s)`.  Input-independent: it only reads a
register the oracle has already filled. -/
def liftSwapMap (lift : Option ι → σ → τ) :
    QBasis ι σ (Option τ × W) → QBasis ι σ (Option τ × W)
  | (i, none, t, w) => (i, none, t, w)
  | (i, some s, t, w) =>
      (i, some s, Equiv.swap none (some (lift i s)) t, w)

lemma liftSwapMap_involutive (lift : Option ι → σ → τ) :
    Function.Involutive (liftSwapMap (ι := ι) (W := W) lift) := by
  rintro ⟨i, s, t, w⟩
  cases s with
  | none => rfl
  | some s =>
      show (i, some s, Equiv.swap none (some (lift i s))
        (Equiv.swap none (some (lift i s)) t), w) = _
      rw [Equiv.swap_apply_self]

/-- The `σ`-answer register is untouched. -/
lemma liftSwapMap_snd (lift : Option ι → σ → τ) (p : QBasis ι σ (Option τ × W)) :
    (liftSwapMap lift p).2.1 = p.2.1 := by
  obtain ⟨i, s, t, w⟩ := p
  cases s <;> rfl

/-- The index register is untouched. -/
lemma liftSwapMap_fst (lift : Option ι → σ → τ) (p : QBasis ι σ (Option τ × W)) :
    (liftSwapMap lift p).1 = p.1 := by
  obtain ⟨i, s, t, w⟩ := p
  cases s <;> rfl

noncomputable def liftSwapMat (lift : Option ι → σ → τ) :
    Matrix (QBasis ι σ (Option τ × W)) (QBasis ι σ (Option τ × W)) ℂ :=
  qPerm (liftSwapMap_involutive (ι := ι) (W := W) lift).toPerm

lemma liftSwapMat_mulVec_apply (lift : Option ι → σ → τ)
    (ψ : QBasis ι σ (Option τ × W) → ℂ) (p : QBasis ι σ (Option τ × W)) :
    (liftSwapMat lift *ᵥ ψ) p = ψ (liftSwapMap lift p) := by
  rw [liftSwapMat, qPerm_mulVec_apply]
  rfl

lemma liftSwapMat_mem_unitaryGroup (lift : Option ι → σ → τ) :
    liftSwapMat (ι := ι) (W := W) lift
      ∈ Matrix.unitaryGroup (QBasis ι σ (Option τ × W)) ℂ :=
  qPerm_mem_unitaryGroup _

/-! ## The gadget -/

/-- **The `σ`-answer register comes back blank**: the two oracle calls cancel
on it, because the middle step does not touch it and the index register is
constant throughout. -/
lemma gadget_snd (lift : Option ι → σ → τ) (a : ι → σ) (p : QBasis ι σ (Option τ × W)) :
    (oracleMap a (liftSwapMap lift (oracleMap a p))).2.1 = p.2.1 := by
  have hfst : (liftSwapMap lift (oracleMap a p)).1 = p.1 := by
    rw [liftSwapMap_fst, oracleMap_fst]
  have hsnd : (liftSwapMap lift (oracleMap a p)).2.1 = (oracleMap a p).2.1 :=
    liftSwapMap_snd lift _
  cases hi : p.1 with
  | none =>
      rw [oracleMap_snd_of_fst_none (by rw [hfst, hi]), hsnd,
        oracleMap_snd_of_fst_none hi]
  | some i =>
      rw [oracleMap_snd_of_fst_some (show (liftSwapMap lift
          (oracleMap a p)).1 = some i from by rw [hfst, hi]), hsnd,
        oracleMap_snd_of_fst_some hi, Equiv.swap_apply_self]

/-- **On a blank input the gadget performs the simulated query.** -/
lemma gadget_blank (lift : Option ι → σ → τ) (a : ι → σ) (i : Option ι) (t : Option τ)
    (w : W) :
    oracleMap a (liftSwapMap lift
        (oracleMap a ((i, none, t, w) : QBasis ι σ (Option τ × W))))
      = ((oracleMap (fun j => lift (some j) (a j)) ((i, t, w) : QBasis ι τ W)).1,
          none,
          (oracleMap (fun j => lift (some j) (a j)) ((i, t, w) : QBasis ι τ W)).2.1,
          (oracleMap (fun j => lift (some j) (a j)) ((i, t, w) : QBasis ι τ W)).2.2) := by
  cases i with
  | none => rfl
  | some i =>
      rw [oracleMap_some, Equiv.swap_apply_left]
      show oracleMap a ((some i, some (a i),
          Equiv.swap none (some (lift (some i) (a i))) t, w) :
            QBasis ι σ (Option τ × W)) = _
      rw [oracleMap_some, Equiv.swap_apply_right]
      rfl

/-- **The gadget, on embedded states**: two `σ`-queries with the lookup in
between act as one `τ`-query. -/
lemma gadget_mulVec (lift : Option ι → σ → τ) (a : ι → σ) (ψ : QBasis ι τ W → ℂ) :
    oracleMat a *ᵥ (liftSwapMat lift *ᵥ
        (oracleMat a *ᵥ embedAnswer (σ := σ) ψ))
      = embedAnswer (σ := σ) (oracleMat (fun j => lift (some j) (a j)) *ᵥ ψ) := by
  funext p
  rw [oracleMat_mulVec_apply, liftSwapMat_mulVec_apply, oracleMat_mulVec_apply]
  obtain ⟨i, s, t, w⟩ := p
  cases s with
  | some s =>
      -- the spectator is not blank on either side, so both sides vanish
      have hs : (oracleMap a (liftSwapMap lift
          (oracleMap a ((i, some s, t, w) : QBasis ι σ (Option τ × W))))).2.1
          = some s := gadget_snd lift a _
      rw [embedAnswer_eq, embedAnswer_eq, hs, blankAnswer_some, mul_zero]
      exact (mul_zero _).symm
  | none =>
      rw [gadget_blank, embedAnswer_apply, embedAnswer_apply,
        oracleMat_mulVec_apply]

/-! ## The compiled routine -/

/-- The two-query section lookup: query, write `lift` into the `τ`-register,
query again to clean the `σ`-register. -/
noncomputable def sectionQuery (lift : Option ι → σ → τ) :
    QRoutine ι σ (Option τ × W) where
  len := 2
  step t := if t = 1 then liftSwapMat lift else 1
  step_unitary t := by
    by_cases h : t = 1
    · rw [if_pos h]
      exact liftSwapMat_mem_unitaryGroup lift
    · rw [if_neg h]
      exact Submonoid.one_mem _

@[simp] lemma sectionQuery_len (lift : Option ι → σ → τ) :
    (sectionQuery (ι := ι) (W := W) lift).len = 2 := rfl

/-- **The compiled routine**: each of `R`'s steps is carried over by
`kronLift`, and each of its queries is replaced by the two-query gadget. -/
noncomputable def mapAlphabet (lift : Option ι → σ → τ) (R : QRoutine ι τ W) :
    QRoutine ι σ (Option τ × W) where
  len := 2 * R.len
  step t :=
    if t % 2 = 1 then liftSwapMat lift
    else kronLift basisEquiv (R.step (t / 2))
  step_unitary t := by
    by_cases h : t % 2 = 1
    · rw [if_pos h]
      exact liftSwapMat_mem_unitaryGroup lift
    · rw [if_neg h]
      exact kronLift_mem_unitaryGroup _ (R.step_unitary _)

@[simp] lemma mapAlphabet_len (lift : Option ι → σ → τ) (R : QRoutine ι τ W) :
    (mapAlphabet (ι := ι) lift R).len = 2 * R.len := rfl

lemma mapAlphabet_step_even (lift : Option ι → σ → τ) (R : QRoutine ι τ W) (j : ℕ) :
    (mapAlphabet (ι := ι) lift R).step (2 * j)
      = kronLift basisEquiv (R.step j) := by
  show (if (2 * j) % 2 = 1 then liftSwapMat lift
      else kronLift basisEquiv (R.step ((2 * j) / 2))) = _
  rw [if_neg (by omega), show 2 * j / 2 = j from by omega]

lemma mapAlphabet_step_odd (lift : Option ι → σ → τ) (R : QRoutine ι τ W) (j : ℕ) :
    (mapAlphabet (ι := ι) lift R).step (2 * j + 1) = liftSwapMat lift := by
  show (if (2 * j + 1) % 2 = 1 then liftSwapMat lift
      else kronLift basisEquiv (R.step ((2 * j + 1) / 2))) = _
  rw [if_pos (by omega)]

/-- **The compiled routine runs as the original**, on embedded states. -/
theorem mapAlphabet_runUpto (lift : Option ι → σ → τ) (R : QRoutine ι τ W) (a : ι → σ)
    (ψ : QBasis ι τ W → ℂ) (t : ℕ) :
    (mapAlphabet lift R).runUpto a (2 * t) *ᵥ embedAnswer (σ := σ) ψ
      = embedAnswer (σ := σ) (R.runUpto (fun j => lift (some j) (a j)) t *ᵥ ψ) := by
  induction t with
  | zero =>
      rw [Nat.mul_zero, QRoutine.runUpto_zero, QRoutine.runUpto_zero,
        show (mapAlphabet (ι := ι) lift R).step 0
          = kronLift basisEquiv (R.step 0) from by
            simpa using mapAlphabet_step_even lift R 0,
        embedAnswer, embedAnswer, kronLift_mulVec_splitVec]
  | succ t ih =>
      have hstep : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [hstep, QRoutine.runUpto_succ, QRoutine.runUpto_succ,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih,
        show (mapAlphabet (ι := ι) lift R).step (2 * t + 1)
          = liftSwapMat lift from mapAlphabet_step_odd lift R t,
        gadget_mulVec,
        show (2 * t + 1) + 1 = 2 * (t + 1) from by omega,
        show (mapAlphabet (ι := ι) lift R).step (2 * (t + 1))
          = kronLift basisEquiv (R.step (t + 1)) from
            mapAlphabet_step_even lift R (t + 1),
        embedAnswer, embedAnswer, kronLift_mulVec_splitVec,
        QRoutine.runUpto_succ, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]

/-- The contract in `run` form. -/
theorem mapAlphabet_run (lift : Option ι → σ → τ) (R : QRoutine ι τ W) (a : ι → σ)
    (ψ : QBasis ι τ W → ℂ) :
    (mapAlphabet lift R).run a *ᵥ embedAnswer (σ := σ) ψ
      = embedAnswer (σ := σ) (R.run (fun j => lift (some j) (a j)) *ᵥ ψ) := by
  rw [QRoutine.run, QRoutine.run, mapAlphabet_len]
  exact mapAlphabet_runUpto lift R a ψ R.len


variable {O : Type} [Fintype O] [DecidableEq O]

/-- Run an optional-output trial through a physical alphabet map, at two
physical queries per simulated query. -/
noncomputable def physicalTrial (lift : Option ι → σ → τ) (T : OTrial ι τ O) : OTrial ι σ O where
  W := Option τ × T.W
  alg := ((mapAlphabet lift (QRoutine.mk T.q T.alg.step T.alg.step_unitary)).toAlg
    (embedAnswer (σ := σ) T.alg.init) (isQState_embedAnswer T.alg.init_isQState)
    (fun p => T.alg.readout (basisEquiv p).1))
  q := 2 * T.q

/-- The physical simulation preserves every outcome probability exactly. -/
theorem physicalTrial_pr (lift : Option ι → σ → τ) (T : OTrial ι τ O) (a : ι → σ) (o : Option O) :
    (physicalTrial lift T).pr a o = T.pr (fun i => lift (some i) (a i)) o := by
  change ((mapAlphabet lift (QRoutine.mk T.q T.alg.step T.alg.step_unitary)).toAlg
    (embedAnswer (σ := σ) T.alg.init) (isQState_embedAnswer T.alg.init_isQState)
    (fun p => T.alg.readout (basisEquiv p).1)).prob a (2 * T.q) o = _
  rw [QAlg.prob, QRoutine.toAlg_state, mapAlphabet_runUpto]
  change qProb (fun p => T.alg.readout (basisEquiv p).1) (embedAnswer _) o = _
  rw [qProb_embedAnswer, ← state_eq_runUpto2 T.alg T.q]
  rfl

/-- Physical simulation doubles the compiled first-success cap exactly. -/
theorem physicalTrials_cap (lift : Option ι → σ → τ) (ts : List (OTrial ι τ O)) :
    (OTrial.firstOf (ts.map (physicalTrial lift))).q = 2 * (OTrial.firstOf ts).q := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change 2 * t.q + (OTrial.firstOf (ts.map (physicalTrial lift))).q =
      2 * (t.q + (OTrial.firstOf ts).q)
    rw [ih]
    omega

/-- Physical simulation preserves the full first-success output law exactly. -/
theorem physicalTrials_pr (lift : Option ι → σ → τ) (ts : List (OTrial ι τ O))
    (a : ι → σ) (o : Option O) :
    (OTrial.firstOf (ts.map (physicalTrial lift))).pr a o =
      (OTrial.firstOf ts).pr (fun i => lift (some i) (a i)) o := by
  induction ts with
  | nil => cases o <;> simp [OTrial.firstOf, OTrial.pr_never_none, OTrial.pr_never_some]
  | cons t ts ih =>
    cases o with
    | none =>
      simp only [List.map_cons, OTrial.firstOf, OTrial.pr_orElse_none, physicalTrial_pr, ih]
    | some o =>
      simp only [List.map_cons, OTrial.firstOf, OTrial.pr_orElse_some, physicalTrial_pr, ih]

/-- Physical simulation doubles the stopped expected charge exactly, so the
input-dependent root estimate is retained rather than replaced by the cap. -/
theorem physicalTrials_stoppedCost (lift : Option ι → σ → τ) (ts : List (OTrial ι τ O))
    (a : ι → σ) :
    stoppedCost a (ts.map (physicalTrial lift)) =
      2 * stoppedCost (fun i => lift (some i) (a i)) ts := by
  induction ts with
  | nil => simp [stoppedCost]
  | cons t ts ih =>
    simp only [List.map_cons, stoppedCost, physicalTrial_pr, ih]
    change ((2 * t.q : ℕ) : ℝ) + t.pr (fun i => lift (some i) (a i)) none *
      (2 * stoppedCost (fun i => lift (some i) (a i)) ts) = _
    push_cast
    ring

/-- Physical trials for an arbitrary known index-dependent Boolean predicate. -/
noncomputable def searchTrials {n : ℕ} (hn : 0 < n) (p : Fin n → σ → Bool) :
    List (OTrial (Fin n) σ (Fin n)) :=
  (stages hn 0 (cutoff n)).map (physicalTrial (fun oi s => oi.elim false (fun i => p i s)))

/-- Verified search with a known, index-dependent physical-symbol predicate. -/
noncomputable def indexedSearch {n : ℕ} (hn : 0 < n) (p : Fin n → σ → Bool) :
    OTrial (Fin n) σ (Fin n) := OTrial.firstOf (searchTrials hn p)

/-- The indexed physical search has exactly the Boolean search outcome law. -/
theorem indexedSearch_pr {n : ℕ} (hn : 0 < n) (p : Fin n → σ → Bool)
    (x : Fin n → σ) (o : Option (Fin n)) :
    (indexedSearch hn p).pr x o =
      (search hn (cutoff n)).pr (fun i => p i (x i)) o :=
  physicalTrials_pr _ _ x o

/-- Known exclusions and symbol predicates cost only a factor two in expected
stopped queries, with no change in the input-dependent mark count. -/
theorem searchTrials_expected {n : ℕ} (hn : 0 < n) (p : Fin n → σ → Bool)
    (x : Fin n → σ) :
    stoppedCost x (searchTrials hn p) ≤
      4096 * Real.sqrt ((n : ℝ) / ((markedCount (fun i => p i (x i)) : ℝ) + 1)) := by
  unfold searchTrials
  rw [physicalTrials_stoppedCost]
  have h := search_cutoff_expected hn (fun i => p i (x i))
  dsimp only [Option.elim_some]
  linarith

/-- The indexed physical search has a deterministic `4096√n` query cap. -/
theorem indexedSearch_cap {n : ℕ} (hn : 0 < n) (p : Fin n → σ → Bool) :
    ((indexedSearch hn p).q : ℝ) ≤ 4096 * Real.sqrt (n : ℝ) := by
  unfold indexedSearch searchTrials
  rw [physicalTrials_cap]
  push_cast
  have h := search_cutoff_cap hn
  change ((OTrial.firstOf (stages hn 0 (cutoff n))).q : ℝ) ≤ _ at h
  linarith

/-- Indexed search never returns a position failing the physical predicate. -/
theorem indexedSearch_verified {n : ℕ} (hn : 0 < n) (p : Fin n → σ → Bool)
    (x : Fin n → σ) (i : Fin n) (hi : p i (x i) = false) :
    (indexedSearch hn p).pr x (some i) = 0 := by
  rw [indexedSearch_pr]
  exact search_verified hn _ _ i hi

/-- Indexed search remains exactly uniform among currently marked positions. -/
theorem indexedSearch_uniform {n : ℕ} (hn : 0 < n) (p : Fin n → σ → Bool)
    (x : Fin n → σ) (i : Fin n) (hi : p i (x i) = true) :
    (markedCount (fun i => p i (x i)) : ℝ) * (indexedSearch hn p).pr x (some i) =
      1 - (indexedSearch hn p).pr x none := by
  simp only [indexedSearch_pr]
  exact search_uniform hn _ _ i hi

/-- Indexed physical search preserves the polynomial no-return tail. -/
theorem indexedSearch_failure {n : ℕ} (hn : 0 < n) (p : Fin n → σ → Bool)
    (x : Fin n → σ) (hr : 0 < markedCount (fun i => p i (x i))) :
    (indexedSearch hn p).pr x none ≤
      1 / (6561 * ((markedCount (fun i => p i (x i)) : ℝ) + 1) ^ 2) := by
  rw [indexedSearch_pr]
  exact search_cutoff_failure hn _ hr le_rfl (markedCount_le n _)

/-- The physical marker for fresh occurrences of `2`, excluding a known finite list. -/
def excludedTwos {n : ℕ} (excluded : Finset (Fin n)) (i : Fin n) (a : Fin 3) : Bool :=
  decide (a = 2 ∧ i ∉ excluded)

/-- The physical marker for any nonzero symbol, used in successor windows. -/
def nonzeroSymbol {n : ℕ} (_ : Fin n) (a : Fin 3) : Bool := decide (a ≠ 0)

/-- Exclusion cannot admit either an already recorded position or a wrong symbol. -/
theorem excludedTwos_valid {n : ℕ} (excluded : Finset (Fin n)) (i : Fin n) (a : Fin 3) :
    excludedTwos excluded i a = true ↔ a = 2 ∧ i ∉ excluded := by
  simp [excludedTwos]

end MonoidProduct.Infix.VerifiedSearch.Indexed
