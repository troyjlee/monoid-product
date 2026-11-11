import MonoidProduct.Tropical.WidthThreeOptimizer
import MonoidProduct.Tropical.WidthThreeProduct

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Semantics and total validation of canonical two-transition records

These are mathematical correctness and validation characterizations. They do
not themselves charge a separate validation algorithm; the query construction
computes the full canonical record directly using the tagged stock optimizer.
-/

namespace MonoidProduct.Tropical.WidthThree

/-- Project the optimum value, retaining bottom for a missing pair. -/
noncomputable def pairRecordValue (r : WithBot PairScore) : Trop :=
  r.map (fun p => (ofLex p).1)

/-- Taking the numerical value preserves the order on canonical records. -/
theorem pairRecordValue_monotone : Monotone pairRecordValue := by
  intro r s h
  cases r using WithBot.recBotCoe with
  | bot => simp [pairRecordValue]
  | coe r =>
    cases s using WithBot.recBotCoe with
    | bot => simp at h
    | coe s =>
      simp only [WithBot.coe_le_coe] at h
      exact WithBot.coe_le_coe.mpr (Prod.Lex.monotone_fst _ _ h)

/-- A single pair record has exactly its tropical pair value. -/
theorem pairRecordValue_pairRecord {m : ℕ} (i j : Fin m) (a b : Trop) :
    pairRecordValue (pairRecord i j a b) = if i < j then a + b else ⊥ := by
  cases a using WithBot.recBotCoe <;> cases b using WithBot.recBotCoe <;>
    by_cases h : i < j <;> simp [pairRecord, pairRecordValue, pairScore, h]

/-- The scalar projection is the actual ordered two-stream maximum, not a
relaxed all-pairs or optional-no-trade objective. -/
theorem pairRecordValue_canonicalPairRecord {m : ℕ} (a b : Fin m → Trop) :
    pairRecordValue (canonicalPairRecord a b) = widthThreePairValue a b := by
  unfold canonicalPairRecord widthThreePairValue
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder pairRecordValue pairRecordValue_monotone rfl]
  apply Finset.sup_congr rfl
  intro i _
  rw [Function.comp_apply,
    Finset.apply_sup_eq_sup_comp_of_linearOrder pairRecordValue pairRecordValue_monotone rfl]
  apply Finset.sup_congr rfl
  intro j _
  exact pairRecordValue_pairRecord i j (a i) (b j)

/-- A single candidate is missing exactly for unordered or missing transitions. -/
theorem pairRecord_eq_bot_iff {m : ℕ} (i j : Fin m) (a b : Trop) :
    pairRecord i j a b = ⊥ ↔ ¬ i < j ∨ a = ⊥ ∨ b = ⊥ := by
  cases a using WithBot.recBotCoe <;> cases b using WithBot.recBotCoe <;>
    by_cases h : i < j <;> simp [pairRecord, h]

/-- Complete validation of the unique missing label, including empty arenas. -/
theorem canonicalPairRecord_eq_bot_iff {m : ℕ} (a b : Fin m → Trop) :
    canonicalPairRecord a b = ⊥ ↔ ∀ i j, i < j → a i = ⊥ ∨ b j = ⊥ := by
  simp only [canonicalPairRecord, Finset.sup_eq_bot_iff, Finset.mem_univ, forall_const,
    pairRecord_eq_bot_iff]
  constructor
  · intro h i j hij
    exact (h i j).resolve_left (not_not.mpr hij)
  · intro h i j
    by_cases hij : i < j
    · exact Or.inr (h i j hij)
    · exact Or.inl hij

/-- Every nonmissing canonical record is attained by a genuine finite pair. -/
theorem canonicalPairRecord_attained {m : ℕ} (a b : Fin m → Trop)
    (hne : canonicalPairRecord a b ≠ ⊥) :
    ∃ i j : Fin m, ∃ u v : ℝ, i < j ∧ a i = (u : Trop) ∧ b j = (v : Trop) ∧
      canonicalPairRecord a b = (pairScore i j u v : WithBot PairScore) := by
  have hm : 0 < m := by
    by_contra h
    have : m = 0 := by omega
    subst m
    exact hne (by simp [canonicalPairRecord])
  let i₀ : Fin m := ⟨0, hm⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨i₀, Finset.mem_univ i₀⟩ (fun i => Finset.univ.sup fun j => pairRecord i j (a i) (b j))
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨i₀, Finset.mem_univ i₀⟩ (fun j => pairRecord i j (a i) (b j))
  have he : canonicalPairRecord a b = pairRecord i j (a i) (b j) := hi.trans hj
  have hp : pairRecord i j (a i) (b j) ≠ ⊥ := fun h => hne (he.trans h)
  have hij : i < j := by
    by_contra h
    exact hp ((pairRecord_eq_bot_iff i j (a i) (b j)).mpr (Or.inl h))
  cases hu : a i using WithBot.recBotCoe with
  | bot => simp [pairRecord, hu] at hp
  | coe u =>
    cases hv : b j using WithBot.recBotCoe with
    | bot => simp [pairRecord, hu, hv] at hp
    | coe v =>
      exact ⟨i, j, u, v, hij, hu, hv, by simpa [pairRecord, hu, hv, hij] using he⟩

/-- Equal finite scores identify both original positions and both raw weights. -/
theorem pairScore_eq_iff {m : ℕ} (i j k l : Fin m) (u v s t : ℝ) :
    pairScore i j u v = pairScore k l s t ↔ i = k ∧ j = l ∧ u = s ∧ v = t := by
  constructor
  · intro h
    have hv : u + v = s + t := congrArg (fun p : PairScore => (ofLex p).1) h
    have hi : -(i.val : ℤ) = -(k.val : ℤ) :=
      congrArg (fun p : PairScore => (ofLex (ofLex p).2).1) h
    have hj : -(j.val : ℤ) = -(l.val : ℤ) :=
      congrArg (fun p : PairScore => (ofLex (ofLex (ofLex p).2).2).1) h
    have hu : u = s := congrArg (fun p : PairScore => (ofLex (ofLex (ofLex p).2).2).2) h
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), hu, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Complete finite-label validation: authentic raw weights at strictly ordered
positions, and absence of any greater score. The score order enforces earliest
first position, then earliest second position among equally good pairs. -/
theorem canonicalPairRecord_eq_iff {m : ℕ} (a b : Fin m → Trop)
    (i j : Fin m) (u v : ℝ) :
    canonicalPairRecord a b = (pairScore i j u v : WithBot PairScore) ↔
      i < j ∧ a i = (u : Trop) ∧ b j = (v : Trop) ∧
        ∀ k l, pairRecord k l (a k) (b l) ≤ (pairScore i j u v : WithBot PairScore) := by
  constructor
  · intro h
    obtain ⟨k, l, s, t, hkl, hs, ht, he⟩ := canonicalPairRecord_attained a b
      (by rw [h]; exact WithBot.coe_ne_bot)
    have heq : pairScore k l s t = pairScore i j u v := WithBot.coe_injective (he.symm.trans h)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (pairScore_eq_iff k l i j s t u v).mp heq
    exact ⟨hkl, hs, ht, fun k l => (pairRecord_le a b k l).trans h.le⟩
  · rintro ⟨hij, hu, hv, hb⟩
    apply le_antisymm
    · exact Finset.sup_le fun k _ => Finset.sup_le fun l _ => hb k l
    · simpa [pairRecord, hu, hv, hij] using pairRecord_le a b i j

/-- For a valid returned pair, no finite competitor has a larger sum. -/
theorem canonicalPairRecord_optimal {m : ℕ} (a b : Fin m → Trop)
    (i j : Fin m) (u v : ℝ)
    (h : canonicalPairRecord a b = (pairScore i j u v : WithBot PairScore))
    (k l : Fin m) (hkl : k < l) : a k + b l ≤ ((u + v : ℝ) : Trop) := by
  have hv := pairRecordValue_canonicalPairRecord a b
  rw [h] at hv
  exact (le_widthThreePairValue a b hkl).trans hv.symm.le

/-- The canonical record chooses the earliest possible first position among
all finite pairs attaining the optimal sum. -/
theorem canonicalPairRecord_earliest_first {m : ℕ} (a b : Fin m → Trop)
    (i j : Fin m) (u v : ℝ)
    (h : canonicalPairRecord a b = (pairScore i j u v : WithBot PairScore))
    (k l : Fin m) (s t : ℝ) (hkl : k < l) (hs : a k = (s : Trop))
    (ht : b l = (t : Trop)) (he : s + t = u + v) : i ≤ k := by
  have hb := ((canonicalPairRecord_eq_iff a b i j u v).mp h).2.2.2 k l
  simp only [hs, ht, pairRecord, hkl, ite_true, WithBot.coe_le_coe] at hb
  have hcode := ((Prod.Lex.toLex_le_toLex').mp hb).2 he
  have hf := Prod.Lex.monotone_fst _ _ hcode
  change -(k.val : ℤ) ≤ -(i.val : ℤ) at hf
  change i.val ≤ k.val
  omega

/-- Once the earliest first position is fixed, the canonical record chooses
the earliest possible second position among equally optimal pairs. -/
theorem canonicalPairRecord_earliest_second {m : ℕ} (a b : Fin m → Trop)
    (i j : Fin m) (u v : ℝ)
    (h : canonicalPairRecord a b = (pairScore i j u v : WithBot PairScore))
    (l : Fin m) (t : ℝ) (hil : i < l) (ht : b l = (t : Trop)) (he : u + t = u + v) : j ≤ l := by
  have hh := (canonicalPairRecord_eq_iff a b i j u v).mp h
  have hb := hh.2.2.2 i l
  simp only [hh.2.1, ht, pairRecord, hil, ite_true, WithBot.coe_le_coe] at hb
  have hcode := ((Prod.Lex.toLex_le_toLex').mp hb).2 he
  have hsecond := ((Prod.Lex.toLex_le_toLex').mp hcode).2 rfl
  have hf := Prod.Lex.monotone_fst _ _ hsecond
  change -(l.val : ℤ) ≤ -(j.val : ℤ) at hf
  change j.val ≤ l.val
  omega

end MonoidProduct.Tropical.WidthThree
