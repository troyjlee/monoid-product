import MonoidProduct.Tropical.CappedProductPaths
import Mathlib.Logic.Encodable.Pi

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Original-position certificates for capped products

A record contains an actual original path, not merely an attained scalar.
Certificates compose by extending the original path at the final position.
Least natural-code tie-breaking gives a unique semantic certificate. This
selection is not a query algorithm, and no query cost or local computation of
the canonical selector is asserted.
-/

namespace MonoidProduct.Tropical.CappedProduct

variable {k n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

/-- A retained entry is witnessed by an original nondecreasing state path. -/
structure PathRecord (τ : ℝ) (letter : σ → TMat (k + 2))
    (x : Fin n → σ) (s t : Fin (k + 2)) where
  /-- States at the original word boundaries. -/
  path : Fin (n + 1) → Fin (k + 2)
  /-- Endpoints and nondecreasing state transitions. -/
  mono : path ∈ tpathMono n s t
  /-- The original path realizes the retained value exactly. -/
  weight : tpathWeight letter x path = cappedLinProd τ letter n x s t
  /-- Missing entries do not carry path records. -/
  retained : cappedLinProd τ letter n x s t ≠ ⊥

/-- Every retained entry equals the original product entry, including the top. -/
theorem retained_entry_eq {letter : σ → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) (τ : ℝ) (x : Fin n → σ)
    (s t : Fin (k + 2)) (hne : cappedLinProd τ letter n x s t ≠ ⊥) :
    cappedLinProd τ letter n x s t = linProd letter n x s t := by
  by_cases h : s = 0 ∧ t = Fin.last (k + 1)
  · rcases h with ⟨rfl, rfl⟩
    exact cappedLinProd_top_of_gt hL τ n x
      ((cappedLinProd_top_ne_bot_iff hL τ n x).mp hne)
  · exact cappedLinProd_proper hL τ n x s t h

/-- Every nonmissing capped entry admits an original-position record. -/
theorem pathRecord_nonempty {letter : σ → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) (τ : ℝ) (x : Fin n → σ)
    (s t : Fin (k + 2)) (hne : cappedLinProd τ letter n x s t ≠ ⊥) :
    Nonempty (PathRecord τ letter x s t) := by
  have heq := retained_entry_eq hL τ x s t hne
  obtain ⟨h, hm, hw, _, _⟩ := exists_optimal_tpath hL n x (heq ▸ hne)
  exact ⟨⟨h, hm, hw.symm.trans heq.symm, hne⟩⟩

/-- A record uses at most the endpoint distance in original query positions. -/
theorem PathRecord.support_card {τ : ℝ} {letter : σ → TMat (k + 2)}
    {x : Fin n → σ} {s t : Fin (k + 2)} (r : PathRecord τ letter x s t) :
    (tpathStrict r.path).card ≤ (t : ℕ) - s := card_tpathStrict_le r.mono

/-- Keeping precisely a record's original strict positions preserves its entry.
This is a certificate identity, not a method for discovering those positions. -/
theorem PathRecord.mask_eq {τ : ℝ} {letter : σ → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) {x : Fin n → σ} {s t : Fin (k + 2)}
    (r : PathRecord τ letter x s t) :
    linProd (optLetter letter) n (mask (tpathStrict r.path) x) s t =
      cappedLinProd τ letter n x s t := by
  have heq := retained_entry_eq hL τ x s t r.retained
  apply le_antisymm
  · rw [heq]
    exact linProd_mask_le hL _ x s t
  · obtain ⟨h0, ht, hm⟩ := mem_tpathMono.mp r.mono
    have hw : tpathWeight (optLetter letter) (mask (tpathStrict r.path) x) r.path =
        tpathWeight letter x r.path := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ tpathStrict r.path
      · rw [mask_apply, ite_eq_left hi, optLetter_some]
      · have hlt : ¬ r.path i.castSucc < r.path i.succ := by
          simpa [tpathStrict] using hi
        have hs := le_antisymm (hm i) (not_lt.mp hlt)
        rw [mask_apply, ite_eq_right hi, optLetter_none, hs, (hL _).diag,
          tone_apply, ite_eq_left rfl]
    rw [linProd_eq_sup_tpathAll, ← r.weight, ← hw]
    exact Finset.le_sup (mem_tpathAll.mpr ⟨h0, ht⟩)

/-- Appending a state above the endpoint preserves path monotonicity. -/
theorem snoc_mem_tpathMono {s v t : Fin (k + 2)}
    {h : Fin (n + 1) → Fin (k + 2)} (hh : h ∈ tpathMono n s v) (hvt : v ≤ t) :
    Fin.snoc h t ∈ tpathMono (n + 1) s t := by
  obtain ⟨h0, hv, hm⟩ := mem_tpathMono.mp hh
  apply mem_tpathMono.mpr
  refine ⟨?_, by simp, ?_⟩
  · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0]
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hv ▸ hvt
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hm j

/-- Compose a supplied prefix record with an authentic last letter. If their
term attains the new retained entry, the resulting record is the explicit
`Fin.snoc` of the supplied path. No fresh optimal-path choice is performed. -/
def PathRecord.snoc {τ : ℝ} {letter : σ → TMat (k + 2)}
    {x : Fin (n + 1) → σ} {s v t : Fin (k + 2)}
    (r : PathRecord τ letter (fun i => x i.castSucc) s v) (hvt : v ≤ t)
    (hatt : cappedLinProd τ letter n (fun i => x i.castSucc) s v +
        letter (x (Fin.last n)) v t = cappedLinProd τ letter (n + 1) x s t)
    (hne : cappedLinProd τ letter (n + 1) x s t ≠ ⊥) :
    PathRecord τ letter x s t where
  path := Fin.snoc r.path t
  mono := snoc_mem_tpathMono r.mono hvt
  weight := by
    rw [tpathWeight_snoc, (mem_tpathMono.mp r.mono).2.1, r.weight, hatt]
  retained := hne

/-- Extension retains every old boundary state at its original index. -/
@[simp] theorem PathRecord.snoc_prefix {τ : ℝ} {letter : σ → TMat (k + 2)}
    {x : Fin (n + 1) → σ} {s v t : Fin (k + 2)}
    (r : PathRecord τ letter (fun i => x i.castSucc) s v) (hvt : v ≤ t)
    (hatt : cappedLinProd τ letter n (fun i => x i.castSucc) s v +
        letter (x (Fin.last n)) v t = cappedLinProd τ letter (n + 1) x s t)
    (hne : cappedLinProd τ letter (n + 1) x s t ≠ ⊥) (i : Fin (n + 1)) :
    (r.snoc hvt hatt hne).path i.castSucc = r.path i := by
  simp [PathRecord.snoc]

/-- Extension preserves exactly the old strict-transition positions. -/
@[simp] theorem snoc_strict_prefix (h : Fin (n + 1) → Fin (k + 2))
    (t : Fin (k + 2)) (i : Fin n) :
    i.castSucc ∈ tpathStrict (Fin.snoc h t) ↔ i ∈ tpathStrict h := by
  simp only [tpathStrict, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.succ_castSucc, Fin.snoc_castSucc]

/-- The new final position is used exactly when the appended transition is strict. -/
@[simp] theorem snoc_strict_last (h : Fin (n + 1) → Fin (k + 2))
    (t : Fin (k + 2)) :
    Fin.last n ∈ tpathStrict (Fin.snoc h t) ↔ h (Fin.last n) < t := by
  simp [tpathStrict]

/-- A nonmissing capped entry is unchanged by the cap itself. -/
theorem cap_entry_eq_of_ne_bot (τ : ℝ) (M : TMat (k + 2))
    (s t : Fin (k + 2)) (hne : cap τ M s t ≠ ⊥) : cap τ M s t = M s t := by
  by_cases h : s = 0 ∧ t = Fin.last (k + 1)
  · rcases h with ⟨rfl, rfl⟩
    exact cap_top_of_gt ((cap_top_ne_bot_iff τ M).mp hne)
  · exact cap_proper τ M s t h

/-- Every retained successor entry can be assembled from a retained prefix
record and an authentic last transition. The supplied record is used verbatim;
there is no optimal-path reselection inside `snoc`. -/
theorem exists_snoc_pathRecord {τ : ℝ} {letter : σ → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) {x : Fin (n + 1) → σ}
    {s t : Fin (k + 2)} (hne : cappedLinProd τ letter (n + 1) x s t ≠ ⊥) :
    ∃ v : Fin (k + 2), ∃ r : PathRecord τ letter (fun i => x i.castSucc) s v,
      ∃ hvt : v ≤ t,
      ∃ hatt : cappedLinProd τ letter n (fun i => x i.castSucc) s v +
          letter (x (Fin.last n)) v t = cappedLinProd τ letter (n + 1) x s t,
        (r.snoc hvt hatt hne).path = Fin.snoc r.path t := by
  let M := cappedLinProd τ letter n (fun i => x i.castSucc)
  let N := cap τ (letter (x (Fin.last n)))
  have he : cappedLinProd τ letter (n + 1) x s t = tmul M N s t :=
    cap_entry_eq_of_ne_bot τ (tmul M N) s t hne
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨(0 : Fin (k + 2)), Finset.mem_univ _⟩ (fun v => M s v + N v t)
  have hatt : M s v + N v t = cappedLinProd τ letter (n + 1) x s t :=
    hv.symm.trans he.symm
  have hp : M s v ≠ ⊥ := by
    intro hb
    apply hne
    rw [← hatt, hb]
    simp
  have hn : N v t ≠ ⊥ := by
    intro hb
    apply hne
    rw [← hatt, hb]
    simp
  have hvt : v ≤ t := by
    by_contra h
    exact hn ((isUtri_cap τ (hL _)).below _ _ (not_le.mp h))
  have hnval : N v t = letter (x (Fin.last n)) v t :=
    cap_entry_eq_of_ne_bot τ _ v t hn
  obtain ⟨r⟩ := pathRecord_nonempty hL τ (fun i => x i.castSucc) s v hp
  refine ⟨v, r, hvt, ?_, rfl⟩
  exact hnval ▸ hatt

/-- Deterministic tie-breaking minimizes the standard natural encoding of the
whole boundary-state vector. This is not earliest-position lexicographic order. -/
def PathRecord.Canonical {τ : ℝ} {letter : σ → TMat (k + 2)}
    {x : Fin n → σ} {s t : Fin (k + 2)} (r : PathRecord τ letter x s t) : Prop :=
  ∀ q : PathRecord τ letter x s t, Encodable.encode r.path ≤ Encodable.encode q.path

/-- A nonempty record type has a least-code record. This semantic existence
result does not assert a query implementation for the selector. -/
theorem exists_canonical_pathRecord {τ : ℝ} {letter : σ → TMat (k + 2)}
    {x : Fin n → σ} {s t : Fin (k + 2)} (hne : Nonempty (PathRecord τ letter x s t)) :
    ∃ r : PathRecord τ letter x s t, r.Canonical := by
  classical
  have hex : ∃ m : ℕ, ∃ r : PathRecord τ letter x s t, Encodable.encode r.path = m := by
    obtain ⟨r⟩ := hne
    exact ⟨_, r, rfl⟩
  obtain ⟨r, hr⟩ := Nat.find_spec hex
  exact ⟨r, fun q => hr ▸ Nat.find_min' hex ⟨q, rfl⟩⟩

/-- The deterministic rule identifies the complete original path uniquely. -/
theorem canonical_path_unique {τ : ℝ} {letter : σ → TMat (k + 2)}
    {x : Fin n → σ} {s t : Fin (k + 2)} {r q : PathRecord τ letter x s t}
    (hr : r.Canonical) (hq : q.Canonical) : r.path = q.path :=
  Encodable.encode_injective (le_antisymm (hr q) (hq r))

end MonoidProduct.Tropical.CappedProduct
