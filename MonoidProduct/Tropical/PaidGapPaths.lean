import MonoidProduct.Tropical.CappedChunkPaths

set_option linter.style.header false

/-! # Word-independent composition of retained path tables

The decoder sees retained matrices and boundary vectors only. Its correctness
is separate from its data, so it cannot inspect an unread input word.
-/
namespace MonoidProduct.Tropical.CappedProduct

/-- A matrix accompanied by an explicit boundary vector for each finite entry.
The type contains no input word or letter oracle. -/
structure RetainedTable (k n : ℕ) where
  /-- Retained capped matrix. -/
  matrix : TMat (k + 2)
  /-- Supplied original boundary vector for every retained entry. -/
  path : ∀ s t, matrix s t ≠ ⊥ → Fin (n + 1) → Fin (k + 2)

/-- Correctness of a word-independent table on a particular original word.
No choice of a path is made by this predicate. -/
def RetainedTable.Valid {k n : ℕ} {σ : Type} (R : RetainedTable k n)
    (τ : ℝ) (letter : σ → TMat (k + 2)) (x : Fin n → σ) : Prop :=
  R.matrix = cappedLinProd τ letter n x ∧
  ∀ s t (h : R.matrix s t ≠ ⊥),
    R.path s t h ∈ tpathMono n s t ∧
    tpathWeight letter x (R.path s t h) = R.matrix s t

private theorem retained_split {k : ℕ} (τ : ℝ) (A B : TMat (k + 2))
    (s t : Fin (k + 2)) (h : mul τ A B s t ≠ ⊥) :
    ∃ v, A s v ≠ ⊥ ∧ B v t ≠ ⊥ ∧ A s v + B v t = mul τ A B s t := by
  have he := cap_entry_eq_of_ne_bot τ (tmul A B) s t h
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨(0 : Fin (k + 2)), Finset.mem_univ _⟩ (fun v => A s v + B v t)
  have hatt : A s v + B v t = mul τ A B s t := hv.symm.trans he.symm
  refine ⟨v, ?_, ?_, hatt⟩
  · intro hb
    apply h
    rw [← hatt, hb]
    simp
  · intro hb
    apply h
    rw [← hatt, hb]
    simp

/-- Compose tables by selecting an attaining intermediate state from the two
retained matrices, then copying their supplied boundary vectors verbatim.
There is no original-word argument and no further query. -/
noncomputable def RetainedTable.append {k n m : ℕ} (τ : ℝ)
    (R : RetainedTable k n) (Q : RetainedTable k m) : RetainedTable k (n + m) where
  matrix := mul τ R.matrix Q.matrix
  path s t h :=
    let hv := retained_split τ R.matrix Q.matrix s t h
    let v := Classical.choose hv
    let hs := Classical.choose_spec hv
    chunkPath (R.path s v hs.1) (Q.path v t hs.2.1)

/-- Matrix readout of table concatenation is exactly capped multiplication. -/
@[simp] theorem RetainedTable.append_matrix {k n m : ℕ} (τ : ℝ)
    (R : RetainedTable k n) (Q : RetainedTable k m) :
    (R.append τ Q).matrix = mul τ R.matrix Q.matrix := rfl

/-- Concatenation of correct tables yields correct original paths on the whole
contiguous word, including positive top entries arising across the boundary. -/
theorem RetainedTable.Valid.append {k n m : ℕ} {σ : Type}
    {τ : ℝ} {letter : σ → TMat (k + 2)} (hL : ∀ a, IsUtri (letter a))
    {R : RetainedTable k n} {Q : RetainedTable k m}
    {x : Fin n → σ} {y : Fin m → σ}
    (hR : R.Valid τ letter x) (hQ : Q.Valid τ letter y) :
    (R.append τ Q).Valid τ letter (Fin.append x y) := by
  refine ⟨?_, ?_⟩
  · rw [RetainedTable.append_matrix, hR.1, hQ.1, cappedLinProd_append hL]
  · intro s t h
    let hv := retained_split τ R.matrix Q.matrix s t h
    let v := Classical.choose hv
    have hs := Classical.choose_spec hv
    have hp := hR.2 s v hs.1
    have hq := hQ.2 v t hs.2.1
    change chunkPath (R.path s v hs.1) (Q.path v t hs.2.1) ∈ _ ∧ _
    refine ⟨chunkPath_mem hp.1 hq.1, ?_⟩
    change tpathWeight letter (Fin.append x y)
      (chunkPath (R.path s v hs.1) (Q.path v t hs.2.1)) = _
    rw [chunkPath_weight letter x y _ _
      ((mem_tpathMono.mp hp.1).2.1.trans (mem_tpathMono.mp hq.1).1.symm), hp.2, hq.2]
    exact hs.2.2

/-- Every retained top entry of a valid table supplies an actual original
positive path; it is the stored vector, not a semantic optimal-path choice. -/
theorem RetainedTable.Valid.positive_path {k n : ℕ} {σ : Type}
    {R : RetainedTable k n} {τ : ℝ} {letter : σ → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) {x : Fin n → σ}
    (hR : R.Valid τ letter x) (h : R.matrix 0 (Fin.last (k + 1)) ≠ ⊥) :
    R.path 0 (Fin.last (k + 1)) h ∈ tpathMono n 0 (Fin.last (k + 1)) ∧
    (τ : Trop) < tpathWeight letter x (R.path 0 (Fin.last (k + 1)) h) := by
  have hp := hR.2 0 (Fin.last (k + 1)) h
  refine ⟨hp.1, ?_⟩
  rw [hp.2, hR.1]
  have hn : cappedLinProd τ letter n x 0 (Fin.last (k + 1)) ≠ ⊥ := hR.1 ▸ h
  have ht := (cappedLinProd_top_ne_bot_iff hL τ n x).mp hn
  rw [cappedLinProd_top_of_gt hL τ n x ht]
  exact ht

end MonoidProduct.Tropical.CappedProduct
