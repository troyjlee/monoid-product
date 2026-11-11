import MonoidProduct.Tropical.CappedPathRecords
import MonoidProduct.Tropical.PureSwitching

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-!
# Composition of supplied original chunk paths

The constructions concatenate actual boundary-state vectors. They do not select
new optimal paths or assert any cost for discovering constituent records.
-/
namespace MonoidProduct.Tropical.CappedProduct

variable {k n m : ℕ} {σ : Type}

/-- Concatenate two boundary vectors, retaining the left copy of their shared boundary. -/
def chunkPath (p : Fin (n + 1) → Fin k) (q : Fin (m + 1) → Fin k)
    (i : Fin (n + m + 1)) : Fin k :=
  if h : i.val ≤ n then p ⟨i.val, by omega⟩ else q ⟨i.val - n, by omega⟩

/-- Every left boundary is retained at its original position. -/
theorem chunkPath_left (p : Fin (n + 1) → Fin k) (q : Fin (m + 1) → Fin k)
    (i : Fin (n + 1)) : chunkPath p q ⟨i.val, by omega⟩ = p i := by
  simp [chunkPath, show i.val ≤ n by omega]

/-- Every right boundary is retained after translation by the left length. -/
theorem chunkPath_right (p : Fin (n + 1) → Fin k) (q : Fin (m + 1) → Fin k)
    (h : p (Fin.last n) = q 0) (i : Fin (m + 1)) :
    chunkPath p q ⟨n + i.val, by omega⟩ = q i := by
  by_cases hi : i.val = 0
  · have hz : i = 0 := Fin.ext hi
    subst i
    simp only [chunkPath, Fin.val_zero, Nat.add_zero, le_refl, dite_eq_left]
    exact h
  · simp [chunkPath, show ¬ n + i.val ≤ n by omega]

/-- Glued nondecreasing paths have the supplied outer endpoints and are nondecreasing. -/
theorem chunkPath_mem {s v t : Fin k} {p : Fin (n + 1) → Fin k}
    {q : Fin (m + 1) → Fin k} (hp : p ∈ tpathMono n s v)
    (hq : q ∈ tpathMono m v t) : chunkPath p q ∈ tpathMono (n + m) s t := by
  obtain ⟨hp0, hpn, hpmono⟩ := mem_tpathMono.mp hp
  obtain ⟨hq0, hqm, hqmono⟩ := mem_tpathMono.mp hq
  have hg : p (Fin.last n) = q 0 := hpn.trans hq0.symm
  apply mem_tpathMono.mpr
  refine ⟨?_, ?_, fun i => ?_⟩
  · exact (chunkPath_left p q 0).trans hp0
  · exact (chunkPath_right p q hg (Fin.last m)).trans hqm
  · by_cases hi : i.val < n
    · have hh := hpmono ⟨i.val, hi⟩
      rw [← chunkPath_left p q, ← chunkPath_left p q] at hh
      exact hh
    · have hj : i.val - n < m := by omega
      have he : n + (i.val - n) = i.val := by omega
      have he' : n + (i.val - n + 1) = i.val + 1 := by omega
      have hh := hqmono ⟨i.val - n, hj⟩
      rw [← chunkPath_right p q hg, ← chunkPath_right p q hg] at hh
      simp only [Fin.val_castSucc, Fin.val_succ, he, he'] at hh
      exact hh

/-- The weight on two contiguous chunks is exactly the sum of their supplied path weights. -/
theorem chunkPath_weight (letter : σ → TMat k) (x : Fin n → σ) (y : Fin m → σ)
    (p : Fin (n + 1) → Fin k) (q : Fin (m + 1) → Fin k)
    (hg : p (Fin.last n) = q 0) :
    tpathWeight letter (Fin.append x y) (chunkPath p q) =
      tpathWeight letter x p + tpathWeight letter y q := by
  unfold tpathWeight
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.append_left]
    exact congrArg₂ (letter (x i)) (chunkPath_left p q i.castSucc)
      (chunkPath_left p q i.succ)
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.append_right]
    apply congrArg₂ (letter (y i))
    · exact chunkPath_right p q hg i.castSucc
    · convert chunkPath_right p q hg i.succ using 1
      congr 1



/-- Concatenation preserves exactly the strict positions inside the left chunk. -/
theorem chunkPath_strict_left (p : Fin (n + 1) → Fin k)
    (q : Fin (m + 1) → Fin k) (i : Fin n) :
    i.castAdd m ∈ tpathStrict (chunkPath p q) ↔ i ∈ tpathStrict p := by
  simp only [tpathStrict, Finset.mem_filter, Finset.mem_univ, true_and]
  have h0 : chunkPath p q (i.castAdd m).castSucc = p i.castSucc :=
    chunkPath_left p q i.castSucc
  have h1 : chunkPath p q (i.castAdd m).succ = p i.succ :=
    chunkPath_left p q i.succ
  rw [h0, h1]

/-- Concatenation translates the right chunk's strict positions by its offset. -/
theorem chunkPath_strict_right (p : Fin (n + 1) → Fin k)
    (q : Fin (m + 1) → Fin k) (hg : p (Fin.last n) = q 0) (i : Fin m) :
    i.natAdd n ∈ tpathStrict (chunkPath p q) ↔ i ∈ tpathStrict q := by
  simp only [tpathStrict, Finset.mem_filter, Finset.mem_univ, true_and]
  have h0 : chunkPath p q (i.natAdd n).castSucc = q i.castSucc :=
    chunkPath_right p q hg i.castSucc
  have h1 : chunkPath p q (i.natAdd n).succ = q i.succ := by
    convert chunkPath_right p q hg i.succ using 1
    congr 1
  rw [h0, h1]

/-- Capped products of two contiguous words multiply to their concatenation. -/
theorem cappedLinProd_append {letter : σ → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) (τ : ℝ) (x : Fin n → σ) (y : Fin m → σ) :
    cappedLinProd τ letter (n + m) (Fin.append x y) =
      mul τ (cappedLinProd τ letter n x) (cappedLinProd τ letter m y) := by
  rw [cappedLinProd_eq_cap hL, cappedLinProd_eq_cap hL, cappedLinProd_eq_cap hL,
    pureSwitching_linProd_append]
  have hu : ∀ l (z : Fin l → σ), IsUtri (linProd letter l z) := by
    intro l
    induction l with
    | zero => intro z; exact isUtri_tone
    | succ l ih => intro z; exact (ih _).tmul (hL _)
  exact cap_tmul τ (hu _ _) (hu _ _)

/-- Assemble a retained entry from supplied constituent records and an attaining
intermediate state. Every original boundary is copied; no path is reselected. -/
def PathRecord.append {τ : ℝ} {letter : σ → TMat (k + 2)}
    {x : Fin n → σ} {y : Fin m → σ} {s v t : Fin (k + 2)}
    (r : PathRecord τ letter x s v) (q : PathRecord τ letter y v t)
    (hatt : cappedLinProd τ letter n x s v + cappedLinProd τ letter m y v t =
      cappedLinProd τ letter (n + m) (Fin.append x y) s t)
    (hne : cappedLinProd τ letter (n + m) (Fin.append x y) s t ≠ ⊥) :
    PathRecord τ letter (Fin.append x y) s t where
  path := chunkPath r.path q.path
  mono := chunkPath_mem r.mono q.mono
  weight := by
    rw [chunkPath_weight letter x y r.path q.path
      ((mem_tpathMono.mp r.mono).2.1.trans (mem_tpathMono.mp q.mono).1.symm),
      r.weight, q.weight, hatt]
  retained := hne

/-- Supplied tables of retained constituent records suffice to assemble any
retained concatenation entry. Only the maximizing intermediate state is selected. -/
theorem exists_append_pathRecord {τ : ℝ} {letter : σ → TMat (k + 2)}
    (hL : ∀ a, IsUtri (letter a)) (x : Fin n → σ) (y : Fin m → σ)
    (s t : Fin (k + 2))
    (left : ∀ v, cappedLinProd τ letter n x s v ≠ ⊥ → PathRecord τ letter x s v)
    (right : ∀ v, cappedLinProd τ letter m y v t ≠ ⊥ → PathRecord τ letter y v t)
    (hne : cappedLinProd τ letter (n + m) (Fin.append x y) s t ≠ ⊥) :
    ∃ v, ∃ hl : cappedLinProd τ letter n x s v ≠ ⊥,
      ∃ hr : cappedLinProd τ letter m y v t ≠ ⊥,
      ∃ hatt : cappedLinProd τ letter n x s v + cappedLinProd τ letter m y v t =
        cappedLinProd τ letter (n + m) (Fin.append x y) s t,
      ((left v hl).append (right v hr) hatt hne).path =
        chunkPath (left v hl).path (right v hr).path := by
  have he := cappedLinProd_append hL τ x y
  have hc : cappedLinProd τ letter (n + m) (Fin.append x y) s t =
      tmul (cappedLinProd τ letter n x) (cappedLinProd τ letter m y) s t := by
    rw [he] at hne ⊢
    exact cap_entry_eq_of_ne_bot τ _ s t hne
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨(0 : Fin (k + 2)), Finset.mem_univ _⟩
    (fun v => cappedLinProd τ letter n x s v + cappedLinProd τ letter m y v t)
  have hatt : cappedLinProd τ letter n x s v + cappedLinProd τ letter m y v t =
      cappedLinProd τ letter (n + m) (Fin.append x y) s t := hv.symm.trans hc.symm
  have hl : cappedLinProd τ letter n x s v ≠ ⊥ := by
    intro hb
    apply hne
    rw [← hatt, hb]
    simp
  have hr : cappedLinProd τ letter m y v t ≠ ⊥ := by
    intro hb
    apply hne
    rw [← hatt, hb]
    simp
  exact ⟨v, hl, hr, hatt, rfl⟩

end MonoidProduct.Tropical.CappedProduct
