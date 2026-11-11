import MonoidProduct.Tropical.Path
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Nearest-neighbor paths for pure tropical letters

Pure letters are unitriangular and have no transitions skipping a state.
Their finite-weight paths have only stays and single-state advances. Two such
paths with reversed endpoint order meet at a time layer. These are concrete
path foundations for the planar uncrossing argument, not a query bound.
-/

namespace MonoidProduct

variable {k : ℕ}

/-- A pure letter has zero diagonal, no backward edges, and no edge skipping
an intermediate state. Purity is a condition on letters, not their products. -/
structure IsPure (M : TMat k) : Prop extends IsUtri M where
  /-- A transition cannot skip an intermediate state. -/
  skip : ∀ (s t : Fin k), (s : ℕ) + 1 < (t : ℕ) → M s t = ⊥

/-- A finite entry of a pure letter is a stay or a single-state advance. -/
theorem IsPure.step {M : TMat k} (hM : IsPure M) {s t : Fin k}
    (hne : M s t ≠ ⊥) : s ≤ t ∧ (t : ℕ) ≤ (s : ℕ) + 1 := by
  constructor
  · exact le_of_not_gt fun h => hne (hM.below s t h)
  · exact le_of_not_gt fun h => hne (hM.skip s t h)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Every step of a finite-weight pure path is finite, and hence advances by
zero or one state. This conclusion follows from the actual matrix entries. -/
theorem tpathWeight_ne_bot_pure_steps {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → σ)
    {h : Fin (n + 1) → Fin k} (hw : tpathWeight letter x h ≠ ⊥) :
    ∀ i : Fin n, h i.castSucc ≤ h i.succ ∧
      (h i.succ : ℕ) ≤ (h i.castSucc : ℕ) + 1 := by
  intro i
  apply (hL (x i)).step
  intro hi
  apply hw
  rw [tpathWeight, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi,
    WithBot.bot_add]

/-- A finite-weight path through pure letters is nondecreasing. -/
theorem tpathWeight_ne_bot_pure_monotone {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → σ)
    {h : Fin (n + 1) → Fin k} (hw : tpathWeight letter x h ≠ ⊥) : Monotone h := by
  rw [Fin.monotone_iff_le_succ]
  exact fun i => (tpathWeight_ne_bot_pure_steps hL x hw i).1

/-- Two discrete nondecreasing nearest-neighbor paths whose endpoint order
reverses share a state at some time. Equality at either endpoint is allowed. -/
theorem nearestNeighbor_paths_intersect :
    ∀ {n : ℕ} (f g : Fin (n + 1) → ℕ),
      (∀ i : Fin n, f i.succ ≤ f i.castSucc + 1) →
      (∀ i : Fin n, g i.castSucc ≤ g i.succ) →
      f 0 ≤ g 0 → g (Fin.last n) ≤ f (Fin.last n) →
      ∃ j, f j = g j
  | 0, f, g, _, _, hstart, hend => by
      exact ⟨0, by simpa using Nat.le_antisymm hstart hend⟩
  | n + 1, f, g, hf, hg, hstart, hend => by
      by_cases hprev : g (Fin.last n).castSucc ≤ f (Fin.last n).castSucc
      · obtain ⟨j, hj⟩ := nearestNeighbor_paths_intersect
          (fun j : Fin (n + 1) => f j.castSucc)
          (fun j : Fin (n + 1) => g j.castSucc)
          (fun i => by simpa only [Fin.succ_castSucc] using hf i.castSucc)
          (fun i => by simpa only [Fin.succ_castSucc] using hg i.castSucc)
          (by simpa using hstart) hprev
        exact ⟨j.castSucc, hj⟩
      · have hf' := hf (Fin.last n)
        have hg' := hg (Fin.last n)
        change f (Fin.last (n + 1)) ≤ f (Fin.last n).castSucc + 1 at hf'
        change g (Fin.last n).castSucc ≤ g (Fin.last (n + 1)) at hg'
        exact ⟨Fin.last (n + 1), by omega⟩

/-- Finite-weight paths through a pure alphabet intersect when their endpoint
order reverses. This supplies the meeting vertex needed for path uncrossing. -/
theorem pure_tpaths_intersect {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → σ)
    {f g : Fin (n + 1) → Fin k}
    (hf : tpathWeight letter x f ≠ ⊥) (hg : tpathWeight letter x g ≠ ⊥)
    (hstart : f 0 ≤ g 0) (hend : g (Fin.last n) ≤ f (Fin.last n)) :
    ∃ j, f j = g j := by
  obtain ⟨j, hj⟩ := nearestNeighbor_paths_intersect
    (fun i => (f i : ℕ)) (fun i => (g i : ℕ))
    (fun i => (tpathWeight_ne_bot_pure_steps hL x hf i).2)
    (fun i => (tpathWeight_ne_bot_pure_steps hL x hg i).1) hstart hend
  exact ⟨j, Fin.ext hj⟩

/-- Every finite entry of a pure product has an optimal path consisting only
of stays and single-state advances. This connects nearest-neighbor geometry
to the existing tropical matrix product, without assuming an optimizer. -/
theorem exists_optimal_pure_tpath {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) (x : Fin n → σ) {s t : Fin k}
    (hne : linProd letter n x s t ≠ ⊥) :
    ∃ h ∈ tpathMono n s t, linProd letter n x s t = tpathWeight letter x h ∧
      ∀ i : Fin n, (h i.succ : ℕ) ≤ (h i.castSucc : ℕ) + 1 := by
  obtain ⟨h, hh, heq, _⟩ := exists_optimal_tpath (fun a => (hL a).toIsUtri) n x hne
  refine ⟨h, hh, heq, ?_⟩
  exact fun i => (tpathWeight_ne_bot_pure_steps hL x (heq ▸ hne) i).2

/-- Paths with prescribed endpoints that only stay or advance one state. -/
def tpathPure (n : ℕ) (s t : Fin k) : Finset (Fin (n + 1) → Fin k) :=
  (tpathMono n s t).filter fun h =>
    ∀ i : Fin n, (h i.succ : ℕ) ≤ (h i.castSucc : ℕ) + 1

/-- For pure letters the matrix product is exactly the maximum over
nearest-neighbor paths, including the bottom value when no such path exists. -/
theorem linProd_eq_sup_tpathPure {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) (n : ℕ) (x : Fin n → σ) (s t : Fin k) :
    linProd letter n x s t = (tpathPure n s t).sup (tpathWeight letter x) := by
  rw [linProd_eq_sup_tpathMono (fun a => (hL a).toIsUtri)]
  refine le_antisymm (Finset.sup_le fun h hh => ?_)
    (Finset.sup_mono (Finset.filter_subset _ _))
  by_cases hw : tpathWeight letter x h = ⊥
  · rw [hw]; exact bot_le
  · exact Finset.le_sup (Finset.mem_filter.2
      ⟨hh, fun i => (tpathWeight_ne_bot_pure_steps hL x hw i).2⟩)

end MonoidProduct
