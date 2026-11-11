import MonoidProduct.Tropical.PaidTermination

set_option linter.style.header false

/-! # Arbitrary-width decoded primary termination
The decoder reads paid payloads only. The semantic lemmas use actual original
products, and erasure retains original neighbors rather than bridging the pivot.
-/
namespace MonoidProduct.Tropical.ParametricTermination
open CappedProduct NeighborPrimaryHistory NeighborPotential NeighborLocalAlgorithm
variable {k : ℕ} {Z : Type} (matrix : Z → Option (TMat (k + 4)))

/-- Accepted full-top table flag at the current width. -/
def vertex (τ : ℝ) (z : Z) : Prop :=
  ∃ M, matrix z = some M ∧ (τ : Trop) < M 0 (Fin.last (k + 3))

/-- Original adjacent-block cross flag, through a strictly interior state. -/
def edge (τ : ℝ) (z w : Z) : Prop :=
  ∃ M N, matrix z = some M ∧ matrix w = some N ∧
    ∃ t : Fin (k + 4), 0 < t ∧ t < Fin.last (k + 3) ∧
      (τ : Trop) < M 0 t + N t (Fin.last (k + 3))

/-- A rejected decoded table cannot supply a positive vertex or either edge. -/
theorem rejected (τ : ℝ) {z : Z} (hz : matrix z = none) (w : Z) :
    ¬ vertex matrix τ z ∧ ¬ edge matrix τ z w ∧ ¬ edge matrix τ w z := by
  simp [vertex, edge, hz]

/-- The decoded vertex test is the true original-product threshold. -/
theorem vertex_correct {σ : Type} {n : ℕ} {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsUtri (letter s)) {τ : ℝ} {x : Fin n → σ} {z : Z}
    (hz : matrix z = some (cappedLinProd τ letter n x)) :
    vertex matrix τ z ↔ (τ : Trop) < linProd letter n x 0 (Fin.last (k + 3)) := by
  constructor
  · rintro ⟨M, hM, ht⟩
    have he := Option.some.inj (hz.symm.trans hM)
    rw [← he] at ht
    exact (cappedLinProd_top_gt_iff hL τ n x).mp ht
  · intro ht
    exact ⟨_, hz, (cappedLinProd_top_gt_iff hL τ n x).mpr ht⟩

/-- Interior table entries retain precisely the original-word neighbor test. -/
theorem edge_correct {σ : Type} {n m : ℕ} {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsUtri (letter s)) {τ : ℝ} {x : Fin n → σ} {y : Fin m → σ}
    {z w : Z} (hz : matrix z = some (cappedLinProd τ letter n x))
    (hw : matrix w = some (cappedLinProd τ letter m y)) :
    edge matrix τ z w ↔ ∃ t : Fin (k + 4), 0 < t ∧ t < Fin.last (k + 3) ∧
      (τ : Trop) < linProd letter n x 0 t + linProd letter m y t (Fin.last (k + 3)) := by
  have he (t : Fin (k + 4)) (h0 : 0 < t) (ht : t < Fin.last (k + 3)) :
      cappedLinProd τ letter n x 0 t + cappedLinProd τ letter m y t (Fin.last (k + 3)) =
        linProd letter n x 0 t + linProd letter m y t (Fin.last (k + 3)) := by
    rw [cappedLinProd_proper hL τ n x 0 t (by rintro ⟨_, h⟩; exact (ne_of_lt ht) h),
      cappedLinProd_proper hL τ m y t (Fin.last (k + 3))
        (by rintro ⟨h, _⟩; exact (ne_of_gt h0) h)]
  constructor
  · rintro ⟨M, N, hM, hN, t, h0, ht, hv⟩
    have eM := Option.some.inj (hz.symm.trans hM)
    have eN := Option.some.inj (hw.symm.trans hN)
    rw [← eM, ← eN, he t h0 ht] at hv
    exact ⟨t, h0, ht, hv⟩
  · rintro ⟨t, h0, ht, hv⟩
    exact ⟨_, _, hz, hw, t, h0, ht, by rwa [he t h0 ht]⟩

/-- A positive accepted vertex yields an actual optimal pure path in the
original word, with strict threshold and only nearest-neighbor steps. -/
theorem vertex_path {σ : Type} [Finite σ] {n : ℕ} {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) {τ : ℝ} {x : Fin n → σ} {z : Z}
    (hz : matrix z = some (cappedLinProd τ letter n x)) (hv : vertex matrix τ z) :
    ∃ f ∈ tpathMono n (0 : Fin (k + 4)) (Fin.last (k + 3)),
      (τ : Trop) < tpathWeight letter x f ∧
      ∀ i : Fin n, (f i.succ : ℕ) ≤ (f i.castSucc : ℕ) + 1 := by
  classical
  let := Fintype.ofFinite σ
  have ht := (vertex_correct matrix (fun s => (hL s).toIsUtri) hz).mp hv
  have hn : linProd letter n x 0 (Fin.last (k + 3)) ≠ ⊥ := by
    intro he
    rw [he] at ht
    exact (not_lt_of_ge bot_le) ht
  obtain ⟨f, hf, he, hs⟩ := exists_optimal_pure_tpath hL n x hn
  exact ⟨f, hf, he ▸ ht, hs⟩

/-- A positive original neighbor edge supplies two actual optimal pure paths
meeting at the same interior state, with combined weight above threshold. -/
theorem edge_paths {σ : Type} [Finite σ] {n m : ℕ} {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) {τ : ℝ} {x : Fin n → σ} {y : Fin m → σ}
    {z w : Z} (hz : matrix z = some (cappedLinProd τ letter n x))
    (hw : matrix w = some (cappedLinProd τ letter m y)) (hv : edge matrix τ z w) :
    ∃ t : Fin (k + 4), 0 < t ∧ t < Fin.last (k + 3) ∧
      ∃ f ∈ tpathMono n 0 t, ∃ g ∈ tpathMono m t (Fin.last (k + 3)),
        (τ : Trop) < tpathWeight letter x f + tpathWeight letter y g ∧
        (∀ i : Fin n, (f i.succ : ℕ) ≤ (f i.castSucc : ℕ) + 1) ∧
        (∀ i : Fin m, (g i.succ : ℕ) ≤ (g i.castSucc : ℕ) + 1) := by
  classical
  let := Fintype.ofFinite σ
  obtain ⟨t, h0, ht, hp⟩ := (edge_correct matrix (fun s => (hL s).toIsUtri) hz hw).mp hv
  have hn : linProd letter n x 0 t ≠ ⊥ := by
    intro he
    simp [he] at hp
  have hm : linProd letter m y t (Fin.last (k + 3)) ≠ ⊥ := by
    intro he
    simp [he] at hp
  obtain ⟨f, hf, he, hs⟩ := exists_optimal_pure_tpath hL n x hn
  obtain ⟨g, hg, hge, hgs⟩ := exists_optimal_pure_tpath hL m y hm
  exact ⟨t, h0, ht, f, hf, g, hg, by rwa [← he, ← hge], hs, hgs⟩

/-- Primary-only child selection uses the retained literal physical descriptor. -/
noncomputable def branch (τ : ℝ) (host : State) (r : DescriptorHistory State Z) :
    Option (State × State) := by
  classical
  exact if terminal (vertex matrix τ) (edge matrix τ) r then none
    else some (children host r.1.1.1)

/-- Termination is exactly the concrete accepted pivot/incident-edge flag. -/
theorem branch_none_iff (τ : ℝ) (host : State) (r : DescriptorHistory State Z) :
    branch matrix τ host r = none ↔ terminal (vertex matrix τ) (edge matrix τ) r := by
  classical
  simp [branch]

/-- Negative primary histories select only their two literal children. -/
theorem branch_negative (τ : ℝ) (host : State) (r : DescriptorHistory State Z)
    (hn : ¬ terminal (vertex matrix τ) (edge matrix τ) r) :
    branch matrix τ host r = some (children host r.1.1.1) := by
  simp [branch, hn]

open Classical in
/-- Appending the deterministic branch preserves the exact paid support/profile. -/
theorem supported_branch {X I S : Type} [Fintype X] [Fintype I] [DecidableEq S]
    (read : X → I → S) (τ : ℝ) (host : State) (r : X → DescriptorHistory State Z)
    (support : X → Set I) (cost : X → ℝ)
    (h : ExactHistory.HasSupportedProfile read r support cost) :
    ExactHistory.HasSupportedProfile read (fun x => (r x, branch matrix τ host (r x)))
      support cost := by
  classical
  apply h.ofKer
  intro x y
  exact ⟨fun he => Prod.ext he (congrArg (branch matrix τ host) he), congrArg Prod.fst⟩

variable {n : ℕ} {F : PhysicalBlocks.HullFamily n}
  (C : NeighborBlockGeometry.IntegralCuts F)

/-- Actual descriptor histories split the original physical path into its
terminal test and original left/right children, never an artificial bridge. -/
theorem physical_split {X : Type} (τ : ℝ) (a b : ℕ) (pivot : X → Fin (n + 1))
    (payload : X → ℕ → Z) (descriptor : X → State) (x : X)
    (ha : a ≤ (pivot x).val) (hp : (pivot x).val < b) (hb : b ≤ n + 1)
    (hd : descriptor x = (C.cut (pivot x), C.cut ((pivot x).val + 1))) :
    physicalPath C (C.cut a, C.cut b) (fun i => vertex matrix τ (payload x i))
      (fun i => edge matrix τ (payload x i) (payload x (i + 1))) ↔
      terminal (vertex matrix τ) (edge matrix τ)
        (descriptorHistory descriptor a b pivot payload x) ∨
      physicalPath C (children (C.cut a, C.cut b) (descriptor x)).1
        (fun i => vertex matrix τ (payload x i))
        (fun i => edge matrix τ (payload x i) (payload x (i + 1))) ∨
      physicalPath C (children (C.cut a, C.cut b) (descriptor x)).2
        (fun i => vertex matrix τ (payload x i))
        (fun i => edge matrix τ (payload x i) (payload x (i + 1))) :=
  descriptor_split C a b pivot payload descriptor (vertex matrix τ) (edge matrix τ)
    x ha hp hb hd

/-- With actual decoded block products, the terminal/child decomposition is
exactly the true original-word path OR, not a postulated semantic conclusion. -/
theorem original_split {X σ : Type} {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsUtri (letter s)) (τ : ℝ) (a b : ℕ)
    (pivot : X → Fin (n + 1)) (payload : X → ℕ → Z) (descriptor : X → State)
    (x : X) (length : ℕ → ℕ) (word : (j : ℕ) → Fin (length j) → σ)
    (hm : ∀ j, matrix (payload x j) = some (cappedLinProd τ letter (length j) (word j)))
    (ha : a ≤ (pivot x).val) (hp : (pivot x).val < b) (hb : b ≤ n + 1)
    (hd : descriptor x = (C.cut (pivot x), C.cut ((pivot x).val + 1))) :
    let V := fun j => (τ : Trop) < linProd letter (length j) (word j) 0 (Fin.last (k + 3))
    let E := fun j => ∃ t : Fin (k + 4), 0 < t ∧ t < Fin.last (k + 3) ∧
      (τ : Trop) < linProd letter (length j) (word j) 0 t +
        linProd letter (length (j + 1)) (word (j + 1)) t (Fin.last (k + 3))
    physicalPath C (C.cut a, C.cut b) V E ↔
      terminal (vertex matrix τ) (edge matrix τ)
        (descriptorHistory descriptor a b pivot payload x) ∨
      physicalPath C (children (C.cut a, C.cut b) (descriptor x)).1 V E ∨
      physicalPath C (children (C.cut a, C.cut b) (descriptor x)).2 V E := by
  dsimp only
  have hv : (fun j => vertex matrix τ (payload x j)) =
      (fun j => (τ : Trop) < linProd letter (length j) (word j) 0 (Fin.last (k + 3))) := by
    funext j
    exact propext (vertex_correct matrix hL (hm j))
  have he : (fun j => edge matrix τ (payload x j) (payload x (j + 1))) =
      (fun j => ∃ t : Fin (k + 4), 0 < t ∧ t < Fin.last (k + 3) ∧
        (τ : Trop) < linProd letter (length j) (word j) 0 t +
          linProd letter (length (j + 1)) (word (j + 1)) t (Fin.last (k + 3))) := by
    funext j
    exact propext (edge_correct matrix hL (hm j) (hm (j + 1)))
  have hs := physical_split matrix C τ a b pivot payload descriptor x ha hp hb hd
  rw [hv, he] at hs
  exact hs

/-- A negative actual primary flag erases exactly the pivot and its original
incident edges from the original-product OR; no cross-gap edge is introduced. -/
theorem original_erase {X σ : Type} {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsUtri (letter s)) (τ : ℝ) (a b : ℕ)
    (pivot : X → Fin (n + 1)) (payload : X → ℕ → Z) (descriptor : X → State)
    (x : X) (length : ℕ → ℕ) (word : (j : ℕ) → Fin (length j) → σ)
    (hm : ∀ j, matrix (payload x j) = some (cappedLinProd τ letter (length j) (word j)))
    (ha : a ≤ (pivot x).val) (hp : (pivot x).val < b) (hb : b ≤ n + 1)
    (hd : descriptor x = (C.cut (pivot x), C.cut ((pivot x).val + 1)))
    (hn : ¬ terminal (vertex matrix τ) (edge matrix τ)
      (descriptorHistory descriptor a b pivot payload x)) :
    let V := fun j => (τ : Trop) < linProd letter (length j) (word j) 0 (Fin.last (k + 3))
    let E := fun j => ∃ t : Fin (k + 4), 0 < t ∧ t < Fin.last (k + 3) ∧
      (τ : Trop) < linProd letter (length j) (word j) 0 t +
        linProd letter (length (j + 1)) (word (j + 1)) t (Fin.last (k + 3))
    physicalPath C (C.cut a, C.cut b) V E ↔
      physicalPath C (children (C.cut a, C.cut b) (descriptor x)).1 V E ∨
      physicalPath C (children (C.cut a, C.cut b) (descriptor x)).2 V E := by
  dsimp only
  have hs := original_split matrix C hL τ a b pivot payload descriptor x length word
    hm ha hp hb hd
  exact hs.trans (or_iff_right hn)

end MonoidProduct.Tropical.ParametricTermination
