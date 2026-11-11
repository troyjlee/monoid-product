import MonoidProduct.Tropical.PurePaths
import Mathlib.Data.Finset.Sort

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Reducing unitriangular products to all increasing state chains

Each subset of states supplies one pure alphabet, on the same input alphabet
and the same word positions. Only adjacent states in the chosen subset are
connected. The family of all these pure products determines the original
unitriangular product. This is a semantic identity, with no query assumptions.
-/

namespace MonoidProduct.UtriChain

variable {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The increasing enumeration of a chosen subset of states. -/
def state (A : Finset (Fin k)) : Fin A.card ↪o Fin k := A.orderEmbOfFin rfl

/-- The pure alphabet on a state chain. A letter contributes exactly one
original edge when advancing to the next chosen state, and zero when staying.
The input alphabet and input positions are unchanged. -/
def letter (L : σ → TMat k) (A : Finset (Fin k)) (a : σ) : TMat A.card :=
  fun i j => if i = j then 0 else if i.val + 1 = j.val then
    L a (state A i) (state A j) else ⊥

/-- Every chain alphabet is pure, even if the original alphabet is arbitrary. -/
theorem isPure (L : σ → TMat k) (A : Finset (Fin k)) (a : σ) :
    IsPure (letter L A a) := by
  constructor
  · constructor
    · intro i; simp [letter]
    · intro i j h
      have hne : i ≠ j := ne_of_gt h
      have hn : ¬ i.val + 1 = j.val := by change j.val < i.val at h; omega
      simp [letter, hne, hn]
  · intro i j h
    have hne : i ≠ j := by intro he; subst j; omega
    have hn : ¬ i.val + 1 = j.val := by omega
    simp [letter, hne, hn]

/-- A chain entry never exceeds the corresponding original entry. -/
theorem letter_le {L : σ → TMat k} (hL : ∀ a, IsUtri (L a))
    (A : Finset (Fin k)) (a : σ) (i j : Fin A.card) :
    letter L A a i j ≤ L a (state A i) (state A j) := by
  by_cases h : i = j
  · subst j; simp [letter, (hL a).diag]
  · simp only [letter, ite_eq_right h]
    split_ifs <;> simp

/-- Lifting a chain path to original states cannot decrease its weight. -/
theorem weight_le {L : σ → TMat k} (hL : ∀ a, IsUtri (L a))
    (A : Finset (Fin k)) {n : ℕ} (x : Fin n → σ) (p : Fin (n + 1) → Fin A.card) :
    tpathWeight (letter L A) x p ≤ tpathWeight L x (fun t => state A (p t)) := by
  apply Finset.sum_le_sum
  intro i _
  exact letter_le hL A _ _ _

/-- Every chain product entry is bounded by the original product entry at
its enumerated endpoints. This also covers empty words and empty chains. -/
theorem product_le {L : σ → TMat k} (hL : ∀ a, IsUtri (L a))
    (A : Finset (Fin k)) (n : ℕ) (x : Fin n → σ) (i j : Fin A.card) :
    linProd (letter L A) n x i j ≤ linProd L n x (state A i) (state A j) := by
  rw [linProd_eq_sup_tpathAll, linProd_eq_sup_tpathAll]
  apply Finset.sup_le
  intro p hp
  obtain ⟨hp0, hpn⟩ := mem_tpathAll.mp hp
  exact (weight_le hL A x p).trans (Finset.le_sup
    (mem_tpathAll.mpr ⟨congrArg (state A) hp0, congrArg (state A) hpn⟩))

/-- A monotone surjection between finite chains cannot skip a state at an
adjacent time step. -/
theorem surjective_monotone_steps {n m : ℕ} (p : Fin (n + 1) → Fin m)
    (hp : Monotone p) (hs : Function.Surjective p) (i : Fin n) :
    (p i.succ).val ≤ (p i.castSucc).val + 1 := by
  by_contra h
  have hm : (p i.castSucc).val + 1 < m := by have := (p i.succ).isLt; omega
  obtain ⟨t, ht⟩ := hs ⟨(p i.castSucc).val + 1, hm⟩
  by_cases hti : t ≤ i.castSucc
  · have hh := hp hti
    rw [ht] at hh
    change (p i.castSucc).val + 1 ≤ (p i.castSucc).val at hh
    omega
  · have hit : i.succ ≤ t := by
      change ¬ t.val ≤ i.val at hti
      change i.val + 1 ≤ t.val
      omega
    have hh := hp hit
    rw [ht] at hh
    exact h hh

/-- A monotone original path factors through the increasing enumeration of
its visited states, and the compressed path only stays or advances one step. -/
theorem compress_path {n : ℕ} (p : Fin (n + 1) → Fin k) (hp : Monotone p) :
    ∃ (A : Finset (Fin k)) (q : Fin (n + 1) → Fin A.card),
      (∀ t, state A (q t) = p t) ∧ Monotone q ∧
      (∀ i : Fin n, (q i.succ).val ≤ (q i.castSucc).val + 1) := by
  classical
  let A := Finset.univ.image p
  let f : Fin (n + 1) → A := fun t => ⟨p t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
  let e := A.orderIsoOfFin rfl
  let q := fun t => e.symm (f t)
  have he : ∀ t, state A (q t) = p t := by
    intro t
    change ((e (e.symm (f t)) : A) : Fin k) = p t
    simp [f]
  have hq : Monotone q := fun i j hij => e.symm.monotone (hp hij)
  have hs : Function.Surjective q := by
    intro j
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (e j).property
    refine ⟨t, ?_⟩
    apply e.injective
    change e (e.symm (f t)) = e j
    rw [e.apply_symm_apply]
    exact Subtype.ext ht
  exact ⟨A, q, he, hq, surjective_monotone_steps q hq hs⟩

/-- Compression preserves every original letter weight, not merely the
maximum. In particular one original input position is never split into edges. -/
theorem weight_eq_of_compressed {L : σ → TMat k} (hL : ∀ a, IsUtri (L a))
    {A : Finset (Fin k)} {n : ℕ} (x : Fin n → σ)
    (q : Fin (n + 1) → Fin A.card) (hq : Monotone q)
    (hstep : ∀ i : Fin n, (q i.succ).val ≤ (q i.castSucc).val + 1) :
    tpathWeight (letter L A) x q = tpathWeight L x (fun t => state A (q t)) := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : q i.castSucc = q i.succ
  · simp [letter, he, (hL _).diag]
  · have hm := hq (Fin.castSucc_le_succ i)
    have hn := hstep i
    have hne : (q i.castSucc).val ≠ (q i.succ).val := fun h => he (Fin.ext h)
    have ha : (q i.castSucc).val + 1 = (q i.succ).val := by
      change (q i.castSucc).val ≤ (q i.succ).val at hm
      omega
    simp [letter, he, ha]

/-- Every nondecreasing original path has exactly the weight of a path in
one of the pure chain products, with matching original endpoints. -/
theorem path_le_chain {L : σ → TMat k} (hL : ∀ a, IsUtri (L a))
    {n : ℕ} (x : Fin n → σ) {s t : Fin k} {p : Fin (n + 1) → Fin k}
    (hp : p ∈ tpathMono n s t) :
    ∃ (A : Finset (Fin k)) (i j : Fin A.card),
      state A i = s ∧ state A j = t ∧
      tpathWeight L x p ≤ linProd (letter L A) n x i j := by
  obtain ⟨hp0, hpn, hpm⟩ := tpathMono_monotone_iff.mp hp
  obtain ⟨A, q, he, hq, hs⟩ := compress_path p hpm
  refine ⟨A, q 0, q (Fin.last n), (he 0).trans hp0,
    (he (Fin.last n)).trans hpn, ?_⟩
  have hw := weight_eq_of_compressed hL x q hq hs
  have he' : (fun t => state A (q t)) = p := funext he
  rw [he'] at hw
  rw [← hw, linProd_eq_sup_tpathAll]
  exact Finset.le_sup (mem_tpathAll.mpr ⟨rfl, rfl⟩)

/-- One chain's contribution to an original entry. Missing endpoints give
bottom, including for the empty subset. -/
noncomputable def entry (L : σ → TMat k) (A : Finset (Fin k)) {n : ℕ}
    (x : Fin n → σ) (s t : Fin k) : Trop :=
  Finset.univ.sup fun i : Fin A.card => Finset.univ.sup fun j : Fin A.card =>
    if state A i = s ∧ state A j = t then linProd (letter L A) n x i j else ⊥

/-- An arbitrary unitriangular product is the maximum of the pure-chain
products over all subsets of states. There are exactly `2^k` such subsets.
No query theorem is assumed; input letters and positions are unchanged. -/
theorem product_eq_sup {L : σ → TMat k} (hL : ∀ a, IsUtri (L a))
    (n : ℕ) (x : Fin n → σ) (s t : Fin k) :
    linProd L n x s t = Finset.univ.sup (fun A : Finset (Fin k) => entry L A x s t) := by
  classical
  apply le_antisymm
  · rw [linProd_eq_sup_tpathMono hL]
    apply Finset.sup_le
    intro p hp
    obtain ⟨A, i, j, hi, hj, hw⟩ := path_le_chain hL x hp
    apply hw.trans
    apply (le_trans ?_ (Finset.le_sup (f := fun A => entry L A x s t) (Finset.mem_univ A)))
    unfold entry
    apply le_trans ?_ (Finset.le_sup (Finset.mem_univ i))
    apply le_trans ?_ (Finset.le_sup (Finset.mem_univ j))
    simp [hi, hj]
  · apply Finset.sup_le
    intro A _
    unfold entry
    apply Finset.sup_le
    intro i _
    apply Finset.sup_le
    intro j _
    split_ifs with h
    · obtain ⟨hi, hj⟩ := h
      simpa [hi, hj] using product_le hL A n x i j
    · exact bot_le

/-- The full family of pure-chain product outputs determines the original
unitriangular product, without any oracle or query assumptions. -/
theorem determines {L : σ → TMat k} (hL : ∀ a, IsUtri (L a))
    {n : ℕ} (x y : Fin n → σ)
    (h : ∀ A : Finset (Fin k), linProd (letter L A) n x = linProd (letter L A) n y) :
    linProd L n x = linProd L n y := by
  classical
  funext s t
  rw [product_eq_sup hL, product_eq_sup hL]
  apply Finset.sup_congr rfl
  intro A _
  simp only [entry, h A]

/-- The reduction uses exactly one chain for each state subset, hence `2^k`
chains, including the empty chain. -/
theorem chain_count (k : ℕ) : Fintype.card (Finset (Fin k)) = 2 ^ k := by simp

end MonoidProduct.UtriChain
