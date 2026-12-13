import QuantumQueryComplexity.Promise.Basic
import QuantumQueryComplexity.Quantum.Plurality
import Mathlib.Tactic
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Independent instances sharing an output

A public slot in the new oracle may be constant or it may encode one
symbol of one instance injectively. Local decoding suffices to detect a change
in the output of a single cell. The general adversary bound then adds over the cells.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct

open QuantumQueryComplexity Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {C X I S J V O P : Type} [Fintype C] [DecidableEq C]
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype I] [DecidableEq I]
  [DecidableEq S] [Fintype J] [DecidableEq J] [DecidableEq V]

private def strand (c : C) (A : Matrix X X ℝ) : Matrix (C → X) (C → X) ℝ :=
  Matrix.of fun x y => if ∀ i, i ≠ c → x i = y i then A (x c) (y c) else 0

private lemma strand_symm (c : C) {A : Matrix X X ℝ} (h : A.IsHermitian) :
    (strand c A).IsHermitian := by
  ext x y
  have e : (∀ i, i ≠ c → y i = x i) ↔ (∀ i, i ≠ c → x i = y i) :=
    forall_congr' fun _ => forall_congr' fun _ => eq_comm
  have h' := h.apply (x c) (y c)
  simp only [conjTranspose_apply, strand, of_apply, star_trivial, e]
  simp only [star_trivial] at h'
  rw [h']

private lemma strand_action (c : C) (A : Matrix X X ℝ) (v : (C → X) → ℝ) (x : C → X) :
    (strand c A *ᵥ v) x = (A *ᵥ fun u => v (Function.update x c u)) (x c) := by
  simp only [mulVec, dotProduct]
  let g := fun u : X => Function.update x c u
  have hg : Function.Injective g := by
    intro u z h
    simpa [g] using congrFun h c
  rw [← Finset.sum_subset (Finset.subset_univ (univ.image g)) (f :=
    fun y => strand c A x y * v y) (by
      intro y _ hy
      have he : ¬∀ i, i ≠ c → x i = y i := by
        intro he
        apply hy
        refine mem_image.mpr ⟨y c, mem_univ _, ?_⟩
        funext i
        by_cases hi : i = c
        · simp [g, hi]
        · simp [g, hi, he i hi]
      simp [strand, he]), sum_image hg.injOn]
  refine sum_congr rfl fun u _ => ?_
  have he : ∀ i, i ≠ c → x i = g u i := fun i hi => by simp [g, hi]
  change (if ∀ i, i ≠ c → x i = g u i then A (x c) (g u c) else 0) * _ = _
  split
  · simp [g]
  · contradiction

private lemma norm_eigen {A : Matrix X X ℝ} (h : A.IsHermitian) :
    ∃ v : X → ℝ, ∃ z : ℝ, v ≠ 0 ∧ A *ᵥ v = z • v ∧ |z| = ‖A‖ := by
  obtain ⟨j, hj⟩ := exists_abs_eigenvalues_eq_norm h
  refine ⟨(h.eigenvectorBasis j).ofLp, h.eigenvalues j, ?_, h.mulVec_eigenvectorBasis j, hj⟩
  intro hz
  apply h.eigenvectorBasis.orthonormal.ne_zero j
  exact WithLp.ofLp_injective 2 hz

private lemma strand_norm (c : C) {A : Matrix X X ℝ} (h : A.IsHermitian) :
    ‖strand c A‖ ≤ ‖A‖ := by
  obtain ⟨v, z, hv, he, hz⟩ := norm_eigen (strand_symm c h)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hv
  rw [← hz]
  apply abs_eigenvalue_le_norm (v := fun u => v (Function.update x c u))
  · funext u
    have hx' := congrFun he (Function.update x c u)
    rw [strand_action] at hx'
    simpa using hx'
  · intro h0
    apply hx
    simpa using congrFun h0 (x c)

private lemma strand_sum_norm (C : Type) [Fintype C] [DecidableEq C]
    {A : Matrix X X ℝ} (h : A.IsHermitian) :
    (Fintype.card C : ℝ) * ‖A‖ ≤ ‖∑ c : C, strand c A‖ := by
  obtain ⟨v, z, hv, he, hz⟩ := norm_eigen h
  let w : (C → X) → ℝ := fun x => ∏ i, v (x i)
  have hw : w ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hv
    exact Function.ne_iff.mpr ⟨fun _ => x, by simpa [w] using pow_ne_zero (Fintype.card C) hx⟩
  have hs (c : C) : strand c A *ᵥ w = z • w := by
    funext x
    rw [strand_action]
    have hw' (u : X) : w (Function.update x c u) =
        v u * ∏ i ∈ univ.erase c, v (x i) := by
      dsimp [w]
      rw [← mul_prod_erase _ _ (mem_univ c), Function.update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
    simp_rw [hw']
    change ∑ u, A (x c) u * (v u * _) = z * ∏ i, v (x i)
    simp_rw [← mul_assoc]
    rw [← sum_mul, ← mul_prod_erase _ (fun i => v (x i)) (mem_univ c)]
    have h' : ∑ u, A (x c) u * v u = z * v (x c) := congrFun he (x c)
    rw [h', mul_assoc]
  have hsum : (∑ c : C, strand c A) *ᵥ w = ((Fintype.card C : ℝ) * z) • w := by
    rw [sum_mulVec]
    simp_rw [hs]
    simp [← Nat.cast_smul_eq_nsmul ℝ, mul_smul]
  simpa [abs_mul, hz] using abs_eigenvalue_le_norm hsum hw

/-- Each slot is public or has the same disagreement relation as one
input symbol of a specified cell. -/
def LocalReads (read : X → I → S) (oracle : (C → X) → J → V) : Prop :=
  ∀ j, (∀ x y, oracle x j = oracle y j) ∨
    ∃ c i, ∀ x y, oracle x j = oracle y j ↔ read (x c) i = read (y c) i

/-- Direct sum with local decoding. Two inputs differing in at most one
cell only need to reveal a change in that cell's answer. A sum of real
scores has this property even when it does not determine all the scores. -/
theorem directSum_local (read : X → I → S) (f : X → O)
    (oracle : (C → X) → J → V) (out : (C → X) → P)
    (hlocal : LocalReads read oracle)
    (hdet : ∀ x y, oracle x = oracle y → out x = out y)
    (hdecode : ∀ x y, out x = out y → ∀ c, (∀ i, i ≠ c → x i = y i) →
      f (x c) = f (y c)) :
    (Fintype.card C : ℝ) * advPMOn read f ≤ advPMOn oracle out := by
  by_cases hC : Nonempty C
  · have hp : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
    rw [mul_comm, ← le_div_iff₀ hp]
    apply advPMOn_le
    intro A hA hq
    rw [le_div_iff₀ hp, mul_comm]
    refine (strand_sum_norm C hA.1).trans (le_advPMOn hdet ?_ ?_)
    · constructor
      · change (∑ c : C, strand c A)ᴴ = _
        rw [conjTranspose_sum]
        exact sum_congr rfl fun c _ => strand_symm c hA.1
      · intro x y hxy
        rw [Matrix.sum_apply]
        apply sum_eq_zero
        intro c _
        by_cases he : ∀ i, i ≠ c → x i = y i
        · simp [strand, hA.2 _ _ (hdecode x y hxy c he)]
        · simp [strand, he]
    · intro j
      rcases hlocal j with h | ⟨c, i, hi⟩
      · have hzero : advDOn oracle j = 0 := by
          ext x y
          simp [h x y]
        simp [hzero]
      have heq : (∑ d : C, strand d A) ⊙ advDOn oracle j =
          strand c (A ⊙ advDOn read i) := by
        ext x y
        simp only [hadamard_advDOn_apply, hi x y, Matrix.sum_apply]
        by_cases h : read (x c) i = read (y c) i
        · simp [h, strand]
        · simp only [h, ↓reduceIte]
          rw [sum_eq_single c]
          · simp [strand, h]
          · intro d _ hdc
            have hn : ¬∀ k, k ≠ d → x k = y k := fun e => h (by rw [e c (Ne.symm hdc)])
            simp [strand, hn]
          · simp
      rw [heq]
      exact (strand_norm c (hA.1.hadamard (advDOn_isHermitian read i))).trans (hq i)
  · have : IsEmpty C := not_nonempty_iff.mp hC
    simpa using advPMOn_nonneg hdet

/-- Direct sum for a promise output which determines the individual answers.
It applies to many-valued answers, including exact max-plus scores. -/
theorem directSum_advPMOn (read : X → I → S) (f : X → O)
    (oracle : (C → X) → J → V) (out : (C → X) → P)
    (hlocal : LocalReads read oracle)
    (hdet : ∀ x y, oracle x = oracle y → out x = out y)
    (hdecode : ∀ x y, out x = out y → ∀ c, f (x c) = f (y c)) :
    (Fintype.card C : ℝ) * advPMOn read f ≤ advPMOn oracle out :=
  directSum_local read f oracle out hlocal hdet fun x y he c _ => hdecode x y he c

/-- Native quantum query lower bound at error one third, with an absolute
constant independent of the number of instances and the oracle alphabet. -/
theorem directSum_qQueryOn [Fintype V] [Fintype P] [DecidableEq P] [Nonempty P]
    (read : X → I → S) (f : X → O) (oracle : (C → X) → J → V) (out : (C → X) → P)
    (hlocal : LocalReads read oracle)
    (hdet : ∀ x y, oracle x = oracle y → out x = out y)
    (hdecode : ∀ x y, out x = out y → ∀ c, f (x c) = f (y c)) :
    7 / 1376 * ((Fintype.card C : ℝ) * advPMOn read f) ≤
      (qQueryOn oracle out (1 / 3) : ℝ) :=
  (mul_le_mul_of_nonneg_left (directSum_advPMOn read f oracle out hlocal hdet hdecode)
    (by norm_num : (0 : ℝ) ≤ 7 / 1376)).trans (mul_advPMOn_le_qQueryOn_third_finiteOutput hdet)

end MonoidProduct.Tropical.LongProduct
