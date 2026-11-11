import QuantumQueryComplexity.Adaptive
import QuantumQueryComplexity.FirstDiff

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Exact-history composition with input-dependent loads

This is the pointwise-profile form of `constant.tex`, `lem:transcript`.
The orthogonal history tags and their mass identities come from
`QuantumQueryComplexity.Adaptive`; we do not reconstruct that machinery.
Unlike its uniform-cost chain corollaries, the result here preserves the sum
of the profiles of the calls actually selected by the input's history.

All local factors use the same physical query positions and observation map,
restricted only to the inputs reaching their exact preceding history. Histories
are retained until a single final disagreement mask, whose load is exactly two.
No quantum algorithm, tropical local factors, or recursive cost estimate is
assumed as a conclusion or constructed by this general composition lemma.
-/

namespace MonoidProduct.Tropical.ExactHistory

open QuantumQueryComplexity
open scoped BigOperators

variable {I S X A O : Type} [Fintype I] [DecidableEq I]
  [DecidableEq S] [Fintype X] [DecidableEq X]
  [DecidableEq A] [DecidableEq O]

/-- Both vector-family loads are bounded at each input, not just in the worst case. -/
def IsProfile {K : Type} [Fintype K] {read : X → I → S} {f : X → A}
    (Q : DualPairOn read K f) (c : X → ℝ) : Prop :=
  (∀ x, ∑ i, ∑ k, Q.u x i k * Q.u x i k ≤ c x) ∧
  (∀ x, ∑ i, ∑ k, Q.v x i k * Q.v x i k ≤ c x)

/-- A finite two-family solution with an input-dependent load profile. -/
def HasProfile (read : X → I → S) (f : X → A) (c : X → ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (Q : DualPairOn read K f), IsProfile Q c

namespace HasProfile

variable {read : X → I → S} {f : X → A} {c d : X → ℝ}

/-- Existing uniform dual bounds are constant-profile solutions. -/
theorem of_hasDualOn {C : ℝ} (h : HasDualOn read f C) :
    HasProfile read f (fun _ => C) := h

/-- Constant calls, including halted/padded calls, have zero profile. -/
theorem const (read : X → I → S) (f : X → A) (hf : ∀ x y, f x = f y) :
    HasProfile read f (fun _ => 0) :=
  of_hasDualOn (hasDualOn_of_const read hf)

/-- Restriction changes only the promise, never the physical query positions. -/
theorem comap {Y : Type} [Fintype Y] [DecidableEq Y]
    (h : HasProfile read f c) (e : Y → X) :
    HasProfile (fun y => read (e y)) (fun y => f (e y)) (fun y => c (e y)) := by
  obtain ⟨K, hK, Q, hQ⟩ := h
  exact ⟨K, hK, Q.comap e, fun y => hQ.1 (e y), fun y => hQ.2 (e y)⟩

/-- Increasing a profile preserves the same vectors. -/
theorem mono (h : HasProfile read f c) (hcd : ∀ x, c x ≤ d x) :
    HasProfile read f d := by
  obtain ⟨K, hK, Q, hQ⟩ := h
  exact ⟨K, hK, Q, fun x => (hQ.1 x).trans (hcd x),
    fun x => (hQ.2 x).trans (hcd x)⟩

/-- Equal output kernels can be recoded without any change in profile. -/
theorem ofKer (h : HasProfile read f c) {g : X → O}
    (hker : ∀ x y, f x = f y ↔ g x = g y) : HasProfile read g c := by
  obtain ⟨K, hK, Q, hQ⟩ := h
  exact ⟨K, hK, Q.ofKer hker, hQ⟩

/-- A pointwise profile yields the usual bundled dual on any uniform envelope. -/
theorem hasDualOn (h : HasProfile read f c) {C : ℝ} (hC : ∀ x, c x ≤ C) :
    HasDualOn read f C := by
  obtain ⟨K, hK, Q, hQ⟩ := h
  exact ⟨K, hK, Q, fun x => (hQ.1 x).trans (hC x),
    fun x => (hQ.2 x).trans (hC x)⟩

/-- One adaptive step adds only the profile on the selected fiber.
The factors are explicitly the existing orthogonally tagged direct sum. -/
theorem descriptorCompose [Fintype A] {g : X → O}
    (hQ : HasProfile read f c)
    (hR : ∀ a, HasProfile (fiberRead read f a)
      (fun z => g z.val) (fun z => d z.val)) :
    HasProfile read (fun x => (f x, g x)) (fun x => c x + d x) := by
  obtain ⟨K₀, hK₀, Q, hQc⟩ := hQ
  choose K hK R hRc using hR
  let := hK
  refine ⟨K₀ ⊕ Σ a, K a, inferInstance, Q.descriptorCompose R, ?_, ?_⟩
  · intro x
    rw [DualPairOn.descriptorCompose_sum_u_sq]
    exact add_le_add (hQc.1 x) ((hRc (f x)).1 ⟨x, rfl⟩)
  · intro x
    rw [DualPairOn.descriptorCompose_sum_v_sq]
    exact add_le_add (hQc.2 x) ((hRc (f x)).2 ⟨x, rfl⟩)

end HasProfile

/-- Elementary tensor-factor identity, used for both feasibility and load. -/
private theorem sum_tensor_mul {K L : Type} [Fintype K] [Fintype L]
    (u v : K → ℝ) (a b : L → ℝ) :
    (∑ p : K × L, (u p.1 * a p.2) * (v p.1 * b p.2)) =
      (∑ k, u k * v k) * ∑ l, a l * b l := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The only output projection: tensor with `(1,e_z)` and `(1,-e_z)`.
The full history need only determine the final output, not be recoverable from it. -/
def maskOutput {K : Type} [Fintype K] [Fintype O]
    {read : X → I → S} {f : X → A} (Q : DualPairOn read K f) (g : X → O)
    (hdet : ∀ x y, f x = f y → g x = g y) :
    DualPairOn read (K × Option O) g where
  u x i p := Q.u x i p.1 * phiVec (g x) p.2
  v x i p := Q.v x i p.1 * psiVec (g x) p.2
  constraint x y := by
    have hstep (i : I) :
        (if read x i = read y i then (0 : ℝ) else
          ∑ p : K × Option O,
            (Q.u x i p.1 * phiVec (g x) p.2) *
              (Q.v y i p.1 * psiVec (g y) p.2)) =
        (if read x i = read y i then (0 : ℝ) else
          ∑ k, Q.u x i k * Q.v y i k) *
            (if g x = g y then (0 : ℝ) else 1) := by
      by_cases hi : read x i = read y i
      · simp [hi]
      · rw [ite_eq_right hi, ite_eq_right hi, sum_tensor_mul, sum_phiVec_mul_psiVec]
    simp_rw [hstep]
    rw [← Finset.sum_mul, Q.constraint]
    by_cases hg : g x = g y
    · simp [hg]
    · have hf : f x ≠ f y := fun h => hg (hdet x y h)
      simp [hg, hf]

/-- The final mask doubles the first load exactly, pointwise. -/
theorem maskOutput_sum_u_sq {K : Type} [Fintype K] [Fintype O]
    {read : X → I → S} {f : X → A} (Q : DualPairOn read K f) (g : X → O)
    (hdet : ∀ x y, f x = f y → g x = g y) (x : X) :
    (∑ i, ∑ p, (maskOutput Q g hdet).u x i p * (maskOutput Q g hdet).u x i p) =
      2 * ∑ i, ∑ k, Q.u x i k * Q.u x i k := by
  change (∑ i, ∑ p : K × Option O,
    (Q.u x i p.1 * phiVec (g x) p.2) * (Q.u x i p.1 * phiVec (g x) p.2)) = _
  simp_rw [sum_tensor_mul, sum_phiVec_sq]
  rw [← Finset.sum_mul, mul_comm]

/-- The final mask doubles the second load exactly, pointwise. -/
theorem maskOutput_sum_v_sq {K : Type} [Fintype K] [Fintype O]
    {read : X → I → S} {f : X → A} (Q : DualPairOn read K f) (g : X → O)
    (hdet : ∀ x y, f x = f y → g x = g y) (x : X) :
    (∑ i, ∑ p, (maskOutput Q g hdet).v x i p * (maskOutput Q g hdet).v x i p) =
      2 * ∑ i, ∑ k, Q.v x i k * Q.v x i k := by
  change (∑ i, ∑ p : K × Option O,
    (Q.v x i p.1 * psiVec (g x) p.2) * (Q.v x i p.1 * psiVec (g x) p.2)) = _
  simp_rw [sum_tensor_mul, sum_psiVec_sq]
  rw [← Finset.sum_mul, mul_comm]

/-- A determined output costs twice the pointwise history profile.
Only the finite image of the output is used, so its ambient type may be infinite. -/
theorem HasProfile.output {read : X → I → S} {f : X → A} {c : X → ℝ}
    (h : HasProfile read f c) (g : X → O)
    (hdet : ∀ x y, f x = f y → g x = g y) :
    HasProfile read g (fun x => 2 * c x) := by
  classical
  let : Fintype (Set.range g) := Fintype.ofFinite _
  let g₀ : X → Set.range g := fun x => ⟨g x, x, rfl⟩
  have hd : ∀ x y, f x = f y → g₀ x = g₀ y :=
    fun x y hxy => Subtype.ext (hdet x y hxy)
  obtain ⟨K, hK, Q, hQ⟩ := h
  have hout : HasProfile read g₀ (fun x => 2 * c x) := by
    refine ⟨K × Option (Set.range g), inferInstance, maskOutput Q g₀ hd, ?_, ?_⟩
    · intro x
      rw [maskOutput_sum_u_sq]
      exact mul_le_mul_of_nonneg_left (hQ.1 x) (by norm_num)
    · intro x
      rw [maskOutput_sum_v_sq]
      exact mul_le_mul_of_nonneg_left (hQ.2 x) (by norm_num)
  exact hout.ofKer fun x y => Subtype.ext_iff

section Transcript

variable [Fintype A] {m : ℕ}

/-- Sum of the selected input profiles through stage `j`; stages beyond the
finite horizon are zero. This representation makes padding explicit. -/
def prefixLoad (c : Fin m → X → ℝ) (j : ℕ) (x : X) : ℝ :=
  ∑ i ∈ Finset.range j, if h : i < m then c ⟨i, h⟩ x else 0

@[simp] theorem prefixLoad_zero (c : Fin m → X → ℝ) (x : X) :
    prefixLoad c 0 x = 0 := by simp [prefixLoad]

/-- At a genuine stage exactly its selected profile is added. -/
theorem prefixLoad_succ (c : Fin m → X → ℝ) {j : ℕ} (hj : j < m) (x : X) :
    prefixLoad c (j + 1) x = prefixLoad c j x + c ⟨j, hj⟩ x := by
  simp [prefixLoad, Finset.sum_range_succ, hj]

@[simp] theorem prefixLoad_full (c : Fin m → X → ℝ) (x : X) :
    prefixLoad c m x = ∑ j, c j x := by
  simp only [prefixLoad, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => dite_eq_left j.isLt

/-- Pointwise-profile chain induction. Local duals are required only on the
fiber of inputs reaching the preceding exact history. -/
theorem profile_preTrans {read : X → I → S} (answer : Fin m → X → A) (a₀ : A)
    (c : Fin m → X → ℝ)
    (hlocal : ∀ (j : Fin m) (t : Fin m → A),
      HasProfile (fiberRead read (preTrans answer a₀ j.val) t)
        (fun z => answer j z.val) (fun z => c j z.val)) :
    ∀ j : ℕ, j ≤ m →
      HasProfile read (preTrans answer a₀ j) (prefixLoad c j) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hc : ∀ x y, preTrans answer a₀ 0 x = preTrans answer a₀ 0 y := by
      intro x y
      funext i
      simp [preTrans]
    refine ⟨Empty, inferInstance, DualPairOn.const read _ hc, ?_, ?_⟩ <;>
      intro x <;> simp [prefixLoad, DualPairOn.const]
  | succ j ih =>
    intro hj
    have hjm : j < m := hj
    have hs := (ih (Nat.le_of_succ_le hj)).descriptorCompose
      (g := fun x => answer ⟨j, hjm⟩ x)
      (d := fun x => c ⟨j, hjm⟩ x) (fun t => hlocal ⟨j, hjm⟩ t)
    have hr := hs.ofKer (g := preTrans answer a₀ (j + 1)) fun x y => by
      rw [Prod.mk.injEq]
      exact preTrans_succ_iff answer a₀ hjm x y
    exact hr.mono fun x => (prefixLoad_succ c hjm x).symm.le

/-- Full retained history, with exactly the sum of the selected stage profiles.
There is no factor per stage or per branch. -/
theorem profile_transcript {read : X → I → S} (answer : Fin m → X → A) (a₀ : A)
    (c : Fin m → X → ℝ)
    (hlocal : ∀ (j : Fin m) (t : Fin m → A),
      HasProfile (fiberRead read (preTrans answer a₀ j.val) t)
        (fun z => answer j z.val) (fun z => c j z.val)) :
    HasProfile read (fun x j => answer j x) (fun x => ∑ j, c j x) := by
  have h := profile_preTrans answer a₀ c hlocal m le_rfl
  have heq (x : X) : preTrans answer a₀ m x = fun j => answer j x := by
    funext j
    simp [preTrans, j.isLt]
  have hr := h.ofKer (g := fun x j => answer j x) fun x y => by rw [heq x, heq y]
  exact hr.mono fun x => (prefixLoad_full c x).le

/-- `constant.tex`, `lem:transcript`: compose locally valid two-family factors
on the original positions, retain history, then apply just one final mask. -/
theorem profile_output {read : X → I → S} (answer : Fin m → X → A) (a₀ : A)
    (c : Fin m → X → ℝ) (g : X → O) (T : X → ℝ)
    (hlocal : ∀ (j : Fin m) (t : Fin m → A),
      HasProfile (fiberRead read (preTrans answer a₀ j.val) t)
        (fun z => answer j z.val) (fun z => c j z.val))
    (hdet : ∀ x y, (fun j => answer j x) = (fun j => answer j y) → g x = g y)
    (hbudget : ∀ x, ∑ j, c j x ≤ T x) :
    HasProfile read g (fun x => 2 * T x) :=
  ((profile_transcript answer a₀ c hlocal).output g hdet).mono fun x =>
    mul_le_mul_of_nonneg_left (hbudget x) (by norm_num)

end Transcript

end MonoidProduct.Tropical.ExactHistory
