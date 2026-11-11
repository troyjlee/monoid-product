import MonoidProduct.Tropical.NeighborORContinuation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Exact-history preparation factors for neighbor OR

An actual label-valued exact-history dual supplies the preparation vectors.
Its constraint proves one minus the shared-label Gram identity, rather than
assuming it. The continuation is required only on genuine label fibers.
Public-seed mixtures preserve exact feasibility and average pointwise loads.
-/

namespace MonoidProduct.Tropical.NeighborORPreparation
open QuantumQueryComplexity NeighborORContinuation
open scoped BigOperators

variable {X I S H K : Type} [Fintype X] [Fintype I] [DecidableEq S]
  [Fintype H] [DecidableEq H] [Fintype K]
  {read : X → I → S} {label : X → H}

/-- Use the exact-history dual's first family on positive inputs and its second
family on negative inputs. Both vectors still query the original oracle. -/
noncomputable abbrev oriented (f : X → Bool) (Q : DualPairOn read K label) : Family X I where
  dim := K
  fintypeDim := inferInstance
  vec x i k := if f x then Q.u x i k else Q.v x i k

/-- The oriented preparation has the exact label-disagreement constraint. -/
theorem oriented_cross (f : X → Bool) (Q : DualPairOn read K label)
    {x y : X} (hx : f x = true) (hy : f y = false) :
    (oriented f Q).cross read x y = if label x = label y then 0 else 1 := by
  simpa only [Family.cross, oriented, hx, hy, ite_true, Bool.false_eq_true, ite_false]
    using Q.constraint x y

/-- Orientation retains the exact-history pointwise profile on either output. -/
theorem oriented_load_le (f : X → Bool) (Q : DualPairOn read K label)
    {c : X → ℝ} (hQ : ExactHistory.IsProfile Q c) (x : X) :
    (oriented f Q).load x ≤ c x := by
  by_cases hx : f x = true
  · simpa [Family.load, oriented, hx] using hQ.1 x
  · simpa [Family.load, oriented, hx] using hQ.2 x

/-- Amplitude one at the actual deterministic history, zero at other labels. -/
def labelAmplitude (label : X → H) (x : X) (h : H) : ℝ :=
  if label x = h then 1 else 0

/-- Actual deterministic history amplitudes have the equality Gram matrix. -/
theorem labelAmplitude_gram (label : X → H) (x y : X) :
    (∑ h, labelAmplitude label x h * labelAmplitude label y h) =
      if label x = label y then 1 else 0 := by
  classical
  simp only [labelAmplitude]
  by_cases hxy : label x = label y
  · simp [hxy]
  · simp [hxy, eq_comm]

/-- The preparation Gram identity follows from the genuine exact-history dual. -/
theorem oriented_preparation_gram (f : X → Bool) (Q : DualPairOn read K label)
    {x y : X} (hx : f x = true) (hy : f y = false) :
    (oriented f Q).cross read x y =
      1 - ∑ h, labelAmplitude label x h * labelAmplitude label y h := by
  rw [oriented_cross f Q hx hy, labelAmplitude_gram]
  split_ifs <;> norm_num

/-- Construct preparation plus continuation using only the actual exact-history
factor and child families on exact label fibers. No preparation Gram premise. -/
noncomputable abbrev historyPrepared (f : X → Bool) (Q : DualPairOn read K label)
    (F : H → Family X I) : Family X I :=
  prepared (oriented f Q) F (labelAmplitude label)

/-- Actual history preparation closes the exact opposite-output identity. -/
theorem historyPrepared_constraint (f : X → Bool) (Q : DualPairOn read K label)
    (F : H → Family X I)
    (hF : ∀ h, (F h).FeasibleOn read (fun x => label x = h) f) :
    (historyPrepared f Q F).FeasibleOn read (fun _ => True) f := by
  apply prepared_constraint (oriented f Q) F (labelAmplitude label) read
    (fun h x => label x = h) f
  · intro x h hx
    simp [labelAmplitude, hx]
  · exact hF
  · intro x y hx hy
    exact oriented_preparation_gram f Q hx hy

/-- A deterministic history pays precisely the continuation of its actual label. -/
theorem historyPrepared_load (f : X → Bool) (Q : DualPairOn read K label)
    (F : H → Family X I) (x : X) :
    (historyPrepared f Q F).load x = (oriented f Q).load x + (F (label x)).load x := by
  rw [prepared_load]
  simp [labelAmplitude]

/-- Pointwise preparation and actual continuation budgets add without a
worst-case replacement over labels or input histories. -/
theorem historyPrepared_load_le (f : X → Bool) (Q : DualPairOn read K label)
    (F : H → Family X I) {c d : X → ℝ}
    (hQ : ExactHistory.IsProfile Q c) (hF : ∀ x, (F (label x)).load x ≤ d x)
    (x : X) : (historyPrepared f Q F).load x ≤ c x + d x := by
  rw [historyPrepared_load]
  exact add_le_add (oriented_load_le f Q hQ x) (hF x)

/-- Existence of an exact-history profile suffices to construct actual globally
feasible oriented vectors with the sum of preparation and continuation loads. -/
theorem exists_historyPrepared (f : X → Bool) (F : H → Family X I)
    {c d : X → ℝ}
    (hQ : ExactHistory.HasProfile read label c)
    (hF : ∀ h, (F h).FeasibleOn read (fun x => label x = h) f)
    (hload : ∀ x, (F (label x)).load x ≤ d x) :
    ∃ G : Family X I, G.FeasibleOn read (fun _ => True) f ∧
      ∀ x, G.load x ≤ c x + d x := by
  obtain ⟨J, hJ, Q, hQc⟩ := hQ
  let := hJ
  exact ⟨historyPrepared f Q F, historyPrepared_constraint f Q F hF,
    historyPrepared_load_le f Q F hQc hload⟩

/-- Terminal labels need no continuation vectors. -/
abbrev zeroFamily : Family X I where
  dim := Empty
  fintypeDim := inferInstance
  vec _ _ k := nomatch k

/-- A terminal label with determined output cannot be shared by opposite
outputs, so its zero continuation is feasible on exactly that label fiber. -/
theorem zeroFamily_terminal (f : X → Bool) (h : H) (b : Bool)
    (hterminal : ∀ x, label x = h → f x = b) :
    (zeroFamily : Family X I).FeasibleOn read (fun x => label x = h) f := by
  intro x y hxv hyv hx hy
  have hxy : f x = f y := (hterminal x hxv).trans (hterminal y hyv).symm
  rw [hx, hy] at hxy
  cases hxy

/-- Terminal continuation incurs zero load on every input. -/
theorem zeroFamily_load (x : X) : (zeroFamily : Family X I).load x = 0 := by
  simp [Family.load, zeroFamily]

section PublicSeeds
variable {R : Type} [Fintype R]

/-- A normalized public seed chooses an orthogonal summand with square-root
probability amplitude. Each seed may have a different finite workspace. -/
noncomputable abbrev seedMixture (F : R → Family X I) (w : R → ℝ) : Family X I :=
  tagged F (fun _ r => Real.sqrt (w r))

/-- Public randomization is an exact average of inputwise squared loads. -/
theorem seedMixture_load (F : R → Family X I) (w : R → ℝ)
    (hw : ∀ r, 0 ≤ w r) (x : X) :
    (seedMixture F w).load x = ∑ r, w r * (F r).load x := by
  rw [tagged_load]
  simp only [Real.sq_sqrt (hw _)]

/-- Public randomization averages filtered constraints exactly. -/
theorem seedMixture_cross (F : R → Family X I) (w : R → ℝ)
    (hw : ∀ r, 0 ≤ w r) (x y : X) :
    (seedMixture F w).cross read x y = ∑ r, w r * (F r).cross read x y := by
  rw [tagged_cross]
  simp only [Real.mul_self_sqrt (hw _)]

/-- A normalized mixture of actual feasible vector families remains feasible;
no stochastic independence among history outcomes is assumed. -/
theorem seedMixture_constraint (F : R → Family X I) (w : R → ℝ)
    (hw : ∀ r, 0 ≤ w r) (hsum : ∑ r, w r = 1) (f : X → Bool)
    (hF : ∀ r, (F r).FeasibleOn read (fun _ => True) f) :
    (seedMixture F w).FeasibleOn read (fun _ => True) f := by
  intro x y _ _ hx hy
  rw [seedMixture_cross F w hw]
  simp only [hF _ x y trivial trivial hx hy, mul_one]
  exact hsum

/-- Pointwise expected profiles bound the actual mixed-vector load. -/
theorem seedMixture_load_le (F : R → Family X I) (w : R → ℝ)
    (hw : ∀ r, 0 ≤ w r) (c : R → X → ℝ)
    (hF : ∀ r x, (F r).load x ≤ c r x) (x : X) :
    (seedMixture F w).load x ≤ ∑ r, w r * c r x := by
  rw [seedMixture_load F w hw]
  exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hF r x) (hw r)

/-- Independent public seeds may run different exact-history vector workspaces
and produce different labels. Each summand is the concrete history construction. -/
noncomputable abbrev seedHistoryPrepared (f : X → Bool)
    (labels : R → X → H) (J : R → Type) [∀ r, Fintype (J r)]
    (Q : ∀ r, DualPairOn read (J r) (labels r))
    (F : R → H → Family X I) (w : R → ℝ) : Family X I :=
  seedMixture (fun r => historyPrepared f (Q r) (F r)) w

/-- Normalized public-seed exact histories close feasibility on the actual
seed-specific label fibers, including terminal fibers with zero continuations. -/
theorem seedHistoryPrepared_constraint (f : X → Bool)
    (labels : R → X → H) (J : R → Type) [∀ r, Fintype (J r)]
    (Q : ∀ r, DualPairOn read (J r) (labels r))
    (F : R → H → Family X I) (w : R → ℝ)
    (hw : ∀ r, 0 ≤ w r) (hsum : ∑ r, w r = 1)
    (hF : ∀ r h, (F r h).FeasibleOn read (fun x => labels r x = h) f) :
    (seedHistoryPrepared f labels J Q F w).FeasibleOn read (fun _ => True) f :=
  seedMixture_constraint _ w hw hsum f
    (fun r => historyPrepared_constraint f (Q r) (F r) (hF r))

/-- The actual randomized preparation/continuation pays the expectation of
its pointwise profiles, rather than a maximum over seeds or histories. -/
theorem seedHistoryPrepared_load_le (f : X → Bool)
    (labels : R → X → H) (J : R → Type) [∀ r, Fintype (J r)]
    (Q : ∀ r, DualPairOn read (J r) (labels r))
    (F : R → H → Family X I) (w : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (c d : R → X → ℝ) (hQ : ∀ r, ExactHistory.IsProfile (Q r) (c r))
    (hF : ∀ r x, (F r (labels r x)).load x ≤ d r x) (x : X) :
    (seedHistoryPrepared f labels J Q F w).load x ≤
      ∑ r, w r * (c r x + d r x) :=
  seedMixture_load_le _ w hw (fun r x => c r x + d r x)
    (fun r x => historyPrepared_load_le f (Q r) (F r) (hQ r) (hF r) x) x

end PublicSeeds
end MonoidProduct.Tropical.NeighborORPreparation
