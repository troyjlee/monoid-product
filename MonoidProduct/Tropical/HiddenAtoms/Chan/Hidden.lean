import MonoidProduct.Tropical.HiddenAtoms.Chan.Optimizer
import MonoidProduct.Tropical.HiddenAtoms.Chan.Cuts

set_option linter.style.header false

/-!
# Fixed-arity record optimization on hidden atoms

`opt:chan` of `square-root-products-and-optimization.tex` on the hidden-atom
interface.  Let `F (u) ∈ ℝ ∪ {-∞}` be an objective on whole-atom subhosts, with

* threshold tests `τ < F u` (every `τ`, including `τ = -∞`, the finite-value
  test) of clean cost `K c √|u|` on the promise of the subhost;
* a crossing value `V_cross u` of clean cost `K_b c √|u|`, such that
  `F u = max (V_cross u, F of the cut children)`, where the cut children are the
  whole-atom gaps left by removing the atoms that meet the `256` public cut
  ticks of `u` (`cutChildren`).

Then `hasProfile_hiddenOpt`: `F` on the host has clean cost
`200 (K + 2 (K_b + 256)) c √L`, independently of the numerical alphabet; and
`qQueryOn_hiddenOpt_le`: a bounded-error algorithm with a literal query cap
`8192 (1 + 200 (K + 2 (K_b + 256)) c √L)` exists.  The cut atoms are located at
cost `256 c √|u|` (`hasProfile_cutChildren`); the general optimizer is
`hasProfile_optimize`.
-/

namespace MonoidProduct.HiddenAtoms.Chan

open MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical.ExactHistory
open MonoidProduct.HiddenAtoms.NeighborOr

variable {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I] [DecidableEq S]

omit [Fintype X] [DecidableEq P] in
theorem valid_root (A : Partition X P) (x : X) : valid A (A.lo, A.hi) x :=
  ⟨A.lo_le_hi, A.lo_mem x, A.hi_mem x⟩

/-- **`opt:chan` on hidden atoms**: an objective with threshold tests of cost
`K c √|u|` and a crossing value of cost `K_b c √|u|` over the cut children has
clean cost `200 (K + 2 (K_b + 256)) c √L` on the host. -/
theorem hasProfile_hiddenOpt {A : Partition X P} {read : X → I → S} {c : ℝ}
    (hloc : A.HasLocator read c) (hc : 0 ≤ c) (F cross : State → X → Trop) {K Kb : ℝ}
    (hK : 0 ≤ K) (hKb : 0 ≤ Kb)
    (hdec : ∀ u x, valid A u x →
      F u x = (cutChildren A u x).foldr (fun w m => max (F w x) m) (cross u x))
    (hcross : ∀ u, HasProfile (fun x : {x // valid A u x} => read x.1) (fun x => cross u x.1)
      (fun _ => Kb * c * Real.sqrt (rank u)))
    (htest : ∀ u (τ : Trop), HasProfile (fun x : {x // valid A u x} => read x.1)
      (fun x => decide (τ < F u x.1)) (fun _ => K * c * Real.sqrt (rank u))) :
    HasProfile read (F (A.lo, A.hi))
      (fun _ => 200 * (K * c + 2 * (Kb + 256) * c) * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ)) := by
  have hdecP : ∀ u, HasProfile (fun x : {x // valid A u x} => read x.1)
      (fun x => (cross u x.1, cutChildren A u x.1))
      (fun _ => 2 * (Kb + 256) * c * Real.sqrt (rank u)) := by
    intro u
    have : DecidableEq I := Classical.decEq I
    have : DecidableEq {x // valid A u x} := Classical.decEq _
    have hch := (hasProfile_cutChildren hloc hc u).output (fun x => cutChildren A u x.1)
      fun x y hxy => congrArg Prod.snd hxy
    have hp := (hcross u).pair hch
    refine hp.mono fun _ => ?_
    have : 0 ≤ c * Real.sqrt (rank u) := mul_nonneg hc (Real.sqrt_nonneg _)
    nlinarith
  have h := hasProfile_optimize read (valid A) rank F cross (cutChildren A) (K * c)
    (2 * (Kb + 256) * c) (mul_nonneg hK hc) (by positivity) hdec
    (fun u x _ => cutChildren_length) (fun u x hu w hw =>
      ⟨cutChildren_valid hu w hw, cutChildren_rank hu w hw⟩)
    (fun u => by convert hdecP u) (fun u τ => by convert htest u τ) (A.lo, A.hi)
    (valid_root A)
  exact h

/-- **A bounded-error algorithm with a literal query cap** for the objective of
`hasProfile_hiddenOpt`. -/
theorem qQueryOn_hiddenOpt_le [DecidableEq I] [Fintype S] {A : Partition X P}
    {read : X → I → S} {c : ℝ} (hloc : A.HasLocator read c) (hc : 0 ≤ c)
    (F cross : State → X → Trop) {K Kb : ℝ} (hK : 0 ≤ K) (hKb : 0 ≤ Kb)
    (hdec : ∀ u x, valid A u x →
      F u x = (cutChildren A u x).foldr (fun w m => max (F w x) m) (cross u x))
    (hcross : ∀ u, HasProfile (fun x : {x // valid A u x} => read x.1) (fun x => cross u x.1)
      (fun _ => Kb * c * Real.sqrt (rank u)))
    (htest : ∀ u (τ : Trop), HasProfile (fun x : {x // valid A u x} => read x.1)
      (fun x => decide (τ < F u x.1)) (fun _ => K * c * Real.sqrt (rank u))) :
    (QuantumQueryComplexity.qQueryOn read (F (A.lo, A.hi)) (1 / 3) : ℝ) ≤
      8192 * (1 + 200 * (K * c + 2 * (Kb + 256) * c) * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ)) := by
  classical
  have h := hasProfile_hiddenOpt hloc hc F cross hK hKb hdec hcross htest
  exact QuantumQueryComplexity.qQueryOn_third_le_of_hasDualOn_uniform
    (h.hasDualOn fun _ => le_rfl) (by positivity)

end MonoidProduct.HiddenAtoms.Chan
