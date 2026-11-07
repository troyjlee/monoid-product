import MonoidProduct.Stock.OptimizationPrimitives

/-!
# Exact validity certificates for canonical stock values and witnesses

A numerical candidate's power-difference code determines its only possible
strict pair. Two physical endpoint reads authenticate its exact value. A
nonnegative candidate is checked by CIP; a negative candidate is checked against
all adjacent gains. Hence validation costs `O(√n)` without an optimizer oracle.
-/

namespace MonoidProduct.Stock.Optimization
open QuantumQueryComplexity
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 4096

variable {n : ℕ} {P S : Type} [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]

instance trade_nonempty_add_two : Nonempty (Trade (n+2)) := trade_nonempty (by omega)

/-- Known perturbation of each queried physical price. -/
def perturbedValue (value : Fin (n+2) → S → P) (i : Fin (n+2)) (s : S) : Lex (P×ℤ) :=
  toLex (value i s,2^i.val)

/-- Decode the unique strict chronological pair having a specified power code,
if such a pair exists. This is free input-independent finite arithmetic. -/
noncomputable def decodePair (n : ℕ) (c : ℤ) : Option (Trade n) := by
  classical
  exact if h : ∃ p : Trade n, pairCode p.val.1.val p.val.2.val = c then
    some (Classical.choose h) else none

/-- Every genuine strict pair is decoded from its code, with no tie ambiguity. -/
theorem decodePair_code {m : ℕ} (p : Trade m) {c : ℤ}
    (h : pairCode p.val.1.val p.val.2.val = c) : decodePair m c = some p := by
  classical
  unfold decodePair
  rw [dif_pos ⟨p,h⟩]
  congr 1
  apply Subtype.ext
  have hc := Classical.choose_spec (show ∃ q : Trade m, pairCode q.val.1.val q.val.2.val=c from ⟨p,h⟩)
  obtain ⟨hi,hj⟩ := pairCode_injective (Classical.choose (show ∃ q : Trade m,
    pairCode q.val.1.val q.val.2.val=c from ⟨p,h⟩)).property p.property (hc.trans h.symm)
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

/-- Cheap upper-bound test for a strict stock candidate. Nonnegative candidates
use the optional threshold; negative candidates use adjacent-gain preprocessing. -/
noncomputable def noBetter (z : Fin (n+2) → P) (v : P) : Bool :=
  if 0 ≤ v then !decide (v < optionalProfit z) else decide (adjacentMaximum z ≤ v)

/-- Passing the upper-bound test rules out every greater strict gain. -/
theorem noBetter_sound (z : Fin (n+2) → P) (v : P) (h : noBetter z v = true)
    (p : Trade (n+2)) : z p.val.2-z p.val.1 ≤ v := by
  unfold noBetter at h
  split_ifs at h with hv
  · have hp : optionalProfit z ≤ v := by simpa using h
    exact (gain_le_optionalProfit z _ _ p.property).trans hp
  · have ha : adjacentMaximum z ≤ v := by simpa using h
    exact (gain_le_adjacentMaximum_of_nonpos z (ha.trans (le_of_not_ge hv))
      _ _ p.property).trans ha

/-- Every genuine upper bound passes the corresponding threshold/adjacent test. -/
theorem noBetter_complete (z : Fin (n+2) → P) (v : P)
    (h : ∀ p : Trade (n+2), z p.val.2-z p.val.1 ≤ v) : noBetter z v = true := by
  unfold noBetter
  split_ifs with hv
  · have hp := optionalProfit_le z hv (fun i j hij => h ⟨(i,j),hij⟩)
    simpa using hp
  · have ha : adjacentMaximum z ≤ v := by
      apply maxFun_le
      intro i
      exact h ⟨(i.castSucc,i.succ),by simp⟩
    simpa using ha

/-- Full authentic score validity, including its uniquely determined pair. -/
noncomputable def scoreValid (value : Fin (n+2) → S → P) (v : Lex (P×ℤ))
    (x : Fin (n+2) → S) : Bool :=
  match decodePair (n+2) (ofLex v).2 with
  | none => false
  | some p => decide (tradeScore (fun i => value i (x i)) p = v) &&
      noBetter (fun i => perturbedValue value i (x i)) v

/-- A candidate passes exactly when it is the true canonical perturbed optimum.
Consequently, common valid labels force both exact profit and pair to agree. -/
theorem scoreValid_iff (value : Fin (n+2) → S → P) (v : Lex (P×ℤ))
    (x : Fin (n+2) → S) :
    scoreValid value v x = true ↔ v = optimumScore (fun i => value i (x i)) := by
  constructor
  · intro hv
    unfold scoreValid at hv
    split at hv
    · contradiction
    · rename_i p hp
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
      have ha := hv.1
      have hn := hv.2
      apply le_antisymm
      · rw [←ha]
        exact le_maxFun _ p
      · apply maxFun_le
        intro q
        exact noBetter_sound (fun i => perturbedValue value i (x i)) v hn q
  · rintro rfl
    have hd := decodePair_code (canonicalTrade (fun i => value i (x i)))
      (congrArg (fun a => (ofLex a).2) (canonicalTrade_score (fun i => value i (x i))))
    simp only [scoreValid,hd]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by simp [canonicalTrade_score],?_⟩
    apply noBetter_complete
    intro p
    exact le_maxFun (tradeScore (fun i => value i (x i))) p

/-- Valid canonical scores determine the exact original value and its pair. -/
theorem scoreValid_separates (value : Fin (n+2) → S → P) (v : Lex (P×ℤ))
    (x y : Fin (n+2) → S) (hx : scoreValid value v x = true) (hy : scoreValid value v y = true) :
    canonicalOutput (fun i => value i (x i)) = canonicalOutput (fun i => value i (y i)) :=
  canonicalOutput_eq_of_score_eq _ _ ((scoreValid_iff value v x).mp hx |>.symm.trans
    ((scoreValid_iff value v y).mp hy))

variable [Fintype S] [DecidableEq S]

/-- Uniform numerical cost assigned to one exact stock-candidate validity test. -/
noncomputable def stockValidityCost (C : ℝ) (m : ℕ) : ℝ :=
  16+16*C*Real.sqrt (2*m)+768*Real.sqrt m

/-- The concrete strict upper-bound predicate has a square-root dual, including
negative candidates, which cannot be passed directly to the CIP reduction. -/
theorem noBetter_hasDual (value : Fin (n+2) → S → P) (v : P) {C : ℝ}
    (hC : 0 ≤ C) (hcip : FiniteCIPBound C) :
    HasDual (fun x => noBetter (fun i => value i (x i)) v)
      (8*C*Real.sqrt (2*(n+2))+384*Real.sqrt (n+2)) := by
  by_cases hv : 0 ≤ v
  · have h := (mappedThreshold_hasDual value id v hC hcip).postcomp (by positivity) Bool.not
    have he := h.ofEq (g:=fun x => noBetter (fun i => value i (x i)) v) (by
      intro x; simp only [noBetter,hv,if_true,id_eq])
    apply he.mono
    have hn : (0:ℝ) ≤ 384*Real.sqrt (n+2) := by positivity
    push_cast
    nlinarith
  · have h := (adjacentMaximum_hasDual value).postcomp (by positivity) (fun w => decide (w ≤ v))
    have he := h.ofEq (g:=fun x => noBetter (fun i => value i (x i)) v) (by
      intro x; simp only [noBetter,hv,if_false])
    apply he.mono
    have hs : Real.sqrt (n+1) ≤ Real.sqrt (n+2) := Real.sqrt_le_sqrt (by norm_num)
    nlinarith [show 0 ≤ C*Real.sqrt (2*(n+2)) by positivity]

/-- Authentic endpoint verification plus the proved upper-bound test yields an
actual exact validity dual of uniform square-root cost. -/
theorem scoreValid_hasDual (value : Fin (n+2) → S → P) (v : Lex (P×ℤ)) {C : ℝ}
    (hC : 0 ≤ C) (hcip : FiniteCIPBound C) :
    HasDual (scoreValid value v) (stockValidityCost C (n+2)) := by
  cases hd : decodePair (n+2) (ofLex v).2 with
  | none =>
      exact (hasDual_const (f:=scoreValid value v) (fun x y => by simp [scoreValid,hd])).mono
        (by unfold stockValidityCost; positivity)
  | some p =>
      have ha : HasDual (fun x : Fin (n+2) → S =>
          decide (tradeScore (fun i => value i (x i)) p = v)) 8 := by
        have hh := HasDual.combine₂ (fun a b : Lex (P×ℤ) => decide (b-a=v))
          (by norm_num) (by norm_num)
          (hasDual_ofCoord p.val.1 (perturbedValue value p.val.1))
          (hasDual_ofCoord p.val.2 (perturbedValue value p.val.2))
        have hf : (fun x : Fin (n+2) → S => decide (tradeScore (fun i => value i (x i)) p = v)) =
            (fun x => decide (perturbedValue value p.val.2 (x p.val.2) -
              perturbedValue value p.val.1 (x p.val.1) = v)) := by
          funext x
          rw [tradeScore_eq_perturbedGain]
          rfl
        rw [hf]
        convert hh using 1 <;> norm_num
      have hn := noBetter_hasDual (perturbedValue value) v hC hcip
      have hh := HasDual.combine₂ Bool.and (by norm_num) (by positivity) ha hn
      have he := hh.ofEq (g:=scoreValid value v) (by intro x; simp only [scoreValid,hd])
      apply he.mono
      unfold stockValidityCost
      push_cast
      ring_nf
      exact le_rfl

end MonoidProduct.Stock.Optimization
