import MonoidProduct.Dyck.M2.ResetWitnessEndpoints

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 10

/-!
# A geometric-cost dyadic witness transcript

A node keeps both child detection bits and the two active boundary records.
Only one child transcript is computed: left if the left child is positive,
right otherwise. All descriptors are retained, so adaptive dual composition
adds costs without a factor-two loss at each recursive level.
-/

namespace MonoidProduct.M2
open QuantumQueryComplexity

/-- A physical slice with known idle padding outside the finite source word. -/
def witnessSlice {n : ℕ} (lo L : ℕ) (x : Fin n → LazyLetter) : Fin L → LazyLetter :=
  fun i => extendWord x (lo + i.val)

/-- Either a known idle symbol or one physical query. -/
theorem witnessSlice_coord_hasDual (n lo L : ℕ) (i : Fin L) :
    HasDual (fun x : Fin n → LazyLetter => witnessSlice lo L x i) 2 := by
  unfold witnessSlice
  by_cases hi : lo + i.val < n
  · simp only [extendWord, dite_eq_left hi]
    exact hasDual_ofCoord (⟨lo + i.val, hi⟩ : Fin n) id
  · simp only [extendWord, dite_eq_right hi]
    exact (hasDual_const (fun _ _ => rfl)).mono (by norm_num)

/-- Adapt any local slice dual to the original physical source coordinates. -/
theorem witnessSlice_hasDual {O : Type} [DecidableEq O] (n lo L : ℕ)
    {f : (Fin L → LazyLetter) → O} {c : ℝ} (h : HasDual f c) :
    HasDual (fun x : Fin n → LazyLetter => f (witnessSlice lo L x)) (2 * c) := by
  exact (h.weighted_const (c₀ := 2) (by norm_num)).composeShared
    (fun _ => by norm_num) (witnessSlice_coord_hasDual n lo L)

/-- Two reset bits and the left-last/right-first active endpoint records. -/
abbrev WitnessDescriptor (L : ℕ) :=
  (Bool × Bool) × (Option (Fin L) × LazyLetter) × (Option (Fin L) × LazyLetter)

/-- The concrete exact descriptor for two adjacent physical intervals. -/
def witnessDescriptor {n : ℕ} (lo L : ℕ) (S : Finset ℕ) (x : Fin n → LazyLetter) :
    WitnessDescriptor L :=
  ((windowResetTest ⟨lo, lo + L⟩ S (extendWord x),
    windowResetTest ⟨lo + L, lo + L + L⟩ S (extendWord x)),
    lastActiveRecord (witnessSlice lo L x),
    firstActiveRecord (witnessSlice (lo + L) L x))

/-- A uniform descriptor coefficient. -/
def witnessDescriptorConstant : ℝ := 2 * eligibleResetSqrtConstant + 40

/-- The complete descriptor has physical square-root cost. -/
theorem witnessDescriptor_hasDual (n lo L : ℕ) (hL : 0 < L) (S : Finset ℕ) :
    HasDual (witnessDescriptor (n := n) lo L S)
      (witnessDescriptorConstant * Real.sqrt (L : ℝ)) := by
  have hleft := windowReset_hasDual_sqrt n ⟨lo, lo + L⟩ S
  have hright := windowReset_hasDual_sqrt n ⟨lo + L, lo + L + L⟩ S
  have hlast := witnessSlice_hasDual n lo L (lastActiveRecord_hasDual_sqrt L hL)
  have hfirst := witnessSlice_hasDual n (lo + L) L (firstActiveRecord_hasDual_sqrt L hL)
  have h := (hleft.adaptiveCall_const hright).adaptiveCall_const
    (hlast.adaptiveCall_const hfirst)
  apply h.ofEq (g := witnessDescriptor lo L S) (fun _ => rfl) |>.mono
  simp only [Window.length, Nat.add_sub_cancel_left]
  unfold witnessDescriptorConstant
  ring_nf
  exact le_rfl

/-- All the dyadic descriptors on one adaptively selected root-to-leaf path. -/
def ResetTrace : ℕ → Type
  | 0 => Unit
  | d + 1 => WitnessDescriptor (2 ^ d) × ResetTrace d

instance resetTraceFintype : (d : ℕ) → Fintype (ResetTrace d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d + 1 => @instFintypeProd (WitnessDescriptor (2 ^ d)) (ResetTrace d)
      inferInstance (resetTraceFintype d)

instance resetTraceDecidableEq : (d : ℕ) → DecidableEq (ResetTrace d)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d + 1 => @instDecidableEqProd (WitnessDescriptor (2 ^ d)) (ResetTrace d)
      inferInstance (resetTraceDecidableEq d)

/-- The exact adaptive transcript, on the original coordinate oracle. -/
def resetTrace {n : ℕ} : (d : ℕ) → ℕ → Finset ℕ → (Fin n → LazyLetter) → ResetTrace d
  | 0, _, _, _ => ()
  | d + 1, lo, S, x =>
    let D := witnessDescriptor lo (2 ^ d) S x
    (D, resetTrace d (if D.1.1 then lo else lo + 2 ^ d) S x)

/-- One fixed multiple absorbs the whole geometric root-to-leaf sum. -/
def resetTraceConstant : ℝ := 4 * witnessDescriptorConstant

private theorem sqrt_pow_step (d : ℕ) :
    (5 / 4 : ℝ) * Real.sqrt ((2 ^ d : ℕ) : ℝ) ≤
      Real.sqrt ((2 ^ (d + 1) : ℕ) : ℝ) := by
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (2 ^ d))
  have ht := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (2 ^ (d + 1)))
  have he : ((2 ^ (d + 1) : ℕ) : ℝ) = 2 * ((2 ^ d : ℕ) : ℝ) := by
    push_cast
    ring
  rw [he] at ht ⊢
  nlinarith [Real.sqrt_nonneg ((2 ^ d : ℕ) : ℝ),
    Real.sqrt_nonneg (2 * ((2 ^ d : ℕ) : ℝ))]

/-- A total transcript with `O(√(2^d))` physical query dual cost.
There is no depth logarithm and no promise on reset count. -/
theorem resetTrace_hasDual (n d lo : ℕ) (S : Finset ℕ) :
    HasDual (resetTrace (n := n) d lo S)
      (resetTraceConstant * Real.sqrt ((2 ^ d : ℕ) : ℝ)) := by
  induction d generalizing lo with
  | zero =>
    exact (hasDual_const (fun _ _ => rfl)).mono
      (by
        unfold resetTraceConstant witnessDescriptorConstant eligibleResetSqrtConstant
        norm_num [Infix.infixSqrtConstant])
  | succ d ih =>
    have hd := witnessDescriptor_hasDual n lo (2 ^ d) (by positivity) S
    have ht := hd.adaptiveCall (T := fun D =>
      resetTrace (n := n) d (if D.1.1 then lo else lo + 2 ^ d) S)
      (fun D => ih _)
    apply (ht.ofEq (g := resetTrace (n := n) (d + 1) lo S) (fun _ => rfl)).mono
    have hC : 0 ≤ witnessDescriptorConstant := by
      unfold witnessDescriptorConstant eligibleResetSqrtConstant Infix.infixSqrtConstant
      norm_num
    have hs := mul_le_mul_of_nonneg_left (sqrt_pow_step d) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC)
    unfold resetTraceConstant
    nlinarith

end MonoidProduct.M2
