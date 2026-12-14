import MonoidProduct.Tropical.LongProduct.BlockValues
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# One width step with a middle block

The states are split into an outer block, a middle block and an outer
block. The crossing from the first to the last block is a batched maximum
over the items of a tree of block products. Scalars and rows of the full
width follow from two calls of the complementary width and one crossing.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {X I σ J : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype σ] [DecidableEq σ] [Fintype J] [DecidableEq J] {read : X → I → σ}
  {H a m g e s L : ℕ} {Va Sa Sb κ δ : ℝ}

/-- Cost of one crossing for c terminal columns. -/
def crossCost (m g e s L c : ℕ) (Va Sa Sb κ δ : ℝ) : ℝ :=
  54 * s * (maskCost L s (8 * √(c : ℝ) * testCost m (g + e) (2 * Va) (2 * Sb + δ)) +
    valueCost g e (c * s) Va Sa Sb κ)

/-- The crossing from the first to the last block, for a family of columns. -/
theorem crossing3 [Nonempty J] (hrow : RowBudget I σ H a Va) (hsa : ScalarBudget I σ H a Sa)
    (hsc : ScalarBudget I σ H (a + m) Sb) (hsc' : ScalarBudget I σ H (m + a) Sb)
    (hV : 0 ≤ Va) (hSa : 0 ≤ Sa) (hS : 0 ≤ Sb) (hκ0 : 0 ≤ κ) (hδ : 0 < δ)
    (hi : Function.Injective read) (hh : g + e ≤ H)
    {W : X → Slot (g + e) → UTrop (a + m + a)} (hw : LocalTree read W)
    (hκ : ∀ i : Slot e, HasDualOn read (fun x => LR (blockProd g e (W x) i)) κ)
    (hL : Fintype.card (Item m e) ≤ 2 ^ L) (hs : 0 < s)
    (hsize : 16 * (Fintype.card (Item m e) + s * Fintype.card J) ≤ 2 ^ s)
    (y : Fin a → Trop) (v : J → Fin a → Trop) :
    HasDualOn read (fun x j => scalar y (LR (node (g + e) (W x))) (v j))
      (crossCost m g e s L (Fintype.card J) Va Sa Sb κ δ) := by
  have hd := duration_pos (g + e)
  have ha : 0 ≤ 8 * √(Fintype.card J : ℝ) * testCost m (g + e) (2 * Va) (2 * Sb + δ) := by
    unfold testCost; positivity
  have hb : 0 ≤ valueCost g e (Fintype.card J * s) Va Sa Sb κ := by
    unfold valueCost prefixCost3
    have := le_min (Nat.cast_nonneg (α := ℝ) (Fintype.card J * s))
      (show (0 : ℝ) ≤ 2 ^ e by positivity)
    positivity
  have h := batched_maxima hi hL hs hsize ha hb
    (item_masks hrow hsc hsc' hV hS hδ hi hh hw y v)
    (item_values hrow hsa hsc hsc' hV hSa hS hκ0 hi hh hw hκ y v s)
  unfold crossCost
  apply h.ofEq
  intro x
  funext j
  change univ.sup (itemScore e y (v j) (blockProd g e (W x))) = _
  rw [items_max, node_blocks]

/-- A scalar of the full width from two scalars of the complementary width
and one crossing. -/
theorem scalar_step3 (hrow : RowBudget I σ H a Va) (hsa : ScalarBudget I σ H a Sa)
    (hsc : ScalarBudget I σ H (a + m) Sb) (hsc' : ScalarBudget I σ H (m + a) Sb)
    (hV : 0 ≤ Va) (hSa : 0 ≤ Sa) (hS : 0 ≤ Sb) (hκ0 : 0 ≤ κ) (hδ : 0 < δ)
    (hi : Function.Injective read) (hh : g + e ≤ H)
    {W : X → Slot (g + e) → UTrop (a + m + a)} (hw : LocalTree read W)
    (hκ : ∀ i : Slot e, HasDualOn read (fun x => LR (blockProd g e (W x) i)) κ)
    (hL : Fintype.card (Item m e) ≤ 2 ^ L) (hs : 0 < s)
    (hsize : 16 * (Fintype.card (Item m e) + s * 1) ≤ 2 ^ s)
    (u v : Fin (a + m + a) → Trop) :
    HasDualOn read (fun x => scalar u (node (g + e) (W x)).val v)
      (3 * (duration (g + e) * Sb + duration (g + e) * Sb +
        crossCost m g e s L 1 Va Sa Sb κ δ)) := by
  have hd := duration_pos (g + e)
  have h₁ := block_budget hsc hi hh hw (LMh a m) (fun i => u (i.castAdd a))
    (fun i => v (i.castAdd a))
  have h₂ := block_budget hsc' hi hh hw (MRh a m) (fun i => u (iMR a i)) (fun i => v (iMR a i))
  have h₃ := crossing3 (J := Unit) hrow hsa hsc hsc' hV hSa hS hκ0 hδ hi hh hw hκ hL hs
    (by simpa using hsize) (fun i => u (iL m i)) (fun _ j => v (iR m j))
  rw [Fintype.card_unit] at h₃
  have hc : 0 ≤ crossCost m g e s L 1 Va Sa Sb κ δ := by
    unfold crossCost maskCost testCost valueCost prefixCost3
    have := le_min (Nat.cast_nonneg (α := ℝ) (1 * s)) (show (0 : ℝ) ≤ 2 ^ e by positivity)
    positivity
  refine output_dual hi (by positivity) (joint_dual (joint_dual h₁ h₂) h₃) ?_
  intro x x' he
  rw [scalar3, scalar3 u v (node (g + e) (W x'))]
  exact congrArg (fun z : (Trop × Trop) × (Unit → Trop) => (z.1.1 ⊔ z.1.2) ⊔ z.2 ()) he

/-- A row of the full width from two rows of the complementary width and
one crossing into every state of the last block. -/
theorem row_step3 (ha : 0 < a) (hrow : RowBudget I σ H a Va) (hsa : ScalarBudget I σ H a Sa)
    (hsc : ScalarBudget I σ H (a + m) Sb) (hsc' : ScalarBudget I σ H (m + a) Sb)
    {Vb : ℝ} (hrb : RowBudget I σ H (a + m) Vb) (hrb' : RowBudget I σ H (m + a) Vb)
    (hVb : 0 ≤ Vb)
    (hV : 0 ≤ Va) (hSa : 0 ≤ Sa) (hS : 0 ≤ Sb) (hκ0 : 0 ≤ κ) (hδ : 0 < δ)
    (hi : Function.Injective read) (hh : g + e ≤ H)
    {W : X → Slot (g + e) → UTrop (a + m + a)} (hw : LocalTree read W)
    (hκ : ∀ i : Slot e, HasDualOn read (fun x => LR (blockProd g e (W x) i)) κ)
    (hL : Fintype.card (Item m e) ≤ 2 ^ L) (hs : 0 < s)
    (hsize : 16 * (Fintype.card (Item m e) + s * a) ≤ 2 ^ s)
    (u : Fin (a + m + a) → Trop) :
    HasDualOn read (fun x => advance u (node (g + e) (W x)))
      (3 * (duration (g + e) * Vb + duration (g + e) * Vb +
        crossCost m g e s L a Va Sa Sb κ δ)) := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have hd := duration_pos (g + e)
  have h₁ := row_block hrb hi hh hw (LMh a m) (fun i => u (i.castAdd a))
  have h₂ := row_block hrb' hi hh hw (MRh a m) (fun i => u (iMR a i))
  have h₃ := crossing3 (J := Fin a) hrow hsa hsc hsc' hV hSa hS hκ0 hδ hi hh hw hκ hL hs
    (by simpa using hsize) (fun i => u (iL m i)) point
  rw [Fintype.card_fin] at h₃
  have hc : 0 ≤ crossCost m g e s L a Va Sa Sb κ δ := by
    unfold crossCost maskCost testCost valueCost prefixCost3
    have := le_min (Nat.cast_nonneg (α := ℝ) (a * s)) (show (0 : ℝ) ≤ 2 ^ e by positivity)
    positivity
  refine output_dual hi (by positivity) (joint_dual (joint_dual h₁ h₂) h₃) ?_
  intro x x' he
  simp only [Prod.mk.injEq] at he
  funext j
  refine Fin.addCases (fun z => ?_) (fun z => ?_) j
  · rw [advance_LM, advance_LM, he.1.1]
  · change advance u _ (iR m z) = advance u _ (iR m z)
    rw [advance_R, advance_R, he.1.2, congrFun he.2 z]

/-! ## The cost of one block matrix -/

lemma sub_local {k : ℕ} {W : X → Slot (g + e) → UTrop k} (hw : LocalTree read W) (i : Slot e) :
    LocalTree read (h := g) (fun x => sub g e (W x) i) := by
  induction e with
  | zero => exact hw
  | succ e ih =>
    rcases i with i | i
    · exact ih (W := fun x j => W x (Sum.inl j)) (fun j => hw (.inl j)) i
    · exact ih (W := fun x j => W x (Sum.inr j)) (fun j => hw (.inr j)) i

/-- A block that is a single letter is read by one query. -/
lemma block_letter (hi : Function.Injective read)
    {W : X → Slot (0 + e) → UTrop (a + m + a)} (hw : LocalTree read W) (i : Slot e) :
    HasDualOn read (fun x => LR (blockProd 0 e (W x) i)) 3 := by
  obtain ⟨j, he⟩ := sub_local hw i ()
  rw [show (3 : ℝ) = 3 * 1 by ring]
  refine output_dual hi zero_le_one (query_letter read j) ?_
  intro x x' h
  exact congrArg (fun M : UTrop (a + m + a) => LR M) (he x x' h)

private lemma entry_scalar {k : ℕ} (A : Fin k → Fin k → Trop) (i j : Fin k) :
    scalar (point i) A (point j) = A i j := by
  rw [point_scalar, singleton_sup i _ (by intro l hl; simp [point, hl])]
  simp [point]

/-- A block of positive height is read entry by entry at the cost of the
full width at the lower height. -/
lemma block_entries {G : ℕ} {Fw : ℝ} (hfull : ScalarBudget I σ G (a + m + a) Fw)
    (ha : 0 < a) (hi : Function.Injective read) (hg : g ≤ G)
    {W : X → Slot (g + e) → UTrop (a + m + a)} (hw : LocalTree read W) (i : Slot e) :
    HasDualOn read (fun x => LR (blockProd g e (W x) i))
      (a * (a * (duration g * Fw))) := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have h := collect (fun x (r : Fin a) (c : Fin a) => LR (blockProd g e (W x) i) r c)
    (fun r => collect (fun x (c : Fin a) => LR (blockProd g e (W x) i) r c) (fun c => by
      apply (hfull hi hg _ (sub_local hw i) (point (iL m r)) (point (iR m c))).ofEq
      intro x
      rw [entry_scalar]
      rfl))
  simpa using h

/-! ## Arithmetic of one crossing -/

/-- The polylogarithmic factor of a crossing. -/
def polyFactor (s L e : ℝ) : ℝ := 54 * s * (64 * (s * L + 1) ^ 2 + 3 * e * s + 9 * s)

lemma cross_bound {w c : ℕ} {Fa Fb ρ : ℝ} (ha : a ≤ w) (hm : m ≤ w) (hw : 1 ≤ w)
    (hh : g + e ≤ H) (hH : 1 ≤ H) (hs : 1 ≤ s) (hFa : 0 ≤ Fa) (hFb : 0 ≤ Fb)
    (hρ : 0 ≤ ρ) (h1 : √(c : ℝ) ≤ ρ) (h2 : (c : ℝ) ≤ ρ * √(w : ℝ))
    (h3 : √(c : ℝ) * √(a : ℝ) ≤ ρ * √(w : ℝ)) :
    crossCost m g e s L c (√(a : ℝ) * Fa) Fa Fb κ (1 / (√(w : ℝ) * √(H : ℝ))) ≤
      ρ * duration (g + e) * (1 + (√(w : ℝ) * H * Fa + √(w : ℝ) * √(H : ℝ) * Fb)) *
        polyFactor s L e + 162 * s * (min ((c * s : ℕ) : ℝ) (2 ^ e) * κ) := by
  set D := duration (g + e) with hDdef
  set A := √(w : ℝ) * H * Fa + √(w : ℝ) * √(H : ℝ) * Fb with hA
  have hD : 0 < D := duration_pos _
  have hwr : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsw : 1 ≤ √(w : ℝ) := one_le_sqrt.mpr hwr
  have hsH : 1 ≤ √(H : ℝ) := one_le_sqrt.mpr hHr
  have hhr : ((g + e : ℕ) : ℝ) ≤ H := by exact_mod_cast hh
  have hA0 : 0 ≤ A := by positivity
  have hFaA : √(w : ℝ) * Fa ≤ A := by
    have : 0 ≤ √(w : ℝ) * Fa * ((H : ℝ) - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hHr)
    have : 0 ≤ √(w : ℝ) * √(H : ℝ) * Fb := by positivity
    rw [hA]; nlinarith
  have hFbA : √(w : ℝ) * Fb ≤ A := by
    have : 0 ≤ √(w : ℝ) * Fb * (√(H : ℝ) - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hsH)
    have : 0 ≤ √(w : ℝ) * H * Fa := by positivity
    rw [hA]; nlinarith
  have hsa : √(a : ℝ) ≤ √(w : ℝ) := sqrt_le_sqrt (by exact_mod_cast ha)
  have hTC : testCost m (g + e) (2 * (√(a : ℝ) * Fa)) (2 * Fb + 1 / (√(w : ℝ) * √(H : ℝ))) ≤
      D * (2 + 2 * A) := by
    unfold testCost
    change D * _ ≤ _
    refine mul_le_mul_of_nonneg_left ?_ hD.le
    have ta : ((g + e : ℕ) : ℝ) * (2 * (√(a : ℝ) * Fa)) ≤ 2 * (√(w : ℝ) * H * Fa) := by
      have := mul_le_mul hhr hsa (sqrt_nonneg _) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right this hFa]
    have tb : √((m : ℝ) * ((g + e : ℕ) : ℝ)) ≤ √(w : ℝ) * √(H : ℝ) := by
      rw [← sqrt_mul (by positivity)]
      exact sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hm) hhr (by positivity) (by positivity))
    have hpos : 0 < √(w : ℝ) * √(H : ℝ) := by positivity
    have tc : √((m : ℝ) * ((g + e : ℕ) : ℝ)) * (1 / (√(w : ℝ) * √(H : ℝ))) ≤ 1 := by
      calc _ ≤ √(w : ℝ) * √(H : ℝ) * (1 / (√(w : ℝ) * √(H : ℝ))) :=
            mul_le_mul_of_nonneg_right tb (by positivity)
        _ = 1 := mul_one_div_cancel hpos.ne'
    have td := mul_le_mul_of_nonneg_right tb (show 0 ≤ 2 * Fb by positivity)
    rw [hA]
    nlinarith
  have hM : √(c : ℝ) * testCost m (g + e) (2 * (√(a : ℝ) * Fa))
      (2 * Fb + 1 / (√(w : ℝ) * √(H : ℝ))) ≤ ρ * (D * (2 + 2 * A)) :=
    mul_le_mul h1 hTC (by unfold testCost; positivity) hρ
  have hn : ((c * s : ℕ) : ℝ) = c * s := by push_cast; ring
  have hss : √(s : ℝ) ≤ s := by
    rw [sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  have q1 : √(c : ℝ) * √(a : ℝ) * Fa ≤ ρ * A :=
    (mul_le_mul_of_nonneg_right h3 hFa).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hFaA hρ)
  have q2 : (c : ℝ) * Fb ≤ ρ * A :=
    (mul_le_mul_of_nonneg_right h2 hFb).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hFbA hρ)
  have q3 : (c : ℝ) * Fa ≤ ρ * A :=
    (mul_le_mul_of_nonneg_right h2 hFa).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hFaA hρ)
  have v1 : prefixCost3 g e (c * s) (√(a : ℝ) * Fa) ≤ e * s * D * (ρ * A) := by
    unfold prefixCost3
    rw [hn, sqrt_mul (by positivity)]
    calc (e : ℝ) * duration (g + e) * (√(c : ℝ) * √(s : ℝ)) * (√(a : ℝ) * Fa)
        = (e * D * √(s : ℝ)) * (√(c : ℝ) * √(a : ℝ) * Fa) := by ring
      _ ≤ (e * D * s) * (ρ * A) := mul_le_mul
          (mul_le_mul_of_nonneg_left hss (by positivity)) q1 (by positivity) (by positivity)
      _ = _ := by ring
  have v2 : ((c * s : ℕ) : ℝ) * (D * (2 * Fb)) ≤ 2 * s * D * (ρ * A) := by
    rw [hn]
    calc (c : ℝ) * s * (D * (2 * Fb)) = (2 * s * D) * (c * Fb) := by ring
      _ ≤ (2 * s * D) * (ρ * A) := mul_le_mul_of_nonneg_left q2 (by positivity)
  have v3 : ((c * s : ℕ) : ℝ) * (D * Fa) ≤ s * D * (ρ * A) := by
    rw [hn]
    calc (c : ℝ) * s * (D * Fa) = (s * D) * (c * Fa) := by ring
      _ ≤ (s * D) * (ρ * A) := mul_le_mul_of_nonneg_left q3 (by positivity)
  have hM' := mul_le_mul_of_nonneg_left hM (show 0 ≤ (2 * ((s : ℝ) * L + 1)) ^ 2 * 8 by positivity)
  unfold crossCost maskCost valueCost polyFactor
  change 54 * (s : ℝ) * ((2 * ((s : ℝ) * L + 1)) ^ 2 * (8 * √(c : ℝ) * testCost m (g + e)
    (2 * (√(a : ℝ) * Fa)) (2 * Fb + 1 / (√(w : ℝ) * √(H : ℝ)))) +
    3 * ((prefixCost3 g e (c * s) (√(a : ℝ) * Fa) + min ((c * s : ℕ) : ℝ) (2 ^ e) * κ +
      ((c * s : ℕ) : ℝ) * (D * (2 * Fb))) + ((c * s : ℕ) : ℝ) * (D * Fa))) ≤ _
  set K := min ((c * s : ℕ) : ℝ) (2 ^ e) * κ
  have hZ : 0 ≤ 54 * (s : ℝ) * (3 * e * s + 9 * s) * (ρ * D) := by positivity
  have hs0 : (0 : ℝ) ≤ 54 * s := by positivity
  have key : (2 * ((s : ℝ) * L + 1)) ^ 2 * (8 * √(c : ℝ) * testCost m (g + e)
      (2 * (√(a : ℝ) * Fa)) (2 * Fb + 1 / (√(w : ℝ) * √(H : ℝ)))) +
      3 * ((prefixCost3 g e (c * s) (√(a : ℝ) * Fa) + K +
        ((c * s : ℕ) : ℝ) * (D * (2 * Fb))) + ((c * s : ℕ) : ℝ) * (D * Fa)) ≤
      (2 * ((s : ℝ) * L + 1)) ^ 2 * 8 * (ρ * (D * (2 + 2 * A))) +
      3 * ((e * s * D * (ρ * A) + K + 2 * s * D * (ρ * A)) + s * D * (ρ * A)) := by
    linarith
  refine (mul_le_mul_of_nonneg_left key hs0).trans ?_
  have hid : ρ * D * (1 + A) * (54 * (s : ℝ) * (64 * ((s : ℝ) * L + 1) ^ 2 + 3 * e * s + 9 * s)) +
      162 * s * K - 54 * s * ((2 * ((s : ℝ) * L + 1)) ^ 2 * 8 * (ρ * (D * (2 + 2 * A))) +
      3 * ((e * s * D * (ρ * A) + K + 2 * s * D * (ρ * A)) + s * D * (ρ * A))) =
      54 * (s : ℝ) * (3 * e * s + 9 * s) * (ρ * D) := by ring
  linarith

/-- The geometric mean bounds the minimum. -/
private lemma min_le_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : min x y ≤ √x * √y := by
  rw [← sqrt_mul hx]
  apply le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hx hy) hx

/-- Blocks that are letters. -/
lemma letters_bound {c : ℕ} {ρ : ℝ} (hs : 1 ≤ s) (hρ : 0 ≤ ρ) (h1 : √(c : ℝ) ≤ ρ) :
    162 * (s : ℝ) * (min ((c * s : ℕ) : ℝ) (2 ^ e) * 3) ≤
      ρ * duration (0 + e) * (486 * (s : ℝ) ^ 2) := by
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hss : √(s : ℝ) ≤ s := by
    rw [sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  have hd : duration (0 + e) = √((2 : ℝ) ^ e) := by unfold duration; rw [Nat.zero_add]
  have h := min_le_sqrt (Nat.cast_nonneg (α := ℝ) (c * s)) (show (0 : ℝ) ≤ 2 ^ e by positivity)
  have hc : √((c * s : ℕ) : ℝ) ≤ ρ * s := by
    push_cast
    rw [sqrt_mul (by positivity)]
    exact mul_le_mul h1 hss (sqrt_nonneg _) hρ
  have h' := h.trans (mul_le_mul_of_nonneg_right hc (sqrt_nonneg _))
  rw [hd]
  have := mul_le_mul_of_nonneg_left h' (show (0 : ℝ) ≤ 486 * s by positivity)
  nlinarith

/-! ## The parameters of the step -/

/-- Rounded logarithm of the width. -/
def lam (w : ℕ) : ℕ := Nat.clog 2 w
/-- Exposure depth. -/
def expo (w : ℕ) : ℕ := 8 * lam w + 60
/-- Number of rounds of the batching. -/
def roundsOf (w : ℕ) : ℕ := 9 * lam w + 65
/-- Number of bits of an item. -/
def itemBits (w : ℕ) : ℕ := 9 * lam w + 60

private lemma two_mul_le_pow (n : ℕ) : 2 * (n + 1) ≤ 2 ^ (n + 1) := by
  have := Nat.lt_two_pow_self (n := n)
  rw [pow_succ]; omega

lemma items_fit {w : ℕ} (hm : m + 1 ≤ w) (he : e ≤ expo w) :
    Fintype.card (Item m e) ≤ 2 ^ itemBits w := by
  have hw : w ≤ 2 ^ lam w := Nat.le_pow_clog (by norm_num) w
  calc Fintype.card (Item m e) ≤ 2 ^ e * (m + 1) := card_item m e
    _ ≤ 2 ^ expo w * 2 ^ lam w :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) he) (hm.trans hw)
    _ = 2 ^ itemBits w := by rw [← pow_add]; unfold itemBits expo; congr 1; ring

lemma rounds_fit {w c : ℕ} (hm : m + 1 ≤ w) (he : e ≤ expo w) (hc : c ≤ w) :
    16 * (Fintype.card (Item m e) + roundsOf w * c) ≤ 2 ^ roundsOf w := by
  have hw : w ≤ 2 ^ lam w := Nat.le_pow_clog (by norm_num) w
  have h1 := items_fit hm he
  have h2 : roundsOf w ≤ 2 ^ expo w := by
    have : 2 * (8 * lam w + 60) ≤ 2 ^ (8 * lam w + 60) := two_mul_le_pow (8 * lam w + 59)
    unfold roundsOf expo; omega
  have h3 : roundsOf w * c ≤ 2 ^ itemBits w := by
    calc roundsOf w * c ≤ 2 ^ expo w * 2 ^ lam w := Nat.mul_le_mul h2 (hc.trans hw)
      _ = 2 ^ itemBits w := by rw [← pow_add]; unfold itemBits expo; congr 1; ring
  have h4 : 2 ^ roundsOf w = 32 * 2 ^ itemBits w := by
    unfold roundsOf itemBits
    rw [show 9 * lam w + 65 = 9 * lam w + 60 + 5 by ring, pow_add]; ring
  omega

private lemma rounds_sq (l : ℕ) : 1944 * (9 * l + 65) ^ 2 ≤ 2 ^ (l + 30) := by
  have h : (9 * l + 65) ^ 2 ≤ 2 ^ (l + 19) := by
    induction l with
    | zero => norm_num
    | succ l ih =>
      rw [show l + 1 + 19 = l + 19 + 1 by ring, pow_succ 2 (l + 19)]
      have : (9 * (l + 1) + 65) ^ 2 ≤ 2 * (9 * l + 65) ^ 2 := by
        ring_nf
        nlinarith [Nat.zero_le (l ^ 2), Nat.zero_le l]
      omega
  calc 1944 * (9 * l + 65) ^ 2 ≤ 2 ^ 11 * 2 ^ (l + 19) := Nat.mul_le_mul (by norm_num) h
    _ = 2 ^ (l + 30) := by rw [← pow_add]; congr 1; ring

/-- Blocks of positive height: their cost is absorbed by the exposure depth. -/
lemma entries_bound {w c : ℕ} {ρ Fw : ℝ} (ha : a ≤ w) (hρ : 0 ≤ ρ) (hFw : 0 ≤ Fw)
    (h2 : (c : ℝ) ≤ ρ * √(w : ℝ)) :
    162 * (roundsOf w : ℝ) * (min ((c * roundsOf w : ℕ) : ℝ) (2 ^ expo w) *
      (a * (a * (duration g * Fw)))) ≤ ρ * duration (g + expo w) * (Fw / 12) := by
  have hw : (w : ℝ) ≤ 2 ^ lam w := by exact_mod_cast Nat.le_pow_clog (by norm_num) w
  have har : (a : ℝ) ≤ 2 ^ lam w := le_trans (by exact_mod_cast ha) hw
  have hsw : √(w : ℝ) ≤ 2 ^ lam w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp
    · have h1 : (1 : ℝ) ≤ w := by exact_mod_cast hpos
      exact le_trans (by rw [sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩) hw
  have hd : duration (g + expo w) = duration g * 2 ^ (4 * lam w + 30) := by
    unfold duration
    rw [pow_add, sqrt_mul (by positivity)]
    congr 1
    rw [show expo w = (4 * lam w + 30) * 2 by unfold expo; ring, pow_mul]
    exact sqrt_sq (by positivity)
  have hs : (1944 : ℝ) * (roundsOf w : ℝ) ^ 2 ≤ 2 ^ (lam w + 30) := by
    have := rounds_sq (lam w)
    unfold roundsOf
    exact_mod_cast this
  have hg := duration_pos g
  have hmin : min ((c * roundsOf w : ℕ) : ℝ) (2 ^ expo w) ≤ ρ * √(w : ℝ) * roundsOf w := by
    refine (min_le_left _ _).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hprod : √(w : ℝ) * (a * a) ≤ (2 : ℝ) ^ lam w * (2 ^ lam w * 2 ^ lam w) :=
    mul_le_mul hsw (mul_le_mul har har (by positivity) (by positivity)) (by positivity)
      (by positivity)
  have hpow : (2 : ℝ) ^ (4 * lam w + 30) =
      2 ^ (lam w + 30) * (2 ^ lam w * (2 ^ lam w * 2 ^ lam w)) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  rw [hd, hpow]
  have e1 := mul_le_mul_of_nonneg_right hmin
    (show 0 ≤ (a : ℝ) * (a * (duration g * Fw)) by positivity)
  have e2 := mul_le_mul_of_nonneg_left e1 (show (0 : ℝ) ≤ 162 * roundsOf w by positivity)
  have e3 := mul_le_mul hs hprod (by positivity) (by positivity)
  have e4 := mul_le_mul_of_nonneg_left e3 (show 0 ≤ ρ * duration g * Fw / 12 / 162 by positivity)
  nlinarith

end MonoidProduct.Tropical.LongProduct
