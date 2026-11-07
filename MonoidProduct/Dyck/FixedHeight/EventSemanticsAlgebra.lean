import MonoidProduct.Dyck.FixedHeight.Algebra
import MonoidProduct.Dyck.M2.AlgebraWalk
import MonoidProduct.Dyck.M2.ResetGeometry

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Algebraic midpoint reduction for level-two physical event semantics

The midpoint transformation retains a sign exactly at an equal-sign junction.
The transition identities below are checked in the finite normal-form monoids,
not assumed as a semantic correspondence for the recursive event hierarchy.
-/
namespace MonoidProduct.FixedHeight

/-- The displacement correction between the first and last edge midpoints. -/
def endpointShift (first last : Bool) : ℤ :=
  if first = last then if first then -1 else 1 else 0

/-- Lift midpoint-counter states to the original counter, retaining endpoint signs. -/
def midpointLift {k : ℕ} (first last : Bool) : DyckNF k → DyckNF (k + 1)
  | .zero => .zero
  | .live t => .live ⟨t.a + (if first then 1 else 0),
      t.b + (if first then 0 else 1), t.e + endpointShift first last,
      by have := t.budget; cases first <;> simp <;> omega,
      by have := t.lower; cases first <;> cases last <;> simp [endpointShift] <;> omega,
      by have := t.upper; cases first <;> cases last <;> simp [endpointShift] <;> omega⟩

/-- Midpoint lifting preserves and reflects zero exactly. -/
@[simp] theorem midpointLift_eq_zero {k : ℕ} (first last : Bool) (p : DyckNF k) :
    midpointLift first last p = DyckNF.zero ↔ p = DyckNF.zero := by
  cases p <;> simp [midpointLift]

set_option maxRecDepth 10000 in
/-- The first physical edge is the lift of the empty midpoint walk. -/
theorem midpointLift_start (k : Fin 2) (b : Bool) :
    midpointLift (k := k.val) b b 1 = dyckLetter (k.val + 1) b := by
  fin_cases k <;> cases b <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks both finite normal-form transition tables.
/-- Appending an opposite sign leaves the midpoint fixed; an equal sign moves
it by that sign. This is the exact finite transition identity at heights one and two. -/
theorem midpointLift_step (k : Fin 2) : ∀ (p : DyckNF k.val) (first last b : Bool),
    midpointLift first last p * dyckLetter (k.val + 1) b =
      midpointLift first b (p * (if last = b then dyckLetter k.val b else 1)) := by
  fin_cases k <;> decide

/-- Retained signs after the current first edge, one for each equal junction. -/
def junctionTail : Bool → List Bool → List Bool
  | _, [] => []
  | a, b :: xs => if a = b then b :: junctionTail b xs else junctionTail b xs

/-- The sign word of equal-sign junctions, without any ordinal query interpretation. -/
def junctions : List Bool → List Bool
  | [] => []
  | a :: xs => junctionTail a xs

/-- The last sign of a nonempty sign word. -/
def lastSign : Bool → List Bool → Bool
  | a, [] => a
  | _, b :: xs => lastSign b xs

/-- Exact product of a sign list at a specified height. -/
def signProduct (k : ℕ) (xs : List Bool) : DyckNF k := (xs.map (dyckLetter k)).prod

/-- The empty sign word has identity product at every height. -/
@[simp] theorem signProduct_nil (k : ℕ) : signProduct k [] = 1 := rfl

/-- Product evaluation respects the first physical sign. -/
@[simp] theorem signProduct_cons (k : ℕ) (a : Bool) (xs : List Bool) :
    signProduct k (a :: xs) = dyckLetter k a * signProduct k xs := rfl

private theorem midpointLift_tail (k : Fin 2) (first a : Bool) (p : DyckNF k.val)
    (xs : List Bool) :
    midpointLift first a p * signProduct (k.val + 1) xs =
      midpointLift first (lastSign a xs) (p * signProduct k.val (junctionTail a xs)) := by
  induction xs generalizing a p with
  | nil => simp [signProduct, junctionTail, lastSign]
  | cons b xs ih =>
    simp only [signProduct_cons, ← mul_assoc]
    rw [midpointLift_step, ih]
    cases hab : (a == b) with
    | false =>
      have hne : a ≠ b := by simpa using hab
      simp only [junctionTail, hne, ite_false, mul_one, lastSign]
    | true =>
      have he : a = b := by simpa using hab
      simp only [junctionTail, he, ite_true, signProduct, List.map_cons,
        List.prod_cons, lastSign, mul_assoc]

/-- Exact midpoint reduction of a nonempty sign word. -/
theorem signProduct_eq_midpointLift (k : Fin 2) (a : Bool) (xs : List Bool) :
    signProduct (k.val + 1) (a :: xs) =
      midpointLift a (lastSign a xs) (signProduct k.val (junctions (a :: xs))) := by
  have h := midpointLift_tail k a a 1 xs
  simpa only [midpointLift_start, signProduct, List.map_cons, List.prod_cons,
    junctions, one_mul] using h

/-- The zero-height counter is killed by exactly the nonempty sign words. -/
theorem signProduct_zero_height (xs : List Bool) :
    signProduct 0 xs = DyckNF.zero ↔ xs ≠ [] := by
  cases xs with
  | nil => simp [signProduct, DyckNF.one_def]
  | cons a xs => cases a <;> simp [signProduct, dyckLetter]

/-- A nonempty physical sign word is zero at the next height precisely when
its equal-junction derivative is zero at the previous height. -/
theorem signProduct_zero_iff_junctions (k : Fin 2) (xs : List Bool) :
    signProduct (k.val + 1) xs = DyckNF.zero ↔
      signProduct k.val (junctions xs) = DyckNF.zero := by
  cases xs with
  | nil => simp [signProduct, junctions, DyckNF.one_def]
  | cons a xs => rw [signProduct_eq_midpointLift, midpointLift_eq_zero]

/-- Height-two zero is exactly nonemptiness of the twice-derived sign list. -/
theorem signProduct_two_zero_iff (xs : List Bool) :
    signProduct 2 xs = DyckNF.zero ↔ junctions (junctions xs) ≠ [] := by
  rw [show (2 : ℕ) = (⟨1, by omega⟩ : Fin 2).val + 1 from rfl,
    signProduct_zero_iff_junctions]
  change signProduct 1 (junctions xs) = DyckNF.zero ↔ _
  rw [show (1 : ℕ) = (⟨0, by omega⟩ : Fin 2).val + 1 from rfl,
    signProduct_zero_iff_junctions, signProduct_zero_height]

/-- Physical interval product at an arbitrary height, retaining identity coordinates. -/
def physicalProduct (k : ℕ) (x : ℕ → LazyLetter) (J : M2.Window) : DyckNF k :=
  ((List.range' J.lo J.length).map fun i => lazyLetter k (x i)).prod

/-- Height two uses exactly the established physical M₂ interval product. -/
theorem physicalProduct_two (x : ℕ → LazyLetter) (J : M2.Window) :
    physicalProduct 2 x J = M2.windowProduct x J := rfl

/-- Cut a physical product at a known boundary, without deleting input positions. -/
theorem physicalProduct_cut (k : ℕ) (x : ℕ → LazyLetter) (J : M2.Window) (c : ℕ)
    (hlo : J.lo ≤ c) (hhi : c ≤ J.hi) :
    physicalProduct k x J = physicalProduct k x ⟨J.lo, c⟩ *
      physicalProduct k x ⟨c, J.hi⟩ := by
  unfold physicalProduct M2.Window.length
  have hlen : J.hi - J.lo = (c - J.lo) + (J.hi - c) := by omega
  have hstart : J.lo + (c - J.lo) = c := by omega
  rw [hlen, ← List.range'_append_1, hstart, List.map_append, List.prod_append]

/-- One physical position contributes exactly its original lazy letter. -/
theorem physicalProduct_singleton (k : ℕ) (x : ℕ → LazyLetter) (i : ℕ) :
    physicalProduct k x ⟨i, i + 1⟩ = lazyLetter k (x i) := by
  simp [physicalProduct, M2.Window.length, List.range'_succ]

/-- An empty or reversed half-open interval has identity product. -/
theorem physicalProduct_empty (k : ℕ) (x : ℕ → LazyLetter) (J : M2.Window)
    (h : J.hi ≤ J.lo) : physicalProduct k x J = 1 := by
  simp [physicalProduct, M2.Window.length, Nat.sub_eq_zero_of_le h]

/-- The M₃-to-M₂ peel acts on each original physical lazy letter. -/
theorem peel_lazyLetter_three : ∀ a : LazyLetter,
    peel (lazyLetter 3 a) = lazyLetter 2 a := by decide

/-- The lower-height product is exactly the peel of the higher-height product. -/
theorem peel_physicalProduct_three (x : ℕ → LazyLetter) (J : M2.Window) :
    peel (physicalProduct 3 x J) = physicalProduct 2 x J := by
  change peelHom 2 _ = _
  rw [physicalProduct, map_list_prod, List.map_map]
  simp only [Function.comp_def, peelHom, MonoidHom.coe_mk, OneHom.coe_mk,
    peel_lazyLetter_three, physicalProduct]

/-- Input forced by a signed range-three hull. -/
def hullInputThree (b : Bool) : Fin 4 := if b then 3 else 0

/-- Output forced by a signed range-three hull. -/
def hullOutputThree (b : Bool) : Fin 4 := if b then 0 else 3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks all 31 possible interior products and all endpoint letters.
/-- Endpoint-minimal M₂ zero factors have equal active endpoint signs and the
exact corresponding rank-one M₃ product. -/
theorem minimalZero_factor : ∀ (a b : LazyLetter) (p : DyckNF 3),
    lazyLetter 2 a * peel p * lazyLetter 2 b = DyckNF.zero →
    lazyLetter 2 a * peel p ≠ DyckNF.zero →
    peel p * lazyLetter 2 b ≠ DyckNF.zero →
    ∃ s : Bool, a = some s ∧ b = some s ∧
      lazyLetter 3 a * p * lazyLetter 3 b = singleton (hullInputThree s) (hullOutputThree s) := by
  decide

/-- A single physical lazy letter cannot vanish in the height-two counter. -/
theorem lazyLetter_two_ne_zero : ∀ a : LazyLetter, lazyLetter 2 a ≠ DyckNF.zero := by decide

/-- Lift a surviving M₂ normal form unchanged into the M₃ counter. -/
def liftTwo : DyckNF 2 → DyckNF 3
  | .zero => .zero
  | .live t => .live ⟨t.a, t.b, t.e, by have := t.budget; omega, t.lower, t.upper⟩

set_option maxRecDepth 10000 in
/-- A surviving lower-height product uniquely determines the higher-height product. -/
theorem liftTwo_peel : ∀ p : DyckNF 3, peel p ≠ DyckNF.zero → liftTwo (peel p) = p := by
  decide

/-- Event-free physical pieces can be reconstructed with only their M₂ product. -/
theorem physicalProduct_three_of_two_ne_zero (x : ℕ → LazyLetter) (J : M2.Window)
    (h : physicalProduct 2 x J ≠ DyckNF.zero) :
    physicalProduct 3 x J = liftTwo (physicalProduct 2 x J) := by
  rw [← peel_physicalProduct_three] at h ⊢
  exact (liftTwo_peel _ h).symm

/-- The three endpoint-minimality products certify a signed physical rank-one hull. -/
theorem physical_minimalZero_singleton (x : ℕ → LazyLetter) (i j : ℕ) (hij : i ≤ j)
    (hz : physicalProduct 2 x ⟨i, j + 1⟩ = DyckNF.zero)
    (hl : physicalProduct 2 x ⟨i + 1, j + 1⟩ ≠ DyckNF.zero)
    (hr : physicalProduct 2 x ⟨i, j⟩ ≠ DyckNF.zero) :
    ∃ b : Bool, x i = some b ∧ x j = some b ∧
      physicalProduct 3 x ⟨i, j + 1⟩ = singleton (hullInputThree b) (hullOutputThree b) := by
  have hij' : i < j := by
    rcases lt_or_eq_of_le hij with h | rfl
    · exact h
    · rw [physicalProduct_singleton] at hz
      exact False.elim (lazyLetter_two_ne_zero _ hz)
  have whole (k : ℕ) : physicalProduct k x ⟨i, j + 1⟩ =
      lazyLetter k (x i) * physicalProduct k x ⟨i + 1, j⟩ * lazyLetter k (x j) := by
    rw [physicalProduct_cut k x ⟨i, j + 1⟩ (i + 1) (by simp) (by dsimp; omega),
      physicalProduct_singleton,
      physicalProduct_cut k x ⟨i + 1, j + 1⟩ j (by dsimp; omega) (by simp),
      physicalProduct_singleton, mul_assoc]
  have left : physicalProduct 2 x ⟨i + 1, j + 1⟩ =
      physicalProduct 2 x ⟨i + 1, j⟩ * lazyLetter 2 (x j) := by
    rw [physicalProduct_cut 2 x ⟨i + 1, j + 1⟩ j (by dsimp; omega) (by simp),
      physicalProduct_singleton]
  have right : physicalProduct 2 x ⟨i, j⟩ =
      lazyLetter 2 (x i) * physicalProduct 2 x ⟨i + 1, j⟩ := by
    rw [physicalProduct_cut 2 x ⟨i, j⟩ (i + 1) (by simp) (by dsimp; omega),
      physicalProduct_singleton]
  rw [whole, ← peel_physicalProduct_three] at hz
  rw [left, ← peel_physicalProduct_three] at hl
  rw [right, ← peel_physicalProduct_three] at hr
  obtain ⟨b, hi, hj, hp⟩ := minimalZero_factor (x i) (x j)
    (physicalProduct 3 x ⟨i + 1, j⟩) hz hr hl
  exact ⟨b, hi, hj, (whole 3).trans hp⟩

end MonoidProduct.FixedHeight
