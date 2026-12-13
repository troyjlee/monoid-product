import MonoidProduct.Tropical.LongProduct.Packing
import MonoidProduct.Tropical.LongProduct.Recurrence
import QuantumQueryComplexity.Quantum.UniformHasDual
import QuantumQueryComplexity.Adaptive
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# From row certificates to a numerical query bound

Outputs are unrestricted real weights with a bottom value. Only the
range on the input promise has to be finite. The factor for requesting
all rows and the uniform extraction constant are absorbed explicitly.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {k n : ℕ} {B t : ℝ} {C : ℕ → ℝ}

/-- The log of the height of the padded time tree. -/
def timeLog (n : ℕ) := lg (⌈lg n⌉₊ : ℝ)

/-- The log of the padded height is nonnegative at length at least two. -/
lemma timeLog_nonneg (hn : 2 ≤ n) : 0 ≤ timeLog n :=
  logb_nonneg (by norm_num) ((lg_ge_one (by exact_mod_cast hn)).trans (Nat.le_ceil _))

/-- Simultaneous recovery of all rows, on any finite promise. -/
theorem rows_to_product {I σ X : Type} [Fintype I] [DecidableEq I] [DecidableEq σ]
    [Fintype X] [DecidableEq X] {read : X → I → σ} {f : X → UTrop k} {c : ℝ}
    (h : ∀ i : Fin k, HasDualOn read (fun x => (f x).val i) c) :
    HasDualOn read f (k * c) := by
  let z : Fin k → Trop := fun _ => ⊥
  let A := insert z (univ.image (fun p : X × Fin k => (f p.1).val p.2))
  let D (i : Fin k) (x : X) : ↥A :=
    ⟨(f x).val i, mem_insert_of_mem (mem_image.mpr ⟨(x, i), mem_univ _, rfl⟩)⟩
  have hd (i : Fin k) : HasDualOn read (D i) c :=
    (h i).ofKer (fun x y => (Subtype.ext_iff (a1 := D i x) (a2 := D i y)).symm)
  apply (hasDualOn_family D ⟨z, mem_insert_self _ _⟩ hd).ofKer
  intro x y
  change (fun i => D i x) = (fun i => D i y) ↔ f x = f y
  constructor
  · intro he
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
  · intro he
    exact funext fun i => Subtype.ext (congrArg (fun M : UTrop k => M.val i) he)

/-- Absorb the cost of k rows and the uniform quantum extraction. -/
private lemma absorb {E : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (he : 0 ≤ E) :
    uniformExtractionConstant * (1 + (k : ℝ) * (√(n : ℝ) * √(k : ℝ) * 2 ^ E)) ≤
      √(n : ℝ) * (2 : ℝ) ^ (E + 14 + 2 * lg k) := by
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hs : √(k : ℝ) ≤ k := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have he1 : 1 ≤ (2 : ℝ) ^ E := one_le_rpow (by norm_num) he
  have hm : 1 ≤ (k : ℝ) * (√(n : ℝ) * k * (2 : ℝ) ^ E) :=
    one_le_mul_of_one_le_of_one_le hk1 (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_sqrt.mpr hn1) hk1) he1)
  have hq : (k : ℝ) * (√(n : ℝ) * √(k : ℝ) * 2 ^ E) ≤
      (k : ℝ) * (√(n : ℝ) * k * 2 ^ E) := by gcongr
  rw [show 2 * lg k = lg k + lg k by ring, rpow_add (by norm_num : (0 : ℝ) < 2),
    rpow_add (by norm_num : (0 : ℝ) < 2), rpow_add (by norm_num : (0 : ℝ) < 2),
    show (2 : ℝ) ^ lg k = k from rpow_logb (by norm_num) (by norm_num) (by linarith)]
  unfold uniformExtractionConstant
  norm_num
  linarith

/-- The numerical full-product upper bound given normalized row duals
and the one-step scalar/row recurrence. The coefficient of the main term
is unchanged by the transition from the dual to bounded-error queries. -/
theorem WidthRecurrence.product_upper (h : WidthRecurrence C B (timeLog n))
    (hB : 0 ≤ B) (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (F : Finset (UTrop k))
    (rows : ∀ i : Fin k, HasDualOn id (fun x => (product F n x).val i)
      (√(n : ℝ) * √(k : ℝ) * C k)) :
    (qQuery (product F n) (1 / 3) : ℝ) ≤
      min (n : ℝ) (√(n : ℝ) * (2 : ℝ) ^ (exponent B t (timeLog n) (lg k) + 14 + 2 * lg k)) := by
  apply le_min
  · have hd : ∀ x y, id x = id y → product F n x = product F n y :=
      fun _ _ hxy => congrArg _ hxy
    have hr := qQueryOn_le_card hd (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Fintype.card_fin] at hr
    exact_mod_cast hr
  have hj := timeLog_nonneg hn
  have hx : 0 ≤ lg k := logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ k by omega))
  have he := (show (0 : ℝ) ≤ B * (1 + lg k) + 8 by positivity).trans
    (exponent_start hB ht ht' hj hx)
  apply le_trans _ (absorb hk hn he)
  refine qQueryOn_third_le_of_hasDualOn_uniform ((rows_to_product rows).mono ?_) (by positivity)
  have := h.bound hB hj ht ht' hk
  gcongr

end MonoidProduct.Tropical.LongProduct
