import MonoidProduct.Tropical.HiddenAtoms.Utri.WidthStep
import MonoidProduct.Tropical.HiddenAtoms.Utri.Checks

set_option linter.style.header false

/-!
# Regression checks for macro-atoms and the width step

* `vFlag_cap`, `eFlag_cap`: the flags of the hidden OR read only what the capped source word
  keeps: the top entry when it exceeds `τ`, and the proper entries.  So the OR on capped
  payloads is the OR on the exact source words.
* `macroPart_single`: when the last hull is the only hull, the macro-atom partition has the
  single atom `[lo, hi)`, whose payload is the capped word of the whole input.
* `thresholdBound_four`, `pureBound_four`: the width step applied to the width-three products;
  `pureConst_four` unfolds the coefficient.
* `unit_utri_qQuery_le_all`: on ordinary arrays, for every width `k`, every finite alphabet of
  unitriangular matrices and every length `n`, the exact full product has bounded-error query
  complexity at most `8192 (1 + 5 · utriConst k · √n)`, with no dependence on the alphabet.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular.SourceChecks

open Finset MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.HiddenAtoms.NeighborOr MonoidProduct.Tropical.CappedProduct
open MonoidProduct.HiddenAtoms.TwoStream (unitArr)
open MonoidProduct.HiddenAtoms.Unitriangular.Checks (unitLetter isUtri_unitLetter unit_product_eq)

variable {k : ℕ}

/-! ## The flags read only the capped data -/

/-- The vertex flag of a capped payload is the vertex flag of the exact payload. -/
theorem vFlag_cap (τ : ℝ) (s t : ℕ) (M : TMat (k + 4)) :
    vFlag τ (s, t, cap τ M) = vFlag τ (s, t, M) := by
  unfold vFlag
  simp only [cap_top_gt_iff]

/-- The neighbouring flag of capped payloads is the neighbouring flag of the exact payloads. -/
theorem eFlag_cap (τ : ℝ) (s t s' t' : ℕ) (M N : TMat (k + 4)) :
    eFlag τ (s, t, cap τ M) (s', t', cap τ N) = eFlag τ (s, t, M) (s', t', N) := by
  unfold eFlag
  congr 1
  refine propext (exists_congr fun u => and_congr_right fun hu => and_congr_right fun hul => ?_)
  dsimp only
  rw [cap_proper τ M 0 u fun h => hul.ne h.2, cap_proper τ N u _ fun h => hu.ne' h.1]

/-! ## A single hull -/

section Single

variable {D : ℕ} {X P : Type} {A : Partition X P} {L : ℕ × ℕ × P → TMat (k + 4)} {τ : ℝ}
  {x : X} {q : DyadicNode D}

/-- **A single hull**: the macro-atom partition has the single atom `[lo, hi)`, and its payload
is the capped word of the whole input. -/
theorem macroPart_single (hL : ∀ w, IsPure (L w)) (hq : IsLastHull A L τ x q)
    (h : preHulls A L τ q x = ∅) :
    (macroPart A L τ q).locate x A.lo = (A.lo, A.hi, cap τ (product A L x)) := by
  have hbd : mbd A L τ q x = {A.lo, A.hi} := by
    simp [mbd, h]
  have hlt : A.lo < A.hi := by
    have h1 := nlo_lt_nmid hL hq.1
    have h2 := nmid_lt_hi hL hq.1
    have h3 : A.lo ≤ nlo A q := Nat.le_add_right _ _
    omega
  have hstop : (macroBase A L τ q).stop x A.lo = A.hi := by
    refine stop_eq_of (A := macroBase A L τ q) ((macroBase A L τ q).hi_mem x) hlt fun b hb hb' => ?_
    change b ∈ mbd A L τ q x at hb
    rw [hbd, mem_insert, mem_singleton] at hb
    omega
  have hstart : (macroPart A L τ q).start x A.lo = A.lo :=
    start_of_mem (A := macroPart A L τ q) ((macroPart A L τ q).lo_mem x)
  unfold locate
  rw [hstart, macroPart_stop, hstop, macroPart_pay]
  unfold source
  rw [hstop, srcEnd_lo hL, srcEnd_hi hL hq.1, product,
    cprod_eq_hprod L (A.lo_mem x) (A.hi_mem x)]

end Single

/-! ## The width step at width four -/

theorem thresholdBound_four : ThresholdBound 4 (thresholdConst widthThreeConst) :=
  thresholdBound_step (k := 0) widthThreeConst_nonneg pureBound_three

theorem pureBound_four :
    PureBound 4 (completionConst widthThreeConst (thresholdConst widthThreeConst)) :=
  pureBound_step (k := 0) widthThreeConst_nonneg pureBound_three

theorem pureConst_four :
    pureConst 4 = completionConst widthThreeConst (thresholdConst widthThreeConst) :=
  rfl

/-! ## Ordinary arrays, every width -/

/-- **Unitriangular products of every width on ordinary arrays**: `O(√n)` queries, uniformly
over all finite alphabets of matrices. -/
theorem unit_utri_qQuery_le_all {V : Type} [Fintype V] [DecidableEq V] (M : V → TMat k)
    (hM : ∀ a, IsUtri (M a)) (n : ℕ) :
    (QuantumQueryComplexity.qQuery (fun x : Fin n → V => linProd M n x) (1 / 3) : ℝ) ≤
      8192 * (1 + 5 * utriConst k * Real.sqrt n) := by
  have h := qQueryOn_product_le_utriConst (unitArr V n) id (by norm_num) (by norm_num)
    unit_hasStrongInterface (unitLetter M) (isUtri_unitLetter hM)
  have hf : product (unitArr V n) (unitLetter M) = fun x => linProd M n x :=
    funext fun x => unit_product_eq M x
  rw [hf] at h
  change _ ≤ 8192 * (1 + utriConst k * (1 + 3 / 2) * 2 * Real.sqrt ((n - 0 : ℕ) : ℝ)) at h
  rw [Nat.sub_zero] at h
  convert h using 2
  ring

end MonoidProduct.HiddenAtoms.Unitriangular.SourceChecks
