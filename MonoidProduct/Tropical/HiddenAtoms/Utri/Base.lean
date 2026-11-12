import MonoidProduct.Tropical.HiddenAtoms.Utri.Defs
import MonoidProduct.Tropical.HiddenAtoms.TwoStream
import MonoidProduct.Tropical.WidthThreeProduct

set_option linter.style.header false

/-!
# The base of the pure induction: widths up to three

`hid:pure-base` of `square-root-products-and-optimization.tex`.

* `pureBound_zero`, `pureBound_one`: products of width `0` and `1` are constant.
* `topEntry_product_two`: for unitriangular letters of width two the top entry of
  the product is the maximum of the single strict field over the atoms, so its
  threshold is a vertex-only hidden OR: `thresholdBound_two` applies
  `NeighborOr.hasProfile_neighborOr` with the vertex test `τ < (X_i)_{01}` and no
  edges.
* `topEntry_product_three`: for pure letters of width three the top entry is the
  ordered pair value `max_{i < j} (a_i + b_j)` with `a = X_{01}` and `b = X_{12}`
  over strictly ordered atoms (`linProd_pure_widthThree_top_eq`), so its threshold
  is two ordered streams: `thresholdBound_three` applies
  `TwoStream.hasProfile_twoStream` (blue before red inside each atom).
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.ExactHistory

/-- Products of width zero are constant. -/
theorem pureBound_zero : PureBound 0 0 := by
  intro X P I S _ _ _ _ A read c K hc hK hS L hL
  classical
  refine (HasProfile.const read (product A L) fun x y => ?_).mono fun _ => by simp
  funext i
  exact i.elim0

/-- Products of width one are constant. -/
theorem pureBound_one : PureBound 1 0 := by
  intro X P I S _ _ _ _ A read c K hc hK hS L hL
  classical
  refine (HasProfile.const read (product A L) fun x y => ?_).mono fun _ => by simp
  funext i j
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  rw [product, product, (isUtri_hprod (fun w => (hL w).toIsUtri) _ x).diag,
    (isUtri_hprod (fun w => (hL w).toIsUtri) _ y).diag]

section Algebra

variable {X P : Type} {A : Partition X P} {x : X}

/-- The atoms of the whole host are all the atoms. -/
theorem base_subStarts_host : subStarts A x (A.lo, A.hi) = A.starts x := by
  ext s
  simp only [subStarts, mem_filter, and_iff_left_iff_imp]
  intro hs
  exact ⟨lo_le_of_mem (mem_starts.1 hs).1, (mem_starts.1 hs).2⟩

/-- A supremum over the sorted indices of a finset is the supremum over the finset. -/
theorem base_sup_orderEmbOfFin {α : Type} [LinearOrder α] [OrderBot α] (S : Finset ℕ)
    (f : ℕ → α) : (univ.sup fun i : Fin S.card => f (S.orderEmbOfFin rfl i)) = S.sup f := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S rfl, Finset.sup_map]
  rfl

/-- **Width two**: the top entry of the product is the maximum of the strict field over
the atoms. -/
theorem topEntry_product_two {L : ℕ × ℕ × P → TMat 2} (hL : ∀ w, IsUtri (L w)) :
    topEntry (product A L x) = (A.starts x).sup fun s => L (A.locate x s) 0 1 := by
  rw [topEntry_succ, product, hprod_eq_linProd,
    linProd_apply_adjacent (fun _ => hL _) (s := 0) (t := Fin.last 1) rfl,
    ← base_subStarts_host (A := A) (x := x)]
  exact base_sup_orderEmbOfFin (subStarts A x (A.lo, A.hi)) fun s => L (A.locate x s) 0 1

/-- **Width three**: the top entry of the product of pure letters is the best ordered pair
`a_s + b_{s'}` over atoms `s < s'`. -/
theorem topEntry_product_three {L : ℕ × ℕ × P → TMat 3} (hL : ∀ w, IsPure (L w)) (τ : Trop) :
    τ < topEntry (product A L x) ↔
      TwoStream.Pred A (fun w => L w 0 1) (fun w => L w 1 2) τ x := by
  rw [topEntry_succ, product, hprod_eq_linProd, show (Fin.last 2 : Fin 3) = 2 from rfl,
    linProd_pure_widthThree_top_eq (fun _ => hL _)]
  unfold widthThreePairValue TwoStream.Pred
  simp only [Finset.lt_sup_iff, mem_univ, true_and, id_eq]
  constructor
  · rintro ⟨i, j, h⟩
    split_ifs at h with hij
    · refine ⟨_, ?_, _, ?_, ((subStarts A x (A.lo, A.hi)).orderEmbOfFin rfl).lt_iff_lt.2 hij,
        h⟩
      · rw [← base_subStarts_host (A := A)]
        exact orderEmbOfFin_mem _ _ _
      · rw [← base_subStarts_host (A := A)]
        exact orderEmbOfFin_mem _ _ _
    · exact absurd h not_lt_bot
  · rintro ⟨s, hs, s', hs', hss', h⟩
    rw [← base_subStarts_host (A := A)] at hs hs'
    obtain ⟨i, rfl⟩ : s ∈ Set.range ((subStarts A x (A.lo, A.hi)).orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]
      exact hs
    obtain ⟨j, rfl⟩ : s' ∈ Set.range ((subStarts A x (A.lo, A.hi)).orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]
      exact hs'
    refine ⟨i, j, ?_⟩
    rw [ite_eq_left (((subStarts A x (A.lo, A.hi)).orderEmbOfFin rfl).lt_iff_lt.1 hss')]
    exact h

end Algebra

/-- Enlarging a coefficient `C c √L` to `C (1 + K) c √L`. -/
theorem base_scale_le {C K c L : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hc : 0 ≤ c) :
    C * c * Real.sqrt L ≤ C * (1 + K) * c * Real.sqrt L := by
  have h0 : 0 ≤ C * c * Real.sqrt L := by positivity
  nlinarith [mul_nonneg hK h0]

/-- **Top thresholds of width two**: a vertex-only hidden OR. -/
theorem thresholdBound_two : ThresholdBound 2 (10 ^ 7) := by
  intro X P I S _ _ _ _ A read c K hc hK hS L hL τ
  classical
  have h := hasProfile_neighborOr hS.1 hc (fun w => decide ((τ : Trop) < L w 0 1))
    (fun _ _ => false)
  have hf : (fun x => decide ((τ : Trop) < topEntry (product A L x))) =
      fun x => target A (fun w => decide ((τ : Trop) < L w 0 1)) (fun _ _ => false)
        (A.lo, A.hi) x := by
    funext x
    rw [topEntry_product_two fun w => (hL w).toIsUtri, target, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Finset.lt_sup_iff, Hit, Bool.false_eq_true, and_false,
      or_false, base_subStarts_host]
  rw [hf]
  exact h.mono fun _ => base_scale_le (by norm_num) hK hc

/-- **Top thresholds of width three**: two ordered streams. -/
theorem thresholdBound_three : ThresholdBound 3 (Cip.cipConst * Real.sqrt 2) := by
  intro X P I S _ _ _ _ A read c K hc hK hS L hL τ
  classical
  have h := TwoStream.hasProfile_twoStream hS.1 hc (fun w => L w 0 1) (fun w => L w 1 2) τ
  have hf : (fun x => decide ((τ : Trop) < topEntry (product A L x))) =
      TwoStream.twoStream A (fun w => L w 0 1) (fun w => L w 1 2) τ := by
    funext x
    rw [TwoStream.twoStream, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact topEntry_product_three hL τ
  have hC : 0 ≤ Cip.cipConst * Real.sqrt 2 := by
    unfold Cip.cipConst
    have := Cip.kap_pos
    positivity
  rw [hf]
  refine h.mono fun _ => ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc Cip.cipConst * c * (Real.sqrt 2 * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ))
      = Cip.cipConst * Real.sqrt 2 * c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ) := by ring
    _ ≤ _ := base_scale_le hC hK hc

end MonoidProduct.HiddenAtoms.Unitriangular
