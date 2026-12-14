import MonoidProduct.Tropical.LongProduct.Lower
import MonoidProduct.Layer.Lower
import QuantumQueryComplexity.Promise.Post
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# An unconditional lower bound at the transition-volume scale

One packet distinguishes two consecutive Hamming weights using a single
superdiagonal. Packing a square array of packets uses linearly many states.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset
open scoped Classical

variable {k m n r s t : ℕ}

private def step (k : ℕ) : UTrop k :=
  UTrop.mk (fun i j => if i.val ≤ j.val ∧ j.val ≤ i.val + 1 then 0 else ⊥)
    ⟨fun i => by simp, fun i j h => by simp [show ¬ i.val ≤ j.val by omega]⟩

private lemma step_int (k : ℕ) : Integral (step k) := by
  intro i j
  change IsInt (if i.val ≤ j.val ∧ j.val ≤ i.val + 1 then 0 else ⊥)
  split_ifs
  exacts [IsInt.zero, IsInt.bot]

private lemma step_far (d : ℕ) (i j : Fin k) (h : i.val + d < j.val) :
    ((step k) ^ d).val i j = ⊥ := by
  induction d generalizing j with
  | zero =>
    have hij : i ≠ j := by omega
    simp [tone, hij]
  | succ d ih =>
    rw [pow_succ, UTrop.val_mul, tmul]
    refine (Finset.sup_eq_bot_iff _ _).mpr fun u _ => ?_
    by_cases hu : i.val + d < u.val
    · rw [ih u hu, WithBot.bot_add]
    · have he : ¬ j.val ≤ u.val + 1 := by omega
      simp [step, he]

private lemma step_exact (d : ℕ) (i j : Fin k) (h : i.val + d = j.val) :
    (0 : Trop) ≤ ((step k) ^ d).val i j := by
  induction d generalizing j with
  | zero =>
    have hij : i = j := Fin.ext (by omega)
    simp [tone, hij]
  | succ d ih =>
    let u : Fin k := ⟨i.val + d, by omega⟩
    rw [pow_succ, UTrop.val_mul, tmul]
    refine le_trans ?_ (Finset.le_sup (f := fun v => (step k ^ d).val i v +
      (step k).val v j) (mem_univ u))
    have hu : (step k).val u j = 0 := by
      have h₁ : u ≤ j := by change i.val + d ≤ j.val; omega
      have h₂ : j.val ≤ u.val + 1 := by change j.val ≤ i.val + d + 1; omega
      simp [step, h₁, h₂]
    rw [hu, add_zero]
    exact ih u rfl

private def bitWord (m r : ℕ) : Program (Layers m r) (r+2) :=
  List.ofFn fun i x => if i ∈ layerSet x then step (r+2) else 1

private lemma bitWord_run (x : Layers m r) :
    run (bitWord m r) x = step (r+2) ^ (layerSet x).card := by
  have sumPow (L : List ℕ) : (L.map fun i => step (r+2) ^ i).prod = step (r+2) ^ L.sum := by
    induction L with
    | nil => simp
    | cons a L ih => simp [ih, pow_add]
  have e := sumPow (List.ofFn fun i : Fin m => if i ∈ layerSet x then 1 else 0)
  rw [List.map_ofFn, Fin.sum_ofFn, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter] at e
  simpa [run, bitWord, List.map_ofFn, Function.comp_def, apply_ite] using e

private lemma bitWord_valid (m r : ℕ) :
    Valid (layerRead (n := m) (r := r) id) {step (r+2),1} (bitWord m r) := by
  have hn : step (r+2) ≠ 1 := by
    intro h
    let i : Fin (r+2) := ⟨0,by omega⟩
    let j : Fin (r+2) := ⟨1,by omega⟩
    have e := congrArg (fun M : UTrop (r+2) => M.val i j) h
    simp [step, i, j, tone] at e
  constructor
  · intro l hl x
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    by_cases hi : i ∈ layerSet x <;> simp [hi]
  · intro l hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    refine Or.inr ⟨i, fun x y => ?_⟩
    by_cases hx : i ∈ layerSet x <;> by_cases hy : i ∈ layerSet y <;>
      simp [layerRead, hx, hy, hn, Ne.symm hn]
  · intro M hM
    rcases mem_insert.mp hM with rfl | hM
    · exact step_int _
    · rw [mem_singleton.mp hM]
      exact integral_one

private lemma bitWord_adv (hr : r + 1 ≤ m) :
    layerTheta m r ≤ advPMOn (layerRead (n := m) (r := r) id)
      (fun x => (run (bitWord m r) x).val 0 (Fin.last (r+1))) := by
  let f := fun x => (run (bitWord m r) x).val 0 (Fin.last (r+1))
  let read := layerRead (n := m) (r := r) (id : Bool → Bool)
  have hd : ∀ x y, read x = read y → f x = f y :=
    separates_of_injective (layerRead_injective Function.injective_id) f
  have hp := advPMOn_comp_le hd (fun z => decide (z ≠ ⊥))
  have e : (fun x => decide (f x ≠ ⊥)) = layerOut := by
    funext x
    cases x with
    | inl S =>
      have he : f (.inl S) = ⊥ := by
        dsimp only [f]
        rw [bitWord_run, card_layerSet_inl]
        exact step_far _ _ _ (by simp)
      simp [he]
    | inr T =>
      have h := step_exact (r+1) (0 : Fin (r+2)) (Fin.last (r+1)) (by simp)
      have h' := ne_of_gt (lt_of_lt_of_le (show (⊥ : Trop) < 0 from
        WithBot.bot_lt_coe (0 : ℝ)) h)
      have he : f (.inr T) ≠ ⊥ := by
        dsimp only [f]
        rw [bitWord_run, card_layerSet_inr]
        exact h'
      simp [he]
  rw [e] at hp
  exact (sqrt_le_advPMOn_layerOut Function.injective_id hr).trans hp

/-- A rectangle of s by t two-layer counting instances, on at most
2s + 2t + 3 letters. This is a lower bound on the ordinary full product. -/
theorem counting_qQuery (s t r m : ℕ) (hr : r + 1 ≤ m)
    (hk : width s t (r + 2) ≤ k) (hn : slots s t m ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ 2*t + 2*s + 3 ∧ (∀ M ∈ F, Integral M) ∧
      7 / 1376 * ((s : ℝ) * t * layerTheta m r) ≤ (qQuery (product F n) (1/3) : ℝ) := by
  obtain ⟨T,_,hT⟩ := Finset.exists_subset_card_eq
    (show r + 1 ≤ (univ : Finset (Fin m)).card by simpa using hr)
  have : Nonempty (Layers m r) := ⟨Sum.inr ⟨T,hT⟩⟩
  obtain ⟨F,hF,hi,hq⟩ := packed_qQuery _ _ _ (bitWord_valid m r) 0 (Fin.last (r+1)) s t hk
    (n := n) (by simpa [bitWord] using hn)
  refine ⟨F, ?_, hi, le_trans ?_ hq⟩
  · have hu : (insert (step (r+2)) ({1} : Finset (UTrop (r+2)))).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    omega
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bitWord_adv hr)
      (by positivity)) (by norm_num)

/-- With d = floor(k/6) and n at least k cubed, a d by d array of
packets fits, and there is room for at least 2d symbols in each cell. -/
theorem fit_square (hk : 12 ≤ k) (hn : k ^ 3 ≤ n) :
    ∃ d m : ℕ, 1 ≤ d ∧ 6*d ≤ k ∧ k ≤ 12*d ∧ 2*d ≤ m ∧
      n ≤ 2 * m * d^2 ∧ width d d (d+2) ≤ k ∧ slots d d m ≤ n := by
  let d := k / 6
  have hd : 1 ≤ d := by unfold d; omega
  have hdk : 6*d ≤ k := by unfold d; omega
  have hkd : k ≤ 12*d := by unfold d; omega
  let u := n / d^2
  have hpos : 0 < d^2 := pow_pos hd _
  have hu : 2*d+8 ≤ u := by
    apply (Nat.le_div_iff_mul_le hpos).mpr
    calc
      _ ≤ (6*d)^3 := by nlinarith [Nat.mul_le_mul_right (d^2) hd]
      _ ≤ k^3 := Nat.pow_le_pow_left hdk 3
      _ ≤ n := hn
  refine ⟨d, u-4, hd, hdk, hkd, by omega, ?_, ?_, ?_⟩
  · have he : n < (u+1) * d^2 := by
      rw [← Nat.div_lt_iff_lt_mul hpos]
      exact Nat.lt_succ_self _
    exact he.le.trans (Nat.mul_le_mul_right _ (by omega))
  · unfold width
    omega
  · have hm : u-4+4 = u := by omega
    calc
      slots d d (u-4) ≤ (u-4+4)*d^2 := by
        unfold slots
        nlinarith
      _ = u*d^2 := by rw [hm]
      _ ≤ n := Nat.div_mul_le_self _ _

/-- An explicit absolute constant in the full-output transition-volume
lower bound for long products. Only O(k) distinct matrices are needed. -/
theorem long_counting_qQuery (hk : 12 ≤ k) (hn : k ^ 3 ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ k ∧ (∀ M ∈ F, Integral M) ∧
      Real.sqrt ((n : ℝ) * k^3) / 20000 ≤ (qQuery (product F n) (1/3) : ℝ) := by
  obtain ⟨d,m,hd,hdk,hkd,hm,hvol,hw,hl⟩ := fit_square hk hn
  obtain ⟨F,hF,hi,hq⟩ := counting_qQuery d d d m (by omega) hw hl
  refine ⟨F, by omega, hi, le_trans ?_ hq⟩
  have hsq : n * k^3 ≤ 6912 * (d*d)^2 * ((m-d)*(d+1)) := by
    calc
      _ ≤ (2*m*d^2) * (12*d)^3 := Nat.mul_le_mul hvol (Nat.pow_le_pow_left hkd 3)
      _ = 3456 * (d*d)^2 * (m*d) := by ring
      _ ≤ 3456 * (d*d)^2 * (2*(m-d)*(d+1)) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
  have hsq' : (n : ℝ) * k^3 ≤ 6912 * ((d : ℝ)*d)^2 * (layerTheta m d)^2 := by
    rw [sq (layerTheta m d), layerTheta_mul_self]
    exact_mod_cast hsq
  have htheta := layerTheta_nonneg (n := m) (r := d)
  have h0 : 0 ≤ (d : ℝ)*d*layerTheta m d := by positivity
  have hb : Real.sqrt ((n : ℝ) * k^3) ≤ 84 * ((d : ℝ)*d*layerTheta m d) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hsq'.trans ?_⟩
    nlinarith [sq_nonneg ((d : ℝ)*d*layerTheta m d)]
  linarith

/-- A single row fits at quadratic length, with room for every counting word. -/
theorem fit_row (hk : 12 ≤ k) (hn : k ^ 2 ≤ n) :
    ∃ d m : ℕ, 1 ≤ d ∧ 6 * d ≤ k ∧ k ≤ 12 * d ∧ 2 * d ≤ m ∧
      n ≤ 2 * m * d ∧ width 1 d (d + 2) ≤ k ∧ slots 1 d m ≤ n := by
  let d := k / 6
  have hd : 1 ≤ d := by unfold d; omega
  have hdk : 6 * d ≤ k := by unfold d; omega
  let u := n / d
  have hu : 2 * d + 8 ≤ u := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    exact le_trans (show (2 * d + 8) * d ≤ (6 * d) ^ 2 by nlinarith)
      ((Nat.pow_le_pow_left hdk 2).trans hn)
  refine ⟨d, u - 4, hd, hdk, by unfold d; omega, by omega, ?_, ?_, ?_⟩
  · have he : n < (u + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    exact he.le.trans (Nat.mul_le_mul_right _ (by omega))
  · unfold width
    omega
  · have e : u - 4 + 4 = u := by omega
    calc
      slots 1 d (u - 4) ≤ (u - 4 + 4) * d := by unfold slots; nlinarith
      _ = u * d := by rw [e]
      _ ≤ n := Nat.div_mul_le_self _ _

/-- Unconditional first-row lower bound, using just one row of packets. -/
theorem long_row_counting_qQuery [NeZero k] (hk : 12 ≤ k) (hn : k ^ 2 ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ k ∧ (∀ M ∈ F, Integral M) ∧
      Real.sqrt ((n : ℝ) * k ^ 2) / 5000 ≤ (qQuery (fun x => (product F n x).val 0)
        (1 / 3) : ℝ) := by
  obtain ⟨d, m, hd, hdk, hkd, hm, hv, hw, hl⟩ := fit_row hk hn
  have hr : d + 1 ≤ m := by omega
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq
    (show d + 1 ≤ (univ : Finset (Fin m)).card by simpa using hr)
  have : Nonempty (Layers m d) := ⟨Sum.inr ⟨T, hT⟩⟩
  obtain ⟨F, hF, hi, hq⟩ := packed_row_qQuery _ _ _ (bitWord_valid m d) 0 (Fin.last (d + 1)) d hw
    (n := n) (by simpa [bitWord] using hl)
  refine ⟨F, ?_, hi, ?_⟩
  · have hu : (insert (step (d + 2)) ({1} : Finset (UTrop (d + 2)))).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    omega
  refine le_trans ?_ hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bitWord_adv hr)
    (by positivity)) (by norm_num))
  have hsq : n * k ^ 2 ≤ 576 * d ^ 2 * ((m - d) * (d + 1)) := by
    calc
      _ ≤ 2 * m * d * (12 * d) ^ 2 := Nat.mul_le_mul hv (Nat.pow_le_pow_left hkd 2)
      _ = 288 * d ^ 2 * (m * d) := by ring
      _ ≤ 288 * d ^ 2 * (2 * (m - d) * (d + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
  have hsq' : (n : ℝ) * k ^ 2 ≤ 576 * (d : ℝ) ^ 2 * (layerTheta m d) ^ 2 := by
    rw [sq (layerTheta m d), layerTheta_mul_self]
    exact_mod_cast hsq
  have htheta := layerTheta_nonneg (n := m) (r := d)
  have hb : Real.sqrt ((n : ℝ) * k ^ 2) ≤ 24 * ((d : ℝ) * layerTheta m d) := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq'.trans_eq (by ring)⟩
  have : 0 ≤ (d : ℝ) * layerTheta m d := by positivity
  linarith

end MonoidProduct.Tropical.LongProduct
