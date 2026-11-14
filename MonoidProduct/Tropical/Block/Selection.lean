import MonoidProduct.Tropical.Block.StreamPatterns
import MonoidProduct.Tropical.HiddenAtoms.Utri.Defs

set_option linter.style.header false

/-!
# Ordered objectives as unitriangular products

The ordered objective `max_{j₁ < ⋯ < j_t} ∑_r g_r(j_r)` of `alg:ordered-objective` of
`square-root-products-and-optimization.tex` is the top entry of the max-plus product of
`(t + 1) × (t + 1)` unitriangular letters: letter `j` has the tropical unit on the diagonal,
`g_r(j)` at `(r, r + 1)` and `-∞` elsewhere (`selMat`).  A path from state `0` to state `t`
advances one state at a time, at strictly increasing letters, and collects the values of the
streams at those letters.  This is how `hid:unitriangular` computes the objectives.

* `selMat v`: the selection matrix of the values `v r` of the `t` streams at one letter;
  `isUtri_selMat`: it is unitriangular.
* `topEntry_lprod_selMat`: the top entry of the ordered product of the selection matrices of the
  letters `0, …, m - 1` is the ordered objective; for `t = 0` both are the tropical unit, and the
  empty maximum is `-∞`.
-/

namespace MonoidProduct.BlockTriangular

open Finset MonoidProduct.HiddenAtoms.Unitriangular

/-- **The selection matrix** of the values `v 0, …, v (t - 1)` of `t` streams at one letter: the
tropical unit on the diagonal, `v r` at `(r, r + 1)`, and `-∞` elsewhere. -/
def selMat {t : ℕ} (v : Fin t → Trop) : TMat (t + 1) := fun i j =>
  if i = j then 0 else if h : (j : ℕ) = i + 1 then v ⟨i, by have := j.2; omega⟩ else ⊥

theorem isUtri_selMat {t : ℕ} (v : Fin t → Trop) : IsUtri (selMat v) := by
  refine ⟨fun s => by simp [selMat], fun s t h => ?_⟩
  have h1 : s ≠ t := ne_of_gt h
  have h2 : ¬ (t : ℕ) = s + 1 := by
    have : (t : ℕ) < s := h
    omega
  simp [selMat, h1, h2]

/-- Row `a < t` of a selection matrix has only two finite entries. -/
private theorem sel_tmul_apply {t : ℕ} (v : Fin t → Trop) (N : TMat (t + 1))
    (a b : Fin (t + 1)) (ha : (a : ℕ) < t) :
    tmul (selMat v) N a b = N a b ⊔ (v ⟨a, ha⟩ + N ⟨a + 1, by omega⟩ b) := by
  have ha' : (a : ℕ) + 1 < t + 1 := by omega
  apply le_antisymm
  · refine Finset.sup_le fun w _ => ?_
    by_cases hw : a = w
    · subst hw
      simp [selMat]
    · by_cases hw' : (w : ℕ) = a + 1
      · obtain rfl : w = ⟨a + 1, ha'⟩ := Fin.ext hw'
        simp [selMat, hw]
      · simp [selMat, hw, hw']
  · refine sup_le ?_ ?_
    · refine le_trans (le_of_eq ?_) (le_tmul_apply (selMat v) N a a b)
      simp [selMat]
    · refine le_trans (le_of_eq ?_) (le_tmul_apply (selMat v) N a ⟨a + 1, by omega⟩ b)
      have : a ≠ ⟨a + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h
        simp at this
      simp [selMat, this]

private theorem sel_add_sup_le {ι : Type*} (s : Finset ι) (f : ι → Trop) (c B : Trop)
    (h : ∀ i ∈ s, c + f i ≤ B) : c + s.sup f ≤ B := by
  rcases s.eq_empty_or_nonempty with he | hne
  · simp [he]
  · obtain ⟨i, hi, hie⟩ := Finset.exists_mem_eq_sup s hne f
    rw [hie]
    exact h i hi

private theorem sel_add_oo_le {n m : ℕ} (c : Trop) (H : Fin n → Fin m → Trop) {B : Trop}
    (h : ∀ j : Fin n → Fin m, StrictMono j → c + ∑ r, H r (j r) ≤ B) :
    c + orderedObjective H ≤ B := by
  unfold orderedObjective
  exact sel_add_sup_le _ _ _ _ fun j hj => h j (mem_filter.1 hj).2

private theorem sel_oo_zero {m : ℕ} (G : Fin 0 → Fin m → Trop) : orderedObjective G = 0 := by
  refine le_antisymm (orderedObjective_le fun j _ => by simp) ?_
  have := le_orderedObjective G (j := fun r => r.elim0) fun r => r.elim0
  simpa using this

private theorem sel_oo_empty {n : ℕ} (G : Fin (n + 1) → Fin 0 → Trop) :
    orderedObjective G = ⊥ :=
  le_bot_iff.1 (orderedObjective_le fun j _ => (j 0).elim0)

/-- A selection from the letters `0, …, m` either avoids letter `0` or starts there. -/
private theorem sel_oo_succ {n m : ℕ} (G : Fin (n + 1) → Fin (m + 1) → Trop) :
    orderedObjective G = orderedObjective (fun r j => G r j.succ) ⊔
      (G 0 0 + orderedObjective (fun r j => G r.succ j.succ)) := by
  apply le_antisymm
  · refine orderedObjective_le fun j hj => ?_
    by_cases h0 : j 0 = 0
    · have hne : ∀ r : Fin n, j r.succ ≠ 0 := fun r h => by
        have := hj (Fin.succ_pos r)
        rw [h, h0] at this
        exact lt_irrefl _ this
      refine le_sup_of_le_right ?_
      rw [Fin.sum_univ_succ, h0]
      have hj' : StrictMono fun r => (j r.succ).pred (hne r) := fun r s hrs => by
        simpa [Fin.pred_lt_pred_iff] using hj (Fin.succ_lt_succ_iff.2 hrs)
      have := le_orderedObjective (fun r j => G r.succ j.succ) hj'
      simp only [Fin.succ_pred] at this
      gcongr
    · have hne : ∀ r, j r ≠ 0 := fun r h => by
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩
        · exact h0 h
        · have := hj (Fin.succ_pos s)
          rw [h] at this
          exact Fin.not_lt_zero _ this
      refine le_sup_of_le_left ?_
      have hj' : StrictMono fun r => (j r).pred (hne r) := fun r s hrs => by
        simpa [Fin.pred_lt_pred_iff] using hj hrs
      have := le_orderedObjective (fun r j => G r j.succ) hj'
      simpa only [Fin.succ_pred] using this
  · refine sup_le (orderedObjective_le fun j hj => ?_) ?_
    · exact le_orderedObjective G (j := fun r => (j r).succ) (Fin.strictMono_succ.comp hj)
    · refine sel_add_oo_le _ _ fun j hj => ?_
      have hJ : StrictMono (Fin.cons 0 fun r => (j r).succ : Fin (n + 1) → Fin (m + 1)) :=
        Fin.strictMono_cons.2 ⟨fun r => Fin.succ_pos _, Fin.strictMono_succ.comp hj⟩
      have := le_orderedObjective G hJ
      simpa [Fin.sum_univ_succ] using this

private theorem sel_lprod_diag {t m : ℕ} (g : Fin t → Fin m → Trop) (a : Fin (t + 1)) :
    lprod (List.ofFn fun j : Fin m => selMat fun r => g r j) a a = 0 := by
  refine (isUtri_lprod fun M hM => ?_).diag a
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hM
  exact isUtri_selMat _

/-- **The entry formula**: the `(a, a + n)` entry of the product of the selection matrices of
the letters `0, …, m - 1` is the ordered objective of the streams `a, …, a + n - 1`. -/
private theorem sel_entry {t : ℕ} (m : ℕ) (g : Fin t → Fin m → Trop) (n : ℕ)
    (a b : Fin (t + 1)) (hb : (b : ℕ) = a + n) :
    lprod (List.ofFn fun j : Fin m => selMat fun r => g r j) a b
      = orderedObjective (t := n) (m := m)
          fun r j => g ⟨a + r, by have := r.2; have := b.2; omega⟩ j := by
  induction m generalizing n a b with
  | zero =>
    rcases n with _ | n
    · obtain rfl : a = b := Fin.ext (by omega)
      rw [sel_oo_zero, sel_lprod_diag]
    rw [sel_oo_empty]
    have hab : a ≠ b := fun h => by
      subst h
      omega
    simp [tone, hab]
  | succ m ih =>
    rcases n with _ | n
    · obtain rfl : a = b := Fin.ext (by omega)
      rw [sel_oo_zero, sel_lprod_diag]
    have ha : (a : ℕ) < t := by have := b.2; omega
    rw [List.ofFn_succ, lprod_cons, sel_tmul_apply _ _ a b ha, sel_oo_succ,
      ih (fun r j => g r j.succ) (n + 1) a b hb,
      ih (fun r j => g r j.succ) n ⟨a + 1, by omega⟩ b (by simp only; omega)]
    congr 3
    funext r j
    congr 2
    simp only [Fin.val_succ]
    omega

/-- **The ordered objective is a top entry**: the top entry of the ordered product of the
selection matrices of the letters `0, …, m - 1` is `max_{j₁ < ⋯ < j_t} ∑_r g_r(j_r)`. -/
theorem topEntry_lprod_selMat {t m : ℕ} (g : Fin t → Fin m → Trop) :
    topEntry (lprod (List.ofFn fun j : Fin m => selMat fun r => g r j)) = orderedObjective g := by
  rw [topEntry_succ, sel_entry m g t 0 (Fin.last t) (by simp)]
  congr 1
  funext r j
  congr 2
  simp

end MonoidProduct.BlockTriangular
