import MonoidProduct.Tropical.LongProduct.Counting
import MonoidProduct.Tropical.LongProduct.ExponentTransfer
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Weighted single-entry lower bounds imply both long-product bounds

The entry estimate is an explicit hypothesis. The two conclusions are
about bounded-error queries for the full numerical answers.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {c : ℝ} {k n r m a r₀ : ℕ}

/-- The single-entry adversary estimate needed from the weighted
graph collision construction, with a linear alphabet bound, for an
alphabet whose finite entries are integers. -/
def EntryEstimate (c : ℝ) (a r₀ : ℕ) : Prop :=
  ∀ r m : ℕ, r₀ ≤ r → r ≤ m →
    ∃ G : Finset (UTrop r), G.Nonempty ∧ (∀ M ∈ G, Integral M) ∧ G.card ≤ a * r ∧
      ∃ i j : Fin r,
      c * √((m : ℝ) * r) * (2 : ℝ) ^ (c * gain 1 r m) ≤
        advPMOn (id : (Fin m → ↥G) → Fin m → ↥G) (fun x => (product G m x).val i j)

private def inputs (G : Finset (UTrop r)) (m : ℕ) : Program (Fin m → ↥G) r :=
  List.ofFn (fun i x => (x i).val)

private lemma inputs_valid (G : Finset (UTrop r)) (hG : ∀ M ∈ G, Integral M) (m : ℕ) :
    Valid id G (inputs G m) := by
  constructor
  · intro l hl x
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact (x i).property
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact Or.inr ⟨i, fun _ _ => Subtype.ext_iff.symm⟩
  · exact hG

private lemma inputs_run (G : Finset (UTrop r)) (x : Fin m → ↥G) :
    run (inputs G m) x = product G m x := by
  simp [run, inputs, product, List.map_ofFn, Function.comp_def]

/-- A single-entry adversary lower bound on a finite promise, including the
alphabet size needed to pack copies of the program. -/
def Score (k n : ℕ) (v : ℝ) (a : ℕ := 2) : Prop :=
  ∃ (X I S : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nonempty X)
      (_ : Fintype I) (_ : DecidableEq I) (_ : DecidableEq S)
      (read : X → I → S) (r : ℕ) (F : Finset (UTrop r)) (w : Program X r) (i j : Fin r),
    Valid read F w ∧ r ≤ k ∧ F.card ≤ a * k ∧ w.length ≤ n ∧
      v ≤ advPMOn read (fun x => (run w x).val i j)

/-- The packing step only needs a single-entry promise. The dimension,
length and alphabet of that promise may be below their budgets. -/
def ScoreEstimate (c : ℝ) (a r₀ : ℕ) : Prop :=
  ∀ r m : ℕ, r₀ ≤ r → r ≤ m →
    Score r m (c * √((m : ℝ) * r) * (2 : ℝ) ^ (c * gain 1 r m)) a

/-- Restrict a total single-entry lower bound to the program formulation. -/
theorem EntryEstimate.promised (H : EntryEstimate c a r₀) : ScoreEstimate c a r₀ := by
  intro d l hd hl
  obtain ⟨G,hG,hGi,hg,i,j,he⟩ := H d l hd hl
  have : Nonempty ↥G := hG.to_subtype
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,_,_,_,_,i,j,inputs_valid G hGi l,le_rfl,hg,by simp [inputs],?_⟩
  simpa only [inputs_run] using he

/-- Full product in the cubic regime. The constant is independent of
the width and length, including at the threshold n = k³. -/
theorem ScoreEstimate.full (H : ScoreEstimate c a r₀) (hc : 0 ≤ c)
    (hk : 256 ≤ k) (hk' : 12 * r₀ ≤ k) (hn : k ^ 3 ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ (a + 1) * k ∧ (∀ M ∈ F, Integral M) ∧
      c / 20000 * √((n : ℝ) * k ^ 3) * (2 : ℝ) ^ (c / 4 * gain 3 k n) ≤
        (qQuery (product F n) (1 / 3) : ℝ) := by
  obtain ⟨d, m, hd, hdk, hkd, hm, hv, hw, hl⟩ := fit_square (by omega : 12 ≤ k) hn
  obtain ⟨X,I,S,hX,hX',hx,hI,hI',hS,R,r,G,w,i,j,hv',hr,hg,hwl,he⟩ :=
    H d m (by omega) (by omega)
  have hw' : width d d r ≤ k := by unfold width at *; omega
  obtain ⟨F, hF, hi, hq⟩ := packed_qQuery _ _ _ hv' i j d d
    hw' (n := n) (by refine le_trans ?_ hl; unfold slots; gcongr)
  refine ⟨F, ?_, hi, ?_⟩
  · have := Nat.mul_le_mul_left a (show d ≤ k by omega)
    rw [add_mul, one_mul]
    omega
  have hlo : 2 * d ^ 2 * d ≤ k ^ 3 := by
    exact le_trans (by nlinarith [Nat.zero_le (d ^ 3)] : 2 * d ^ 2 * d ≤ (6 * d) ^ 3)
      (Nat.pow_le_pow_left hdk 3)
  have hhi : k ^ 3 ≤ 1728 * d ^ 2 * d :=
    (Nat.pow_le_pow_left hkd 3).trans_eq (by ring)
  have hn' : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega : 0 < k)) hn
  have ht := scale_packet hc hk (by omega : d ≤ k) (by omega) (by omega)
    hn' (by decide : 3 ≤ 3) hv hlo hhi he
  rw [Nat.cast_pow, sq (d : ℝ)] at ht
  exact ht.trans hq

/-- First row in the quadratic regime. -/
theorem ScoreEstimate.row [NeZero k] (H : ScoreEstimate c a r₀) (hc : 0 ≤ c)
    (hk : 256 ≤ k) (hk' : 12 * r₀ ≤ k) (hn : k ^ 2 ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ (a + 1) * k ∧ (∀ M ∈ F, Integral M) ∧
      c / 20000 * √((n : ℝ) * k ^ 2) * (2 : ℝ) ^ (c / 4 * gain 2 k n) ≤
        (qQuery (fun x => (product F n x).val 0) (1 / 3) : ℝ) := by
  obtain ⟨d, m, hd, hdk, hkd, hm, hv, hw, hl⟩ := fit_row (by omega : 12 ≤ k) hn
  obtain ⟨X,I,S,hX,hX',hx,hI,hI',hS,R,r,G,w,i,j,hv',hr,hg,hwl,he⟩ :=
    H d m (by omega) (by omega)
  obtain ⟨F, hF, hi, hq⟩ := packed_row_qQuery _ _ _ hv' i j d
    (k := k) (by unfold width at *; omega) (n := n) (by refine le_trans ?_ hl; unfold slots; gcongr)
  refine ⟨F, ?_, hi, ?_⟩
  · have := Nat.mul_le_mul_left a (show d ≤ k by omega)
    rw [add_mul, one_mul]
    omega
  have hlo : 2 * d * d ≤ k ^ 2 := by nlinarith
  have hhi : k ^ 2 ≤ 1728 * d * d := by nlinarith
  have hn' : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega : 0 < k)) hn
  exact (scale_packet hc hk (by omega : d ≤ k) (by omega) (by omega : d ≤ m)
    hn' (by decide : 2 ≤ 3) hv hlo hhi he).trans hq

/-- Full product in the cubic regime. The constant is independent of
the width and length, including at the threshold n = k³. -/
theorem EntryEstimate.full (H : EntryEstimate c a r₀) (hc : 0 ≤ c)
    (hk : 256 ≤ k) (hk' : 12 * r₀ ≤ k) (hn : k ^ 3 ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ (a + 1) * k ∧ (∀ M ∈ F, Integral M) ∧
      c / 20000 * √((n : ℝ) * k ^ 3) * (2 : ℝ) ^ (c / 4 * gain 3 k n) ≤
        (qQuery (product F n) (1 / 3) : ℝ) :=
  H.promised.full hc hk hk' hn

/-- First row in the quadratic regime. -/
theorem EntryEstimate.row [NeZero k] (H : EntryEstimate c a r₀) (hc : 0 ≤ c)
    (hk : 256 ≤ k) (hk' : 12 * r₀ ≤ k) (hn : k ^ 2 ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ (a + 1) * k ∧ (∀ M ∈ F, Integral M) ∧
      c / 20000 * √((n : ℝ) * k ^ 2) * (2 : ℝ) ^ (c / 4 * gain 2 k n) ≤
        (qQuery (fun x => (product F n x).val 0) (1 / 3) : ℝ) :=
  H.promised.row hc hk hk' hn

end MonoidProduct.Tropical.LongProduct
