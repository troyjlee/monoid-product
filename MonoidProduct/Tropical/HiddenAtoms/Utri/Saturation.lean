import MonoidProduct.Tropical.HiddenAtoms.Utri.Defs
import MonoidProduct.Tropical.PureSwitching
import MonoidProduct.Tropical.CappedProduct
import MonoidProduct.Tropical.PureOptimizationSplit

set_option linter.style.header false

/-!
# Saturation of center-assigned hidden words

The algebra of `hid:switching` of `square-root-products-and-optimization.tex` on the words of
a hidden partition, for pure letters of width `k + 4`.

* `widest M = U(M) = M_{0,k+2} + M_{1,k+3} - M_{1,k+2}` (`hid:U`, with zero-based states;
  a missing defining entry gives `⊥`), and `Sat τ M` is saturation `τ < U(M)`.  The widest
  switch reads only proper entries (`widest_eraseTop`).
* `cStarts A x a b`: the atoms whose center `(s + t)/2` lies in the real window `[a, b)`;
  `cprod A L a b x` is the ordered product of their letters (the center-assigned word).
  Centers increase with the atoms (`center_lt_center`), so the word of a window is a
  contiguous run of atoms: it splits at every real point (`cprod_split`), it is the
  left-end product of its whole-atom span (`cprod_eq_hprod_span`), and on a whole-atom
  window it is the left-end product (`cprod_eq_hprod`).
* `mass_lt_of_two`: two distinct atoms centered in a window of length `ℓ` both have mass
  below `2ℓ` (the distance between two centers is at least half of each mass).
* `sat_cprod_mono`: saturation persists under contiguous extension of the window
  (`pure_linProd_switchingBound_tmul_left` and `_right`); words of at most one atom are
  unsaturated (`not_sat_cprod_of_card_le_one`); an unsaturated pure word has top entry at
  most `τ` (`top_le_of_not_sat`).
* `capValue_top_tmul_eq_cross` (`hid:hull-cross`): when both factors have top entry at most
  `τ`, the capped top of their product is the capped best interior cross.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.PureOptimizationSplit MonoidProduct.Tropical.CappedProduct

variable {k : ℕ}

/-! ## The widest switch -/

/-- **The widest switch** `U(M) = M_{0,k+2} + M_{1,k+3} - M_{1,k+2}` (`hid:U`). -/
def widest (M : TMat (k + 4)) : Trop :=
  switchingBound M 0 (Fin.last (k + 3)) 1 ⟨k + 2, by omega⟩

/-- **Saturation** at a real threshold: `τ < U(M)`. -/
def Sat (τ : ℝ) (M : TMat (k + 4)) : Prop := (τ : Trop) < widest M

/-- The widest switch reads only proper entries. -/
theorem widest_eraseTop (M : TMat (k + 4)) : widest (eraseTop M) = widest M := by
  unfold widest switchingBound
  rw [eraseTop_proper, eraseTop_proper, eraseTop_proper]
  all_goals simp [Fin.ext_iff]

theorem sat_eraseTop (τ : ℝ) (M : TMat (k + 4)) : Sat τ (eraseTop M) ↔ Sat τ M := by
  rw [Sat, Sat, widest_eraseTop]

/-- Saturation depends only on the proper entries. -/
theorem sat_congr_eraseTop {τ : ℝ} {M N : TMat (k + 4)} (h : eraseTop M = eraseTop N) :
    Sat τ M ↔ Sat τ N := by
  rw [← sat_eraseTop τ M, h, sat_eraseTop]

/-- The identity is unsaturated. -/
theorem not_sat_tone (τ : ℝ) : ¬ Sat τ (tone (k + 4)) := by
  have h : widest (tone (k + 4)) = ⊥ := by
    simp [widest, switchingBound, tone, switchingValue, Fin.ext_iff]
  rw [Sat, h]
  exact not_lt_bot

/-- A pure letter is unsaturated. -/
theorem not_sat_of_isPure {M : TMat (k + 4)} (hM : IsPure M) (τ : ℝ) : ¬ Sat τ M := by
  rw [Sat, widest, hM.switchingBound_eq_bot _ _ _ _ (by simp)]
  exact not_lt_bot

/-! ## Center-assigned words -/

section Center

variable {X P : Type} (A : Partition X P)

open Classical in
/-- The left ends of the atoms whose center lies in the real window `[a, b)`. -/
noncomputable def cStarts (x : X) (a b : ℝ) : Finset ℕ :=
  (A.starts x).filter fun s => a ≤ A.center x s ∧ A.center x s < b

/-- **The center-assigned word** of the window `[a, b)`: the ordered product of the letters
of the atoms whose center lies in `[a, b)`. -/
noncomputable def cprod (L : ℕ × ℕ × P → TMat k) (a b : ℝ) (x : X) : TMat k :=
  lprod (((cStarts A x a b).sort (· ≤ ·)).map fun s => L (A.locate x s))

variable {A} {x : X}

theorem mem_cStarts {a b : ℝ} {s : ℕ} :
    s ∈ cStarts A x a b ↔ s ∈ A.starts x ∧ a ≤ A.center x s ∧ A.center x s < b := by
  classical
  rw [cStarts, mem_filter]

theorem cStarts_subset (a b : ℝ) : cStarts A x a b ⊆ A.starts x := fun _ hs =>
  (mem_cStarts.1 hs).1

private theorem sat_mass_eq {s : ℕ} (hs : s ∈ A.starts x) :
    (A.mass x s : ℝ) = A.stop x s - s := by
  rw [mass_of_mem (mem_starts.1 hs).1, Nat.cast_sub (lt_stop (mem_starts.1 hs).2).le]

/-- The left end of an atom is its center minus half its mass. -/
theorem center_sub_start {s : ℕ} (hs : s ∈ A.starts x) :
    A.center x s - s = (A.mass x s : ℝ) / 2 := by
  rw [sat_mass_eq hs, center]
  ring

/-- The right end of an atom is its center plus half its mass. -/
theorem stop_sub_center {s : ℕ} (hs : s ∈ A.starts x) :
    (A.stop x s : ℝ) - A.center x s = (A.mass x s : ℝ) / 2 := by
  rw [sat_mass_eq hs, center]
  ring

/-- **Centers increase with the atoms.** -/
theorem center_lt_center {s t : ℕ} (hs : s ∈ A.starts x) (ht : t ∈ A.starts x)
    (hst : s < t) : A.center x s < A.center x t := by
  have h : (A.stop x s : ℝ) ≤ t := by exact_mod_cast stop_le (mem_starts.1 ht).1 hst
  linarith [center_lt_stop hs, start_lt_center ht]

theorem lt_of_center_lt_center {s t : ℕ} (hs : s ∈ A.starts x) (ht : t ∈ A.starts x)
    (h : A.center x s < A.center x t) : s < t := by
  rcases lt_trichotomy s t with hst | rfl | hst
  · exact hst
  · exact absurd h (lt_irrefl _)
  · exact absurd (center_lt_center ht hs hst) (not_lt.2 h.le)

private theorem sat_center_le_center {s t : ℕ} (hs : s ∈ A.starts x) (ht : t ∈ A.starts x)
    (hst : s ≤ t) : A.center x s ≤ A.center x t := by
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  · exact (center_lt_center hs ht hst).le

/-- **Two atoms centered in a window have mass below twice its length.** -/
theorem mass_lt_of_two {a b : ℝ} {s t : ℕ} (hs : s ∈ cStarts A x a b)
    (ht : t ∈ cStarts A x a b) (hst : s ≠ t) : (A.mass x s : ℝ) < 2 * (b - a) := by
  obtain ⟨hs, hsa, hsb⟩ := mem_cStarts.1 hs
  obtain ⟨ht, hta, htb⟩ := mem_cStarts.1 ht
  have hms := center_sub_start hs
  have hms' := stop_sub_center hs
  have hmt := center_sub_start ht
  have hmt' := stop_sub_center ht
  have hpos : (0 : ℝ) < A.mass x t := by exact_mod_cast mass_pos (mem_starts.1 ht).2
  rcases lt_or_gt_of_ne hst with h | h
  · have h' : (A.stop x s : ℝ) ≤ t := by exact_mod_cast stop_le (mem_starts.1 ht).1 h
    linarith
  · have h' : (A.stop x t : ℝ) ≤ s := by exact_mod_cast stop_le (mem_starts.1 hs).1 h
    linarith

/-- An atom right of a boundary `g` has mass at most twice the distance from `g` to its
center. -/
theorem mass_le_of_le_start {g s : ℕ} (hs : s ∈ A.starts x) (hgs : g ≤ s) :
    (A.mass x s : ℝ) ≤ 2 * (A.center x s - g) := by
  have h : (g : ℝ) ≤ s := by exact_mod_cast hgs
  linarith [center_sub_start hs]

/-- An atom left of a boundary `g` has mass at most twice the distance from its center
to `g`. -/
theorem mass_le_of_stop_le {g s : ℕ} (hs : s ∈ A.starts x) (hsg : A.stop x s ≤ g) :
    (A.mass x s : ℝ) ≤ 2 * (g - A.center x s) := by
  have h : (A.stop x s : ℝ) ≤ g := by exact_mod_cast hsg
  linarith [stop_sub_center hs]

theorem cStarts_split {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) :
    cStarts A x a b = cStarts A x a m ∪ cStarts A x m b := by
  ext s
  simp only [mem_union, mem_cStarts]
  constructor
  · rintro ⟨hs, h1, h2⟩
    by_cases hm : A.center x s < m
    · exact Or.inl ⟨hs, h1, hm⟩
    · exact Or.inr ⟨hs, le_of_not_gt hm, h2⟩
  · rintro (⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩)
    · exact ⟨hs, h1, h2.trans_le hmb⟩
    · exact ⟨hs, ham.trans h1, h2⟩

/-- Atoms centered left of `m` precede atoms centered right of `m`. -/
theorem lt_of_mem_cStarts {a m b : ℝ} {s t : ℕ} (hs : s ∈ cStarts A x a m)
    (ht : t ∈ cStarts A x m b) : s < t := by
  obtain ⟨hs, -, hsm⟩ := mem_cStarts.1 hs
  obtain ⟨ht, htm, -⟩ := mem_cStarts.1 ht
  exact lt_of_center_lt_center hs ht (hsm.trans_le htm)

/-- **The word splits at every real point.** -/
theorem cprod_split (L : ℕ × ℕ × P → TMat k) {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (x : X) :
    cprod A L a b x = tmul (cprod A L a m x) (cprod A L m b x) := by
  unfold cprod
  rw [cStarts_split ham hmb, sort_union_of_lt, List.map_append, lprod_append]
  intro s hs t ht
  exact lt_of_mem_cStarts hs ht

theorem cprod_of_empty (L : ℕ × ℕ × P → TMat k) {a b : ℝ} (h : cStarts A x a b = ∅) :
    cprod A L a b x = tone k := by
  simp [cprod, h]

theorem cprod_single (L : ℕ × ℕ × P → TMat k) {a b : ℝ} {s : ℕ} (h : cStarts A x a b = {s}) :
    cprod A L a b x = L (A.locate x s) := by
  simp [cprod, h]

theorem isUtri_cprod {L : ℕ × ℕ × P → TMat k} (hL : ∀ w, IsUtri (L w)) (a b : ℝ) (x : X) :
    IsUtri (cprod A L a b x) :=
  isUtri_lprod fun M hM => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hM
    exact hL _

/-- The center-assigned word is an ordered product `linProd`. -/
theorem cprod_eq_linProd (L : ℕ × ℕ × P → TMat k) (a b : ℝ) (x : X) :
    cprod A L a b x = linProd (fun i : Fin (cStarts A x a b).card =>
      L (A.locate x ((cStarts A x a b).orderEmbOfFin rfl i))) _ id := by
  rw [← lprod_ofFn]
  unfold cprod
  congr 1
  apply List.ext_get (by simp [length_sort])
  intro i h₁ h₂
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn, id_eq,
    orderEmbOfFin_apply, Fin.getElem_fin]

/-- **On a whole-atom window** the centered atoms are the atoms of the subhost. -/
theorem cStarts_eq_subStarts {g₁ g₂ : ℕ} (h₁ : g₁ ∈ A.bd x) (h₂ : g₂ ∈ A.bd x) :
    cStarts A x g₁ g₂ = subStarts A x (g₁, g₂) := by
  ext s
  rw [mem_cStarts, mem_subStarts]
  constructor
  · rintro ⟨hs, h1, h2⟩
    exact ⟨hs, le_of_le_center h₁ hs h1, lt_of_center_lt hs h2⟩
  · rintro ⟨hs, h1, h2⟩
    have h1' : (g₁ : ℝ) ≤ s := by exact_mod_cast h1
    have h2' : (A.stop x s : ℝ) ≤ g₂ := by exact_mod_cast stop_le h₂ h2
    exact ⟨hs, h1'.trans (start_lt_center hs).le, (center_lt_stop hs).trans_le h2'⟩

theorem cprod_eq_hprod (L : ℕ × ℕ × P → TMat k) {g₁ g₂ : ℕ} (h₁ : g₁ ∈ A.bd x)
    (h₂ : g₂ ∈ A.bd x) : cprod A L g₁ g₂ x = hprod A L (g₁, g₂) x := by
  rw [cprod, cStarts_eq_subStarts h₁ h₂]
  rfl

/-- **The span of a window**: its centered atoms are the atoms of the whole-atom subhost from
the first centered atom to the end of the last. -/
theorem cStarts_eq_subStarts_span {a b : ℝ} (h : (cStarts A x a b).Nonempty) :
    cStarts A x a b =
      subStarts A x ((cStarts A x a b).min' h, A.stop x ((cStarts A x a b).max' h)) := by
  have hmin := (cStarts_subset a b) ((cStarts A x a b).min'_mem h)
  have hmax := (cStarts_subset a b) ((cStarts A x a b).max'_mem h)
  obtain ⟨-, hmina, -⟩ := mem_cStarts.1 ((cStarts A x a b).min'_mem h)
  obtain ⟨-, -, hmaxb⟩ := mem_cStarts.1 ((cStarts A x a b).max'_mem h)
  ext s
  rw [mem_subStarts]
  constructor
  · intro hs
    exact ⟨cStarts_subset a b hs, min'_le _ _ hs,
      (le_max' _ _ hs).trans_lt (lt_stop (mem_starts.1 hmax).2)⟩
  · rintro ⟨hs, h1, h2⟩
    have h2' : s ≤ (cStarts A x a b).max' h := by
      by_contra hlt
      exact absurd (stop_le (mem_starts.1 hs).1 (not_le.1 hlt)) (not_le.2 h2)
    exact mem_cStarts.2 ⟨hs, hmina.trans (sat_center_le_center hmin hs h1),
      (sat_center_le_center hs hmax h2').trans_lt hmaxb⟩

theorem cprod_eq_hprod_span (L : ℕ × ℕ × P → TMat k) {a b : ℝ} (h : (cStarts A x a b).Nonempty) :
    cprod A L a b x =
      hprod A L ((cStarts A x a b).min' h, A.stop x ((cStarts A x a b).max' h)) x := by
  conv_lhs => rw [cprod, cStarts_eq_subStarts_span h]
  rfl

/-! ## Saturation of center-assigned words -/

variable {L : ℕ × ℕ × P → TMat (k + 4)}

/-- **Saturation persists under contiguous extension** of the window. -/
theorem sat_cprod_mono (hL : ∀ w, IsPure (L w)) (τ : ℝ) {a b a' b' : ℝ} (ha : a' ≤ a)
    (hab : a ≤ b) (hb : b ≤ b') (h : Sat τ (cprod A L a b x)) : Sat τ (cprod A L a' b' x) := by
  have hU : ∀ c d, IsUtri (cprod A L c d x) := fun c d =>
    isUtri_cprod (fun w => (hL w).toIsUtri) c d x
  have hR : widest (cprod A L a b x) ≤ widest (cprod A L a b' x) := by
    rw [cprod_split L hab hb x]
    unfold widest
    rw [cprod_eq_linProd L a b x]
    exact pure_linProd_switchingBound_tmul_right (fun _ => hL _) id (hU b b') (Fin.zero_le _)
  have hLt : widest (cprod A L a b' x) ≤ widest (cprod A L a' b' x) := by
    rw [cprod_split L ha (hab.trans hb) x]
    unfold widest
    rw [cprod_eq_linProd L a b' x]
    exact pure_linProd_switchingBound_tmul_left (fun _ => hL _) id (hU a' a) (Fin.le_last _)
  exact h.trans_le (hR.trans hLt)

/-- A word of at most one atom is unsaturated. -/
theorem not_sat_cprod_of_card_le_one (hL : ∀ w, IsPure (L w)) (τ : ℝ) {a b : ℝ}
    (h : (cStarts A x a b).card ≤ 1) : ¬ Sat τ (cprod A L a b x) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · rw [cprod_of_empty L (card_eq_zero.1 h0)]
    exact not_sat_tone τ
  · obtain ⟨s, hs⟩ := card_eq_one.1 h1
    rw [cprod_single L hs]
    exact not_sat_of_isPure (hL _) τ

/-- A saturated word has at least two atoms. -/
theorem two_le_card_of_sat (hL : ∀ w, IsPure (L w)) {τ a b : ℝ} (h : Sat τ (cprod A L a b x)) :
    2 ≤ (cStarts A x a b).card := by
  by_contra hc
  exact not_sat_cprod_of_card_le_one hL τ (by omega) h

/-- The top entry of a pure word is at most its widest switch. -/
theorem top_le_widest (hL : ∀ w, IsPure (L w)) (a b : ℝ) (x : X) :
    cprod A L a b x 0 (Fin.last (k + 3)) ≤ widest (cprod A L a b x) := by
  unfold widest
  rw [cprod_eq_linProd L a b x]
  exact pure_linProd_le_switchingBound (fun _ => hL _) id (Fin.zero_le _)
    (by simp [Fin.le_def]) (Fin.le_last _)

/-- **An unsaturated pure word has top entry at most the threshold.** -/
theorem top_le_of_not_sat (hL : ∀ w, IsPure (L w)) {τ a b : ℝ}
    (h : ¬ Sat τ (cprod A L a b x)) : cprod A L a b x 0 (Fin.last (k + 3)) ≤ τ :=
  (top_le_widest hL a b x).trans (le_of_not_gt h)

end Center

/-- **The capped top of a product whose factors have small tops** (`hid:hull-cross`): it is the
capped best cross through an interior state. -/
theorem capValue_top_tmul_eq_cross {M N : TMat (k + 4)} (hM : IsUtri M) (hN : IsUtri N)
    {τ : ℝ} (hMτ : M 0 (Fin.last (k + 3)) ≤ τ) (hNτ : N 0 (Fin.last (k + 3)) ≤ τ) :
    capValue τ (tmul M N 0 (Fin.last (k + 3))) =
      capValue τ ((Finset.Ioo 0 (Fin.last (k + 3))).sup fun t =>
        M 0 t + N t (Fin.last (k + 3))) := by
  classical
  set f : Fin (k + 4) → Trop := fun t => M 0 t + N t (Fin.last (k + 3)) with hf
  have huniv : (Finset.univ : Finset (Fin (k + 4))) =
      insert 0 (insert (Fin.last (k + 3)) (Finset.Ioo 0 (Fin.last (k + 3)))) := by
    ext v
    simp only [mem_univ, mem_insert, mem_Ioo, true_iff]
    by_cases h0 : v = 0
    · exact Or.inl h0
    by_cases hl : v = Fin.last (k + 3)
    · exact Or.inr (Or.inl hl)
    exact Or.inr (Or.inr ⟨(Fin.pos_iff_ne_zero' v).2 h0, Fin.lt_last_iff_ne_last.2 hl⟩)
  have h0 : capValue τ (f 0) = ⊥ := capValue_of_le (by simpa [hf, hM.diag] using hNτ)
  have hl : capValue τ (f (Fin.last (k + 3))) = ⊥ :=
    capValue_of_le (by simpa [hf, hN.diag] using hMτ)
  change capValue τ (Finset.univ.sup f) = capValue τ ((Finset.Ioo 0 (Fin.last (k + 3))).sup f)
  rw [huniv, sup_insert, sup_insert, capValue_sup, capValue_sup, h0, hl, bot_sup_eq,
    bot_sup_eq]

end MonoidProduct.HiddenAtoms.Unitriangular
