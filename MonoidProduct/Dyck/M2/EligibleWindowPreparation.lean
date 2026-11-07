import MonoidProduct.Dyck.M2.EligibleWindowLabels
import MonoidProduct.Dyck.M2.EligibleHostPreparation
import MonoidProduct.Dyck.M2.LabelGramPushforward

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual eligible separator Gram data on every public physical window -/
namespace MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix
open scoped Matrix

/-- Reindex a host separator into its original physical window, preserving every exact
Gram identity, geometric load, and balanced-progress guarantee. -/
theorem EligibleSeparatorGramData.window_pullback {n M : ℕ} {C g : ℝ}
    (J : Window) (hhi : J.hi ≤ n) (hJ : J.lo ≤ J.hi) (S : Finset ℕ)
    (D : EligibleSeparatorGramData J.length (hostWindow J.length) (windowMask J S) M C g) :
    Nonempty (EligibleSeparatorGramData n J S M C g) := by
  classical
  let r : M2Word n → M2Word J.length := fun x => physicalWindowWord (extendWord x) J
  let f := EligibleLabel.map (windowEmb J hhi)
  obtain ⟨Q, hQ, hQr, hQc⟩ := exists_queryGram_pullback (windowEmb J hhi) D.prep_psd
  have hr (x : M2Word n) : r x = x ∘ windowEmb J hhi := physicalWindowWord_comp J hhi x
  have hg (x : M2Word n) := physicalWindowWord_host_geometry (extendWord x) J S hJ
  let mass := pushLabelGram r f D.mass
  refine ⟨{
    mass := mass
    prep := Q
    mass_psd := pushLabelGram_posSemidef r f D.mass D.mass_psd
    prep_psd := hQ
    normalized := ?_
    supported := ?_
    prep_factor := ?_
    prep_load := ?_
    no_small_split := ?_
    progress := ?_
  }⟩
  · intro x
    exact (sum_pushLabelGram r f D.mass x x).trans (D.normalized (r x))
  · intro p x y hxy
    obtain ⟨q, hq, hqxy⟩ := pushLabelGram_nonzero r f D.mass p x y hxy
    obtain ⟨hx, hy⟩ := D.supported q (r x) (r y) hqxy
    subst p
    exact ⟨(eligibleLabel_window_valid J hhi hJ S x q).mpr hx,
      (eligibleLabel_window_valid J hhi hJ S y q).mpr hy⟩
  · intro x y
    rw [hQr, ← hr x, ← hr y, D.prep_factor]
    congr 1
    exact (sum_pushLabelGram r f D.mass x y).symm
  · intro side x
    rw [hQc, ← hr x]
    have h := D.prep_load side (r x)
    dsimp only [r] at h
    rw [(hg x).1, (hg x).2.1, (hg x).2.2.2] at h
    exact h
  · intro x hx i j
    by_contra hne
    obtain ⟨p, hp, hpx⟩ := pushLabelGram_nonzero r f D.mass (.split i j) x x hne
    have hs : localActiveCount (r x) (hostWindow J.length) (windowMask J S) < M := by
      change localActiveCount (physicalWindowWord (extendWord x) J) _ _ < M
      rw [(hg x).2.1]
      exact hx
    cases p with
    | pair a b sign => cases hp
    | zero => cases hp
    | fail => cases hp
    | split a b => exact hpx (D.no_small_split (r x) hs a b)
  · intro x hx
    have hs : M ≤ localActiveCount (r x) (hostWindow J.length) (windowMask J S) := by
      change M ≤ localActiveCount (physicalWindowWord (extendWord x) J) _ _
      rw [(hg x).2.1]
      exact hx
    have hd := D.progress (r x) hs
    have heq := pushLabelGram_weighted_sum r f D.mass x x
      (fun p => if EligibleProgress J S x p then (1 : ℝ) else 0)
    simp only [ite_mul, one_mul, zero_mul] at heq
    change (∑ p, if EligibleProgress J S x p then mass p x x else 0) = _ at heq
    rw [heq]
    convert hd using 1
    apply Finset.sum_congr rfl
    intro p _
    have hp := eligibleLabel_window_progress J hhi hJ S x p
    change (if EligibleProgress J S x (f p) then D.mass p (r x) (r x) else 0) = _
    by_cases h : EligibleProgress J S x (f p)
    · have h' : EligibleProgress (hostWindow J.length) (windowMask J S) (r x) p := hp.mp h
      simp only [ite_eq_left h, ite_eq_left h']
    · have h' : ¬EligibleProgress (hostWindow J.length) (windowMask J S) (r x) p :=
        fun hc => h (hp.mpr hc)
      simp only [ite_eq_right h, ite_eq_right h']

/-- The actual purified separator supplies local Gram data on every nonempty eligible
physical window, with no density assumption and no assumed recursive dual. -/
theorem exists_eligibleWindowGramData {n : ℕ} (J : Window) (S : Finset ℕ)
    (hhi : J.hi ≤ n) (hk : 0 < eligibleSize J S) :
    Nonempty (EligibleSeparatorGramData n J S 128 8000000000000 (1 / 4)) := by
  have hJ : J.lo ≤ J.hi := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hk
    have hi' := (mem_eligible.mp hi).2
    omega
  have hcard : 0 < (windowMask J S).card := by rw [windowMask_card J S hJ]; exact hk
  have hD := exists_eligibleHostGramData hcard (windowEnumeration J S)
    (windowEnumeration_strictMono J S)
  rw [windowEnumeration_listMask] at hD
  obtain ⟨D⟩ := hD
  exact D.window_pullback J hhi hJ S

/-- Every recursive nonempty subwindow has actual local eligible Gram data on the
original physical query coordinates. -/
theorem exists_eligibleSubwindowGramData {n : ℕ} (J : Window) (S : Finset ℕ)
    (hhi : J.hi ≤ n) (H : Window) (hH : H.Within J) (hk : 0 < eligibleSize H S) :
    Nonempty (EligibleSeparatorGramData n H S 128 8000000000000 (1 / 4)) :=
  exists_eligibleWindowGramData H S (hH.2.trans hhi) hk

end MonoidProduct.M2
