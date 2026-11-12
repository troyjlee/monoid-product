import MonoidProduct.Tropical.HiddenAtoms.Utri.MacroRound
import MonoidProduct.Tropical.HiddenAtoms.Utri.MacroWords

set_option linter.style.header false

/-!
# Strongly paid containing-block access for macro-atoms

`hid:macro-locator` of `square-root-products-and-optimization.tex`, for pure letters of width
`k + 4`, assuming the full products of pure width `k + 3`.

* `macroLocate A L τ q p x`: the boundaries named by the last round of the doubling search for
  `p` (`MacroSearch`, `MacroRound`), and the payload computed from its incident hulls
  (`MacroPayload`, `MacroWords`).
  On an input whose last hull is `q` it is the containing macro-atom of `p` with its capped
  source word (`macroLocate_eq`).
* `hasLocator_macroPart`: on every promise whose inputs all have last hull `q`, the macro-atom
  partition has the containing-atom locator with coefficient `locConst C (1 + K) c`,
  `locConst C = 20000 accConst C` (`hid:macro-profile`).  The search transcript, then the
  payload on each fiber of the transcript; the search costs `5000 a √(2^firstDone) ≤
  5000 a √(2 D_i)` and the payload `200 a √D_i`, with `a = accConst C (1 + K) c`, and the output
  doubles the sum.  The hull addresses, endpoints and the excluded last hull are fixed by the
  exact histories; nothing is assumed about free access to derived products.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.CappedProduct MonoidProduct.Tropical.ExactHistory

/-- The coefficient of the macro-atom locator. -/
def locConst (C : ℝ) : ℝ := 20000 * accConst C

theorem locConst_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ locConst C := by
  unfold locConst
  have := accConst_nonneg hC
  positivity

section Semantics

variable {k D : ℕ} {X P : Type} (A : Partition X P) (L : ℕ × ℕ × P → TMat (k + 4)) (τ : ℝ)
  (q : DyadicNode D)

/-- **The paid located macro-atom** of `p`: the boundaries named by the last round of the
search, and the payload from its incident hulls. -/
noncomputable def macroLocate (p : ℕ) (x : X) : ℕ × ℕ × TMat (k + 4) :=
  (leftEnd A (round A L τ q p (firstDone A L τ q p x) x),
    rightEnd A (round A L τ q p (firstDone A L τ q p x) x),
    payload A L τ q (round A L τ q p (firstDone A L τ q p x) x).1
      (round A L τ q p (firstDone A L τ q p x) x).2 x)

variable {A L τ q} {x : X}

/-- **The paid located macro-atom is the containing macro-atom** with its capped source word,
on an input whose last hull is `q`. -/
theorem macroLocate_eq (hL : ∀ w, IsPure (L w)) (hq : IsLastHull A L τ x q)
    (hD : A.hi ≤ A.lo + 2 ^ D) {p : ℕ} (hp : A.lo ≤ p) (hp' : p < A.hi) :
    macroLocate A L τ q p x = (macroPart A L τ q).locate x p := by
  obtain ⟨h1, h2, h3, h4⟩ := round_correct hL hq hp hp' (done_firstDone hL hq hD hp hp')
  have hpay := payload_eq (lft := (round A L τ q p (firstDone A L τ q p x) x).1)
    (rgt := (round A L τ q p (firstDone A L τ q p x) x).2) hL hq hD hp' h1 h2 h3 h4
  rw [macroLocate, Partition.locate, macroPart_pay, ← hpay, h1, h2]

/-- The search transcript is never empty. -/
private theorem ml_search_ne_nil (p : ℕ) (x : X) : search A L τ q p 0 x ≠ [] := by
  rw [search]
  exact List.cons_ne_nil _ _

/-- The last round of the search is a function of the transcript. -/
private theorem ml_round_congr (p : ℕ) {x y : X}
    (h : search A L τ q p 0 x = search A L τ q p 0 y) :
    round A L τ q p (firstDone A L τ q p x) x = round A L τ q p (firstDone A L τ q p y) y := by
  rw [← getLast_search p (ml_search_ne_nil p x), ← getLast_search p (ml_search_ne_nil p y)]
  exact List.getLast_congr _ _ h

end Semantics

section Cost

variable {k D : ℕ} {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I] [DecidableEq S]
  {A : Partition X P} {read : X → I → S} {c K C : ℝ} {L : ℕ × ℕ × P → TMat (k + 4)}

/-- **Strongly paid containing-block access** (`hid:macro-locator`): on every promise whose
inputs all have last hull `q`, the macro-atom partition has the containing-atom locator with
coefficient `locConst C (1 + K) c` on the original physical source. -/
theorem hasLocator_macroPart (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ) (q : DyadicNode D)
    (hD : A.hi ≤ A.lo + 2 ^ D) {Y : Type} [Fintype Y] (e : Y → X)
    (he : ∀ y, IsLastHull A L τ (e y) q) :
    ((macroPart A L τ q).comap e).HasLocator (fun y => read (e y)) (locConst C * (1 + K) * c) := by
  classical
  intro p hp hp'
  have hpD : p < A.lo + 2 ^ D := lt_of_lt_of_le hp' hD
  have ha0 : 0 ≤ accConst C * (1 + K) * c :=
    mul_nonneg (mul_nonneg (accConst_nonneg hC) (by linarith)) hc
  have hκa : 4 * (K * c) ≤ accConst C * (1 + K) * c := by
    unfold accConst
    nlinarith [mul_nonneg (mul_nonneg hC (by linarith : (0 : ℝ) ≤ 1 + K)) hc]
  -- the transcript, then the payload on each fiber of the transcript
  have hsp := (hasProfile_search hP hC hc hK hS hL τ q hp hpD).seq
    (g := fun x => payload A L τ q (round A L τ q p (firstDone A L τ q p x) x).1
      (round A L τ q p (firstDone A L τ q p x) x).2 x)
    (d := fun x => payCost A q (accConst C * (1 + K) * c) (K * c)
      (round A L τ q p (firstDone A L τ q p x) x).1
      (round A L τ q p (firstDone A L τ q p x) x).2) fun T => by
    by_cases hT : ∃ x₀, search A L τ q p 0 x₀ = T
    · obtain ⟨x₀, hx₀⟩ := hT
      have hr : ∀ z : {x // search A L τ q p 0 x = T},
          round A L τ q p (firstDone A L τ q p z.1) z.1 =
            round A L τ q p (firstDone A L τ q p x₀) x₀ := fun z =>
        ml_round_congr p (z.2.trans hx₀.symm)
      refine (((hasProfile_payload hP hC hc hK hS hL τ q hD
        (round A L τ q p (firstDone A L τ q p x₀) x₀).1
        (round A L τ q p (firstDone A L τ q p x₀) x₀).2).comap
          (fun z : {x // search A L τ q p 0 x = T} => z.1)).ofKer fun z w => ?_).mono
            fun z => ?_
      · simp only [hr]
      · simp only [hr, le_refl]
    · exact (HasProfile.const _ _ fun z => absurd ⟨z.1, z.2⟩ hT).mono
        fun z => absurd ⟨z.1, z.2⟩ hT
  -- the located macro-atom is a function of the transcript and the payload
  have hout := hsp.output (fun x => macroLocate A L τ q p x) fun x y hxy => by
    have hs : search A L τ q p 0 x = search A L τ q p 0 y := congrArg Prod.fst hxy
    have hpl := congrArg Prod.snd hxy
    simp only at hpl
    unfold macroLocate
    rw [hpl, ml_round_congr p hs]
  refine ((hout.comap e).ofKer (g := fun y => ((macroPart A L τ q).comap e).locate y p)
    fun y w => ?_).mono fun y => ?_
  · rw [comap_locate, comap_locate, macroLocate_eq hL (he y) hD hp hp',
      macroLocate_eq hL (he w) hD hp hp']
  · obtain ⟨h1, h2, h3, h4⟩ :=
      round_correct hL (he y) hp hp' (done_firstDone hL (he y) hD hp hp')
    have hpc := payCost_le hL (he y) hp' h1 h2 h3 h4 ha0 hκa
    have hm : (2 : ℝ) ^ firstDone A L τ q p (e y) ≤
        2 * ((macroPart A L τ q).mass (e y) p : ℝ) := by
      exact_mod_cast two_pow_firstDone_le hL (he y) hp hp'
    have h2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hs : Real.sqrt ((2 : ℝ) ^ firstDone A L τ q p (e y)) ≤
        3 / 2 * Real.sqrt ((macroPart A L τ q).mass (e y) p) := by
      calc _ ≤ Real.sqrt (2 * ((macroPart A L τ q).mass (e y) p : ℝ)) := Real.sqrt_le_sqrt hm
        _ = Real.sqrt 2 * Real.sqrt ((macroPart A L τ q).mass (e y) p) :=
          Real.sqrt_mul (by norm_num) _
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    have hsm := mul_le_mul_of_nonneg_left hs ha0
    have hnn := mul_nonneg ha0 (Real.sqrt_nonneg ((macroPart A L τ q).mass (e y) p : ℝ))
    rw [comap_mass, locConst]
    linarith

end Cost

end MonoidProduct.HiddenAtoms.Unitriangular
