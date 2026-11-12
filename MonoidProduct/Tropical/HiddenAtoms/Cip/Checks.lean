import MonoidProduct.Tropical.HiddenAtoms.Cip.Unit

set_option linter.style.header false

/-!
# Regression checks for hidden colored inversion

* `unit_hasProfile_CIP`: on ordinary unit atoms, hidden colored inversion gives a
  clean profile `2 cipConst √n` for ordinary colored inversion, with no dependence on
  the finite value alphabet.
* `classify_of_compat`: on a compatible subhost every band outcome is the negative
  terminal answer (the band of any atom is the whole subhost).
* `cip_empty`: an empty subhost has no inversion.
* `inv_order`: a red atom before a blue atom of larger value is an inversion, while
  the same records in the opposite order are not (when they are the only colored
  atoms): the target sees the atom order, not only the values.
-/

namespace MonoidProduct.HiddenAtoms.Cip.Checks

open Finset MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.HiddenAtoms.Cip MonoidProduct.Tropical.ExactHistory
open MonoidProduct.HiddenAtoms.NeighborOr (State valid rank subStarts mem_subStarts)
open MonoidProduct.ColoredInversion (CRecord CWord CIP)

/-- **Ordinary colored inversion through unit atoms**: a clean profile
`2 cipConst √n`, uniform in the finite totally ordered alphabet `V`. -/
theorem unit_hasProfile_CIP {V : Type} [Fintype V] [LinearOrder V] (n : ℕ) :
    HasProfile (id : CWord n V → Fin n → CRecord V) (CIP n)
      (fun _ => cipConst * 2 * Real.sqrt n) := by
  classical
  have h := hasProfile_cip (unit_hasLocator (read := (id : CWord n V → Fin n → CRecord V))
    (φ := id)) (by norm_num) recU
  have hf : (fun x => cip (unitPartition (id : CWord n V → Fin n → CRecord V) id) recU
      ((unitPartition (id : CWord n V → Fin n → CRecord V) id).lo,
        (unitPartition (id : CWord n V → Fin n → CRecord V) id).hi) x) = CIP n :=
    funext unit_cip_eq
  rw [hf] at h
  change HasProfile _ _ (fun _ => cipConst * 2 * Real.sqrt ((n - 0 : ℕ) : ℝ)) at h
  simpa only [Nat.sub_zero] using h

variable {X P : Type} {A : Partition X P} {rec : ℕ × ℕ × P → CRecord ℝ} {x : X}

/-- **On a compatible subhost every band outcome is negative.** -/
theorem classify_of_compat {u : State} (hu : valid A u x) (hc : Compat A rec x u.1 u.2)
    {s : ℕ} (hs : s ∈ subStarts A x u) : classify A rec u x s = .term false := by
  obtain ⟨⟨hsb, -⟩, hs1, hs2⟩ := mem_subStarts.1 hs
  have hr := rad_spec (rec := rec) hsb hu.2.2 hs2
  have hrad : rad A rec u.2 x s = u.2 :=
    le_antisymm hr.2.1 (le_rad hu.2.2 hs2 le_rfl (compat_mono hc hs1 le_rfl))
  have hb := bandL_spec (rec := rec) hu.2.2 hu.1
  have hband : bandL A rec u.1 u.2 x = u.1 :=
    le_antisymm (bandL_le hu.2.1 le_rfl hu.1 hc) hb.1
  simp [classify, classifyOf, rout, lout, hrad, hband]

/-- **An empty subhost has no inversion.** -/
theorem cip_empty (a : ℕ) : cip A rec (a, a) x = false := by
  simp only [cip, decide_eq_false_iff_not]
  rintro ⟨s, hs, -⟩
  obtain ⟨-, h1, h2⟩ := mem_subStarts.1 hs
  exact absurd (h1.trans_lt h2) (lt_irrefl a)

/-- **The target sees the atom order.** -/
theorem inv_order {u : State} {s s' : ℕ} (hs : s ∈ subStarts A x u)
    (hs' : s' ∈ subStarts A x u) (hlt : s < s') {α β : ℝ} (hαβ : α < β) :
    (rec (A.locate x s) = .red α → rec (A.locate x s') = .blue β → cip A rec u x = true) ∧
    (rec (A.locate x s) = .blue β → rec (A.locate x s') = .red α →
      (∀ t ∈ subStarts A x u, t ≠ s → t ≠ s' → rec (A.locate x t) = .idle) →
      cip A rec u x = false) := by
  refine ⟨fun hr hb => ?_, fun hb hr hidle => ?_⟩
  · simp only [cip, decide_eq_true_eq]
    exact ⟨s, hs, s', hs', hlt, α, β, hr, hb, hαβ⟩
  · simp only [cip, decide_eq_false_iff_not]
    rintro ⟨t, ht, t', ht', htt', α', β', hα', hβ', -⟩
    have h1 : t = s' := by
      by_contra h
      by_cases hts : t = s
      · rw [hts, hb] at hα'
        cases hα'
      · rw [hidle t ht hts h] at hα'
        cases hα'
    have h2 : t' = s := by
      by_contra h
      by_cases hts : t' = s'
      · rw [hts, hr] at hβ'
        cases hβ'
      · rw [hidle t' ht' h hts] at hβ'
        cases hβ'
    omega

end MonoidProduct.HiddenAtoms.Cip.Checks
