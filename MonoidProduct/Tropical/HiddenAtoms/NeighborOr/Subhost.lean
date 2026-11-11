import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Recursion

set_option linter.style.header false

/-!
# Hidden neighbour OR on a whole-atom subhost

`hasProfile_target_valid`: on the promise of the inputs for which `[a, b)` is a
whole-atom subhost, the neighbour OR of the subhost has profile
`10^7 c √(b - a)`.  It is `hasProfile_neighborOr` for the partition restricted
to the subhost (`Partition.restrict`, after restricting the promise), whose
locator is inherited (`HasLocator.restrict`); the restricted target coincides
with the target of the subhost (`target_restrict`).
-/

namespace MonoidProduct.HiddenAtoms.NeighborOr

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical.ExactHistory

variable {X P : Type} {A : Partition X P}

section Restrict

variable {Y : Type} (e₀ : Y → X) {a b : ℕ} (hab : a ≤ b) (ha : ∀ y, a ∈ A.bd (e₀ y))
  (hb : ∀ y, b ∈ A.bd (e₀ y))

theorem subStarts_restrict (y : Y) :
    subStarts ((A.comap e₀).restrict a b hab ha hb) y (a, b) = subStarts A (e₀ y) (a, b) := by
  ext s
  simp only [subStarts, Finset.mem_filter, mem_starts]
  have hbh : b ≤ A.hi := le_hi_of_mem (hb y)
  constructor
  · rintro ⟨⟨h1, -⟩, h2, h3⟩
    exact ⟨⟨(mem_restrict_bd (A := A.comap e₀)).1 h1 |>.1, by omega⟩, h2, h3⟩
  · rintro ⟨⟨h1, -⟩, h2, h3⟩
    exact ⟨⟨(mem_restrict_bd (A := A.comap e₀)).2 ⟨h1, h2, by omega⟩, h3⟩, h2, h3⟩

/-- **The restricted target is the target of the subhost.** -/
theorem target_restrict (v : ℕ × ℕ × P → Bool) (e : ℕ × ℕ × P → ℕ × ℕ × P → Bool) (y : Y) :
    target ((A.comap e₀).restrict a b hab ha hb) v e (a, b) y = target A v e (a, b) (e₀ y) := by
  classical
  have hiff : (∃ s ∈ subStarts ((A.comap e₀).restrict a b hab ha hb) y (a, b),
      Hit ((A.comap e₀).restrict a b hab ha hb) v e (a, b) y s) ↔
      ∃ s ∈ subStarts A (e₀ y) (a, b), Hit A v e (a, b) (e₀ y) s := by
    rw [subStarts_restrict]
    refine exists_congr fun s => and_congr_right fun hs => ?_
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
    change a ≤ s at h1
    change s < b at h2
    have hloc : ((A.comap e₀).restrict a b hab ha hb).locate y s = A.locate (e₀ y) s :=
      restrict_locate (A := A.comap e₀) h1 h2
    have hnext : ((A.comap e₀).restrict a b hab ha hb).nextB y s = A.nextB (e₀ y) s :=
      restrict_stop (A := A.comap e₀) h1 h2
    unfold Hit
    rw [hloc, hnext]
    refine or_congr_right (and_congr_right fun hlt => ?_)
    change A.nextB (e₀ y) s < b at hlt
    have hs' : s < A.nextB (e₀ y) s :=
      lt_nextB ((mem_starts.1 (Finset.mem_filter.1 hs).1).2)
    have hl2 : ((A.comap e₀).restrict a b hab ha hb).locate y (A.nextB (e₀ y) s) =
        A.locate (e₀ y) (A.nextB (e₀ y) s) :=
      restrict_locate (A := A.comap e₀) (le_trans h1 hs'.le) hlt
    rw [hl2]
  simp only [target]
  exact Bool.eq_iff_iff.2 (by simpa only [decide_eq_true_eq] using hiff)

end Restrict

variable {I S : Type} [Fintype I] [DecidableEq S] [Fintype X] [DecidableEq P]

/-- **Neighbour OR on a whole-atom subhost**, on its own promise. -/
theorem hasProfile_target_valid {read : X → I → S} {c : ℝ} (hloc : A.HasLocator read c)
    (hc : 0 ≤ c) (v : ℕ × ℕ × P → Bool) (e : ℕ × ℕ × P → ℕ × ℕ × P → Bool) (u : State) :
    HasProfile (fun x : {x // valid A u x} => read x.1) (fun x => target A v e u x.1)
      (fun _ => 10 ^ 7 * c * Real.sqrt (rank u)) := by
  classical
  rcases isEmpty_or_nonempty {x // valid A u x} with hY | ⟨⟨y₀, hy₀⟩⟩
  · exact Partition.hasProfile_of_isEmpty _ _ _
  obtain ⟨a, b⟩ := u
  have hab : a ≤ b := hy₀.1
  have ha : ∀ y : {x // valid A (a, b) x}, a ∈ A.bd y.1 := fun y => y.2.2.1
  have hb : ∀ y : {x // valid A (a, b) x}, b ∈ A.bd y.1 := fun y => y.2.2.2
  have hloc' := (hloc.comap (Subtype.val : {x // valid A (a, b) x} → X)).restrict hab ha hb
  have h := hasProfile_neighborOr hloc' hc v e
  have hfun := target_restrict (A := A) (Subtype.val : {x // valid A (a, b) x} → X) hab ha hb v e
  refine (h.ofKer fun y₁ y₂ => ?_).mono fun _ => le_of_eq rfl
  change target _ v e (a, b) y₁ = target _ v e (a, b) y₂ ↔ _
  rw [hfun y₁, hfun y₂]

end MonoidProduct.HiddenAtoms.NeighborOr
