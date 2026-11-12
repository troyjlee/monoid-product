import MonoidProduct.Tropical.HiddenAtoms.Cip.Semantics
import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Subhost

set_option linter.style.header false

/-!
# Hidden colored inversion: extremum summaries

The extremum summary of a whole-atom subhost `[p, q)` (the maximum of `-α` over its
red atoms and of `β` over its blue atoms) has clean cost `ks c √(q - p)` on the
promise of the subhost, `ks = 400 (10^7 + 1536)` (`hasProfile_summ`).  Each
coordinate is the hidden maximum of a public score (`Chan.hasProfile_hiddenMax`,
`opt:chan` on hidden atoms, locator only) for the partition restricted to the
subhost; the restricted maximum is the maximum of the subhost (`maxG_restrict`).
No colored-inversion subroutine is used.
-/

namespace MonoidProduct.HiddenAtoms.Cip

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical.ExactHistory
open MonoidProduct.HiddenAtoms.NeighborOr (State valid rank subStarts)
open MonoidProduct.ColoredInversion (CRecord)

variable {X P : Type} {A : Partition X P} {rec : ℕ × ℕ × P → CRecord ℝ}

/-- The summary coefficient `ks = 400 (10^7 + 1536)`: two hidden maxima. -/
noncomputable def ks : ℝ := 400 * (10 ^ 7 + 1536)

theorem ks_pos : 0 < ks := by norm_num [ks]

section Restrict

variable {Y : Type} (e₀ : Y → X) {a b : ℕ} (hab : a ≤ b) (ha : ∀ y, a ∈ A.bd (e₀ y))
  (hb : ∀ y, b ∈ A.bd (e₀ y))

/-- **The restricted maximum is the maximum of the subhost.** -/
theorem maxG_restrict (g : ℕ × ℕ × P → Trop) (y : Y) :
    Chan.maxG ((A.comap e₀).restrict a b hab ha hb) g (a, b) y =
      Chan.maxG A g (a, b) (e₀ y) := by
  unfold Chan.maxG
  rw [NeighborOr.subStarts_restrict]
  refine Finset.sup_congr rfl fun s hs => ?_
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
  change a ≤ s at h1
  change s < b at h2
  have hloc : ((A.comap e₀).restrict a b hab ha hb).locate y s = A.locate (e₀ y) s :=
    restrict_locate (A := A.comap e₀) h1 h2
  rw [hloc]

end Restrict

variable {I S : Type} [Fintype I] [DecidableEq S] [Fintype X] [DecidableEq P]

/-- **The extremum summary of a whole-atom subhost** has clean cost `ks c √(q - p)` on
the promise of the subhost. -/
theorem hasProfile_summ {read : X → I → S} {c : ℝ} (hloc : A.HasLocator read c) (hc : 0 ≤ c)
    (p q : ℕ) :
    HasProfile (fun x : {x // valid A (p, q) x} => read x.1) (fun x => summ A rec x.1 p q)
      (fun _ => ks * c * Real.sqrt ((q - p : ℕ) : ℝ)) := by
  classical
  rcases isEmpty_or_nonempty {x // valid A (p, q) x} with hY | ⟨⟨y₀, hy₀⟩⟩
  · exact Partition.hasProfile_of_isEmpty _ _ _
  have hpq : p ≤ q := hy₀.1
  have ha : ∀ y : {x // valid A (p, q) x}, p ∈ A.bd y.1 := fun y => y.2.2.1
  have hb : ∀ y : {x // valid A (p, q) x}, q ∈ A.bd y.1 := fun y => y.2.2.2
  have hloc' := (hloc.comap (Subtype.val : {x // valid A (p, q) x} → X)).restrict hpq ha hb
  have h₁ := Chan.hasProfile_hiddenMax hloc' hc fun w => negRed (rec w)
  have h₂ := Chan.hasProfile_hiddenMax hloc' hc fun w => blueVal (rec w)
  have hf := maxG_restrict (A := A) (Subtype.val : {x // valid A (p, q) x} → X) hpq ha hb
  refine ((h₁.pair h₂).ofKer fun y₁ y₂ => ?_).mono fun _ => le_of_eq ?_
  · change (Chan.maxG _ _ (p, q) y₁, Chan.maxG _ _ (p, q) y₁) =
      (Chan.maxG _ _ (p, q) y₂, Chan.maxG _ _ (p, q) y₂) ↔ _
    rw [hf, hf, hf, hf]
    rfl
  · change 200 * (10 ^ 7 * c + 2 * (512 + 256) * c) * Real.sqrt ((q - p : ℕ) : ℝ) +
      200 * (10 ^ 7 * c + 2 * (512 + 256) * c) * Real.sqrt ((q - p : ℕ) : ℝ) =
      ks * c * Real.sqrt ((q - p : ℕ) : ℝ)
    rw [ks]
    ring

end MonoidProduct.HiddenAtoms.Cip
