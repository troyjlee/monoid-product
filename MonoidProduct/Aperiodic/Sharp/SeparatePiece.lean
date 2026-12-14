import MonoidProduct.Aperiodic.Sharp.SeparateDefs
import MonoidProduct.Aperiodic.CubeRoot.FirstEntry
import MonoidProduct.Tropical.ProfileCompose

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Obtaining a transcript for one piece

Every piece that enters the ideal is split at its first entry. The transcript
includes the quotient product, the trace with the crossing letter, and the
projected suffix product. Equality of these transcripts is enough to apply
the separated product estimate. No actual suffix product is needed here.
-/

namespace MonoidProduct.Sharp.Separate
open BlockTriangular QuantumQueryComplexity FirstEntry Tropical.ExactHistory

variable {M T : Type} [Monoid M] [Monoid T] [Fintype M] [DecidableEq M] [DecidableEq T]
  {I : Finset M} {φ : M →* T} {J : ReesIdeal M} {A D : ℝ}
  {S : Type} [Fintype S] [DecidableEq S] {n : ℕ}

private theorem entered (l : S → M) (hn : 0 < n) (x : Fin n → S)
    (hz : ReesQuot.proj J (wordProd l x) = ReesQuot.zero) :
    entryOf l (paidOf J l hn x) ∈ J.carrier ∧
    wordProd l x = entryOf l (paidOf J l hn x) *
      winProd l x (cutOf (paidOf J l hn x).1) n := by
  obtain ⟨i, hi, _, _, _, hc⟩ := conf_horizon_spec l x hz
  rw [entryOf_paidOf l hn x hz, cutOf_paidOf, hi]
  constructor
  · rw [← ReesQuot.proj_eq_zero_iff, winProd_succ, ReesQuot.proj_mul]
    exact hc
  · rw [wordProd_eq_winProd]
    exact (rangeProd_split _ (Nat.zero_le _) i.isLt).symm

private theorem projected_window (hT : DiagonalRootFamily T A) (φ : M →* T)
    (l : S → M) {a : ℕ} (ha : a ≤ n) :
    HasDual (fun x : Fin n → S => φ (winProd l x a n)) (A * Real.sqrt n) := by
  have he : a + (n - a) ≤ n := by omega
  have hp := (hT S (fun c => φ (l c)) (n - a)).pullback (winEmb_injective he)
  refine (hp.ofEq fun x => ?_).mono
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le n a))) hT.nonneg)
  rw [pullbackFun_apply]
  change wordProd (fun c => φ (l c)) (fun j => x (winEmb a (n - a) he j)) = _
  rw [← map_wordProd, wordProd_winEmb l x he, Nat.add_sub_of_le ha]

/-- The paid data for a nonempty piece with a proper ideal. -/
private def descriptor (J : ReesIdeal M) (φ : M →* T) (l : S → M) (hn : 0 < n)
    (x : Fin n → S) :=
  ((ReesQuot.proj J (wordProd l x), paidOf J l hn x),
    φ (winProd l x (cutOf (paidOf J l hn x).1) n))

private theorem descriptor_cost (hT : DiagonalRootFamily T A)
    (hQ : DiagonalRootFamily (ReesQuot J) D) (hD : 1 ≤ D)
    (φ : M →* T) (l : S → M) (hn : 0 < n) :
    HasDual (descriptor J φ l hn) (8 * (A + D) * Real.sqrt n) := by
  have hq : HasWordProdDualUpTo (fun c => ReesQuot.proj J (l c)) n D :=
    ⟨hQ.nonneg, fun m _ => hQ S (fun c => ReesQuot.proj J (l c)) m⟩
  have hp : HasDual (fun x : Fin n → S => ReesQuot.proj J (wordProd l x))
      (D * Real.sqrt n) :=
    (hq.apply le_rfl).ofEq fun x => ReesQuot.wordProd_proj l x
  have hf := hp.adaptiveCall_const (hasDual_paidOf l hn hq)
  have hg := hf.adaptiveCall
    (T := fun d (x : Fin n → S) => φ (winProd l x (cutOf d.2.1) n))
    (fun d => projected_window hT φ l (cutOf_le hn d.2.1))
  refine hg.mono ?_
  have hs : 1 ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  linarith [one_le_mul_of_one_le_of_one_le hD hs,
    mul_nonneg hT.nonneg (Real.sqrt_nonneg n)]

private theorem descriptor_compatible (l : S → M) (hn : 0 < n) (x y : Fin n → S)
    (he : descriptor J φ l hn x = descriptor J φ l hn y) :
    Compatible J.carrier φ (wordProd l x) (wordProd l y) := by
  unfold descriptor at he
  obtain ⟨he, ht⟩ := Prod.mk.inj he
  obtain ⟨hq, hp⟩ := Prod.mk.inj he
  by_cases hz : ReesQuot.proj J (wordProd l x) = ReesQuot.zero
  · obtain ⟨ha, hx⟩ := entered l hn x hz
    obtain ⟨_, hy⟩ := entered l hn y (hq.symm.trans hz)
    refine Or.inr ⟨_, ha, _, _, ht, hx, ?_⟩
    rw [hp]
    exact hy
  · exact Or.inl ((ReesQuot.proj_eq_iff_of_ne_zero hz).mp hq)

/-- The cost of obtaining one piece's descriptor. The descriptor may be
constant for an empty piece. For the whole ideal the identity is a common
factor, so the projection by itself suffices. -/
theorem piece (hne : I.Nonempty) (hideal : ∀ p {a : M}, a ∈ I → ∀ q, p * a * q ∈ I)
    (hD : 1 ≤ D) (hT : DiagonalRootFamily T A)
    (hQ : ∀ J : ReesIdeal M, J.carrier = I → DiagonalRootFamily (ReesQuot J) D)
    (φ : M →* T) (l : S → M) (n : ℕ) :
    ∃ (Y : Type) (_ : DecidableEq Y) (f : (Fin n → S) → Y),
      HasDual f (8 * (A + D) * Real.sqrt n) ∧
      ∀ x y, f x = f y → Compatible I φ (wordProd l x) (wordProd l y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Unit, inferInstance, fun _ => (), ?_, ?_⟩
    · exact (hasDual_const fun _ _ => rfl).mono (by simp)
    · exact fun x y _ => Or.inl (congrArg (wordProd l) (Subsingleton.elim x y))
  by_cases h1 : (1 : M) ∈ I
  · refine ⟨T, inferInstance, fun x => φ (wordProd l x), ?_, ?_⟩
    · have hp : HasDual (fun x : Fin n → S => φ (wordProd l x)) (A * Real.sqrt n) :=
        (hT S (fun c => φ (l c)) n).ofEq fun x => (map_wordProd φ l x).symm
      exact hp.mono (mul_le_mul_of_nonneg_right (by linarith [hT.nonneg]) (Real.sqrt_nonneg _))
    · exact fun x y e => Or.inr ⟨1, h1, _, _, e, (one_mul _).symm, (one_mul _).symm⟩
  · let J : ReesIdeal M := ⟨I, hideal, hne, h1⟩
    exact ⟨_, inferInstance, descriptor J φ l hn,
      descriptor_cost hT (hQ J rfl) hD φ l hn, descriptor_compatible l hn⟩

end MonoidProduct.Sharp.Separate
