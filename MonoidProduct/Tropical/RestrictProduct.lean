import MonoidProduct.Tropical.PurePaths

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Principal restrictions of ordered tropical products

Deleting the last or first state of unitriangular matrices commutes with
multiplication and ordered word products. A path cannot leave such a principal
state interval and return. These identities justify the two previous-width
products used for the widest switching predicate in `constant.tex`.
-/

namespace MonoidProduct

variable {k : ℕ}

/-- The principal matrix obtained by deleting the last state. -/
def leadingPrincipal (M : TMat (k + 1)) : TMat k :=
  fun s t => M s.castSucc t.castSucc

/-- The principal matrix obtained by deleting the first state. -/
def trailingPrincipal (M : TMat (k + 1)) : TMat k :=
  fun s t => M s.succ t.succ

/-- Deleting the last state preserves unitriangularity. -/
theorem IsUtri.leadingPrincipal {M : TMat (k + 1)} (hM : IsUtri M) :
    IsUtri (leadingPrincipal M) where
  diag s := hM.diag s.castSucc
  below s t h := hM.below s.castSucc t.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h)

/-- Deleting the first state preserves unitriangularity. -/
theorem IsUtri.trailingPrincipal {M : TMat (k + 1)} (hM : IsUtri M) :
    IsUtri (trailingPrincipal M) where
  diag s := hM.diag s.succ
  below s t h := hM.below s.succ t.succ (Fin.succ_lt_succ_iff.mpr h)

/-- The leading principal restriction of a pure letter is pure. -/
theorem IsPure.leadingPrincipal {M : TMat (k + 1)} (hM : IsPure M) :
    IsPure (leadingPrincipal M) where
  toIsUtri := hM.toIsUtri.leadingPrincipal
  skip s t h := hM.skip s.castSucc t.castSucc h

/-- The trailing principal restriction of a pure letter is pure. -/
theorem IsPure.trailingPrincipal {M : TMat (k + 1)} (hM : IsPure M) :
    IsPure (trailingPrincipal M) where
  toIsUtri := hM.toIsUtri.trailingPrincipal
  skip s t h := hM.skip _ _ (by simpa using Nat.add_lt_add_right h 1)

/-- The leading principal restriction preserves the identity, including
restriction to zero states. -/
@[simp] theorem leadingPrincipal_tone : leadingPrincipal (tone (k + 1)) = tone k := by
  funext s t
  simp [leadingPrincipal, tone]

/-- The trailing principal restriction preserves the identity. -/
@[simp] theorem trailingPrincipal_tone : trailingPrincipal (tone (k + 1)) = tone k := by
  funext s t
  simp [trailingPrincipal, tone]

/-- Deleting the last state commutes with tropical multiplication when the
right factor has no backward transitions. -/
theorem leadingPrincipal_tmul (M : TMat (k + 1)) {N : TMat (k + 1)}
    (hN : IsUtri N) :
    leadingPrincipal (tmul M N) = tmul (leadingPrincipal M) (leadingPrincipal N) := by
  funext s t
  change (Finset.univ.sup fun v => M s.castSucc v + N v t.castSucc) =
    (Finset.univ.sup fun v : Fin k => M s.castSucc v.castSucc + N v.castSucc t.castSucc)
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    refine Fin.lastCases ?_ (fun j => ?_) v
    · rw [hN.below _ _ (Fin.castSucc_lt_last t), WithBot.add_bot]
      exact bot_le
    · exact Finset.le_sup (f := fun v : Fin k =>
        M s.castSucc v.castSucc + N v.castSucc t.castSucc) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro v _
    exact Finset.le_sup (f := fun v => M s.castSucc v + N v t.castSucc)
      (Finset.mem_univ v.castSucc)

/-- Deleting the first state commutes with tropical multiplication when the
left factor has no backward transitions. -/
theorem trailingPrincipal_tmul {M : TMat (k + 1)} (hM : IsUtri M)
    (N : TMat (k + 1)) :
    trailingPrincipal (tmul M N) = tmul (trailingPrincipal M) (trailingPrincipal N) := by
  funext s t
  change (Finset.univ.sup fun v => M s.succ v + N v t.succ) =
    (Finset.univ.sup fun v : Fin k => M s.succ v.succ + N v.succ t.succ)
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    refine Fin.cases ?_ (fun j => ?_) v
    · rw [hM.below _ _ (Fin.succ_pos s), WithBot.bot_add]
      exact bot_le
    · exact Finset.le_sup (f := fun v : Fin k =>
        M s.succ v.succ + N v.succ t.succ) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro v _
    exact Finset.le_sup (f := fun v => M s.succ v + N v t.succ)
      (Finset.mem_univ v.succ)

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The leading previous-width product is exactly the restriction of the
original ordered product, for every word length including zero. -/
theorem leadingPrincipal_linProd {letter : S → TMat (k + 1)}
    (hL : ∀ a, IsUtri (letter a)) (m : ℕ) (x : Fin m → S) :
    leadingPrincipal (linProd letter m x) =
      linProd (fun a => leadingPrincipal (letter a)) m x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [linProd_succ, leadingPrincipal_tmul _ (hL _), ih, linProd_succ]

/-- The trailing previous-width product is exactly the restriction of the
original ordered product, without changing or reordering any letter address. -/
theorem trailingPrincipal_linProd {letter : S → TMat (k + 1)}
    (hL : ∀ a, IsUtri (letter a)) (m : ℕ) (x : Fin m → S) :
    trailingPrincipal (linProd letter m x) =
      linProd (fun a => trailingPrincipal (letter a)) m x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [linProd_succ, trailingPrincipal_tmul (isUtri_linProd hL _ _) _, ih, linProd_succ]

/-- Principal deletion of the last state commutes with each product in the
fixed original dyadic tree, including empty out-of-range leaves. -/
theorem leadingPrincipal_nodeProd {letter : S → TMat (k + 1)}
    (hL : ∀ a, IsUtri (letter a)) {L : ℕ} (j p : ℕ) (x : Fin (2 ^ L) → S) :
    leadingPrincipal (nodeProd letter L j p x) =
      nodeProd (fun a => leadingPrincipal (letter a)) L j p x := by
  induction j generalizing p with
  | zero =>
    by_cases hp : p < 2 ^ L
    · rw [nodeProd_zero_of_lt _ hp, nodeProd_zero_of_lt _ hp]
    · rw [nodeProd_zero_of_le _ hp, nodeProd_zero_of_le _ hp, leadingPrincipal_tone]
  | succ j ih =>
    rw [nodeProd_succ, leadingPrincipal_tmul _ (isUtri_nodeProd hL _ _ x),
      ih, ih, nodeProd_succ]

/-- Principal deletion of the first state commutes with each original dyadic
product, so local factors retain the same physical node. -/
theorem trailingPrincipal_nodeProd {letter : S → TMat (k + 1)}
    (hL : ∀ a, IsUtri (letter a)) {L : ℕ} (j p : ℕ) (x : Fin (2 ^ L) → S) :
    trailingPrincipal (nodeProd letter L j p x) =
      nodeProd (fun a => trailingPrincipal (letter a)) L j p x := by
  induction j generalizing p with
  | zero =>
    by_cases hp : p < 2 ^ L
    · rw [nodeProd_zero_of_lt _ hp, nodeProd_zero_of_lt _ hp]
    · rw [nodeProd_zero_of_le _ hp, nodeProd_zero_of_le _ hp, trailingPrincipal_tone]
  | succ j ih =>
    rw [nodeProd_succ, trailingPrincipal_tmul (isUtri_nodeProd hL _ _ x) _,
      ih, ih, nodeProd_succ]

end MonoidProduct
