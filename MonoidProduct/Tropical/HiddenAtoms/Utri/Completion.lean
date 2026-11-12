import MonoidProduct.Tropical.HiddenAtoms.Utri.Pieces
import MonoidProduct.Tropical.FiniteThresholdBottom

set_option linter.style.header false

/-!
# Numerical completion: from top thresholds to the full product

The first paragraph of `hid:completion` of `square-root-products-and-optimization.tex`
(the step from the top threshold to the exact numerical product), at every width
`k + 2`, assuming the full products of pure width `k + 1`:

* `hasProfile_hprod_valid`, `hasProfile_test_valid`: the assumed bounds on the
  whole-atom subhost `u`, on its own promise (`NeighborOr.valid`), through
  `Partition.restrict`; `τ = ⊥` (finite-path existence) is a real threshold test at
  a public floor below every finite value (`FiniteThresholdBottom.profile`).
* `hasProfile_crossVal`: the crossing value costs the 256 cut atoms and, on each
  fiber of the cut atoms, two products of width `k + 1` (the two principal
  restrictions) on each of the at most 256 children; the crossing value is a
  function of these answers (`crossVal_congr`), which doubles the profile
  (`HasProfile.output`).
* `pureBound_of_thresholdBound`: `Chan.hasProfile_hiddenOpt` with these threshold
  tests and crossing values gives the exact top entry; two products of width
  `k + 1` on the whole host give all proper entries; together they determine the
  full product (`eraseTop_eq_of_principals`).  The coefficient is
  `completionConst C T = 2 C + 200 (T + 1536 + 2048 C)`.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.HiddenAtoms.Chan MonoidProduct.Tropical.PureOptimizationSplit
open MonoidProduct.Tropical.ExactHistory

variable {k : ℕ}

/-- The coefficient of the completion step. -/
noncomputable def completionConst (C T : ℝ) : ℝ := 2 * C + 200 * (T + 1536 + 2048 * C)

section Subhost

variable {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I] [DecidableEq S]
  {A : Partition X P} {read : X → I → S} {c K : ℝ}

/-- The assumed full product on a subhost `w` which is whole-atom for every input of a
restricted promise `e : Y → X`. -/
theorem completion_hprod_comap {Y : Type} [Fintype Y] {C : ℝ} (hP : PureBound k C)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hS : A.HasStrongInterface read c K)
    {L : ℕ × ℕ × P → TMat k} (hL : ∀ w, IsPure (L w)) (e : Y → X) (w : State)
    (hw : ∀ y, valid A w (e y)) :
    HasProfile (fun y => read (e y)) (fun y => hprod A L w (e y))
      (fun _ => C * (1 + K) * c * Real.sqrt (rank w)) := by
  classical
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · exact Partition.hasProfile_of_isEmpty _ _ _
  obtain ⟨a, b⟩ := w
  have hab : a ≤ b := (hw y₀).1
  have ha : ∀ y, a ∈ A.bd (e y) := fun y => (hw y).2.1
  have hb : ∀ y, b ∈ A.bd (e y) := fun y => (hw y).2.2
  have h := hP _ _ _ _ ((A.comap e).restrict a b hab ha hb) (fun y => read (e y)) c K hc hK
    ((hS.comap e).restrict hab ha hb) L hL
  refine h.ofKer fun y₁ y₂ => ?_
  rw [product_restrict, product_restrict]

/-- The assumed real top thresholds on a subhost `w` which is whole-atom for every input of
a restricted promise `e : Y → X`. -/
theorem completion_test_comap {Y : Type} [Fintype Y] {T : ℝ} (hT : ThresholdBound k T)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hS : A.HasStrongInterface read c K)
    {L : ℕ × ℕ × P → TMat k} (hL : ∀ w, IsPure (L w)) (e : Y → X) (w : State)
    (hw : ∀ y, valid A w (e y)) (τ : ℝ) :
    HasProfile (fun y => read (e y)) (fun y => decide ((τ : Trop) < topEntry (hprod A L w (e y))))
      (fun _ => T * (1 + K) * c * Real.sqrt (rank w)) := by
  classical
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · exact Partition.hasProfile_of_isEmpty _ _ _
  obtain ⟨a, b⟩ := w
  have hab : a ≤ b := (hw y₀).1
  have ha : ∀ y, a ∈ A.bd (e y) := fun y => (hw y).2.1
  have hb : ∀ y, b ∈ A.bd (e y) := fun y => (hw y).2.2
  have h := hT _ _ _ _ ((A.comap e).restrict a b hab ha hb) (fun y => read (e y)) c K hc hK
    ((hS.comap e).restrict hab ha hb) L hL τ
  refine h.ofKer fun y₁ y₂ => ?_
  rw [product_restrict, product_restrict]

/-- **The assumed full product on a whole-atom subhost**, on its own promise. -/
theorem hasProfile_hprod_valid {C : ℝ} (hP : PureBound k C) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) {L : ℕ × ℕ × P → TMat k} (hL : ∀ w, IsPure (L w))
    (u : State) :
    HasProfile (fun x : {x // valid A u x} => read x.1) (fun x => hprod A L u x.1)
      (fun _ => C * (1 + K) * c * Real.sqrt (rank u)) :=
  completion_hprod_comap hP hc hK hS hL Subtype.val u fun x => x.2

/-- **The assumed top threshold on a whole-atom subhost**, on its own promise, for every
tropical threshold, `⊥` included. -/
theorem hasProfile_test_valid {T : ℝ} (hT : ThresholdBound k T) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) {L : ℕ × ℕ × P → TMat k} (hL : ∀ w, IsPure (L w))
    (u : State) (τ : Trop) :
    HasProfile (fun x : {x // valid A u x} => read x.1)
      (fun x => decide (τ < topEntry (hprod A L u x.1)))
      (fun _ => T * (1 + K) * c * Real.sqrt (rank u)) := by
  classical
  exact MonoidProduct.Tropical.FiniteThresholdBottom.profile _
    (fun x : {x // valid A u x} => topEntry (hprod A L u x.1)) _
    (fun τ' => completion_test_comap hT hc hK hS hL Subtype.val u (fun x => x.2) τ') τ

/-- **The crossing value** of a whole-atom subhost: the cut atoms, then two products of
width `k + 1` on each child. -/
theorem hasProfile_crossVal {C : ℝ} (hC : 0 ≤ C) (hP : PureBound (k + 1) C) (hc : 0 ≤ c)
    (hK : 0 ≤ K) (hS : A.HasStrongInterface read c K) {L : ℕ × ℕ × P → TMat (k + 2)}
    (hL : ∀ w, IsPure (L w)) (u : State) :
    HasProfile (fun x : {x // valid A u x} => read x.1) (fun x => crossVal A L u x.1)
      (fun _ => 2 * (256 + 512 * C * (1 + K)) * c * Real.sqrt (rank u)) := by
  classical
  have hLu : ∀ w, IsUtri (L w) := fun w => (hL w).toIsUtri
  have hL₁ : ∀ w, IsPure (leadingPrincipal (L w)) := fun w => (hL w).leadingPrincipal
  have hL₂ : ∀ w, IsPure (trailingPrincipal (L w)) := fun w => (hL w).trailingPrincipal
  let : DecidableEq (List (TMat (k + 1) × TMat (k + 1))) := inferInstance
  let H : State → X → TMat (k + 1) × TMat (k + 1) := fun w x =>
    (hprod A (fun v => leadingPrincipal (L v)) w x,
      hprod A (fun v => trailingPrincipal (L v)) w x)
  let g : {x // valid A u x} → List (TMat (k + 1) × TMat (k + 1)) := fun x =>
    (cutChildren A u x.1).map fun w => H w x.1
  have hfib : ∀ t, HasProfile
      (fun z : {z : {x // valid A u x} // cutAtoms A u z.1 = t} => read z.1.1)
      (fun z => g z.1) (fun _ => 512 * C * (1 + K) * c * Real.sqrt (rank u)) := by
    intro t
    rcases isEmpty_or_nonempty {z : {x // valid A u x} // cutAtoms A u z.1 = t} with
      hZ | ⟨⟨z₀, hz₀⟩⟩
    · exact Partition.hasProfile_of_isEmpty _ _ _
    subst hz₀
    have hval : ∀ w ∈ cutChildren A u z₀.1,
        ∀ z : {z : {x // valid A u x} // cutAtoms A u z.1 = cutAtoms A u z₀.1},
          valid A w z.1.1 := by
      intro w hw z
      have hch : cutChildren A u z.1.1 = cutChildren A u z₀.1 := by
        simp only [cutChildren, z.2]
      exact cutChildren_valid z.1.2 w (hch ▸ hw)
    have hlist := hasProfile_mapList
      (read := fun z : {z : {x // valid A u x} // cutAtoms A u z.1 = cutAtoms A u z₀.1} =>
        read z.1.1) (cutChildren A u z₀.1) (fun w z => H w z.1.1)
      (fun w _ => C * (1 + K) * c * Real.sqrt (rank w) + C * (1 + K) * c * Real.sqrt (rank w))
      fun w hw => (completion_hprod_comap hP hc hK hS hL₁ (fun z : {z : {x // valid A u x} //
          cutAtoms A u z.1 = cutAtoms A u z₀.1} => z.1.1) w (hval w hw)).pair
        (completion_hprod_comap hP hc hK hS hL₂ (fun z : {z : {x // valid A u x} //
          cutAtoms A u z.1 = cutAtoms A u z₀.1} => z.1.1) w (hval w hw))
    have hfun : (fun z : {z : {x // valid A u x} // cutAtoms A u z.1 = cutAtoms A u z₀.1} =>
        g z.1) = fun z => (cutChildren A u z₀.1).map fun w => H w z.1.1 := by
      funext z
      simp only [g, cutChildren, z.2]
    rw [hfun]
    refine hlist.mono fun _ => ?_
    have hB : 0 ≤ C * (1 + K) * c := by positivity
    have hle : ∀ y ∈ (cutChildren A u z₀.1).map
        (fun w => C * (1 + K) * c * Real.sqrt (rank w) + C * (1 + K) * c * Real.sqrt (rank w)),
        y ≤ 2 * (C * (1 + K) * c * Real.sqrt (rank u)) := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
      have hr : (rank w : ℝ) ≤ rank u := by exact_mod_cast (cutChildren_rank z₀.2 w hw).1.le
      have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) hB
      linarith
    have hsum := List.sum_le_length_nsmul _ _ hle
    rw [List.length_map, nsmul_eq_mul] at hsum
    have hlen : ((cutChildren A u z₀.1).length : ℝ) ≤ 256 := by
      exact_mod_cast cutChildren_length (A := A) (u := u) (x := z₀.1)
    calc _ ≤ _ := hsum
      _ ≤ 256 * (2 * (C * (1 + K) * c * Real.sqrt (rank u))) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = _ := by ring
  have hseq := (hasProfile_cutAtoms hS.1 hc u).seq (g := g)
    (d := fun _ => 512 * C * (1 + K) * c * Real.sqrt (rank u)) hfib
  have hout := hseq.output (fun x => crossVal A L u x.1) fun x y hxy => by
    obtain ⟨hcut, hg⟩ := Prod.mk.inj hxy
    refine crossVal_congr hLu x.2 hcut fun w hw => ?_
    have hch : cutChildren A u x.1 = cutChildren A u y.1 := by simp only [cutChildren, hcut]
    simp only [g, hch] at hg
    have hw' := (List.map_inj_left.1 hg) w (hch ▸ hw)
    simp only [H, Prod.mk.injEq] at hw'
    rw [leadingPrincipal_hprod hLu, leadingPrincipal_hprod hLu, trailingPrincipal_hprod hLu,
      trailingPrincipal_hprod hLu]
    exact hw'
  exact hout.mono fun _ => le_of_eq (by ring)

end Subhost

/-- **Numerical completion** (`hid:completion`): the full products of pure width `k + 1`
and the top thresholds of pure width `k + 2` give the full products of pure width `k + 2`,
with coefficient `completionConst C T`. -/
theorem pureBound_of_thresholdBound {C T : ℝ} (hC : 0 ≤ C) (hT0 : 0 ≤ T)
    (hP : PureBound (k + 1) C) (hT : ThresholdBound (k + 2) T) :
    PureBound (k + 2) (completionConst C T) := by
  intro X P I S _ _ _ _ A read c K hc hK hS L hL
  classical
  have hLu : ∀ w, IsUtri (L w) := fun w => (hL w).toIsUtri
  have hKb : 0 ≤ 2 * (256 + 512 * C * (1 + K)) := by positivity
  have htop := hasProfile_hiddenOpt hS.1 hc (fun u x => topEntry (hprod A L u x))
    (fun u x => crossVal A L u x) (K := T * (1 + K)) (Kb := 2 * (256 + 512 * C * (1 + K)))
    (by positivity) hKb (fun u x hu => topEntry_hprod_eq_foldr hLu hu)
    (fun u => hasProfile_crossVal hC hP hc hK hS hL u)
    (fun u τ => hasProfile_test_valid hT hc hK hS hL u τ)
  have hl := hP _ _ _ _ A read c K hc hK hS (fun w => leadingPrincipal (L w))
    fun w => (hL w).leadingPrincipal
  have hr := hP _ _ _ _ A read c K hc hK hS (fun w => trailingPrincipal (L w))
    fun w => (hL w).trailingPrincipal
  have h3 := (hl.pair hr).pair htop
  refine (h3.ofKer fun x y => ?_).mono fun _ => ?_
  · simp only [Prod.mk.injEq]
    unfold product
    rw [← leadingPrincipal_hprod hLu, ← leadingPrincipal_hprod hLu,
      ← trailingPrincipal_hprod hLu, ← trailingPrincipal_hprod hLu]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have he := eraseTop_eq_of_principals (isUtri_hprod hLu _ x) (isUtri_hprod hLu _ y) h1 h2
      funext i j
      by_cases hij : i = 0 ∧ j = Fin.last (k + 1)
      · obtain ⟨rfl, rfl⟩ := hij
        simpa using h3
      · rw [← eraseTop_proper (hprod A L (A.lo, A.hi) x) i j hij,
          ← eraseTop_proper (hprod A L (A.lo, A.hi) y) i j hij, he]
    · intro h
      rw [h]
      exact ⟨⟨rfl, rfl⟩, rfl⟩
  · have : 0 ≤ K * c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ) := by positivity
    unfold completionConst
    linarith

end MonoidProduct.HiddenAtoms.Unitriangular
