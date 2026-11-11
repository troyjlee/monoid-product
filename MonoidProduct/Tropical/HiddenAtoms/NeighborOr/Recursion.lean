import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Preparation
import MonoidProduct.Tropical.NeighborPromisedSeeds
import MonoidProduct.Tropical.ExactHistoryFiniteRange

set_option linter.style.header false

/-!
# Hidden neighbour OR: the recursion

`hid:neighbor-or` of `square-root-products-and-optimization.tex`: on the hidden-atom
interface with a locator of coefficient `c`, the OR of public vertex values `v` over
the atoms of the host and of public edge values `e` over its adjacent pairs has clean
cost `10⁷ c √L` (`hasProfile_neighborOr`).  The proof is the recursion of
`adv:erasure` on whole-atom subhosts, with the budget `B (10000 √L - Φ / L)`,
`B = κ c`, `κ = 1000`.

* Base states (`rank u ≤ 16`): the located atoms of all ticks of the subhost
  (`ticks`, `hasProfile_ticks`) determine the target (`target_congr`); after the
  output mask this costs `2 L c √L`, paid by the budget (`base_family`).
* Other states: the nested public seeds are a uniform pivot of the middle quarter and
  one uniform tick per child; the labels are the primary and auxiliary labels in
  finite encodings (`primaryLabel`, `auxiliaryLabel`), the children are named by the
  primary label alone (`branch_some`, `rank_children_lt`), the weights are the public
  reciprocal weights, and the history profile is the primary call followed by the
  auxiliary calls on its fibers (`history`).  The two ledgers are
  `preparation` and `continuation_saved` (`localData`).
* The root `[lo, hi)` is valid for every input, and its budget is at most
  `10000 κ c √L` (`hasProfile_neighborOr`).
-/

namespace MonoidProduct.HiddenAtoms.NeighborOr

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical
open MonoidProduct.Tropical.ExactHistory MonoidProduct.Tropical.PublicCellSeeds
open MonoidProduct.Tropical.NeighborORContinuation

/-! ## Semantics of the target -/

section Semantics

variable {X P : Type} {A : Partition X P}

/-- **The target is a function of the located atoms of the ticks of the subhost.** -/
theorem target_congr (v : ℕ × ℕ × P → Bool) (e : ℕ × ℕ × P → ℕ × ℕ × P → Bool)
    {u : State} {x y : X} (hx : valid A u x) (hy : valid A u y)
    (h : ∀ p, u.1 ≤ p → p < u.2 → A.locate x p = A.locate y p) :
    target A v e u x = target A v e u y := by
  have key : ∀ {x y : X}, valid A u x → valid A u y →
      (∀ p, u.1 ≤ p → p < u.2 → A.locate x p = A.locate y p) →
      (∃ s ∈ subStarts A x u, Hit A v e u x s) → ∃ s ∈ subStarts A y u, Hit A v e u y s := by
    intro x y _ _ h ⟨s, hs, hhit⟩
    obtain ⟨⟨hsb, hsh⟩, hs1, hs2⟩ := mem_subStarts.1 hs
    have hl := h s hs1 hs2
    have hstart : A.start y s = s := by
      have h' : A.start x s = A.start y s := congrArg Prod.fst hl
      rw [← h', start_of_mem hsb]
    have hsb' : s ∈ A.bd y := hstart ▸ start_mem (lo_le_of_mem hsb)
    have hstop : A.stop x s = A.stop y s := congrArg (fun a => a.2.1) hl
    refine ⟨s, mem_subStarts.2 ⟨⟨hsb', hsh⟩, hs1, hs2⟩, ?_⟩
    rcases hhit with hv | ⟨hn, he⟩
    · exact Or.inl (by rw [← hl]; exact hv)
    · have hn' : A.nextB y s = A.nextB x s := hstop.symm
      have hs3 : s < A.stop x s := lt_stop hsh
      have hl2 := h (A.nextB x s) (by change u.1 ≤ A.stop x s; omega) hn
      refine Or.inr ⟨by rw [hn']; exact hn, ?_⟩
      rw [hn', ← hl, ← hl2]
      exact he
  rw [Bool.eq_iff_iff]
  simp only [target, decide_eq_true_eq]
  exact ⟨key hx hy h, key hy hx fun p h1 h2 => (h p h1 h2).symm⟩

variable (A) in
/-- The located atoms of the first `n` ticks of a subhost. -/
def ticks (u : State) (x : X) (n : ℕ) : List (ℕ × ℕ × P) :=
  (List.range n).map fun k => A.locate x (u.1 + k)

theorem ticks_eq_iff {u : State} {x y : X} {n : ℕ} :
    ticks A u x n = ticks A u y n ↔ ∀ k < n, A.locate x (u.1 + k) = A.locate y (u.1 + k) := by
  simp only [ticks, List.map_inj_left, List.mem_range]

/-- The children are named by the primary label: a non-terminal label erases its atom. -/
theorem branch_some {v : ℕ × ℕ × P → Bool} {e : ℕ × ℕ × P → ℕ × ℕ × P → Bool}
    {u : State} {lab : PrimaryLab P} {l t : State} (h : branch v e u lab = some (l, t)) :
    tested v e lab = false ∧ (u.1, lab.1.1) = l ∧ (lab.1.2.1, u.2) = t := by
  unfold branch at h
  by_cases ht : tested v e lab = true
  · simp [ht] at h
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by simpa using ht, h.1, h.2⟩

/-- Both children of a pivot erasure have smaller rank. -/
theorem rank_children_lt {u : State} {x : X} (hx : valid A u x) (h17 : 17 ≤ rank u)
    (r : Fin (qLen u)) :
    rank (u.1, A.start x (pivot u r)) < rank u ∧ rank (A.stop x (pivot u r), u.2) < rank u := by
  have h := child_contract hx r
  omega

variable (A) in
/-- The primary label on the inputs of a valid subhost. -/
def primaryOn (u : State) (r : Fin (qLen u)) (x : {x // valid A u x}) : PrimaryLab P :=
  primary A u r x.1

variable (A) in
/-- The auxiliary label on the inputs of a valid subhost. -/
def auxOn (u : State) (r : Fin (qLen u)) (t : Seed (rank u) × Seed (rank u))
    (x : {x // valid A u x}) : AuxLab P :=
  auxiliary A u r t x.1

end Semantics

open Classical in
/-- A Boolean exact profile gives a feasible family with the same loads. -/
theorem family_of_profile {Y I S : Type} [Fintype Y] [Fintype I] [DecidableEq S]
    (read : Y → I → S) (f : Y → Bool) (c : Y → ℝ) (hf : HasProfile read f c) :
    ∃ F : Family Y I, F.FeasibleOn read (fun _ => True) f ∧ ∀ y, F.load y ≤ c y := by
  obtain ⟨K, hK, Q, hQ⟩ := hf
  let := hK
  refine ⟨NeighborORPreparation.oriented f Q, ?_, NeighborORPreparation.oriented_load_le f Q hQ⟩
  intro x y _ _ hx hy
  rw [NeighborORPreparation.oriented_cross f Q hx hy]
  simp [hx, hy]

/-! ## The base case -/

section Local

variable {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I] [DecidableEq S]
  {A : Partition X P} {read : X → I → S} {c : ℝ}

/-- **Locating every tick** of a subhost costs the sum of the locator profiles. -/
theorem hasProfile_ticks (hloc : A.HasLocator read c) (u : State) (n : ℕ) (hn : n ≤ rank u) :
    HasProfile (fun x : {x // valid A u x} => read x.1) (fun x => ticks A u x.1 n)
      (fun x => ∑ k ∈ range n, c * Real.sqrt (A.mass x.1 (u.1 + k))) := by
  classical
  rcases isEmpty_or_nonempty {x // valid A u x} with hY | ⟨⟨x₀, hx₀⟩⟩
  · exact hasProfile_of_isEmpty _ _ _
  have hlo : A.lo ≤ u.1 := lo_le_of_mem hx₀.2.1
  have hhi : u.2 ≤ A.hi := le_hi_of_mem hx₀.2.2
  induction n with
  | zero => exact (HasProfile.const _ _ fun _ _ => rfl).mono fun _ => by simp
  | succ n ih =>
    have hstep := (hloc (u.1 + n) (by omega) (by unfold rank at hn; omega)).comap
      (fun x : {x // valid A u x} => x.1)
    refine (((ih (by omega)).pair hstep).ofKer fun x y => ?_).mono fun x => ?_
    · rw [Prod.mk.injEq, ticks_eq_iff, ticks_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact h1 k hk
        · exact h2
      · intro h'
        exact ⟨fun k hk => h' k (hk.trans (Nat.lt_succ_self n)), h' n (Nat.lt_succ_self n)⟩
    · simp only [sum_range_succ, le_refl]

/-- **The base case**: a subhost of mass at most `16` is solved by locating all its
ticks, within its budget. -/
theorem base_family (hloc : A.HasLocator read c) (hc : 0 ≤ c) (v : ℕ × ℕ × P → Bool)
    (e : ℕ × ℕ × P → ℕ × ℕ × P → Bool) (u : State) (hu : rank u ≤ 16) :
    ∃ F : Family X I, F.FeasibleOn read (valid A u) (target A v e u) ∧
      ∀ x, valid A u x → F.load x ≤ profile A (kappa * c) u x := by
  classical
  by_cases hz : rank u = 0
  · refine ⟨NeighborORPreparation.zeroFamily, ?_, ?_⟩
    · intro x y _ _ ht _
      have hf : target A v e u x = false := by
        simp only [target, decide_eq_false_iff_not, not_exists, not_and]
        intro s hs
        obtain ⟨-, hs1, hs2⟩ := mem_subStarts.1 hs
        unfold rank at hz
        omega
      rw [hf] at ht
      cases ht
    · intro x _
      simp [profile, ReciprocalWeightBudget.budget, hz, NeighborORPreparation.zeroFamily_load]
  have hp : 0 < rank u := Nat.pos_of_ne_zero hz
  have hb := (hasProfile_ticks hloc u (rank u) le_rfl).output (fun x => target A v e u x.1)
    fun x y hxy => target_congr v e x.2 y.2 fun p h1 h2 => by
      have h := ticks_eq_iff.1 hxy (p - u.1) (by unfold rank; omega)
      rwa [Nat.add_sub_cancel' h1] at h
  obtain ⟨F, hF, hload⟩ := family_of_profile _ _ _ hb
  refine ⟨NeighborORPromised.extend (valid A u) F,
    NeighborORPromised.extend_feasible _ F read _ hF, fun x hx => ?_⟩
  rw [NeighborORPromised.extend_load _ F x hx]
  refine (hload ⟨x, hx⟩).trans ?_
  have hterm : ∀ k ∈ range (rank u),
      c * Real.sqrt (A.mass x (u.1 + k)) ≤ c * Real.sqrt (rank u) := by
    intro k hk
    have hk' := mem_range.1 hk
    have hm := mass_le_rank hx (p := u.1 + k) (by omega) (by unfold rank at hk'; omega)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hm)) hc
  have hs := sum_le_sum hterm
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  have hbud := base_le_budget hc hp hu (potential_le hx)
  unfold profile
  dsimp only
  linarith

/-! ## One round -/

/-- **The history of a round**: the primary call, then the auxiliary calls on each
fiber of its label. -/
theorem history (hloc : A.HasLocator read c) (u : State) (r : Fin (qLen u))
    (t : Seed (rank u) × Seed (rank u)) :
    HasProfile (fun x : {x // valid A u x} => read x.1)
      (fun x => (FiniteRange.primaryLabel (primaryOn A u) r x,
        FiniteRange.auxiliaryLabel (auxOn A u) r t x))
      (fun x => primaryCost A c u r x.1 + auxCost A c u r t x.1) := by
  classical
  refine ((hasProfile_primary hloc u r).ofKer fun x y =>
    (FiniteRange.encode_eq_iff (fun z : Fin (qLen u) × {x // valid A u x} =>
      primaryOn A u z.1 z.2) (r, x) (r, y)).symm).seq fun a => ?_
  have h := (hasProfile_auxiliary hloc u r t a.val).comap
    (fun z : {x : {x // valid A u x} // FiniteRange.primaryLabel (primaryOn A u) r x = a} =>
      (⟨z.1, congrArg Subtype.val z.2⟩ : {x : {x // valid A u x} // primary A u r x.1 = a.val}))
  exact h.ofKer fun x y => (FiniteRange.encode_eq_iff
    (fun z : Fin (qLen u) × (Seed (rank u) × Seed (rank u)) × {x // valid A u x} =>
      auxOn A u z.1 z.2.1 z.2.2) (r, t, x.1) (r, t, y.1)).symm

/-- **The local data of a non-base state** for the promised recursion. -/
noncomputable def localData (hloc : A.HasLocator read c) (hc : 0 ≤ c) (v : ℕ × ℕ × P → Bool)
    (e : ℕ × ℕ × P → ℕ × ℕ × P → Bool) (u : State) (h17 : 17 ≤ rank u) :
    NeighborORPromised.LocalData (R := Fin (qLen u) × (Seed (rank u) × Seed (rank u)))
      (P := FiniteRange.PrimaryLabel (primaryOn A u))
      (A := FiniteRange.AuxiliaryLabel (auxOn A u))
      read (valid A) (target A v e) rank (profile A (kappa * c)) u :=
  have : Nonempty (Fin (qLen u)) := ⟨⟨0, qLen_pos h17⟩⟩
  NeighborPromisedSeeds.localData read (valid A) (target A v e) rank (profile A (kappa * c)) u
    (weight (Fin (qLen u))) (weight (Seed (rank u) × Seed (rank u)))
    (weight_nonneg _) (weight_nonneg _) (weight_sum _) (weight_sum _)
    (FiniteRange.primaryLabel (primaryOn A u)) (FiniteRange.auxiliaryLabel (auxOn A u))
    (fun _ a => branch v e u a.val)
    (fun _ a l t h => by
      obtain ⟨-, rfl, rfl⟩ := branch_some h
      obtain ⟨⟨r', x'⟩, hx'⟩ := a.2
      have hx'' : primary A u r' x'.1 = a.val := hx'
      rw [← hx'']
      exact rank_children_lt x'.2 h17 r')
    (fun r a l t h x hxa => by
      obtain ⟨-, rfl, rfl⟩ := branch_some h
      have ha : primary A u r x.1 = a.val := congrArg Subtype.val hxa
      rw [← ha]
      exact ⟨valid_left x.2 (pivot_mem_geom u r).1, valid_right x.2 (pivot_mem_geom u r).2⟩)
    (fun r a h x y hxa hya => by
      have ht : tested v e a.val = true := by
        by_contra ht
        simp [branch, ht] at h
      have hx : primary A u r x.1 = a.val := congrArg Subtype.val hxa
      have hy : primary A u r y.1 = a.val := congrArg Subtype.val hya
      rw [target_of_tested x.2 (hx ▸ ht), target_of_tested y.2 (hy ▸ ht)])
    (fun r a l t h x hxa => by
      obtain ⟨ht, rfl, rfl⟩ := branch_some h
      have ha : primary A u r x.1 = a.val := congrArg Subtype.val hxa
      rw [← ha] at ht ⊢
      exact target_split x.2 rfl ht)
    (fun _ _ a b => weights u a.val b.val) (fun _ _ a b j => weights_pos u a.val b.val j)
    (fun r x => primaryCost A c u r x.1) (fun r t x => auxCost A c u r t x.1)
    (fun r t => by convert history hloc u r t)
    (fun _ x => kappa * c * potential A x.1 u / rank u / 10)
    (fun x => preparation x.2 h17 hc)
    (fun child hchild r x => continuation_saved v e (mul_nonneg kappa_pos.le hc) h17 child
      hchild r x.2)

/-- Finite seed and label types for every non-base state. -/
theorem exists_localData (hloc : A.HasLocator read c) (hc : 0 ≤ c) (v : ℕ × ℕ × P → Bool)
    (e : ℕ × ℕ × P → ℕ × ℕ × P → Bool) (u : State) (h17 : 17 ≤ rank u) :
    ∃ (R P' A' : Type) (_ : Fintype R) (_ : Fintype P') (_ : DecidableEq P') (_ : Fintype A')
      (_ : DecidableEq A'), Nonempty (NeighborORPromised.LocalData (R := R) (P := P')
        (A := A') read (valid A) (target A v e) rank (profile A (kappa * c)) u) :=
  ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨localData hloc hc v e u h17⟩⟩

end Local

/-! ## The root -/

/-- **Hidden vertex-and-neighbour OR** (`hid:neighbor-or`): with a locator of
coefficient `c`, the OR of public vertex values over the atoms of the host and of
public edge values over its adjacent pairs has clean cost `10⁷ c √L` at every input,
where `L = hi - lo` is the host mass. -/
theorem hasProfile_neighborOr {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I]
    [DecidableEq S] {A : Partition X P} {read : X → I → S} {c : ℝ}
    (hloc : A.HasLocator read c) (hc : 0 ≤ c)
    (v : ℕ × ℕ × P → Bool) (e : ℕ × ℕ × P → ℕ × ℕ × P → Bool) :
    HasProfile read (fun x => target A v e (A.lo, A.hi) x)
      (fun _ => 10 ^ 7 * c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ)) := by
  classical
  have h := NeighborORPromised.root_profile read (valid A) (target A v e) rank
    (profile A (kappa * c)) (fun u => rank u ≤ 16) (fun u hu => base_family hloc hc v e u hu)
    (fun u hu => exists_localData hloc hc v e u (by omega)) (A.lo, A.hi)
    (fun x => ⟨A.lo_le_hi, A.lo_mem x, A.hi_mem x⟩)
  refine h.mono fun x => ?_
  have hΦ := potential_nonneg (A := A) (x := x) (u := (A.lo, A.hi))
  have hd : 0 ≤ potential A x (A.lo, A.hi) / ((A.hi - A.lo : ℕ) : ℝ) :=
    div_nonneg hΦ (Nat.cast_nonneg _)
  change kappa * c * (10000 * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ) -
    potential A x (A.lo, A.hi) / ((A.hi - A.lo : ℕ) : ℝ)) ≤ _
  unfold kappa
  nlinarith [mul_nonneg hc hd]

end MonoidProduct.HiddenAtoms.NeighborOr
