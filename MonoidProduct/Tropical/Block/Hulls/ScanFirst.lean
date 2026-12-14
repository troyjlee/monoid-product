import MonoidProduct.Tropical.Block.Hulls.AtomPay

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The paid first macroletter scan

The first half of the size-capped atom-center scanner of `alg:atom-access` of
[MS1] for the macroletter partition
`macroPart a letter read q` (`q` the last hull), at a public scale `R > 0` and a public window
`[α, β)` of length at most `R`.  Write `m = capOf R` (atoms of mass at most `2R` are those of
mass at most `m`) and `h = hgtOf R` (so `m ≤ 2^h`); a delimiter is visible when it is a host end
or the midpoint of a hull left of `q` of height at most `h` (`visDelims`).

* `firstSearch`: two capped midpoint searches, the last hull midpoint in the ticks `[α - m, α]`
  and the first one in `(α, α + m]`, both clipped before `q`'s midpoint; `firstPQ` adds the
  host-end sentinels and gives the visible delimiters `p` and `q'` of the manuscript.
* `firstThird`: after `q'`, the first capped hull midpoint in `(q', q' + m]`; `firstR` gives the
  next visible delimiter `r`.  This search depends on the earlier history only through `q'`.
* `firstPair`: the pair chosen by `pick` from `(p, q')` and `(q', r)`; `firstScan` adds its paid
  macroletter `atomPay`.
* `firstScan_eq`: on an input in the class whose last hull is `q`, the paid scan is the first
  scan of the partition (`firstIn_eq_pick` with the visible delimiters, and `atomPay_eq`).
* `hasProfile_firstScan`: the history is the three searches followed by one payload on each
  fiber; the reported pair is an actual atom of mass at most `m`, so the payload costs at most
  `72 (1 + A + C) √m`, and the output mask doubles the total: `scanCost A C R`.
* `hasProfile_firstIn_macro`: the first scan of the macroletters costs `scanConst A C √R`
  (below scale `1/2` it is the constant `none`).
-/

namespace MonoidProduct.BlockTriangular.Hulls

open Finset MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.Tropical.ExactHistory

variable {V : Type} [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    {S X : Type} {n D : ℕ}
variable (a : W) (letter : S → V) (read : X → Fin n → S) (q : DyadicNode D)

/-- **The first two searches of the first scan**: the last capped hull midpoint in the ticks
`[α - m, α]` and the first one in `(α, α + m]`, both clipped before `q`'s midpoint. -/
noncomputable def firstSearch (x : X) (R α : ℝ) :
    Option (DyadicNode D) × Option (DyadicNode D) :=
  (lastMid a letter read x (winCC (α - capOf R) α).1
      (min (winCC (α - capOf R) α).2 (dmid q)) (hgtOf R),
    firstMid a letter read x (winOC α (α + capOf R)).1
      (min (winOC α (α + capOf R)).2 (dmid q)) (hgtOf R))

/-- The visible delimiters `p` (the last one in `[α - m, α]`) and `q'` (the first one in
`(α, α + m]`), from the first two searches and the host-end sentinels. -/
noncomputable def firstPQ (D : ℕ) (R α : ℝ) (o : Option (DyadicNode D) × Option (DyadicNode D)) :
    Option ℕ × Option ℕ :=
  (lastOf D (winCC (α - capOf R) α).1 (winCC (α - capOf R) α).2 o.1,
    firstOf D (winOC α (α + capOf R)).1 (winOC α (α + capOf R)).2 o.2)

/-- **The third search of the first scan**: after the delimiter `v`, the first capped hull
midpoint in the ticks `(v, v + m]`, clipped before `q`'s midpoint; nothing without `v`. -/
noncomputable def firstThird (x : X) (R : ℝ) : Option ℕ → Option (DyadicNode D)
  | some v => firstMid a letter read x (v + 1) (min (v + capOf R + 1) (dmid q)) (hgtOf R)
  | none => none

/-- The visible delimiter `r` (the first one in `(v, v + m]`) from the third search. -/
noncomputable def firstR (D : ℕ) (R : ℝ) : Option ℕ → Option (DyadicNode D) → Option ℕ
  | some v, o => firstOf D (v + 1) (v + capOf R + 1) o
  | none, _ => none

/-- The decision of the first scan from the delimiters `(p, q')` and the third search. -/
noncomputable def firstDecide (D : ℕ) (R α β : ℝ) (pq : Option ℕ × Option ℕ)
    (o : Option (DyadicNode D)) : Option (ℕ × ℕ) :=
  pick (capOf R) α β (Option.map₂ Prod.mk pq.1 pq.2)
    (Option.map₂ Prod.mk pq.2 (firstR D R pq.2 o))

/-- **The pair chosen by the first scan.** -/
noncomputable def firstPair (x : X) (R α β : ℝ) : Option (ℕ × ℕ) :=
  firstDecide D R α β (firstPQ D R α (firstSearch a letter read q x R α))
    (firstThird a letter read q x R (firstPQ D R α (firstSearch a letter read q x R α)).2)

/-- **The paid first scan**: the chosen pair with its paid macroletter. -/
noncomputable def firstScan (x : X) (R α β : ℝ) : Option (ℕ × ℕ × V) :=
  (firstPair a letter read q x R α β).map fun st =>
    (st.1, st.2, atomPay a letter read q x st.1 st.2)

variable {a letter read q} {x : X}

/-- **The paid first scan is the first scan**, on an input in the class whose last hull is
`q`. -/
theorem firstScan_eq (hx : InClass a letter read x) (hq : IsLastHull a letter read x q)
    {R α β : ℝ} (hR : 0 < R) (hαβ : β - α ≤ R) :
    firstScan a letter read q x R α β = (macroPart a letter read q).firstIn x R α β := by
  have hE := visibleSet_visDelims (a := a) (letter := letter) (read := read) (q := q) (x := x)
    (capOf_le_pow R)
  have hp := (isMaxIn_lastOf hq (winCC (α - capOf R) α).1 (winCC (α - capOf R) α).2
    (hgtOf R)).congr fun _ => mem_winCC
  have hq' := (isMinIn_firstOf hq (winOC α (α + capOf R)).1 (winOC α (α + capOf R)).2
    (hgtOf R)).congr fun _ => mem_winOC
  have key := firstIn_eq_pick (le_capOf_iff hR) hαβ hE
    (p := (firstPQ D R α (firstSearch a letter read q x R α)).1)
    (q := (firstPQ D R α (firstSearch a letter read q x R α)).2) hp hq'
    (r := firstR D R (firstPQ D R α (firstSearch a letter read q x R α)).2
      (firstThird a letter read q x R (firstPQ D R α (firstSearch a letter read q x R α)).2))
    fun v hv => by
      rw [hv]
      exact (isMinIn_firstOf hq (v + 1) (v + capOf R + 1) (hgtOf R)).congr fun _ => by omega
  rw [key]
  refine Option.map_congr fun ⟨s, t⟩ hst => ?_
  have h1 : (macroPart a letter read q).firstIn x R α β =
      some (s, t, (macroPart a letter read q).pay x s) := by
    rw [key]
    exact congrArg (Option.map _) hst
  obtain ⟨s', hs', he⟩ := firstIn_eq_some h1
  have hs's := candidates_subset hs'
  rw [locate, start_of_mem (mem_starts.1 hs's).1, Prod.mk.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, -⟩ := he
  simp only
  rw [atomPay_eq hx hq hs's, macroPart_pay]

section Cost

variable [Finite S] [DecidableEq S] [Fintype X]

/-- **The cost of the paid first scan**: `scanCost A C R`, on a promise in the class whose last
hull is `q`. -/
theorem hasProfile_firstScan {A C : ℝ} (hA : DiagonalRootFamily W A) (hC : 0 ≤ C)
    (hF : ProjectedAbove V a C) (hx : ∀ x, InClass a letter read x)
    (hq : ∀ x, IsLastHull a letter read x q) {R α β : ℝ} (hR : 0 < R) (hαβ : β - α ≤ R) :
    HasProfile read (fun x => firstScan a letter read q x R α β) (fun _ => scanCost A C R) := by
  classical
  have hA0 := hA.nonneg
  have hmh := capOf_le_pow R
  have hpow : capOf R + 1 ≤ 2 ^ (hgtOf R + 1) := by
    have := Nat.one_le_two_pow (n := hgtOf R)
    rw [pow_succ]
    omega
  have hqD : dmid q ≤ 2 ^ (D + 1) := by
    have h1 := (dmid_mem q).2
    have h2 := q.hi_le_length
    rw [pow_succ]
    omega
  have hCC := winCC_le (lo := α - capOf R) (hi := α) (m := capOf R) (by linarith)
  have hOC := winOC_le (lo := α) (hi := α + capOf R) (m := capOf R) (by linarith)
  have hK0 : 0 ≤ 400 * A * Real.sqrt ((2 ^ hgtOf R : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hA0) (Real.sqrt_nonneg _)
  have h1 : HasProfile read (fun x => firstSearch a letter read q x R α)
      (fun _ => 400 * A * Real.sqrt ((2 ^ hgtOf R : ℕ) : ℝ) +
        400 * A * Real.sqrt ((2 ^ hgtOf R : ℕ) : ℝ)) :=
    (hasProfile_lastMid hA (by omega) (by omega)).pair
      (hasProfile_firstMid hA (by omega) (by omega))
  have h2 := h1.seq
    (g := fun x => firstThird a letter read q x R
      (firstPQ D R α (firstSearch a letter read q x R α)).2)
    (d := fun _ => 400 * A * Real.sqrt ((2 ^ hgtOf R : ℕ) : ℝ)) fun o => by
      have e : ∀ z : {x // firstSearch a letter read q x R α = o},
          firstThird a letter read q z.1 R (firstPQ D R α (firstSearch a letter read q z.1 R α)).2 =
            firstThird a letter read q z.1 R (firstPQ D R α o).2 := fun z => by rw [z.2]
      rcases hv : (firstPQ D R α o).2 with _ | v
      · refine (HasProfile.const _ _ fun z w => ?_).mono fun _ => hK0
        rw [e, e, hv]
        rfl
      · refine ((hasProfile_firstMid (D := D) (a := a) (letter := letter) (read := read) hA
          (s := v + 1) (t := min (v + capOf R + 1) (dmid q))
          (h := hgtOf R) (by omega) (by omega)).comap
          (fun z : {x // firstSearch a letter read q x R α = o} => z.1)).ofKer fun z w => ?_
        rw [e, e, hv]
        rfl
  have hB : 0 ≤ 72 * (1 + A + C) * Real.sqrt (capOf R : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
  have h3 := h2.seq
    (g := fun x => (firstPair a letter read q x R α β).map fun st =>
      atomPay a letter read q x st.1 st.2)
    (d := fun x => (firstPair a letter read q x R α β).elim 0 fun st => payCost q A C st.1 st.2)
    fun o => by
      have e : ∀ z : {x // (firstSearch a letter read q x R α, firstThird a letter read q x R
          (firstPQ D R α (firstSearch a letter read q x R α)).2) = o},
          firstPair a letter read q z.1 R α β = firstDecide D R α β (firstPQ D R α o.1) o.2 :=
        fun z => by
          obtain ⟨y, hy⟩ := z
          change firstPair a letter read q y R α β = _
          rw [← hy]
          rfl
      rcases hP : firstDecide D R α β (firstPQ D R α o.1) o.2 with _ | ⟨s, t⟩
      · refine (HasProfile.const _ _ fun z w => ?_).mono fun z => ?_
        · simp only [e, hP, Option.map_none]
        · simp only [e, hP, Option.elim_none, le_refl]
      · refine (((hasProfile_atomPay (letter := letter) (q := q) hA hC hF s t).comap
          (fun z : {x // (firstSearch a letter read q x R α, firstThird a letter read q x R
            (firstPQ D R α (firstSearch a letter read q x R α)).2) = o} => z.1)).ofKer
          fun z w => ?_).mono fun z => ?_
        · simp only [e, hP, Option.map_some, Option.some.injEq]
        · simp only [e, hP, Option.elim_some, le_refl]
  have hd : ∀ x, (firstPair a letter read q x R α β).elim 0
      (fun st => payCost q A C st.1 st.2) ≤ 72 * (1 + A + C) * Real.sqrt (capOf R : ℝ) := by
    intro x
    rcases hP : firstPair a letter read q x R α β with _ | ⟨s, t⟩
    · exact hB
    · have hS : (macroPart a letter read q).firstIn x R α β =
          some (s, t, atomPay a letter read q x s t) := by
        rw [← firstScan_eq (hx x) (hq x) hR hαβ, firstScan, hP]
        rfl
      obtain ⟨s', hs', he⟩ := firstIn_eq_some hS
      have hs's := candidates_subset hs'
      rw [locate, start_of_mem (mem_starts.1 hs's).1, Prod.mk.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, -⟩ := he
      have hmass : (macroPart a letter read q).mass x s ≤ capOf R :=
        (le_capOf_iff hR _).1 (mem_candidates.1 hs').2.2.2
      refine (payCost_le hA0 hC hs's).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast hmass)) ?_)
      exact mul_nonneg (by norm_num) (by linarith)
  refine (h3.output (fun x => firstScan a letter read q x R α β) fun x y hxy => ?_).mono
    fun x => ?_
  · simp only [Prod.mk.injEq] at hxy
    obtain ⟨⟨h1e, h2e⟩, hze⟩ := hxy
    have hP : firstPair a letter read q x R α β = firstPair a letter read q y R α β :=
      congrArg₂ (fun o p => firstDecide D R α β (firstPQ D R α o) p) h1e h2e
    unfold firstScan
    rw [← hP] at hze ⊢
    generalize firstPair a letter read q x R α β = P at hze ⊢
    rcases P with _ | ⟨s, t⟩
    · simp only [Option.map_none]
    · simp only [Option.map_some, Option.some.injEq] at hze ⊢
      rw [hze]
  · have := hd x
    unfold scanCost
    linarith

/-- **The first macroletter scan** (`alg:atom-access`): the first atom with center in `[α, β)`
and mass at most `2R`, with its endpoints and macroletter, costs `scanConst A C √R`. -/
theorem hasProfile_firstIn_macro {A C : ℝ} (hA : DiagonalRootFamily W A) (hC : 0 ≤ C)
    (hF : ProjectedAbove V a C) (hx : ∀ x, InClass a letter read x)
    (hq : ∀ x, IsLastHull a letter read x q) {R α β : ℝ} (hR : 0 < R) (hαβ : β - α ≤ R) :
    HasProfile read (fun x => (macroPart a letter read q).firstIn x R α β)
      (fun _ => scanConst A C * Real.sqrt R) := by
  classical
  by_cases hm0 : capOf R = 0
  · have h2R : 2 * R < 1 := Nat.floor_eq_zero.1 hm0
    refine (HasProfile.const read _ fun x y => ?_).mono fun _ =>
      mul_nonneg (scanConst_nonneg hA.nonneg hC) (Real.sqrt_nonneg _)
    rw [firstIn_eq_none_of_lt h2R, firstIn_eq_none_of_lt h2R]
  · have h := (hasProfile_firstScan hA hC hF hx hq hR hαβ).mono fun _ =>
      scanCost_le hA.nonneg hC hR hm0
    rwa [show (fun x => firstScan a letter read q x R α β) =
      fun x => (macroPart a letter read q).firstIn x R α β from
      funext fun x => firstScan_eq (hx x) (hq x) hR hαβ] at h

end Cost

end MonoidProduct.BlockTriangular.Hulls
