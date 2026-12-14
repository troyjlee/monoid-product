import MonoidProduct.Tropical.Block.Hulls.AtomPay
import MonoidProduct.Tropical.HiddenAtoms.DelimScanLast

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The paid last macroletter scan

The second half of the size-capped atom-center scanner of `alg:atom-access` of
[MS1] for the macroletter partition
`macroPart a letter read q` (`q` the last hull): the mirror image of `ScanFirst.lean`, at a
public scale `R > 0` and a public window `[α, β)` of length at most `R`, with `m = capOf R` and
`h = hgtOf R`.

* `lastSearch`: two capped midpoint searches, the last hull midpoint in the ticks `[β - m, β)`
  and the first one in `[β, β + m]`, both clipped before `q`'s midpoint; `lastPQ` adds the
  host-end sentinels and gives the visible delimiters `p` and `q'`.
* `lastThird`: before `p`, the last capped hull midpoint in `[p - m, p)`; `lastO` gives the
  previous visible delimiter `o`.  This search depends on the earlier history only through `p`.
* `lastPair`: the pair chosen by `pick` from `(p, q')` and `(o, p)`; `lastScan` adds its paid
  macroletter `atomPay`.
* `lastScan_eq`: on an input in the class whose last hull is `q`, the paid scan is the last
  scan of the partition (`lastIn_eq_pick` with the visible delimiters, and `atomPay_eq`).
* `hasProfile_lastScan`: three searches and one payload, doubled by the output mask:
  `scanCost A C R`.
* `hasProfile_lastIn_macro`: the last scan of the macroletters costs `scanConst A C √R`.
-/

namespace MonoidProduct.BlockTriangular.Hulls

open Finset MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.Tropical.ExactHistory

variable {V : Type} [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    {S X : Type} {n D : ℕ}
variable (a : W) (letter : S → V) (read : X → Fin n → S) (q : DyadicNode D)

/-- **The first two searches of the last scan**: the last capped hull midpoint in the ticks
`[β - m, β)` and the first one in `[β, β + m]`, both clipped before `q`'s midpoint. -/
noncomputable def lastSearch (x : X) (R β : ℝ) :
    Option (DyadicNode D) × Option (DyadicNode D) :=
  (lastMid a letter read x (winCO (β - capOf R) β).1
      (min (winCO (β - capOf R) β).2 (dmid q)) (hgtOf R),
    firstMid a letter read x (winCC β (β + capOf R)).1
      (min (winCC β (β + capOf R)).2 (dmid q)) (hgtOf R))

/-- The visible delimiters `p` (the last one in `[β - m, β)`) and `q'` (the first one in
`[β, β + m]`), from the first two searches and the host-end sentinels. -/
noncomputable def lastPQ (D : ℕ) (R β : ℝ) (o : Option (DyadicNode D) × Option (DyadicNode D)) :
    Option ℕ × Option ℕ :=
  (lastOf D (winCO (β - capOf R) β).1 (winCO (β - capOf R) β).2 o.1,
    firstOf D (winCC β (β + capOf R)).1 (winCC β (β + capOf R)).2 o.2)

/-- **The third search of the last scan**: before the delimiter `u`, the last capped hull
midpoint in the ticks `[u - m, u)`, clipped before `q`'s midpoint; nothing without `u`. -/
noncomputable def lastThird (x : X) (R : ℝ) : Option ℕ → Option (DyadicNode D)
  | some u => lastMid a letter read x (u - capOf R) (min u (dmid q)) (hgtOf R)
  | none => none

/-- The visible delimiter `o` (the last one in `[u - m, u)`) from the third search. -/
noncomputable def lastO (D : ℕ) (R : ℝ) : Option ℕ → Option (DyadicNode D) → Option ℕ
  | some u, o => lastOf D (u - capOf R) u o
  | none, _ => none

/-- The decision of the last scan from the delimiters `(p, q')` and the third search. -/
noncomputable def lastDecide (D : ℕ) (R α β : ℝ) (pq : Option ℕ × Option ℕ)
    (o : Option (DyadicNode D)) : Option (ℕ × ℕ) :=
  pick (capOf R) α β (Option.map₂ Prod.mk pq.1 pq.2)
    (Option.map₂ Prod.mk (lastO D R pq.1 o) pq.1)

/-- **The pair chosen by the last scan.** -/
noncomputable def lastPair (x : X) (R α β : ℝ) : Option (ℕ × ℕ) :=
  lastDecide D R α β (lastPQ D R β (lastSearch a letter read q x R β))
    (lastThird a letter read q x R (lastPQ D R β (lastSearch a letter read q x R β)).1)

/-- **The paid last scan**: the chosen pair with its paid macroletter. -/
noncomputable def lastScan (x : X) (R α β : ℝ) : Option (ℕ × ℕ × V) :=
  (lastPair a letter read q x R α β).map fun st =>
    (st.1, st.2, atomPay a letter read q x st.1 st.2)

variable {a letter read q} {x : X}

/-- **The paid last scan is the last scan**, on an input in the class whose last hull is `q`. -/
theorem lastScan_eq (hx : InClass a letter read x) (hq : IsLastHull a letter read x q)
    {R α β : ℝ} (hR : 0 < R) (hαβ : β - α ≤ R) :
    lastScan a letter read q x R α β = (macroPart a letter read q).lastIn x R α β := by
  have hm := le_capOf_iff hR
  have hE := visibleSet_visDelims (a := a) (letter := letter) (read := read) (q := q) (x := x)
    (capOf_le_pow R)
  have hp : IsMaxIn (visDelims a letter read q x (hgtOf R))
      (fun e => β - capOf R ≤ (e : ℝ) ∧ (e : ℝ) < β)
      (lastPQ D R β (lastSearch a letter read q x R β)).1 :=
    (isMaxIn_lastOf hq _ _ _).congr fun _ => mem_winCO
  have hq' : IsMinIn (visDelims a letter read q x (hgtOf R))
      (fun e => β ≤ (e : ℝ) ∧ (e : ℝ) ≤ β + capOf R)
      (lastPQ D R β (lastSearch a letter read q x R β)).2 :=
    (isMinIn_firstOf hq _ _ _).congr fun _ => mem_winCC
  have ho : ∀ u, (lastPQ D R β (lastSearch a letter read q x R β)).1 = some u →
      IsMaxIn (visDelims a letter read q x (hgtOf R)) (fun e => u ≤ e + capOf R ∧ e < u)
        (lastO D R (lastPQ D R β (lastSearch a letter read q x R β)).1
          (lastThird a letter read q x R (lastPQ D R β (lastSearch a letter read q x R β)).1)) := by
    intro u hu
    rw [hu]
    exact (isMaxIn_lastOf hq (u - capOf R) u (hgtOf R)).congr fun e => by omega
  have hL : (macroPart a letter read q).lastIn x R α β =
      (lastPair a letter read q x R α β).map
        fun st => (st.1, st.2, (macroPart a letter read q).pay x st.1) :=
    lastIn_eq_pick hm hαβ hE hp hq' ho
  unfold lastScan
  rw [hL]
  rcases hst : lastPair a letter read q x R α β with _ | ⟨s, t⟩
  · rw [Option.map_none, Option.map_none]
  · rw [hst, Option.map_some] at hL
    obtain ⟨s', hs, he⟩ := lastIn_eq_some hL
    have hs' := (mem_candidates.1 hs).1
    simp only [Partition.locate, start_of_mem (mem_starts.1 hs').1, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    simp only [Option.map_some, atomPay_eq hx hq hs', macroPart_pay]

section Cost

variable [Finite S] [DecidableEq S] [Fintype X]

/-- **The cost of the paid last scan**: `scanCost A C R`, on a promise in the class whose last
hull is `q`. -/
theorem hasProfile_lastScan {A C : ℝ} (hA : DiagonalRootFamily W A) (hC : 0 ≤ C)
    (hF : ProjectedAbove V a C) (hx : ∀ x, InClass a letter read x)
    (hq : ∀ x, IsLastHull a letter read x q) {R α β : ℝ} (hR : 0 < R) (hαβ : β - α ≤ R) :
    HasProfile read (fun x => lastScan a letter read q x R α β) (fun _ => scanCost A C R) := by
  classical
  have hA0 := hA.nonneg
  have hK : 0 ≤ 1 + A + C := by linarith
  have hm := le_capOf_iff hR
  have hmh := capOf_le_pow R
  have hh : capOf R + 1 ≤ 2 ^ (hgtOf R + 1) := by
    have := Nat.one_le_two_pow (n := hgtOf R)
    rw [pow_succ]
    omega
  have hqD : dmid q ≤ 2 ^ (D + 1) := by
    have := (dmid_mem q).2
    have := q.hi_le_length
    rw [pow_succ]
    omega
  have hc0 : 0 ≤ 400 * A * Real.sqrt ((2 ^ hgtOf R : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hA0) (Real.sqrt_nonneg _)
  -- the first two searches
  have hw1 := winCO_le (lo := β - capOf R) (hi := β) (m := capOf R) (by linarith)
  have hw2 := winCC_le (lo := β) (hi := β + capOf R) (m := capOf R) (by linarith)
  have H1 : HasProfile read (fun x => lastSearch a letter read q x R β)
      (fun _ => 400 * A * Real.sqrt ((2 ^ hgtOf R : ℕ) : ℝ) +
        400 * A * Real.sqrt ((2 ^ hgtOf R : ℕ) : ℝ)) :=
    (hasProfile_lastMid hA (by omega) (by omega)).pair
      (hasProfile_firstMid hA (by omega) (by omega))
  -- the third search, on each fiber of the first two
  have F2 : ∀ o, HasProfile (fun z : {x // lastSearch a letter read q x R β = o} => read z.1)
      (fun z => lastThird a letter read q z.1 R
        (lastPQ D R β (lastSearch a letter read q z.1 R β)).1)
      (fun _ => 400 * A * Real.sqrt ((2 ^ hgtOf R : ℕ) : ℝ)) := by
    intro o
    rcases hu : (lastPQ D R β o).1 with _ | u
    · refine (HasProfile.const _ _ fun z w => ?_).mono fun _ => hc0
      rw [z.2, w.2, hu]
      rfl
    · have e : ∀ z : {x // lastSearch a letter read q x R β = o},
          lastThird a letter read q z.1 R (lastPQ D R β (lastSearch a letter read q z.1 R β)).1 =
            lastMid a letter read z.1 (u - capOf R) (min u (dmid q)) (hgtOf R) := fun z => by
        rw [z.2, hu]
        rfl
      refine ((hasProfile_lastMid (D := D) (a := a) (letter := letter) (read := read) hA
        (s := u - capOf R) (t := min u (dmid q)) (h := hgtOf R) (by omega) (by omega)).comap
        (fun z : {x // lastSearch a letter read q x R β = o} => z.1)).ofKer fun z w => ?_
      rw [e z, e w]
  have H2 := H1.seq
    (g := fun x => lastThird a letter read q x R
      (lastPQ D R β (lastSearch a letter read q x R β)).1)
    (d := fun _ => 400 * A * Real.sqrt ((2 ^ hgtOf R : ℕ) : ℝ)) F2
  -- the payload, on each fiber of the three searches
  have e3 : ∀ (o : (Option (DyadicNode D) × Option (DyadicNode D)) × Option (DyadicNode D))
      (y : X), (lastSearch a letter read q y R β,
        lastThird a letter read q y R (lastPQ D R β (lastSearch a letter read q y R β)).1) = o →
      lastPair a letter read q y R α β = lastDecide D R α β (lastPQ D R β o.1) o.2 :=
    fun o y hy => by
      subst hy
      rfl
  have F3 : ∀ o : (Option (DyadicNode D) × Option (DyadicNode D)) × Option (DyadicNode D),
      HasProfile (fun z : {x // (lastSearch a letter read q x R β,
        lastThird a letter read q x R (lastPQ D R β (lastSearch a letter read q x R β)).1) = o} =>
          read z.1)
      (fun z => (lastPair a letter read q z.1 R α β).map
        fun st => atomPay a letter read q z.1 st.1 st.2)
      (fun z => (lastPair a letter read q z.1 R α β).elim 0
        fun st => payCost q A C st.1 st.2) := by
    intro o
    rcases hP : lastDecide D R α β (lastPQ D R β o.1) o.2 with _ | st
    · refine (HasProfile.const _ _ fun z w => ?_).mono fun z => ?_
      · rw [e3 o z.1 z.2, e3 o w.1 w.2, hP, Option.map_none, Option.map_none]
      · rw [e3 o z.1 z.2, hP, Option.elim_none]
    · refine (((hasProfile_atomPay (a := a) (letter := letter) (read := read) (q := q) hA hC hF
        st.1 st.2).comap (fun z : {x // (lastSearch a letter read q x R β,
          lastThird a letter read q x R (lastPQ D R β (lastSearch a letter read q x R β)).1) = o} =>
            z.1)).ofKer fun z w => ?_).mono fun z => ?_
      · rw [e3 o z.1 z.2, e3 o w.1 w.2, hP]
        simp only [Option.map_some, Option.some.injEq]
      · rw [e3 o z.1 z.2, hP, Option.elim_some]
  have H3 := H2.seq
    (g := fun x => (lastPair a letter read q x R α β).map
        fun st => atomPay a letter read q x st.1 st.2)
    (d := fun x => (lastPair a letter read q x R α β).elim 0
        fun st => payCost q A C st.1 st.2) F3
  refine (H3.output (fun x => lastScan a letter read q x R α β) fun x y hxy => ?_).mono
    fun x => ?_
  · -- the paid scan is a function of the history
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨⟨h1, h2⟩, h3⟩ := hxy
    have hP : lastPair a letter read q x R α β = lastPair a letter read q y R α β :=
      congrArg₂ (fun p o => lastDecide D R α β (lastPQ D R β p) o) h1 h2
    unfold lastScan
    rw [← hP] at h3 ⊢
    rcases hst : lastPair a letter read q x R α β with _ | st
    · rw [Option.map_none, Option.map_none]
    · rw [hst, Option.map_some, Option.map_some, Option.some.injEq] at h3
      rw [Option.map_some, Option.map_some, h3]
  · -- the payload is that of an actual atom of mass at most `capOf R`
    have hd : (lastPair a letter read q x R α β).elim 0 (fun st => payCost q A C st.1 st.2) ≤
        72 * (1 + A + C) * Real.sqrt (capOf R : ℝ) := by
      rcases hst : lastPair a letter read q x R α β with _ | ⟨s, t⟩
      · rw [Option.elim_none]
        exact mul_nonneg (mul_nonneg (by norm_num) hK) (Real.sqrt_nonneg _)
      · rw [Option.elim_some]
        have hS := lastScan_eq (hx x) (hq x) hR hαβ
        unfold lastScan at hS
        rw [hst, Option.map_some] at hS
        obtain ⟨s', hs, he⟩ := lastIn_eq_some hS.symm
        have hs' := (mem_candidates.1 hs).1
        have hmass := (hm _).1 (mem_candidates.1 hs).2.2.2
        simp only [Partition.locate, start_of_mem (mem_starts.1 hs').1, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, -⟩ := he
        refine (payCost_le hA0 hC hs').trans ?_
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hmass))
          (mul_nonneg (by norm_num) hK)
    unfold scanCost
    linarith

/-- **The last macroletter scan** (`alg:atom-access`): the last atom with center in `[α, β)` and
mass at most `2R`, with its endpoints and macroletter, costs `scanConst A C √R`. -/
theorem hasProfile_lastIn_macro {A C : ℝ} (hA : DiagonalRootFamily W A) (hC : 0 ≤ C)
    (hF : ProjectedAbove V a C) (hx : ∀ x, InClass a letter read x)
    (hq : ∀ x, IsLastHull a letter read x q) {R α β : ℝ} (hR : 0 < R) (hαβ : β - α ≤ R) :
    HasProfile read (fun x => (macroPart a letter read q).lastIn x R α β)
      (fun _ => scanConst A C * Real.sqrt R) := by
  classical
  have hA0 := hA.nonneg
  by_cases hm0 : capOf R = 0
  · have h2R : 2 * R < 1 := Nat.floor_eq_zero.1 hm0
    refine (HasProfile.const read _ fun x y => ?_).mono fun _ =>
      mul_nonneg (scanConst_nonneg hA0 hC) (Real.sqrt_nonneg _)
    rw [lastIn_eq_none_of_lt h2R, lastIn_eq_none_of_lt h2R]
  · have e : (fun x => (macroPart a letter read q).lastIn x R α β) =
        fun x => lastScan a letter read q x R α β :=
      funext fun x => (lastScan_eq (hx x) (hq x) hR hαβ).symm
    rw [e]
    exact (hasProfile_lastScan hA hC hF hx hq hR hαβ).mono fun _ => scanCost_le hA0 hC hR hm0

end Cost

end MonoidProduct.BlockTriangular.Hulls
