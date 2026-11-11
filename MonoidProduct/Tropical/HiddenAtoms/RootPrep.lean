import MonoidProduct.Tropical.HiddenAtoms.Walk

set_option linter.style.header false

/-!
# Preparing the root context of the inflated partition

The root context of the inflated partition in the proof of `mass:inflation` of
`square-root-products-and-optimization.tex`: the two inflated host ends
`rootCtx h x = (inflY x h lo, inflY x h hi)` are computed from the base
containing-atom interface by walking `h` atoms inward from each host end.
Since `prevB^[k] lo = lo` and `nextB^[k] hi = hi`, the inflated end
`inflY x h lo` depends only on the right neighbours `nextB^[k] lo`, and
`inflY x h hi` only on the left neighbours `prevB^[k] hi`, for `k ≤ h`.

* `locWalkR x n b`: at most `n` locator calls walking right from the tick `b`.
  At a tick `b < hi` it records `locate x b` and moves to the right end
  `nextB x b` of that atom; at `hi` it stops, without a call, since every
  further neighbour is the known host end.
* `locWalkL x n b`: at most `n` locator calls walking left.  At a tick
  `b > lo` it records `locate x (b - 1)`, the atom ending at the boundary `b`,
  and moves to its left end `prevB x b`; at `lo` it stops without a call.
* `nextB_iter_eq_of_locWalkR`, `prevB_iter_eq_of_locWalkL`: the recorded
  atoms determine the first `n` right (left) neighbours of `b`, so the two
  walks of length `h` from the host ends determine the root context
  (`rootCtx_eq_of_locWalk`).
* `HasLocator.hasProfile_locWalkR`, `HasLocator.hasProfile_locWalkL`: with a
  locator of coefficient `c ≥ 0`, a walk of `n` calls has the constant profile
  `n · c √(hi - lo)` on any promise, by exact-history composition on the
  fibers of the previous answer; every atom has mass at most `hi - lo`
  (`mass_le_host`).
* `HasLocator.hasProfile_rootCtx`: the root context has the constant profile
  `4 h c √(hi - lo)`, where `hi - lo` is the truncated difference of naturals
  (exact, as `lo ≤ hi`).  The pair of walks costs `2 h c √(hi - lo)`, and the
  single final output mask doubles it.
-/

namespace MonoidProduct.HiddenAtoms.Partition

open Finset MonoidProduct.Tropical.ExactHistory

variable {X P : Type} (A : Partition X P)

/-! ## Locator walks -/

/-- At most `n` locator calls walking right from the tick `b`: each records the
atom containing the current tick and moves to its right end; the walk stops at
`hi`. -/
def locWalkR (x : X) : ℕ → ℕ → List (ℕ × ℕ × P)
  | 0, _ => []
  | n + 1, b => if b < A.hi then A.locate x b :: locWalkR x n (A.nextB x b) else []

/-- At most `n` locator calls walking left from the tick `b`: each records the
atom containing the tick `b - 1` and moves to its left end; the walk stops at
`lo`. -/
def locWalkL (x : X) : ℕ → ℕ → List (ℕ × ℕ × P)
  | 0, _ => []
  | n + 1, b => if A.lo < b then A.locate x (b - 1) :: locWalkL x n (A.prevB x b) else []

variable {A} {x x' : X}

/-- Every atom of the host has mass at most the host mass. -/
theorem mass_le_host {p : ℕ} (hp : A.lo ≤ p) : A.mass x p ≤ A.hi - A.lo :=
  tsub_le_tsub stop_le_hi (lo_le_start hp)

/-- From a tick at or beyond `hi`, every right neighbour is `hi`. -/
theorem nextB_iter_succ_of_hi_le {b : ℕ} (hb : A.hi ≤ b) (k : ℕ) :
    (A.nextB x)^[k + 1] b = A.hi := by
  rw [Function.iterate_succ_apply, nextB_of_hi_le hb, nextB_iter_hi]

/-- From a tick at or below `lo`, every left neighbour is `lo`. -/
theorem prevB_iter_succ_of_le_lo {b : ℕ} (hb : b ≤ A.lo) (k : ℕ) :
    (A.prevB x)^[k + 1] b = A.lo := by
  rw [Function.iterate_succ_apply, prevB_of_le_lo hb, prevB_iter_lo]

/-- **A right walk determines the right neighbours it passes**: equal walks of
length `n` from `b` give equal `k`-th right neighbours of `b` for `k ≤ n`. -/
theorem nextB_iter_eq_of_locWalkR {n b : ℕ} (he : A.locWalkR x n b = A.locWalkR x' n b) :
    ∀ k ≤ n, (A.nextB x)^[k] b = (A.nextB x')^[k] b := by
  induction n generalizing b with
  | zero =>
    intro k hk
    obtain rfl := Nat.le_zero.1 hk
    rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      by_cases hb : b < A.hi
      · simp only [locWalkR, hb, ↓reduceIte, List.cons.injEq] at he
        have h1 : A.nextB x b = A.nextB x' b := congrArg (fun w => w.2.1) he.1
        have he2 := he.2
        rw [← h1] at he2
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← h1]
        exact ih he2 k (by omega)
      · rw [nextB_iter_succ_of_hi_le (not_lt.1 hb), nextB_iter_succ_of_hi_le (not_lt.1 hb)]

/-- **A left walk determines the left neighbours it passes**: equal walks of
length `n` from `b` give equal `k`-th left neighbours of `b` for `k ≤ n`. -/
theorem prevB_iter_eq_of_locWalkL {n b : ℕ} (he : A.locWalkL x n b = A.locWalkL x' n b) :
    ∀ k ≤ n, (A.prevB x)^[k] b = (A.prevB x')^[k] b := by
  induction n generalizing b with
  | zero =>
    intro k hk
    obtain rfl := Nat.le_zero.1 hk
    rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      by_cases hb : A.lo < b
      · simp only [locWalkL, hb, ↓reduceIte, List.cons.injEq] at he
        have h1 : A.prevB x b = A.prevB x' b := by
          simp only [prevB, hb, ↓reduceIte]
          exact congrArg (fun w => w.1) he.1
        have he2 := he.2
        rw [← h1] at he2
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← h1]
        exact ih he2 k (by omega)
      · rw [prevB_iter_succ_of_le_lo (not_lt.1 hb), prevB_iter_succ_of_le_lo (not_lt.1 hb)]

/-- **The walks from the host ends determine the root context**: the right walk
from `lo` fixes `inflY x h lo` and the left walk from `hi` fixes
`inflY x h hi`. -/
theorem rootCtx_eq_of_locWalk (h : ℕ) (hR : A.locWalkR x h A.lo = A.locWalkR x' h A.lo)
    (hL : A.locWalkL x h A.hi = A.locWalkL x' h A.hi) : A.rootCtx h x = A.rootCtx h x' := by
  have e1 : ∑ k ∈ range h, (A.nextB x)^[k + 1] A.lo = ∑ k ∈ range h, (A.nextB x')^[k + 1] A.lo :=
    sum_congr rfl fun k hk => nextB_iter_eq_of_locWalkR hR (k + 1) (mem_range.1 hk)
  have e2 : ∑ k ∈ range h, (A.prevB x)^[k + 1] A.hi = ∑ k ∈ range h, (A.prevB x')^[k + 1] A.hi :=
    sum_congr rfl fun k hk => prevB_iter_eq_of_locWalkL hL (k + 1) (mem_range.1 hk)
  simp only [rootCtx, inflY, prevB_iter_lo, nextB_iter_hi, e1, e2]

/-! ## Profiles -/

section Profiles

variable {I S : Type} [Fintype I] [DecidableEq S] [Fintype X] [DecidableEq P]

/-- **One locator call** at a host tick costs at most `c √(hi - lo)`, on any
promise. -/
theorem HasLocator.hasProfile_locate_host {read : X → I → S} {c : ℝ}
    (hloc : A.HasLocator read c) (hc : 0 ≤ c) {p : ℕ} (hp : A.lo ≤ p) (hp' : p < A.hi)
    {Y : Type} [Fintype Y] (e : Y → X) :
    HasProfile (fun y => read (e y)) (fun y => A.locate (e y) p)
      (fun _ => c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ)) := by
  classical
  refine ((hloc p hp hp').comap e).mono fun y => ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast mass_le_host hp)) hc

/-- **A right locator walk** of `n` calls from a tick `b ≥ lo` has the constant
profile `n · c √(hi - lo)`, on any promise. -/
theorem HasLocator.hasProfile_locWalkR {read : X → I → S} {c : ℝ}
    (hloc : A.HasLocator read c) (hc : 0 ≤ c) (n : ℕ) {Y : Type} [Fintype Y] (e : Y → X)
    {b : ℕ} (hb : A.lo ≤ b) :
    HasProfile (fun y => read (e y)) (fun y => A.locWalkR (e y) n b)
      (fun _ => n * (c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ))) := by
  classical
  induction n generalizing Y b with
  | zero =>
    simpa [locWalkR] using HasProfile.const (fun y => read (e y))
      (fun _ => ([] : List (ℕ × ℕ × P))) fun _ _ => rfl
  | succ n ih =>
    by_cases hbh : b < A.hi
    · have hstep := hloc.hasProfile_locate_host hc hb hbh e
      have hpair := hstep.seq (g := fun y => A.locWalkR (e y) n (A.nextB (e y) b))
        (d := fun _ => n * (c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ))) fun w => by
          rcases isEmpty_or_nonempty {y // A.locate (e y) b = w} with hY | ⟨⟨z₀⟩⟩
          · exact hasProfile_of_isEmpty _ _ _
          have hw : ∀ z : {y // A.locate (e y) b = w}, A.nextB (e z.1) b = w.2.1 :=
            fun z => congrArg (fun o => o.2.1) z.2
          have hlo : A.lo ≤ w.2.1 := by
            rw [← hw z₀]
            exact hb.trans (lt_nextB hbh).le
          simp only [hw]
          exact ih (fun z : {y // A.locate (e y) b = w} => e z.1) hlo
      refine (hpair.ofKer fun y₁ y₂ => ?_).mono fun _ => by push_cast; linarith
      simp only [locWalkR, hbh, ↓reduceIte, List.cons.injEq, Prod.mk.injEq]
    · refine (HasProfile.const _ _ fun y₁ y₂ => ?_).mono fun _ => by positivity
      simp only [locWalkR, hbh, ↓reduceIte]

/-- **A left locator walk** of `n` calls from a tick `b ≤ hi` has the constant
profile `n · c √(hi - lo)`, on any promise. -/
theorem HasLocator.hasProfile_locWalkL {read : X → I → S} {c : ℝ}
    (hloc : A.HasLocator read c) (hc : 0 ≤ c) (n : ℕ) {Y : Type} [Fintype Y] (e : Y → X)
    {b : ℕ} (hb : b ≤ A.hi) :
    HasProfile (fun y => read (e y)) (fun y => A.locWalkL (e y) n b)
      (fun _ => n * (c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ))) := by
  classical
  induction n generalizing Y b with
  | zero =>
    simpa [locWalkL] using HasProfile.const (fun y => read (e y))
      (fun _ => ([] : List (ℕ × ℕ × P))) fun _ _ => rfl
  | succ n ih =>
    by_cases hbl : A.lo < b
    · have hstep := hloc.hasProfile_locate_host hc (p := b - 1) (by omega) (by omega) e
      have hpair := hstep.seq (g := fun y => A.locWalkL (e y) n (A.prevB (e y) b))
        (d := fun _ => n * (c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ))) fun w => by
          rcases isEmpty_or_nonempty {y // A.locate (e y) (b - 1) = w} with hY | ⟨⟨z₀⟩⟩
          · exact hasProfile_of_isEmpty _ _ _
          have hw : ∀ z : {y // A.locate (e y) (b - 1) = w}, A.prevB (e z.1) b = w.1 :=
            fun z => by
              simp only [prevB, hbl, ↓reduceIte]
              exact congrArg (fun o => o.1) z.2
          have hhi : w.1 ≤ A.hi := by
            rw [← hw z₀]
            exact (prevB_lt hbl).le.trans hb
          simp only [hw]
          exact ih (fun z : {y // A.locate (e y) (b - 1) = w} => e z.1) hhi
      refine (hpair.ofKer fun y₁ y₂ => ?_).mono fun _ => by push_cast; linarith
      simp only [locWalkL, hbl, ↓reduceIte, List.cons.injEq, Prod.mk.injEq]
    · refine (HasProfile.const _ _ fun y₁ y₂ => ?_).mono fun _ => by positivity
      simp only [locWalkL, hbl, ↓reduceIte]

/-- **The root context is prepared from the locator**: the two inflated host
ends of the inflated partition have the constant profile `4 h c √(hi - lo)`.
The right walk from `lo` and the left walk from `hi`, `h` locator calls each,
are kept as the history, and the root context is one output of it. -/
theorem HasLocator.hasProfile_rootCtx {read : X → I → S} {c : ℝ} (hloc : A.HasLocator read c)
    (hc : 0 ≤ c) (h : ℕ) :
    HasProfile read (fun x => A.rootCtx h x)
      (fun _ => 4 * h * c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ)) := by
  classical
  have hR := hloc.hasProfile_locWalkR hc h (fun x => x) (b := A.lo) le_rfl
  have hL := hloc.hasProfile_locWalkL hc h (fun x => x) (b := A.hi) le_rfl
  refine ((hR.pair hL).output _ fun x x' hxx' =>
    rootCtx_eq_of_locWalk h (Prod.mk.inj hxx').1 (Prod.mk.inj hxx').2).mono fun _ => ?_
  exact le_of_eq (by ring)

end Profiles

end MonoidProduct.HiddenAtoms.Partition
