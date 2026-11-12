import MonoidProduct.Tropical.HiddenAtoms.Cip.Summary

set_option linter.style.header false

/-!
# Hidden colored inversion: the exact radius search

Finding the exact compatible-prefix radius `rad b x s` of `hid:cip`
(`square-root-products-and-optimization.tex`, "Finding the exact compatible
prefix"), as one exact history on the original physical filters.

The search starts from a known compatible prefix `[s, s + w)` of whole atoms
(`RProm`); its transcript `rsearch` is the summary of that prefix followed by

* the **doubling rounds** `dbl`: with accepted mass `w`, locate the atom `H` of the
  tick `min (s + 2w - 1) (b - 1)` and summarize `[s, stop H)` (`dprobe`).  If it is
  compatible, accept it (the accepted mass at least doubles) and stop at `b`;
  otherwise
* the **cached bisection** `bisect` on the unknown whole-atom interval
  `[s + w, stop H)`: locate the atom `K` of the physical midpoint and summarize only
  the atoms between the cached compatible prefix and `K` (`bprobe`); the cache is
  combined with this summary and with the record of `K`.  Either the prefix before
  `K` is already incompatible (keep the part before `K`), or adding `K` breaks
  compatibility (`K` is the right guard: stop), or both are absorbed (keep the part
  after `K`).  Each continuing unknown interval has at most half the mass.

`hasProfile_rsearch`: the transcript has clean cost `cr c (√R + ovR)` with
`R = rad b x s - s` and `cr = 20 (1 + ks)`; the overshoot charge `ovR` pays for the
atom of the failed doubling probe.  `rsearch_det`: the transcript determines the
radius end and the right guard (`rout`).

Two differences from the manuscript's description, each costing at most a constant
factor: a doubling round summarizes the whole tested prefix `[s, stop H)` from
scratch rather than only its extension beyond the accepted prefix (the tested mass
at least doubles from round to round); and the atom of the failed probe is charged
through `ovR`, the atom of the tick `min (s + 2R - 1) (b - 1)` fixed by the exact
radius.  The failed probe's atom is either that atom, or it ends at or before that
tick and starts at or after the radius end, so its mass is at most `R`.

Both are proved along the recursion, one `HasProfile.seq` step per probe on the
fibers of its entry: the bisection costs `4 (1 + ks) c √(hi - lo)` on its promise
`BProm` (`hasProfile_bisect`), and the doubling rounds cost
`cr c (√R + ovR) - 4 (1 + ks) c √w` on theirs, `DProm` (`hasProfile_dbl`,
`dbl_step_le`); equal transcripts take the same branches (`bisect_det`, `dbl_det`).
-/

namespace MonoidProduct.HiddenAtoms.Cip

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical.ExactHistory
open MonoidProduct.HiddenAtoms.NeighborOr (State valid rank subStarts)
open MonoidProduct.ColoredInversion (CRecord)

variable {X P : Type} (A : Partition X P) (rec : ℕ × ℕ × P → CRecord ℝ)

/-- One entry of a search transcript: a located atom and a summary. -/
abbrev Entry (P : Type) := (ℕ × ℕ × P) × (Trop × Trop)

noncomputable instance entryDecidableEq [DecidableEq P] : DecidableEq (Entry P) :=
  haveI : DecidableEq (ℕ × ℕ × P) := inferInstance
  haveI : DecidableEq (Trop × Trop) := inferInstance
  inferInstance

noncomputable instance transcriptDecidableEq [DecidableEq P] :
    DecidableEq ((Trop × Trop) × List (Entry P)) :=
  haveI : DecidableEq (Trop × Trop) := inferInstance
  haveI : DecidableEq (List (Entry P)) := inferInstance
  inferInstance

/-- The physical midpoint of the unknown interval `[lo, hi)`. -/
def bmid (lo hi : ℕ) : ℕ := lo + (hi - lo) / 2

/-- **A bisection probe** on the unknown interval `[lo, hi)`: the atom of the
physical midpoint and the summary of the atoms from `lo` to it. -/
noncomputable def bprobe (lo hi : ℕ) (x : X) : Entry P :=
  (A.locate x (bmid lo hi), summ A rec x lo (A.start x (bmid lo hi)))

open Classical in
/-- **The cached bisection** on the unknown interval `[lo, hi)` with the cached
summary `σ` of the compatible prefix ending at `lo`. -/
noncomputable def bisect : ℕ → ℕ → ℕ → Trop × Trop → X → List (Entry P)
  | 0, _, _, _, _ => []
  | n + 1, lo, hi, σ, x =>
    bprobe A rec lo hi x ::
      (if Good (comb σ (bprobe A rec lo hi x).2) then
        (if Good (comb (comb σ (bprobe A rec lo hi x).2) (single rec (bprobe A rec lo hi x).1))
          then bisect n (bprobe A rec lo hi x).1.2.1 hi
            (comb (comb σ (bprobe A rec lo hi x).2) (single rec (bprobe A rec lo hi x).1)) x
          else [])
      else bisect n lo (bprobe A rec lo hi x).1.1 σ x)

/-- The tick `min (s + 2w - 1) (b - 1)` of a doubling probe with accepted mass `w`. -/
def dtick (s b w : ℕ) : ℕ := min (s + 2 * w - 1) (b - 1)

/-- **A doubling probe** with accepted mass `w`: the atom of the tick
`min (s + 2w - 1) (b - 1)` and the summary of `[s, its right end)`. -/
noncomputable def dprobe (s b w : ℕ) (x : X) : Entry P :=
  (A.locate x (dtick s b w), summ A rec x s (A.stop x (dtick s b w)))

open Classical in
/-- **The doubling rounds** from the accepted compatible prefix `[s, s + w)` with
summary `σ`, right end `b`, and fuel `n`. -/
noncomputable def dbl (s b : ℕ) : ℕ → ℕ → Trop × Trop → X → List (Entry P)
  | 0, _, _, _ => []
  | n + 1, w, σ, x =>
    if s + w < b then
      dprobe A rec s b w x ::
        (if Good (dprobe A rec s b w x).2 then
          (if (dprobe A rec s b w x).1.2.1 < b then
            dbl s b n ((dprobe A rec s b w x).1.2.1 - s) (dprobe A rec s b w x).2 x
          else [])
        else bisect A rec ((dprobe A rec s b w x).1.2.1 - (s + w)) (s + w)
          (dprobe A rec s b w x).1.2.1 σ x)
    else []

/-- **The radius search transcript** from the compatible prefix `[s, s + w)` with
right end `b`: the summary of the prefix, then the doubling rounds (fuel `b`). -/
noncomputable def rsearch (s w b : ℕ) (x : X) : (Trop × Trop) × List (Entry P) :=
  (summ A rec x s (s + w), dbl A rec s b b w (summ A rec x s (s + w)) x)

/-- **The promise of a radius search**: `s`, `s + w` and `b` are boundaries,
`0 < w`, `s + w ≤ b`, and `[s, s + w)` is compatible. -/
def RProm (s w b : ℕ) (x : X) : Prop :=
  s ∈ A.bd x ∧ s + w ∈ A.bd x ∧ b ∈ A.bd x ∧ 0 < w ∧ s + w ≤ b ∧ Compat A rec x s (s + w)

noncomputable instance (s w b : ℕ) : DecidablePred (RProm A rec s w b) := Classical.decPred _

/-- The search coefficient `cr = 20 (1 + ks)`. -/
noncomputable def cr : ℝ := 20 * (1 + ks)

theorem cr_pos : 0 < cr := by
  unfold cr
  linarith [ks_pos]

/-! ## Promises, continuations, charges -/

/-- **The promise of a bisection** on the unknown interval `[lo, hi)` with cached
summary `σ`: `[s, lo)` is compatible with summary `σ`, `[s, hi)` is not, all ends are
boundaries, and `s < lo < hi ≤ b`. -/
def BProm (s b lo hi : ℕ) (σ : Trop × Trop) (x : X) : Prop :=
  s ∈ A.bd x ∧ lo ∈ A.bd x ∧ hi ∈ A.bd x ∧ b ∈ A.bd x ∧ s < lo ∧ lo < hi ∧ hi ≤ b ∧
    summ A rec x s lo = σ ∧ Compat A rec x s lo ∧ ¬ Compat A rec x s hi

/-- **The promise of the doubling rounds**: the accepted prefix `[s, s + w)` is a
compatible whole-atom interval with summary `σ`, `0 < w`, and `s + w ≤ b`. -/
def DProm (s b w : ℕ) (σ : Trop × Trop) (x : X) : Prop :=
  s ∈ A.bd x ∧ s + w ∈ A.bd x ∧ b ∈ A.bd x ∧ 0 < w ∧ s + w ≤ b ∧ Compat A rec x s (s + w) ∧
    summ A rec x s (s + w) = σ

open Classical in
/-- The continuation of a bisection after its probe `a`. -/
noncomputable def restB (n lo hi : ℕ) (σ : Trop × Trop) (a : Entry P) (x : X) :
    List (Entry P) :=
  if Good (comb σ a.2) then
    (if Good (comb (comb σ a.2) (single rec a.1)) then
      bisect A rec n a.1.2.1 hi (comb (comb σ a.2) (single rec a.1)) x
    else [])
  else bisect A rec n lo a.1.1 σ x

open Classical in
/-- The continuation of a doubling round after its probe `a`. -/
noncomputable def restD (s b n w : ℕ) (σ : Trop × Trop) (a : Entry P) (x : X) :
    List (Entry P) :=
  if Good a.2 then
    (if a.1.2.1 < b then dbl A rec s b n (a.1.2.1 - s) a.2 x else [])
  else bisect A rec (a.1.2.1 - (s + w)) (s + w) a.1.2.1 σ x

open Classical in
/-- The charge of the continuation of a doubling round after its probe `a`. -/
noncomputable def costD (c : ℝ) (s b w : ℕ) (a : Entry P) (x : X) : ℝ :=
  if Good a.2 then
    (if a.1.2.1 < b then
      cr * c * (Real.sqrt ((rad A rec b x s - s : ℕ) : ℝ) + ovR A rec b x s) -
        4 * (1 + ks) * c * Real.sqrt ((a.1.2.1 - s : ℕ) : ℝ)
    else 0)
  else 4 * (1 + ks) * c * Real.sqrt ((a.1.2.1 - (s + w) : ℕ) : ℝ)

/-! ## Arithmetic -/

theorem cip_sqrt_le {k M : ℕ} (h : k ≤ M) : Real.sqrt (k : ℝ) ≤ Real.sqrt (M : ℝ) :=
  Real.sqrt_le_sqrt (by exact_mod_cast h)

/-- `√k ≤ 0.71 √M` when `2k ≤ M`. -/
theorem cip_sqrt_half {k M : ℕ} (h : 2 * k ≤ M) :
    Real.sqrt (k : ℝ) ≤ 71 / 100 * Real.sqrt (M : ℝ) := by
  have h' : (2 : ℝ) * k ≤ M := by exact_mod_cast h
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hM]
  nlinarith

theorem cip_sqrt_two_add {k R m : ℕ} (h : k ≤ 4 * R + m) :
    Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (R : ℝ) + Real.sqrt (m : ℝ) := by
  have h' : (k : ℝ) ≤ 4 * R + m := by exact_mod_cast h
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hR, Real.sq_sqrt hm,
    mul_nonneg (Real.sqrt_nonneg (R : ℝ)) (Real.sqrt_nonneg (m : ℝ))]

variable {A rec}

/-! ## Unfolding -/

theorem bisect_succ (n lo hi : ℕ) (σ : Trop × Trop) (x : X) :
    bisect A rec (n + 1) lo hi σ x =
      bprobe A rec lo hi x :: restB A rec n lo hi σ (bprobe A rec lo hi x) x := rfl

theorem dbl_succ (s b n w : ℕ) (σ : Trop × Trop) (x : X) :
    dbl A rec s b (n + 1) w σ x =
      if s + w < b then dprobe A rec s b w x :: restD A rec s b n w σ (dprobe A rec s b w x) x
      else [] := rfl

/-! ## Radii -/

theorem rad_eq_self {s b : ℕ} {x : X} (hs : s ∈ A.bd x) (hb : b ∈ A.bd x) (hsb : s < b)
    (hc : Compat A rec x s b) : rad A rec b x s = b :=
  le_antisymm (rad_spec (rec := rec) hs hb hsb).2.1 (le_rad hb hsb le_rfl hc)

theorem rout_of_rad_eq {s b : ℕ} {x : X} (h : rad A rec b x s = b) :
    rout A rec b x s = (b, none) := by
  simp [rout, h]

theorem ovR_nonneg (b : ℕ) (x : X) (s : ℕ) : 0 ≤ ovR A rec b x s := by
  unfold ovR
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-! ## The bisection probe -/

theorem bprobe_facts {s b lo hi : ℕ} {σ : Trop × Trop} {x : X}
    (h : BProm A rec s b lo hi σ x) :
    A.lo ≤ bmid lo hi ∧ bmid lo hi < A.hi ∧ lo ≤ A.start x (bmid lo hi) ∧
      A.start x (bmid lo hi) ≤ bmid lo hi ∧ bmid lo hi < A.stop x (bmid lo hi) ∧
      A.stop x (bmid lo hi) ≤ hi ∧ A.start x (bmid lo hi) ∈ A.bd x ∧
      A.stop x (bmid lo hi) ∈ A.bd x ∧
      comb σ (summ A rec x lo (A.start x (bmid lo hi))) =
        summ A rec x s (A.start x (bmid lo hi)) ∧
      comb (summ A rec x s (A.start x (bmid lo hi))) (single rec (A.locate x (bmid lo hi))) =
        summ A rec x s (A.stop x (bmid lo hi)) := by
  obtain ⟨-, hlo, hhi, -, hslo, hlohi, -, hσ, -, -⟩ := h
  have hm : bmid lo hi = lo + (hi - lo) / 2 := rfl
  have hm1 : A.lo ≤ bmid lo hi := (lo_le_of_mem hlo).trans (by omega)
  have hm2 : bmid lo hi < A.hi := lt_of_lt_of_le (by omega) (le_hi_of_mem hhi)
  have hk1 : lo ≤ A.start x (bmid lo hi) := le_start hlo (by omega)
  have hk1' : A.start x (bmid lo hi) ≤ bmid lo hi := start_le_self
  have hk2 : bmid lo hi < A.stop x (bmid lo hi) := lt_stop hm2
  have hk1m : A.start x (bmid lo hi) ∈ A.bd x := start_mem hm1
  refine ⟨hm1, hm2, hk1, hk1', hk2, stop_le hhi (by omega), hk1m, (stop_mem hm2).1, ?_, ?_⟩
  · rw [← hσ, ← summ_split hslo.le hk1]
  · rw [summ_split (show s ≤ A.start x (bmid lo hi) by omega) (hk1'.trans hk2.le),
      ← NeighborOr.locate_start' hm1 hm2, ← summ_single hk1m (hk1'.trans_lt hm2),
      stop_start hm2]

theorem bprobe_left_len {s b lo hi : ℕ} {σ : Trop × Trop} {x : X}
    (h : BProm A rec s b lo hi σ x) : 2 * ((bprobe A rec lo hi x).1.1 - lo) ≤ hi - lo := by
  obtain ⟨-, -, hk1, hk1', -⟩ := bprobe_facts h
  have hm : bmid lo hi = lo + (hi - lo) / 2 := rfl
  change 2 * (A.start x (bmid lo hi) - lo) ≤ hi - lo
  omega

theorem bprobe_right_len {s b lo hi : ℕ} {σ : Trop × Trop} {x : X}
    (h : BProm A rec s b lo hi σ x) : 2 * (hi - (bprobe A rec lo hi x).1.2.1) ≤ hi - lo := by
  obtain ⟨-, -, -, -, hk2, hk2', -⟩ := bprobe_facts h
  have hm : bmid lo hi = lo + (hi - lo) / 2 := rfl
  have hlohi := h.2.2.2.2.2.1
  change 2 * (hi - A.stop x (bmid lo hi)) ≤ hi - lo
  omega

/-- The prefix before the probed atom is incompatible: keep the left part. -/
theorem bprom_left {s b lo hi : ℕ} {σ : Trop × Trop} {x : X} (h : BProm A rec s b lo hi σ x)
    (hG : ¬ Good (comb σ (bprobe A rec lo hi x).2)) :
    BProm A rec s b lo (bprobe A rec lo hi x).1.1 σ x := by
  obtain ⟨-, -, hk1, hk1', -, -, hk1m, -, e1, -⟩ := bprobe_facts h
  obtain ⟨hs, hlo, -, hb, hslo, hlohi, hhib, hσ, hc1, -⟩ := h
  change ¬ Good (comb σ (summ A rec x lo (A.start x (bmid lo hi)))) at hG
  rw [e1, good_summ_iff] at hG
  have hm : bmid lo hi = lo + (hi - lo) / 2 := rfl
  refine ⟨hs, hlo, hk1m, hb, hslo, ?_, by change A.start x (bmid lo hi) ≤ b; omega, hσ, hc1,
    hG⟩
  rcases hk1.lt_or_eq with hlt | heq
  · exact hlt
  · exact (hG (heq ▸ hc1)).elim

/-- The probed atom is absorbed: keep the right part. -/
theorem bprom_right {s b lo hi : ℕ} {σ : Trop × Trop} {x : X} (h : BProm A rec s b lo hi σ x)
    (hG : Good (comb (comb σ (bprobe A rec lo hi x).2) (single rec (bprobe A rec lo hi x).1))) :
    BProm A rec s b (bprobe A rec lo hi x).1.2.1 hi
      (comb (comb σ (bprobe A rec lo hi x).2) (single rec (bprobe A rec lo hi x).1)) x := by
  obtain ⟨-, -, hk1, hk1', hk2, hk2', -, hk2m, e1, e2⟩ := bprobe_facts h
  obtain ⟨hs, -, hhi, hb, hslo, -, hhib, -, -, hc2⟩ := h
  change Good (comb (comb σ (summ A rec x lo (A.start x (bmid lo hi))))
    (single rec (A.locate x (bmid lo hi)))) at hG
  rw [e1, e2, good_summ_iff] at hG
  change BProm A rec s b (A.stop x (bmid lo hi)) hi
    (comb (comb σ (summ A rec x lo (A.start x (bmid lo hi))))
      (single rec (A.locate x (bmid lo hi)))) x
  rw [e1, e2]
  refine ⟨hs, hk2m, hhi, hb, by omega, ?_, hhib, rfl, hG, hc2⟩
  rcases hk2'.lt_or_eq with hlt | heq
  · exact hlt
  · exact (hc2 (heq ▸ hG)).elim

/-- The probed atom breaks compatibility: it is the right guard. -/
theorem bprobe_stop {s b lo hi : ℕ} {σ : Trop × Trop} {x : X} (h : BProm A rec s b lo hi σ x)
    (hG1 : Good (comb σ (bprobe A rec lo hi x).2))
    (hG2 : ¬ Good (comb (comb σ (bprobe A rec lo hi x).2) (single rec (bprobe A rec lo hi x).1))) :
    rout A rec b x s = ((bprobe A rec lo hi x).1.1, some (bprobe A rec lo hi x).1) := by
  obtain ⟨hm1, hm2, hk1, hk1', hk2, hk2', hk1m, -, e1, e2⟩ := bprobe_facts h
  obtain ⟨hs, -, -, hb, hslo, hlohi, hhib, -, -, -⟩ := h
  change Good (comb σ (summ A rec x lo (A.start x (bmid lo hi)))) at hG1
  change ¬ Good (comb (comb σ (summ A rec x lo (A.start x (bmid lo hi))))
    (single rec (A.locate x (bmid lo hi)))) at hG2
  rw [e1, good_summ_iff] at hG1
  rw [e1, e2, good_summ_iff] at hG2
  obtain ⟨-, -, hr3, hr4⟩ := rad_spec (rec := rec) hs hb (by omega)
  have hle : A.start x (bmid lo hi) ≤ rad A rec b x s := le_rad hk1m (by omega) (by omega) hG1
  have hrad : rad A rec b x s = A.start x (bmid lo hi) := by
    refine le_antisymm ?_ hle
    by_contra hgt
    replace hgt := not_le.mp hgt
    rcases lt_or_ge (rad A rec b x s) (A.stop x (bmid lo hi)) with h3 | h3
    · exact not_mem_of_lt_of_lt hr3 hgt h3
    · exact hG2 (compat_mono hr4 le_rfl h3)
  change rout A rec b x s = (A.start x (bmid lo hi), some (A.locate x (bmid lo hi)))
  unfold rout
  rw [hrad, ite_eq_left (show A.start x (bmid lo hi) < b by omega),
    NeighborOr.locate_start' hm1 hm2]

/-! ## The doubling probe -/

theorem dprobe_facts {s b w : ℕ} {σ : Trop × Trop} {x : X} (h : DProm A rec s b w σ x)
    (hlt : s + w < b) :
    A.lo ≤ dtick s b w ∧ dtick s b w < A.hi ∧ s + w ≤ A.start x (dtick s b w) ∧
      A.start x (dtick s b w) ≤ dtick s b w ∧ dtick s b w < A.stop x (dtick s b w) ∧
      A.stop x (dtick s b w) ≤ b ∧ A.start x (dtick s b w) ∈ A.bd x ∧
      A.stop x (dtick s b w) ∈ A.bd x := by
  obtain ⟨-, hsw, hb, hw, -, -, -⟩ := h
  have hp : dtick s b w = min (s + 2 * w - 1) (b - 1) := rfl
  have hp1 : s + w ≤ dtick s b w := by omega
  have hp2 : dtick s b w < b := by omega
  have hlo : A.lo ≤ dtick s b w := (lo_le_of_mem hsw).trans hp1
  have hhi : dtick s b w < A.hi := lt_of_lt_of_le hp2 (le_hi_of_mem hb)
  exact ⟨hlo, hhi, le_start hsw hp1, start_le_self, lt_stop hhi, stop_le hb hp2, start_mem hlo,
    (stop_mem hhi).1⟩

/-- An incompatible doubling probe hands its unknown interval to the bisection. -/
theorem bprom_of_dprobe {s b w : ℕ} {σ : Trop × Trop} {x : X} (h : DProm A rec s b w σ x)
    (hlt : s + w < b) (hG : ¬ Good (dprobe A rec s b w x).2) :
    BProm A rec s b (s + w) (dprobe A rec s b w x).1.2.1 σ x := by
  obtain ⟨-, -, hh1, hh1', hh2, hh2', -, hh2m⟩ := dprobe_facts h hlt
  obtain ⟨hs, hsw, hb, hw, -, hc, hσ⟩ := h
  change ¬ Good (summ A rec x s (A.stop x (dtick s b w))) at hG
  rw [good_summ_iff] at hG
  exact ⟨hs, hsw, hh2m, hb, by omega, by change s + w < A.stop x (dtick s b w); omega, hh2', hσ,
    hc, hG⟩

/-- A compatible doubling probe is accepted. -/
theorem dprom_cont {s b w : ℕ} {σ : Trop × Trop} {x : X} (h : DProm A rec s b w σ x)
    (hlt : s + w < b) (hG : Good (dprobe A rec s b w x).2) :
    DProm A rec s b ((dprobe A rec s b w x).1.2.1 - s) (dprobe A rec s b w x).2 x := by
  obtain ⟨-, -, hh1, hh1', hh2, hh2', -, hh2m⟩ := dprobe_facts h hlt
  obtain ⟨hs, -, hb, -, -, -, -⟩ := h
  change Good (summ A rec x s (A.stop x (dtick s b w))) at hG
  rw [good_summ_iff] at hG
  change DProm A rec s b (A.stop x (dtick s b w) - s) (summ A rec x s (A.stop x (dtick s b w))) x
  have he : s + (A.stop x (dtick s b w) - s) = A.stop x (dtick s b w) := by omega
  unfold DProm
  rw [he]
  exact ⟨hs, hh2m, hb, by omega, hh2', hG, rfl⟩

/-- A compatible doubling probe reaching `b` ends the search at `b`. -/
theorem dprobe_end {s b w : ℕ} {σ : Trop × Trop} {x : X} (h : DProm A rec s b w σ x)
    (hlt : s + w < b) (hG : Good (dprobe A rec s b w x).2)
    (hB : ¬ (dprobe A rec s b w x).1.2.1 < b) : rad A rec b x s = b := by
  obtain ⟨-, -, -, -, -, hh2', -, -⟩ := dprobe_facts h hlt
  obtain ⟨hs, -, hb, -, -, -, -⟩ := h
  change Good (summ A rec x s (A.stop x (dtick s b w))) at hG
  change ¬ A.stop x (dtick s b w) < b at hB
  have he : A.stop x (dtick s b w) = b := by omega
  rw [he, good_summ_iff] at hG
  exact rad_eq_self hs hb (by omega) hG

theorem rad_of_full {s b w : ℕ} {σ : Trop × Trop} {x : X} (h : DProm A rec s b w σ x)
    (hge : b - s ≤ w) : rad A rec b x s = b := by
  obtain ⟨hs, -, hb, hw, hswb, hc, -⟩ := h
  have he : s + w = b := by omega
  rw [he] at hc
  exact rad_eq_self hs hb (by omega) hc

theorem w_le_rad {s b w : ℕ} {σ : Trop × Trop} {x : X} (h : DProm A rec s b w σ x) :
    w ≤ rad A rec b x s - s := by
  obtain ⟨-, hsw, -, hw, hswb, hc, -⟩ := h
  have := le_rad hsw (by omega) hswb hc
  omega

/-! ## The charges of the doubling rounds -/

theorem dtarget_nonneg {c : ℝ} (hc : 0 ≤ c) {s b w : ℕ} {σ : Trop × Trop} {x : X}
    (h : DProm A rec s b w σ x) :
    0 ≤ cr * c * (Real.sqrt ((rad A rec b x s - s : ℕ) : ℝ) + ovR A rec b x s) -
      4 * (1 + ks) * c * Real.sqrt (w : ℝ) := by
  have hW := cip_sqrt_le (w_le_rad h)
  have hO := ovR_nonneg (A := A) (rec := rec) b x s
  have hk := ks_pos.le
  have hW0 := Real.sqrt_nonneg (w : ℝ)
  rw [cr]
  nlinarith [mul_le_mul_of_nonneg_left hW hc, mul_le_mul_of_nonneg_left hW (mul_nonneg hk hc),
    mul_nonneg hc hO, mul_nonneg (mul_nonneg hk hc) hO, mul_nonneg hc hW0,
    mul_nonneg (mul_nonneg hk hc) hW0]

/-- **One doubling round** stays within the charge of the search. -/
theorem dbl_step_le {c : ℝ} (hc : 0 ≤ c) {s b w : ℕ} {σ : Trop × Trop} {x : X}
    (h : DProm A rec s b w σ x) (hlt : s + w < b) :
    c * Real.sqrt (A.mass x (dtick s b w)) +
        ks * c * Real.sqrt ((A.stop x (dtick s b w) - s : ℕ) : ℝ) +
        costD A rec c s b w (dprobe A rec s b w x) x ≤
      cr * c * (Real.sqrt ((rad A rec b x s - s : ℕ) : ℝ) + ovR A rec b x s) -
        4 * (1 + ks) * c * Real.sqrt (w : ℝ) := by
  obtain ⟨hlo, hhi, hh1, hh1', hh2, hh2', -, -⟩ := dprobe_facts h hlt
  have hwR := w_le_rad h
  obtain ⟨hs, hsw, hb, hw, hswb, hcomp, -⟩ := h
  obtain ⟨hr1, hr2, hr3, hr4⟩ := rad_spec (rec := rec) hs hb (by omega : s < b)
  have hk := ks_pos.le
  have hkc := mul_nonneg hk hc
  have hp : dtick s b w = min (s + 2 * w - 1) (b - 1) := rfl
  have hmass : A.mass x (dtick s b w) = A.stop x (dtick s b w) - A.start x (dtick s b w) := rfl
  unfold costD
  by_cases hG : Good (dprobe A rec s b w x).2
  · rw [ite_eq_left hG]
    change Good (summ A rec x s (A.stop x (dtick s b w))) at hG
    rw [good_summ_iff] at hG
    by_cases hB : (dprobe A rec s b w x).1.2.1 < b
    · rw [ite_eq_left hB]
      change A.stop x (dtick s b w) < b at hB
      simp only [dprobe, Partition.locate]
      have hu := cip_sqrt_le (show A.mass x (dtick s b w) ≤ A.stop x (dtick s b w) - s by omega)
      have hv := cip_sqrt_half (show 2 * w ≤ A.stop x (dtick s b w) - s by omega)
      have ht := Real.sqrt_nonneg ((A.stop x (dtick s b w) - s : ℕ) : ℝ)
      nlinarith [mul_le_mul_of_nonneg_left hu hc, mul_le_mul_of_nonneg_left hv hc,
        mul_le_mul_of_nonneg_left hv hkc, mul_nonneg hc ht, mul_nonneg hkc ht]
    · rw [ite_eq_right hB]
      change ¬ A.stop x (dtick s b w) < b at hB
      have he : A.stop x (dtick s b w) = b := by omega
      have hrad : rad A rec b x s = b := rad_eq_self hs hb (by omega) (he ▸ hG)
      have hov : ovR A rec b x s = 0 := by simp only [ovR, hrad, lt_irrefl, ↓reduceIte]
      have hu := cip_sqrt_le (show A.mass x (dtick s b w) ≤ b - s by omega)
      have hW := cip_sqrt_le (show w ≤ b - s by omega)
      have hR := Real.sqrt_nonneg ((b - s : ℕ) : ℝ)
      have hW0 := Real.sqrt_nonneg (w : ℝ)
      rw [hov, hrad, he, cr]
      nlinarith [mul_le_mul_of_nonneg_left hu hc, mul_le_mul_of_nonneg_left hW hc,
        mul_le_mul_of_nonneg_left hW hkc, mul_nonneg hc hR, mul_nonneg hkc hR,
        mul_nonneg hc hW0, mul_nonneg hkc hW0]
  · rw [ite_eq_right hG]
    change ¬ Good (summ A rec x s (A.stop x (dtick s b w))) at hG
    rw [good_summ_iff] at hG
    simp only [dprobe, Partition.locate]
    have hlt2 : rad A rec b x s < A.stop x (dtick s b w) := by
      by_contra hge
      replace hge := not_lt.mp hge
      exact hG (compat_mono hr4 le_rfl hge)
    have hle1 : rad A rec b x s ≤ A.start x (dtick s b w) := by
      by_contra hgt
      replace hgt := not_le.mp hgt
      exact not_mem_of_lt_of_lt hr3 hgt hlt2
    have hrb : rad A rec b x s < b := by omega
    have hkey : Real.sqrt (A.mass x (dtick s b w)) ≤
        Real.sqrt ((rad A rec b x s - s : ℕ) : ℝ) + ovR A rec b x s := by
      have hov : ovR A rec b x s =
          Real.sqrt (A.mass x (min (s + 2 * (rad A rec b x s - s) - 1) (b - 1))) := by
        unfold ovR
        rw [ite_eq_left hrb]
      rw [hov]
      set q := min (s + 2 * (rad A rec b x s - s) - 1) (b - 1) with hq
      have hpq : dtick s b w ≤ q := by omega
      by_cases hq2 : q < A.stop x (dtick s b w)
      · have hmq : A.mass x q = A.mass x (dtick s b w) := by
          unfold Partition.mass
          rw [start_eq_start hlo (hh1'.trans hpq) hq2, stop_eq_stop hhi (hh1'.trans hpq) hq2]
        rw [hmq]
        linarith [Real.sqrt_nonneg ((rad A rec b x s - s : ℕ) : ℝ)]
      · have := cip_sqrt_le (show A.mass x (dtick s b w) ≤ rad A rec b x s - s by omega)
        linarith [Real.sqrt_nonneg ((A.mass x q : ℕ) : ℝ)]
    have hK := cip_sqrt_two_add (show A.stop x (dtick s b w) - s ≤
      4 * (rad A rec b x s - s) + A.mass x (dtick s b w) by omega)
    have hJ := cip_sqrt_two_add (show A.stop x (dtick s b w) - (s + w) ≤
      4 * (rad A rec b x s - s) + A.mass x (dtick s b w) by omega)
    have hW := cip_sqrt_le hwR
    have hO := ovR_nonneg (A := A) (rec := rec) b x s
    have hR := Real.sqrt_nonneg ((rad A rec b x s - s : ℕ) : ℝ)
    rw [cr]
    nlinarith [mul_le_mul_of_nonneg_left hkey hc, mul_le_mul_of_nonneg_left hkey hkc,
      mul_le_mul_of_nonneg_left hK hkc, mul_le_mul_of_nonneg_left hJ hc,
      mul_le_mul_of_nonneg_left hJ hkc, mul_le_mul_of_nonneg_left hW hc,
      mul_le_mul_of_nonneg_left hW hkc, mul_nonneg hc hR, mul_nonneg hkc hR, mul_nonneg hc hO,
      mul_nonneg hkc hO]

/-! ## Determinism -/

theorem bisect_det {s b : ℕ} {x y : X} (n : ℕ) :
    ∀ (lo hi : ℕ) (σ : Trop × Trop), hi - lo ≤ n → BProm A rec s b lo hi σ x →
      BProm A rec s b lo hi σ y → bisect A rec n lo hi σ x = bisect A rec n lo hi σ y →
      rout A rec b x s = rout A rec b y s := by
  induction n with
  | zero =>
    intro lo hi σ hn hx _ _
    have := hx.2.2.2.2.2.1
    omega
  | succ n ih =>
    intro lo hi σ hn hx hy h
    rw [bisect_succ, bisect_succ, List.cons.injEq] at h
    obtain ⟨hp, hr⟩ := h
    rw [hp] at hr
    have hlohi := hx.2.2.2.2.2.1
    by_cases h1 : Good (comb σ (bprobe A rec lo hi y).2)
    · by_cases h2 :
          Good (comb (comb σ (bprobe A rec lo hi y).2) (single rec (bprobe A rec lo hi y).1))
      · simp only [restB, h1, h2, ↓reduceIte] at hr
        have hx' := bprom_right hx (by rw [hp]; exact h2)
        rw [hp] at hx'
        have hlen := bprobe_right_len hy
        exact ih _ _ _ (by omega) hx' (bprom_right hy h2) hr
      · rw [bprobe_stop hx (by rw [hp]; exact h1) (by rw [hp]; exact h2), bprobe_stop hy h1 h2,
          hp]
    · simp only [restB, h1, ↓reduceIte] at hr
      have hx' := bprom_left hx (by rw [hp]; exact h1)
      rw [hp] at hx'
      have hlen := bprobe_left_len hy
      exact ih _ _ _ (by omega) hx' (bprom_left hy h1) hr

theorem dbl_det {s b : ℕ} {x y : X} (n : ℕ) :
    ∀ (w : ℕ) (σ : Trop × Trop), b - s ≤ n + w → DProm A rec s b w σ x →
      DProm A rec s b w σ y → dbl A rec s b n w σ x = dbl A rec s b n w σ y →
      rout A rec b x s = rout A rec b y s := by
  induction n with
  | zero =>
    intro w σ hn hx hy _
    rw [rout_of_rad_eq (rad_of_full hx (by omega)), rout_of_rad_eq (rad_of_full hy (by omega))]
  | succ n ih =>
    intro w σ hn hx hy h
    by_cases hlt : s + w < b
    · rw [dbl_succ, dbl_succ, ite_eq_left hlt, ite_eq_left hlt, List.cons.injEq] at h
      obtain ⟨hp, hr⟩ := h
      rw [hp] at hr
      by_cases h1 : Good (dprobe A rec s b w y).2
      · by_cases h2 : (dprobe A rec s b w y).1.2.1 < b
        · simp only [restD, h1, h2, ↓reduceIte] at hr
          have hx' := dprom_cont hx hlt (by rw [hp]; exact h1)
          rw [hp] at hx'
          have hgt : s + w < (dprobe A rec s b w y).1.2.1 := by
            obtain ⟨-, -, hh1, hh1', hh2, -⟩ := dprobe_facts hy hlt
            change s + w < A.stop y (dtick s b w)
            omega
          exact ih _ _ (by omega) hx' (dprom_cont hy hlt h1) hr
        · rw [rout_of_rad_eq (dprobe_end hx hlt (by rw [hp]; exact h1) (by rw [hp]; exact h2)),
            rout_of_rad_eq (dprobe_end hy hlt h1 h2)]
      · simp only [restD, h1, ↓reduceIte] at hr
        have hx' := bprom_of_dprobe hx hlt (by rw [hp]; exact h1)
        rw [hp] at hx'
        exact bisect_det _ _ _ _ le_rfl hx' (bprom_of_dprobe hy hlt h1) hr
    · rw [rout_of_rad_eq (rad_of_full hx (by omega)), rout_of_rad_eq (rad_of_full hy (by omega))]

/-! ## Profiles -/

variable {I S : Type} [Fintype I] [DecidableEq S] [Fintype X] [DecidableEq P]

/-- **A bisection probe** costs at most `c √M + 0.71 ks c √M`, `M = hi - lo`. -/
theorem hasProfile_bprobe {read : X → I → S} {c : ℝ} (hloc : A.HasLocator read c) (hc : 0 ≤ c)
    {s b lo hi : ℕ} {σ : Trop × Trop} {Y : Type} [Fintype Y] (e : Y → X)
    (he : ∀ y, BProm A rec s b lo hi σ (e y)) :
    HasProfile (fun y => read (e y)) (fun y => bprobe A rec lo hi (e y))
      (fun _ => c * Real.sqrt ((hi - lo : ℕ) : ℝ) +
        ks * c * (71 / 100 * Real.sqrt ((hi - lo : ℕ) : ℝ))) := by
  classical
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · exact hasProfile_of_isEmpty _ _ _
  obtain ⟨hm1, hm2, -⟩ := bprobe_facts (he y₀)
  have hseq := ((hloc _ hm1 hm2).comap e).seq
    (g := fun y => summ A rec (e y) lo (A.start (e y) (bmid lo hi)))
    (d := fun _ => ks * c * (71 / 100 * Real.sqrt ((hi - lo : ℕ) : ℝ))) fun K => by
      have hK : ∀ z : {y // A.locate (e y) (bmid lo hi) = K},
          A.start (e z.1) (bmid lo hi) = K.1 := fun z => congrArg Prod.fst z.2
      have hv : ∀ z : {y // A.locate (e y) (bmid lo hi) = K}, valid A (lo, K.1) (e z.1) := by
        intro z
        obtain ⟨-, -, hk1, -, -, -, hk1m, -⟩ := bprobe_facts (he z.1)
        rw [← hK z]
        exact ⟨hk1, (he z.1).2.1, hk1m⟩
      simp only [hK]
      refine ((hasProfile_summ (rec := rec) hloc hc lo K.1).comap
        fun z : {y // A.locate (e y) (bmid lo hi) = K} =>
          (⟨e z.1, hv z⟩ : {x // valid A (lo, K.1) x})).mono fun z => ?_
      obtain ⟨-, -, hk1, hk1', -⟩ := bprobe_facts (he z.1)
      have hm : bmid lo hi = lo + (hi - lo) / 2 := rfl
      rw [← hK z]
      exact mul_le_mul_of_nonneg_left (cip_sqrt_half (by omega)) (mul_nonneg ks_pos.le hc)
  refine hseq.mono fun y => ?_
  obtain ⟨-, -, hk1, -, -, hk2', -⟩ := bprobe_facts (he y)
  have hmass : A.mass (e y) (bmid lo hi) ≤ hi - lo := by
    unfold Partition.mass
    omega
  have := mul_le_mul_of_nonneg_left (cip_sqrt_le hmass) hc
  linarith

/-- **The cached bisection** costs at most `4 (1 + ks) c √(hi - lo)`. -/
theorem hasProfile_bisect {read : X → I → S} {c : ℝ} (hloc : A.HasLocator read c) (hc : 0 ≤ c)
    {s b : ℕ} (n : ℕ) :
    ∀ {Y : Type} [Fintype Y] (e : Y → X) (lo hi : ℕ) (σ : Trop × Trop),
      (∀ y, BProm A rec s b lo hi σ (e y)) →
      HasProfile (fun y => read (e y)) (fun y => bisect A rec n lo hi σ (e y))
        (fun _ => 4 * (1 + ks) * c * Real.sqrt ((hi - lo : ℕ) : ℝ)) := by
  classical
  have hk := ks_pos.le
  have hD : 0 ≤ 4 * (1 + ks) * c := mul_nonneg (by linarith) hc
  induction n with
  | zero =>
    intro Y _ e lo hi σ _
    exact (HasProfile.const _ _ fun _ _ => rfl).mono fun _ => mul_nonneg hD (Real.sqrt_nonneg _)
  | succ n ih =>
    intro Y _ e lo hi σ he
    have hseq := (hasProfile_bprobe hloc hc e he).seq
      (g := fun y => restB A rec n lo hi σ (bprobe A rec lo hi (e y)) (e y))
      (d := fun _ => 4 * (1 + ks) * c * (71 / 100 * Real.sqrt ((hi - lo : ℕ) : ℝ))) fun a => by
        have ha : ∀ z : {y // bprobe A rec lo hi (e y) = a}, bprobe A rec lo hi (e z.1) = a :=
          fun z => z.2
        simp only [ha, restB]
        by_cases h1 : Good (comb σ a.2)
        · by_cases h2 : Good (comb (comb σ a.2) (single rec a.1))
          · simp only [h1, h2, ↓reduceIte]
            refine (ih (fun z : {y // bprobe A rec lo hi (e y) = a} => e z.1) a.1.2.1 hi
              (comb (comb σ a.2) (single rec a.1)) fun z => ?_).mono fun z => ?_
            · have := bprom_right (he z.1) (by rw [ha z]; exact h2)
              rwa [ha z] at this
            · have := bprobe_right_len (he z.1)
              rw [ha z] at this
              exact mul_le_mul_of_nonneg_left (cip_sqrt_half this) hD
          · simp only [h1, h2, ↓reduceIte]
            exact (HasProfile.const _ _ fun _ _ => rfl).mono fun _ =>
              mul_nonneg hD (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        · simp only [h1, ↓reduceIte]
          refine (ih (fun z : {y // bprobe A rec lo hi (e y) = a} => e z.1) lo a.1.1 σ
            fun z => ?_).mono fun z => ?_
          · have := bprom_left (he z.1) (by rw [ha z]; exact h1)
            rwa [ha z] at this
          · have := bprobe_left_len (he z.1)
            rw [ha z] at this
            exact mul_le_mul_of_nonneg_left (cip_sqrt_half this) hD
    refine (hseq.ofKer fun y₁ y₂ => ?_).mono fun _ => ?_
    · simp only [bisect_succ, List.cons.injEq, Prod.mk.injEq]
    · have hM := Real.sqrt_nonneg ((hi - lo : ℕ) : ℝ)
      nlinarith [mul_nonneg hc hM, mul_nonneg (mul_nonneg hk hc) hM]

/-- **A doubling probe** costs the locator call and the summary of `[s, stop H)`. -/
theorem hasProfile_dprobe {read : X → I → S} {c : ℝ} (hloc : A.HasLocator read c) (hc : 0 ≤ c)
    {s b w : ℕ} {σ : Trop × Trop} (hlt : s + w < b) {Y : Type} [Fintype Y] (e : Y → X)
    (he : ∀ y, DProm A rec s b w σ (e y)) :
    HasProfile (fun y => read (e y)) (fun y => dprobe A rec s b w (e y))
      (fun y => c * Real.sqrt (A.mass (e y) (dtick s b w)) +
        ks * c * Real.sqrt ((A.stop (e y) (dtick s b w) - s : ℕ) : ℝ)) := by
  classical
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · exact hasProfile_of_isEmpty _ _ _
  obtain ⟨hp1, hp2, -⟩ := dprobe_facts (he y₀) hlt
  refine ((hloc _ hp1 hp2).comap e).seq
    (g := fun y => summ A rec (e y) s (A.stop (e y) (dtick s b w)))
    (d := fun y => ks * c * Real.sqrt ((A.stop (e y) (dtick s b w) - s : ℕ) : ℝ)) fun H => ?_
  have hH : ∀ z : {y // A.locate (e y) (dtick s b w) = H},
      A.stop (e z.1) (dtick s b w) = H.2.1 := fun z => congrArg (fun o => o.2.1) z.2
  have hv : ∀ z : {y // A.locate (e y) (dtick s b w) = H}, valid A (s, H.2.1) (e z.1) := by
    intro z
    obtain ⟨-, -, hh1, hh1', hh2, -, -, hh2m⟩ := dprobe_facts (he z.1) hlt
    rw [← hH z]
    exact ⟨by omega, (he z.1).1, hh2m⟩
  simp only [hH]
  exact (hasProfile_summ (rec := rec) hloc hc s H.2.1).comap
    fun z : {y // A.locate (e y) (dtick s b w) = H} =>
      (⟨e z.1, hv z⟩ : {x // valid A (s, H.2.1) x})

/-- **The doubling rounds** cost at most `cr c (√R + ovR) - 4 (1 + ks) c √w`. -/
theorem hasProfile_dbl {read : X → I → S} {c : ℝ} (hloc : A.HasLocator read c) (hc : 0 ≤ c)
    {s b : ℕ} (n : ℕ) :
    ∀ {Y : Type} [Fintype Y] (e : Y → X) (w : ℕ) (σ : Trop × Trop),
      (∀ y, DProm A rec s b w σ (e y)) →
      HasProfile (fun y => read (e y)) (fun y => dbl A rec s b n w σ (e y))
        (fun y => cr * c * (Real.sqrt ((rad A rec b (e y) s - s : ℕ) : ℝ) +
          ovR A rec b (e y) s) - 4 * (1 + ks) * c * Real.sqrt (w : ℝ)) := by
  classical
  induction n with
  | zero =>
    intro Y _ e w σ he
    exact (HasProfile.const _ _ fun _ _ => rfl).mono fun y => dtarget_nonneg hc (he y)
  | succ n ih =>
    intro Y _ e w σ he
    by_cases hlt : s + w < b
    · have hseq := (hasProfile_dprobe hloc hc hlt e he).seq
        (g := fun y => restD A rec s b n w σ (dprobe A rec s b w (e y)) (e y))
        (d := fun y => costD A rec c s b w (dprobe A rec s b w (e y)) (e y)) fun a => by
          have ha : ∀ z : {y // dprobe A rec s b w (e y) = a}, dprobe A rec s b w (e z.1) = a :=
            fun z => z.2
          simp only [ha, restD, costD]
          by_cases h1 : Good a.2
          · by_cases h2 : a.1.2.1 < b
            · simp only [h1, h2, ↓reduceIte]
              refine ih (fun z : {y // dprobe A rec s b w (e y) = a} => e z.1) (a.1.2.1 - s) a.2
                fun z => ?_
              have := dprom_cont (he z.1) hlt (by rw [ha z]; exact h1)
              rwa [ha z] at this
            · simp only [h1, h2, ↓reduceIte]
              exact HasProfile.const _ _ fun _ _ => rfl
          · simp only [h1, ↓reduceIte]
            refine hasProfile_bisect (s := s) (b := b) hloc hc _
              (fun z : {y // dprobe A rec s b w (e y) = a} => e z.1)
              (s + w) a.1.2.1 σ fun z => ?_
            have := bprom_of_dprobe (he z.1) hlt (by rw [ha z]; exact h1)
            rwa [ha z] at this
      refine (hseq.ofKer fun y₁ y₂ => ?_).mono fun y => ?_
      · simp only [dbl_succ, hlt, ↓reduceIte, List.cons.injEq, Prod.mk.injEq]
      · exact dbl_step_le hc (he y) hlt
    · refine (HasProfile.const _ _ fun y₁ y₂ => ?_).mono fun y => dtarget_nonneg hc (he y)
      simp only [dbl_succ, hlt, ↓reduceIte]

/-- **The radius search** has clean cost `cr c (√R + ovR)`, `R = rad b x s - s`. -/
theorem hasProfile_rsearch {read : X → I → S} {c : ℝ} (hloc : A.HasLocator read c) (hc : 0 ≤ c)
    (s w b : ℕ) :
    HasProfile (fun x : {x // RProm A rec s w b x} => read x.1) (fun x => rsearch A rec s w b x.1)
      (fun x => cr * c * (Real.sqrt ((rad A rec b x.1 s - s : ℕ) : ℝ) + ovR A rec b x.1 s)) := by
  classical
  have hv : ∀ x : {x // RProm A rec s w b x}, valid A (s, s + w) x.1 :=
    fun x => ⟨Nat.le_add_right s w, x.2.1, x.2.2.1⟩
  have hseq := ((hasProfile_summ (rec := rec) hloc hc s (s + w)).comap
    fun x : {x // RProm A rec s w b x} => (⟨x.1, hv x⟩ : {x // valid A (s, s + w) x})).seq
    (g := fun x => dbl A rec s b b w (summ A rec x.1 s (s + w)) x.1)
    (d := fun x => cr * c * (Real.sqrt ((rad A rec b x.1 s - s : ℕ) : ℝ) + ovR A rec b x.1 s) -
      4 * (1 + ks) * c * Real.sqrt (w : ℝ)) fun σ₀ => by
      have hσ : ∀ z : {x : {x // RProm A rec s w b x} // summ A rec x.1 s (s + w) = σ₀},
          summ A rec z.1.1 s (s + w) = σ₀ := fun z => z.2
      simp only [hσ]
      exact hasProfile_dbl hloc hc b
        (fun z : {x : {x // RProm A rec s w b x} // summ A rec x.1 s (s + w) = σ₀} => z.1.1) w σ₀
        fun z => ⟨z.1.2.1, z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2.1, z.1.2.2.2.2.2.1,
          z.1.2.2.2.2.2.2, z.2⟩
  refine hseq.mono fun x => ?_
  have hk := ks_pos.le
  have hw := Real.sqrt_nonneg (w : ℝ)
  simp only [Nat.add_sub_cancel_left]
  nlinarith [mul_nonneg hc hw, mul_nonneg (mul_nonneg hk hc) hw]

omit [Fintype X] [DecidableEq P] in
/-- **The transcript determines the radius end and the right guard.** -/
theorem rsearch_det {s w b : ℕ} {x y : X} (hx : RProm A rec s w b x) (hy : RProm A rec s w b y)
    (h : rsearch A rec s w b x = rsearch A rec s w b y) : rout A rec b x s = rout A rec b y s := by
  unfold rsearch at h
  rw [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  obtain ⟨hs, hsw, hb, hw, hswb, hc⟩ := hx
  exact dbl_det b w _ (by omega) ⟨hs, hsw, hb, hw, hswb, hc, h1⟩
    ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2, rfl⟩ h2

end MonoidProduct.HiddenAtoms.Cip
