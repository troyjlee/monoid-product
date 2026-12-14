import MonoidProduct.Tropical.Block.Hulls.Sources
import MonoidProduct.Tropical.HiddenAtoms.DelimScan

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Visible delimiters of the macroletters and their capped searches

The search side of `alg:atom-access` of [MS1] for the
macroletter partition `macroPart a letter read q` of `Sources.lean` (`q` the last hull).

* `dmid_injective`: distinct nodes have distinct tick midpoints (`dmid u = 2^k (2j + 1)` for the
  node of height `k` and prefix `j`); `nodeAt D m` is the node with tick midpoint `m`, if any.
  `pubEnd D m` is the public source end of a delimiter tick: the right end of that node, or `m/2`
  when there is none.  On the delimiters it is the source end `srcEnd` (`srcEnd_eq_pubEnd`), so
  the represented word of an atom is a public function of its two endpoints.
* `visDelims a letter read q x h`: the *visible* delimiters at height `h`: the host ends and the
  tick midpoints of the hulls left of `q` of height at most `h` (length at most `2^h`).  They form
  a visible delimiter set for every mass cap `m ≤ 2^h` (`visibleSet_visDelims`): an atom of mass
  at most `m` has both incident hulls of length at most `m`, and an omitted hull of length at
  least `2^(h+1)` puts more than `m` between any two delimiters around its midpoint (a hull
  midpoint is at least half the hull length from every other delimiter, `len_le_of_mem_mbd`).
* `firstOf`, `lastOf`: the first (last) visible delimiter in a tick window `[s, t)`, from one
  capped midpoint search (`firstMid`, `lastMid`) of the window clipped before `q`'s own midpoint,
  which is not a delimiter, together with the literal host-end sentinels `0` and `2^(D+1)`
  (`isMinIn_firstOf`, `isMaxIn_lastOf`, on inputs whose last hull is `q`).
* `capOf R = ⌊2R⌋₊`, the integer mass cap of a scale `R > 0` (`le_capOf_iff`), and `hgtOf R`, the
  least height with `capOf R ≤ 2^(hgtOf R)` (`capOf_le_pow`).  `scanCost A C R`: three capped
  midpoint searches and one macroletter payload, doubled by the final output mask; it is at most
  `scanConst A C √R` with `scanConst A C = 10000 (1 + A + C)` (`scanCost_le`).
-/

namespace MonoidProduct.BlockTriangular.Hulls

open Finset MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Partition

/-! ## Nodes from tick midpoints -/

/-- The tick midpoint of the node of height `k` and prefix `j` is `(2j + 1) 2^k`. -/
private theorem de_dmid_eq {D : ℕ} (u : DyadicNode D) :
    dmid u = (2 * u.prefix + 1) * 2 ^ u.height := by
  simp only [dmid, DyadicNode.lo, DyadicNode.hi]
  ring

/-- The odd part and the power of two of `(2p + 1) 2^k` are determined. -/
private theorem de_odd_pow {k k' p p' : ℕ} (hk : k ≤ k')
    (h : (2 * p + 1) * 2 ^ k = (2 * p' + 1) * 2 ^ k') : k = k' ∧ p = p' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h' : (2 * p + 1) * 2 ^ k = ((2 * p' + 1) * 2 ^ d) * 2 ^ k := by
    rw [h, pow_add]
    ring
  have h2 := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k) h'
  cases d with
  | zero =>
    rw [pow_zero, mul_one] at h2
    omega
  | succ d =>
    rw [pow_succ, ← mul_assoc] at h2
    omega

/-- **Distinct nodes have distinct tick midpoints.** -/
theorem dmid_injective {D : ℕ} : Function.Injective (dmid : DyadicNode D → ℕ) := by
  intro u v huv
  rw [de_dmid_eq, de_dmid_eq] at huv
  rcases le_total u.height v.height with h | h
  · obtain ⟨h1, h2⟩ := de_odd_pow h huv
    exact DyadicNode.ext h1 h2
  · obtain ⟨h1, h2⟩ := de_odd_pow h huv.symm
    exact DyadicNode.ext h1.symm h2.symm

open Classical in
/-- The node with tick midpoint `m`, if any. -/
noncomputable def nodeAt (D m : ℕ) : Option (DyadicNode D) :=
  if h : ∃ v : DyadicNode D, dmid v = m then some h.choose else none

theorem nodeAt_eq_some_iff {D m : ℕ} {v : DyadicNode D} : nodeAt D m = some v ↔ dmid v = m := by
  unfold nodeAt
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · intro hv
      exact dmid_injective (h.choose_spec.trans hv.symm)
  · exact ⟨fun hc => (by cases hc), fun hv => (h ⟨v, hv⟩).elim⟩

theorem nodeAt_eq_none_iff {D m : ℕ} : nodeAt D m = none ↔ ∀ v : DyadicNode D, dmid v ≠ m := by
  unfold nodeAt
  split_ifs with h
  · exact ⟨fun hc => (by cases hc), fun hc => (hc _ h.choose_spec).elim⟩
  · exact ⟨fun _ v hv => h ⟨v, hv⟩, fun _ => rfl⟩

/-- **The public source end** of a delimiter tick `m`: the right end of the node with tick
midpoint `m`, and `m / 2` when there is none (`0` at `0`, `2^D` at `2^(D+1)`). -/
noncomputable def pubEnd (D m : ℕ) : ℕ :=
  match nodeAt D m with
  | some v => v.hi
  | none => m / 2

section Semantics

variable {V : Type} [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    {S X : Type} {n D : ℕ}
variable (a : W) (letter : S → V) (read : X → Fin n → S) (q : DyadicNode D)

open Classical in
/-- **The visible delimiters at height `h`**: the host ends and the tick midpoints of the hulls
left of `q` of height at most `h`. -/
noncomputable def visDelims (x : X) (h : ℕ) : Finset ℕ :=
  insert 0 (insert (2 ^ (D + 1))
    (((preHulls a letter read q x).filter fun v => v.height ≤ h).image dmid))

variable {a letter read q} {x : X}

/-- **On the delimiters the source end is public.** -/
theorem srcEnd_eq_pubEnd {m : ℕ} (hm : m ∈ mbd a letter read q x) :
    srcEnd a letter read q x m = pubEnd D m := by
  rcases mem_mbd.1 hm with rfl | rfl | ⟨v, hv, rfl⟩
  · have h0 : nodeAt D 0 = none := nodeAt_eq_none_iff.2 fun v hv => by
      have := (dmid_mem v).1
      omega
    rw [srcEnd_zero, pubEnd, h0]
  · have h0 : nodeAt D (2 ^ (D + 1)) = none := nodeAt_eq_none_iff.2 fun v hv => by
      have h1 := (dmid_mem v).2
      have h2 := v.hi_le_length
      rw [pow_succ] at hv
      omega
    rw [srcEnd_top, pubEnd, h0, pow_succ, Nat.mul_div_cancel _ two_pos]
  · rw [srcEnd_dmid hv, pubEnd, nodeAt_eq_some_iff.2 rfl]

/-- **A hull midpoint is far from the other delimiters**: if one of two delimiters `u < v` is
the tick midpoint of a hull left of `q`, that hull is no longer than `v - u`. -/
theorem len_le_of_mem_mbd {u v : ℕ} (hu : u ∈ mbd a letter read q x)
    (hv : v ∈ mbd a letter read q x) (huv : u < v) {w : DyadicNode D}
    (hw : w ∈ preHulls a letter read q x) (h : dmid w = u ∨ dmid w = v) : len w ≤ v - u := by
  have hw1 := (mem_preHulls.1 hw).1
  have hlo := w.lo_lt_hi
  have hhi := w.hi_le_length
  have he := hi_eq w
  have hdw : dmid w = w.lo + w.hi := rfl
  have hpow : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ, mul_comm]
  rcases h with rfl | rfl
  · rcases mem_mbd.1 hv with rfl | rfl | ⟨w', hw', rfl⟩
    · omega
    · omega
    · have h1 := hi_le_lo_of_dmid_lt hw1 (mem_preHulls.1 hw').1 huv
      have h2 := w'.lo_lt_hi
      have hdw' : dmid w' = w'.lo + w'.hi := rfl
      omega
  · rcases mem_mbd.1 hu with rfl | rfl | ⟨w', hw', rfl⟩
    · omega
    · omega
    · have h1 := hi_le_lo_of_dmid_lt (mem_preHulls.1 hw').1 hw1 huv
      have h2 := w'.lo_lt_hi
      have hdw' : dmid w' = w'.lo + w'.hi := rfl
      omega

/-- The visible delimiters are delimiters. -/
private theorem de_visDelims_subset (h : ℕ) :
    visDelims a letter read q x h ⊆ mbd a letter read q x := by
  unfold visDelims mbd
  exact insert_subset_insert _ (insert_subset_insert _ (image_subset_image (filter_subset _ _)))

private theorem de_mem_visDelims {h e : ℕ} :
    e ∈ visDelims a letter read q x h ↔
      e = 0 ∨ e = 2 ^ (D + 1) ∨
        ∃ v ∈ preHulls a letter read q x, v.height ≤ h ∧ dmid v = e := by
  unfold visDelims
  simp only [mem_insert, mem_image, mem_filter, and_assoc]

/-- A delimiter whose hulls have length at most `2^h` is visible at height `h`. -/
private theorem de_mem_of_len {h e : ℕ} (he : e ∈ mbd a letter read q x)
    (hlen : ∀ w ∈ preHulls a letter read q x, dmid w = e → len w ≤ 2 ^ h) :
    e ∈ visDelims a letter read q x h := by
  rw [de_mem_visDelims]
  rcases mem_mbd.1 he with rfl | rfl | ⟨w, hw, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr
      ⟨w, hw, (Nat.pow_le_pow_iff_right (by norm_num)).1 (hlen w hw rfl), rfl⟩)

/-- **The visible delimiters form a visible delimiter set** of the macroletter partition at
every mass cap `m ≤ 2^h`. -/
theorem visibleSet_visDelims {m h : ℕ} (hmh : m ≤ 2 ^ h) :
    (macroPart a letter read q).VisibleSet x m (visDelims a letter read q x h) := by
  refine ⟨de_visDelims_subset h, fun s hs hsm => ?_, fun u hu v hv w hw hwE huw hwv => ?_⟩
  · have hsB : s ∈ mbd a letter read q x := (mem_starts.1 hs).1
    have hshi : s < 2 ^ (D + 1) := (mem_starts.1 hs).2
    obtain ⟨htB, hst⟩ := stop_mem (A := macroPart a letter read q) (x := x) (p := s) hshi
    rw [mass_of_mem (A := macroPart a letter read q) hsB] at hsm
    refine ⟨de_mem_of_len hsB fun w hw hws => ?_, de_mem_of_len htB fun w hw hwt => ?_⟩
    · have := len_le_of_mem_mbd hsB htB hst hw (Or.inl hws)
      omega
    · have := len_le_of_mem_mbd hsB htB hst hw (Or.inr hwt)
      omega
  · have hwB : w ∈ mbd a letter read q x := hw
    rcases mem_mbd.1 hwB with rfl | rfl | ⟨w', hw', rfl⟩
    · exact absurd (de_mem_visDelims.2 (Or.inl rfl)) hwE
    · exact absurd (de_mem_visDelims.2 (Or.inr (Or.inl rfl))) hwE
    · have hh : h < w'.height := by
        by_contra hc
        exact hwE (de_mem_visDelims.2 (Or.inr (Or.inr ⟨w', hw', by omega, rfl⟩)))
      have hl : 2 ^ (h + 1) ≤ len w' := Nat.pow_le_pow_right (by norm_num) hh
      have h1 := len_le_of_mem_mbd (de_visDelims_subset h hu) hwB huw hw' (Or.inr rfl)
      have h2 := len_le_of_mem_mbd hwB (de_visDelims_subset h hv) hwv hw' (Or.inl rfl)
      have h3 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ, mul_comm]
      omega

end Semantics

/-! ## Capped delimiter searches -/

/-- **The first visible delimiter in the tick window `[s, t)`**, from the first capped hull
midpoint `o` of the window clipped before `q`'s midpoint, and the host-end sentinels. -/
def firstOf (D s t : ℕ) (o : Option (DyadicNode D)) : Option ℕ :=
  if s = 0 ∧ 0 < t then some 0
  else match o with
    | some v => some (dmid v)
    | none => if s ≤ 2 ^ (D + 1) ∧ 2 ^ (D + 1) < t then some (2 ^ (D + 1)) else none

/-- **The last visible delimiter in the tick window `[s, t)`**, from the last capped hull
midpoint `o` of the window clipped before `q`'s midpoint, and the host-end sentinels. -/
def lastOf (D s t : ℕ) (o : Option (DyadicNode D)) : Option ℕ :=
  if s ≤ 2 ^ (D + 1) ∧ 2 ^ (D + 1) < t then some (2 ^ (D + 1))
  else match o with
    | some v => some (dmid v)
    | none => if s = 0 ∧ 0 < t then some 0 else none

section Search

variable {V : Type} [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    {S X : Type} {n D : ℕ}
variable {a : W} {letter : S → V} {read : X → Fin n → S} {q : DyadicNode D}
  {x : X}

/-- Tick midpoints lie before the right host end. -/
private theorem de_dmid_lt_top (v : DyadicNode D) : dmid v < 2 ^ (D + 1) := by
  have h1 := (dmid_mem v).2
  have h2 := v.hi_le_length
  rw [pow_succ]
  omega

/-- A visible hull midpoint in `[s, t)` is a capped hull midpoint of the clipped window. -/
private theorem de_mem_midHulls {s t h : ℕ} {w : DyadicNode D}
    (hw : w ∈ preHulls a letter read q x) (hwh : w.height ≤ h) (hW : s ≤ dmid w ∧ dmid w < t) :
    w ∈ midHulls a letter read x s (min t (dmid q)) h :=
  mem_midHulls.2 ⟨(mem_preHulls.1 hw).1, hW.1, lt_min hW.2 (dmid_lt_dmid_of_mem_preHulls hw),
    hwh⟩

/-- A capped hull midpoint of the clipped window is a visible hull midpoint in `[s, t)`. -/
private theorem de_of_mem_midHulls (hq : IsLastHull a letter read x q) {s t h : ℕ}
    {v : DyadicNode D} (hv : v ∈ midHulls a letter read x s (min t (dmid q)) h) :
    v ∈ preHulls a letter read q x ∧ v.height ≤ h ∧ s ≤ dmid v ∧ dmid v < t := by
  obtain ⟨hv1, hv2, hv3, hv4⟩ := mem_midHulls.1 hv
  refine ⟨(mem_preHulls_iff hq).2 ⟨hv1, ?_⟩, hv4, hv2, lt_of_lt_of_le hv3 (min_le_left _ _)⟩
  rintro rfl
  exact lt_irrefl _ (lt_of_lt_of_le hv3 (min_le_right _ _))

/-- **The first visible delimiter search** is exact, on an input whose last hull is `q`. -/
theorem isMinIn_firstOf (hq : IsLastHull a letter read x q) (s t h : ℕ) :
    IsMinIn (visDelims a letter read q x h) (fun e => s ≤ e ∧ e < t)
      (firstOf D s t (firstMid a letter read x s (min t (dmid q)) h)) := by
  unfold firstOf
  by_cases h0 : s = 0 ∧ 0 < t
  · rw [ite_eq_left h0]
    exact ⟨de_mem_visDelims.2 (Or.inl rfl), ⟨h0.1.le, h0.2⟩, fun e _ _ => Nat.zero_le e⟩
  rw [ite_eq_right h0]
  have hn0 : ¬ (s ≤ 0 ∧ 0 < t) := fun hc => h0 ⟨by omega, hc.2⟩
  rcases hf : firstMid a letter read x s (min t (dmid q)) h with _ | v
  · rw [firstMid_eq_none_iff] at hf
    have hno : ∀ w ∈ preHulls a letter read q x, w.height ≤ h → ¬ (s ≤ dmid w ∧ dmid w < t) :=
      fun w hw hwh hW => by
        have := de_mem_midHulls hw hwh hW
        rw [hf] at this
        exact notMem_empty _ this
    dsimp only
    split_ifs with ht
    · refine ⟨de_mem_visDelims.2 (Or.inr (Or.inl rfl)), ht, fun e he hW => ?_⟩
      rcases de_mem_visDelims.1 he with rfl | rfl | ⟨w, hw, hwh, rfl⟩
      · exact absurd hW hn0
      · exact le_rfl
      · exact absurd hW (hno w hw hwh)
    · intro e he hW
      rcases de_mem_visDelims.1 he with rfl | rfl | ⟨w, hw, hwh, rfl⟩
      · exact hn0 hW
      · exact ht hW
      · exact hno w hw hwh hW
  · obtain ⟨hv, hmin⟩ := firstMid_eq_some_iff.1 hf
    obtain ⟨hvP, hvh, hvs, hvt⟩ := de_of_mem_midHulls hq hv
    refine ⟨de_mem_visDelims.2 (Or.inr (Or.inr ⟨v, hvP, hvh, rfl⟩)), ⟨hvs, hvt⟩,
      fun e he hW => ?_⟩
    rcases de_mem_visDelims.1 he with rfl | rfl | ⟨w, hw, hwh, rfl⟩
    · exact absurd hW hn0
    · exact (de_dmid_lt_top v).le
    · have hlo := hmin w (de_mem_midHulls hw hwh hW)
      by_contra hc
      have h1 := hi_le_lo_of_dmid_lt (mem_preHulls.1 hw).1 (mem_preHulls.1 hvP).1 (not_le.1 hc)
      have h2 := w.lo_lt_hi
      omega

/-- **The last visible delimiter search** is exact, on an input whose last hull is `q`. -/
theorem isMaxIn_lastOf (hq : IsLastHull a letter read x q) (s t h : ℕ) :
    IsMaxIn (visDelims a letter read q x h) (fun e => s ≤ e ∧ e < t)
      (lastOf D s t (lastMid a letter read x s (min t (dmid q)) h)) := by
  have hle : ∀ e ∈ visDelims a letter read q x h, e ≤ 2 ^ (D + 1) := fun e he =>
    (mem_Icc.1 (mbd_subset a letter read q x (de_visDelims_subset h he))).2
  unfold lastOf
  by_cases h0 : s ≤ 2 ^ (D + 1) ∧ 2 ^ (D + 1) < t
  · rw [ite_eq_left h0]
    exact ⟨de_mem_visDelims.2 (Or.inr (Or.inl rfl)), h0, fun e he _ => hle e he⟩
  rw [ite_eq_right h0]
  rcases hf : lastMid a letter read x s (min t (dmid q)) h with _ | v
  · rw [lastMid_eq_none_iff] at hf
    have hno : ∀ w ∈ preHulls a letter read q x, w.height ≤ h → ¬ (s ≤ dmid w ∧ dmid w < t) :=
      fun w hw hwh hW => by
        have := de_mem_midHulls hw hwh hW
        rw [hf] at this
        exact notMem_empty _ this
    dsimp only
    split_ifs with ht
    · refine ⟨de_mem_visDelims.2 (Or.inl rfl), ⟨ht.1.le, ht.2⟩, fun e he hW => ?_⟩
      rcases de_mem_visDelims.1 he with rfl | rfl | ⟨w, hw, hwh, rfl⟩
      · exact le_rfl
      · exact absurd hW h0
      · exact absurd hW (hno w hw hwh)
    · intro e he hW
      rcases de_mem_visDelims.1 he with rfl | rfl | ⟨w, hw, hwh, rfl⟩
      · exact ht ⟨by omega, hW.2⟩
      · exact h0 hW
      · exact hno w hw hwh hW
  · obtain ⟨hv, hmax⟩ := lastMid_eq_some_iff.1 hf
    obtain ⟨hvP, hvh, hvs, hvt⟩ := de_of_mem_midHulls hq hv
    refine ⟨de_mem_visDelims.2 (Or.inr (Or.inr ⟨v, hvP, hvh, rfl⟩)), ⟨hvs, hvt⟩,
      fun e he hW => ?_⟩
    rcases de_mem_visDelims.1 he with rfl | rfl | ⟨w, hw, hwh, rfl⟩
    · exact Nat.zero_le _
    · exact absurd hW h0
    · have hlo := hmax w (de_mem_midHulls hw hwh hW)
      by_contra hc
      have h1 := hi_le_lo_of_dmid_lt (mem_preHulls.1 hvP).1 (mem_preHulls.1 hw).1 (not_le.1 hc)
      have h2 := v.lo_lt_hi
      omega

end Search

/-! ## Scales and the scan cost -/

/-- **The integer mass cap** of a scale `R`: atoms of mass at most `2R` are those of mass at most
`capOf R`. -/
noncomputable def capOf (R : ℝ) : ℕ := ⌊2 * R⌋₊

/-- **The search height** of a scale `R`: the least height `h` with `capOf R ≤ 2^h`. -/
noncomputable def hgtOf (R : ℝ) : ℕ := Nat.clog 2 (capOf R)

/-- The least power of two above a positive integer is at most twice it. -/
private theorem de_pow_clog_le {k : ℕ} (hk : 1 ≤ k) : 2 ^ Nat.clog 2 k ≤ 2 * k := by
  rcases Nat.lt_or_ge 1 k with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have h2 := Nat.clog_pos (b := 2) (by norm_num) h
    have h3 : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k).pred := by
      rw [← pow_succ']
      congr 1
      rw [Nat.pred_eq_sub_one]
      omega
    omega
  · have : k = 1 := by omega
    subst this
    simp [Nat.clog_one_right]

theorem le_capOf_iff {R : ℝ} (hR : 0 < R) (k : ℕ) : (k : ℝ) ≤ 2 * R ↔ k ≤ capOf R :=
  (Nat.le_floor_iff (by linarith)).symm

theorem capOf_le_pow (R : ℝ) : capOf R ≤ 2 ^ hgtOf R :=
  Nat.le_pow_clog (by norm_num) _

/-- **The scanner coefficient.** -/
noncomputable def scanConst (A C : ℝ) : ℝ := 10000 * (1 + A + C)

theorem scanConst_nonneg {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) : 0 ≤ scanConst A C := by
  unfold scanConst
  linarith

/-- **The explicit cost of one scan**: three capped midpoint searches of height `hgtOf R` and one
macroletter payload of mass at most `capOf R`, doubled by the final output mask. -/
noncomputable def scanCost (A C R : ℝ) : ℝ :=
  2 * (1200 * A * Real.sqrt ((2 ^ hgtOf R : ℕ) : ℝ) +
    72 * (1 + A + C) * Real.sqrt (capOf R : ℝ))

theorem scanCost_le {A C R : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hR : 0 < R) (hm : capOf R ≠ 0) :
    scanCost A C R ≤ scanConst A C * Real.sqrt R := by
  have hm1 : 1 ≤ capOf R := Nat.one_le_iff_ne_zero.2 hm
  have hpow : 2 ^ hgtOf R ≤ 2 * capOf R := de_pow_clog_le hm1
  have hmR : (capOf R : ℝ) ≤ 2 * R := (le_capOf_iff hR _).2 le_rfl
  have hs4 : Real.sqrt (4 * R) = 2 * Real.sqrt R := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h1 : Real.sqrt ((2 ^ hgtOf R : ℕ) : ℝ) ≤ 2 * Real.sqrt R := by
    rw [← hs4]
    apply Real.sqrt_le_sqrt
    have : ((2 ^ hgtOf R : ℕ) : ℝ) ≤ 2 * (capOf R : ℝ) := by exact_mod_cast hpow
    linarith
  have h2 : Real.sqrt (capOf R : ℝ) ≤ 2 * Real.sqrt R := by
    rw [← hs4]
    apply Real.sqrt_le_sqrt
    linarith
  have hsR := Real.sqrt_nonneg R
  have hK : 0 ≤ 1 + A + C := by linarith
  unfold scanCost scanConst
  nlinarith [mul_le_mul_of_nonneg_left h1 hA, mul_le_mul_of_nonneg_left h2 hK,
    mul_nonneg hA hsR, mul_nonneg hC hsR]

end MonoidProduct.BlockTriangular.Hulls
