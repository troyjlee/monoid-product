import MonoidProduct.Stock.ColoredFinishBand
import MonoidProduct.Stock.ColoredGeometryCanonical

/-! Correct canonical bands are classified into exactly valid primary labels. -/
namespace MonoidProduct.ColoredInversion

open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

variable {n : ℕ} {V : Type} [Fintype V] [LinearOrder V]

/-- Finite encoding of the canonical band's left endpoint. -/
noncomputable def canonicalLeft (x : CWord n V) (p : Fin n) : Fin (n + 1) :=
  ⟨bandStart x p, by have := (bandStart_spec x p).1; have := p.isLt; omega⟩

/-- Finite encoding of the canonical band's right endpoint. -/
noncomputable def canonicalRight (x : CWord n V) (p : Fin n) : Fin (n + 1) :=
  ⟨bandEnd x p, by have := (bandEnd_bounds x p).2; omega⟩

/-- The deterministic primary label obtained when both endpoint searches and
the final honest summary are correct. -/
noncomputable def canonicalPrimaryLabel (x : CWord n V) (p : Fin n) : PrimaryLabel n :=
  classifyBand p (canonicalLeft x p) (canonicalRight x p)
    (psExactSummary x (interval n (bandStart x p) (bandEnd x p)))
    (bandObservations x (canonicalLeft x p) (canonicalRight x p))

private def RightCheck (x : CWord n V) (l r : Fin (n + 1)) (s : PSSummary n V)
    (obs : Option (Fin n × CRecord V)) : Prop :=
  match obs with
  | some (j, .blue b) => ∃ i a, s.1 = some (i, a) ∧ x i = .red a ∧
      x j = .blue b ∧ i < j ∧ a < b
  | _ => RightGuard x l.val r.val

private def LeftCheck (x : CWord n V) (l r : Fin (n + 1)) (s : PSSummary n V)
    (obs : Option (Fin n × CRecord V)) : Prop :=
  match obs with
  | some (i, .red a) => ∃ j b, s.2 = some (j, b) ∧ x i = .red a ∧
      x j = .blue b ∧ i < j ∧ a < b
  | _ => LeftGuard x l.val r.val

private theorem right_check (x : CWord n V) (l r : Fin (n + 1)) (hlr : l.val < r.val)
    (s : PSSummary n V) (hs : PSExact x (interval n l.val r.val) s)
    (hc : Compatible x (interval n l.val r.val))
    (hmax : r.val < n → ¬ Compatible x (interval n l.val (r.val + 1))) :
    RightCheck x l r s (guardObservation x (rightGuardIndex r)) := by
  classical
  by_cases hr : r.val < n
  · let g : Fin n := ⟨r.val, hr⟩
    have he : insert g (interval n l.val r.val) = interval n l.val (r.val + 1) := by
      ext i
      simp only [Finset.mem_insert, mem_interval, Fin.ext_iff]
      dsimp [g]
      omega
    have hh := incompatible_insert hc (by rw [he]; exact hmax hr)
    simp only [rightGuardIndex, dif_pos hr, guardObservation, Option.map_some]
    change RightCheck x l r s (some (g, x g))
    cases hg : x g with
    | idle =>
        rcases hh with ⟨k, hk, a, b, hgr, hkb, hab⟩ | ⟨k, hk, a, b, hkr, hgb, hab⟩
        · rw [hg] at hgr; cases hgr
        · rw [hg] at hgb; cases hgb
    | red a =>
        change RightGuard x l.val r.val
        rcases hh with ⟨k, hk, a', b, hgr, hkb, hab⟩ | ⟨k, hk, a', b, hkr, hgb, hab⟩
        · intro _
          exact ⟨g, rfl, k, hk, a', b, hgr, hkb, hab⟩
        · rw [hg] at hgb; cases hgb
    | blue b =>
        change ∃ i a, s.1 = some (i, a) ∧ x i = .red a ∧ x g = .blue b ∧ i < g ∧ a < b
        rcases hh with ⟨k, hk, a, b', hgr, hkb, hab⟩ | ⟨k, hk, a, b', hkr, hgb, hab⟩
        · rw [hg] at hgr; cases hgr
        · have heb : b' = b := CRecord.blue.inj (hgb.symm.trans hg)
          subst b'
          obtain ⟨i, a', hi, hia⟩ := hs.2.1 k hk a hkr
          have hhon := hs.1.1 i a' hi
          exact ⟨i, a', hi, hhon.2, hg, (mem_interval.mp hhon.1).2, hia.trans_lt hab⟩
  · simp only [rightGuardIndex, dif_neg hr, guardObservation, Option.map_none, RightCheck]
    intro h
    exact (hr h).elim

private theorem left_check (x : CWord n V) (l r : Fin (n + 1)) (hlr : l.val < r.val)
    (s : PSSummary n V) (hs : PSExact x (interval n l.val r.val) s)
    (hc : Compatible x (interval n l.val r.val))
    (hmax : 0 < l.val → ¬ Compatible x (interval n (l.val - 1) r.val)) :
    LeftCheck x l r s (guardObservation x (leftGuardIndex l)) := by
  classical
  by_cases hl : 0 < l.val
  · let g : Fin n := ⟨l.val - 1, by have := l.isLt; omega⟩
    have he : insert g (interval n l.val r.val) = interval n (l.val - 1) r.val := by
      ext i
      simp only [Finset.mem_insert, mem_interval, Fin.ext_iff]
      dsimp [g]
      omega
    have hh := incompatible_insert hc (by rw [he]; exact hmax hl)
    simp only [leftGuardIndex, dif_pos hl, guardObservation, Option.map_some]
    change LeftCheck x l r s (some (g, x g))
    cases hg : x g with
    | idle =>
        rcases hh with ⟨k, hk, a, b, hgr, hkb, hab⟩ | ⟨k, hk, a, b, hkr, hgb, hab⟩
        · rw [hg] at hgr; cases hgr
        · rw [hg] at hgb; cases hgb
    | red a =>
        change ∃ j b, s.2 = some (j, b) ∧ x g = .red a ∧ x j = .blue b ∧ g < j ∧ a < b
        rcases hh with ⟨k, hk, a', b, hgr, hkb, hab⟩ | ⟨k, hk, a', b, hkr, hgb, hab⟩
        · have hea : a' = a := CRecord.red.inj (hgr.symm.trans hg)
          subst a'
          obtain ⟨j, b', hj, hbj⟩ := hs.2.2 k hk b hkb
          have hhon := hs.1.2 j b' hj
          refine ⟨j, b', hj, hg, hhon.2, ?_, hab.trans_le hbj⟩
          have hjl := (mem_interval.mp hhon.1).1
          change g.val < j.val
          dsimp [g]
          omega
        · rw [hg] at hgb; cases hgb
    | blue b =>
        change LeftGuard x l.val r.val
        rcases hh with ⟨k, hk, a, b', hgr, hkb, hab⟩ | ⟨k, hk, a, b', hkr, hgb, hab⟩
        · rw [hg] at hgr; cases hgr
        · intro _
          exact ⟨g, rfl, k, hk, a, b', hgb, hkr, hab⟩
  · simp only [leftGuardIndex, dif_neg hl, guardObservation, Option.map_none, LeftCheck]
    intro h
    exact (hl h).elim

/-- The original pivot prefix, not merely the final enlarged band, is maximal on the right. -/
theorem band_pivot_right_maximal (x : CWord n V) (p : Fin n) (hr : bandEnd x p < n) :
    ¬ Compatible x (interval n p.val (bandEnd x p + 1)) := by
  intro hc
  have he : bandEnd x p + 1 = p.val + (radiusAt x n p.val + 1) := by
    unfold bandEnd rightEnd
    omega
  rw [he] at hc
  have h := le_radiusAt x (r := n) (p := p.val) (d := radiusAt x n p.val + 1)
    (by unfold bandEnd rightEnd at hr; omega) hc
  omega

private theorem classify_left_valid (x : CWord n V) (p : Fin n) (l r : Fin (n + 1))
    (s : PSSummary n V) (obs : Option (Fin n × CRecord V))
    : LeftCheck x l r s obs →
    (LeftGuard x l.val r.val → PrimaryValid x (.erase p l r)) →
    PrimaryValid x (match obs with
      | some (i, .red a) => match s.2 with
        | some (j, b) => if i < j ∧ a < b then .pair i j else .fail
        | none => .fail
      | _ => .erase p l r) := by
  intro hleft herase
  cases obs with
  | none => exact herase hleft
  | some obs =>
      rcases obs with ⟨i, record⟩
      cases record with
      | idle => exact herase hleft
      | blue b => exact herase hleft
      | red a =>
          obtain ⟨j, b, hs, hi, hj, hij, hab⟩ := hleft
          simp only [hs, hij, hab, and_self, ite_true, PrimaryValid]
          exact ⟨hij, a, b, hi, hj, hab⟩

/-- Correct endpoint searches and an exact final summary always produce a
valid primary witness, whole-compatible label, or guarded erasure. -/
theorem canonicalPrimaryLabel_valid (x : CWord n V) (p : Fin n) (hp : CentralPivot n p) :
    PrimaryValid x (canonicalPrimaryLabel x p) := by
  classical
  let l := canonicalLeft x p
  let r := canonicalRight x p
  let s := psExactSummary x (interval n l.val r.val)
  let obs := bandObservations x l r
  have hc : Compatible x (interval n l.val r.val) := band_compatible x p
  have hlr : l.val < r.val := bandStart_lt_end x p
  have hs := psExactSummary_exact x (interval n l.val r.val)
  have hR : RightCheck x l r s obs.2 :=
    right_check x l r hlr s hs hc (band_right_maximal x p)
  have hL : LeftCheck x l r s obs.1 :=
    left_check x l r hlr s hs hc (band_left_maximal x p)
  change PrimaryValid x (classifyBand p l r s obs)
  unfold classifyBand
  by_cases hwhole : l.val = 0 ∧ r.val = n
  · rw [if_pos hwhole]
    simpa only [PrimaryValid, hwhole.1, hwhole.2] using hc
  · rw [if_neg hwhole]
    have herase (hRight : RightGuard x l.val r.val) (hLeft : LeftGuard x l.val r.val) :
        PrimaryValid x (.erase p l r) := by
      refine ⟨hp, (bandStart_spec x p).1, (bandEnd_bounds x p).1, ?_,
        ⟨hlr, (bandEnd_bounds x p).2, hc, hLeft, hRight⟩, band_pivot_right_maximal x p⟩
      have hn := (bandEnd_bounds x p).2
      change r.val ≤ n at hn
      omega
    cases hobs : obs.2 with
    | none =>
        exact classify_left_valid x p l r s obs.1 hL (herase (by simpa [hobs, RightCheck] using hR))
    | some robs =>
        rcases robs with ⟨j, record⟩
        cases record with
        | idle =>
            exact classify_left_valid x p l r s obs.1 hL (herase (by simpa [hobs, RightCheck] using hR))
        | red a =>
            exact classify_left_valid x p l r s obs.1 hL (herase (by simpa [hobs, RightCheck] using hR))
        | blue b =>
            have hh : ∃ i a, s.1 = some (i, a) ∧ x i = .red a ∧ x j = .blue b ∧ i < j ∧ a < b :=
              by simpa [hobs, RightCheck] using hR
            obtain ⟨i, a, hi, hir, hjb, hij, hab⟩ := hh
            simp only [hi, hij, hab, and_self, ite_true, PrimaryValid]
            exact ⟨hij, a, b, hir, hjb, hab⟩

/-- Canonical finishing succeeds with the final summary's explicit error allowance. -/
theorem finishBand_canonical_correct (x : CWord n V) (p : Fin n) :
    1 - 2 * (1 / 8 : ℝ) ^ 6 ≤
      (finishBand p (canonicalLeft x p) (canonicalRight x p)).prob x (canonicalPrimaryLabel x p) :=
  finishBand_correct p _ _ ⟨(bandStart_spec x p).1, (bandEnd_bounds x p).1⟩ x

end MonoidProduct.ColoredInversion
