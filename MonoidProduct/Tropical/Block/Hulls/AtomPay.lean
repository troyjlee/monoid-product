import MonoidProduct.Tropical.Block.Hulls.Delims
import MonoidProduct.Tropical.Block.Hulls.Pieces

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Paid macroletters

The payload side of `alg:atom-access` of [MS1]: once a
scan has found the two delimiters of an atom, its macroletter is computed from the incident
hull and the hull-free gap by the paid products of `alg:hull-gap` (`Pieces.lean`), so every
higher-class call is preceded by its diagonal check.

* `atomPay a letter read q x s t`: the paid macroletter of the delimiter pair `[s, t)`.  When `t`
  is the tick midpoint of a node `w`, it is the hull-free gap from the public source end of `s`
  to `w`, followed by the hull `w`.  Otherwise (`t` the host end) it is the gap up to `q`, the hull
  `q` and the hull-free final tail after `q`: the last hull and its tail are recomputed inside
  the last macroletter, whose tick mass pays for them.
* `atomPay_eq`: on the promise, at an actual atom, it is the macroletter `source` (the
  consecutive delimiters leave no whole hull in the gap, and `q` is the last hull).
* `hasProfile_atomPay`: the profile `payCost q A C s t`, a public function of the pair (the
  pieces, doubled once by the output mask that multiplies them).
* `payCost_le`: at an actual atom the cost is at most `72 (1 + A + C) √mass`: the pieces lie
  inside the represented word, which is no longer than the atom (`srcSpan_le_mass`); for the last
  atom they fill at most half of it (the host has the doubled length), and Cauchy–Schwarz absorbs
  the output mask's factor two.
-/

namespace MonoidProduct.BlockTriangular.Hulls

open Finset MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.Tropical.ExactHistory

variable {V : Type} [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    {S X : Type} {n D : ℕ}
variable (a : W) (letter : S → V) (read : X → Fin n → S) (q : DyadicNode D)

/-- **The paid macroletter** of the delimiter pair `[s, t)`: the hull-free gap from the source
end of `s` to the hull `w` with tick midpoint `t`, then `w`; at the host end, the gap up to `q`,
the hull `q` and the hull-free final tail. -/
noncomputable def atomPay (x : X) (s t : ℕ) : V :=
  match nodeAt D t with
  | some w => freeProd a letter read D x (pubEnd D s) w.lo * hullProd a letter read x w
  | none => freeProd a letter read D x (pubEnd D s) q.lo * hullProd a letter read x q *
      freeProd a letter read D x q.hi (2 ^ D)

/-- **The public cost** of `atomPay` at the delimiter pair `[s, t)`: the paid pieces, doubled by
the output mask that multiplies them. -/
noncomputable def payCost (A C : ℝ) (s t : ℕ) : ℝ :=
  match nodeAt D t with
  | some w => 2 * (32 * (1 + A + C) * Real.sqrt ((w.lo - pubEnd D s : ℕ) : ℝ) +
      8 * (1 + A + C) * Real.sqrt (len w))
  | none => 2 * (32 * (1 + A + C) * Real.sqrt ((q.lo - pubEnd D s : ℕ) : ℝ) +
      8 * (1 + A + C) * Real.sqrt (len q) +
      32 * (1 + A + C) * Real.sqrt ((2 ^ D - q.hi : ℕ) : ℝ))

variable {a letter read q} {x : X}

/-- A delimiter before the host end lies before the tick midpoint of every node starting at or
after its source end. -/
private theorem ap_lt_dmid {s : ℕ} (hsB : s ∈ mbd a letter read q x) (hshi : s < 2 ^ (D + 1))
    {v : DyadicNode D} (hv : srcEnd a letter read q x s ≤ v.lo) : s < dmid v := by
  have h1 := dmid_mem v
  rcases mem_mbd.1 hsB with rfl | rfl | ⟨u, hu, rfl⟩
  · omega
  · omega
  · rw [srcEnd_dmid hu] at hv
    have h2 := dmid_mem u
    omega

/-- The source end of a delimiter before the host end is at most the left end of `w`, when every
hull left of `q` with that tick midpoint ends before `w`. -/
private theorem ap_srcEnd_le {s : ℕ} (hsB : s ∈ mbd a letter read q x) (hshi : s < 2 ^ (D + 1))
    {w : DyadicNode D} (h : ∀ u ∈ preHulls a letter read q x, dmid u = s → u.hi ≤ w.lo) :
    srcEnd a letter read q x s ≤ w.lo := by
  rcases mem_mbd.1 hsB with rfl | rfl | ⟨u, hu, rfl⟩
  · rw [srcEnd_zero]
    exact Nat.zero_le _
  · omega
  · rw [srcEnd_dmid hu]
    exact h u hu rfl

/-- The gap from the source end of an atom start to `e` contains no whole hull, when `e ≤ q.lo`
and the atom reaches the tick `2 e`. -/
private theorem ap_free {s : ℕ} (hs : s ∈ (macroPart a letter read q).starts x) {e : ℕ}
    (he : e ≤ q.lo) (hte : 2 * e ≤ (macroPart a letter read q).stop x s) :
    ∀ v : DyadicNode D, IsHull a letter read x v →
      ¬ (srcEnd a letter read q x s ≤ v.lo ∧ v.hi ≤ e) := by
  rintro v hv ⟨h1, h2⟩
  have hsB : s ∈ mbd a letter read q x := (mem_starts.1 hs).1
  have hshi : s < 2 ^ (D + 1) := (mem_starts.1 hs).2
  have hvB : dmid v ∈ mbd a letter read q x :=
    mem_mbd.2 (Or.inr (Or.inr ⟨v, mem_preHulls.2 ⟨hv, h2.trans he⟩, rfl⟩))
  have hle := stop_le (A := macroPart a letter read q) (x := x) hvB (ap_lt_dmid hsB hshi h1)
  have := (dmid_mem v).2
  omega

/-- A delimiter that is the tick midpoint of a node is the midpoint of a hull left of `q`. -/
private theorem ap_mem_preHulls {t : ℕ} (ht : t ∈ mbd a letter read q x) {w : DyadicNode D}
    (hw : nodeAt D t = some w) : w ∈ preHulls a letter read q x := by
  have hwt := nodeAt_eq_some_iff.1 hw
  have h1 := dmid_mem w
  have h2 := w.hi_le_length
  rcases mem_mbd.1 ht with rfl | rfl | ⟨v, hv, hvt⟩
  · omega
  · rw [pow_succ] at hwt
    omega
  · exact dmid_injective (hvt.trans hwt.symm) ▸ hv

/-- A nonzero delimiter that is no node's tick midpoint is the host end. -/
private theorem ap_eq_top {t : ℕ} (ht : t ∈ mbd a letter read q x) (h0 : t ≠ 0)
    (hw : nodeAt D t = none) : t = 2 ^ (D + 1) := by
  rcases mem_mbd.1 ht with rfl | rfl | ⟨v, -, hvt⟩
  · exact absurd rfl h0
  · rfl
  · exact absurd hvt (nodeAt_eq_none_iff.1 hw v)

/-- **The paid macroletter is the macroletter**, at an actual atom, on the promise. -/
theorem atomPay_eq (hx : InClass a letter read x) (hq : IsLastHull a letter read x q) {s : ℕ}
    (hs : s ∈ (macroPart a letter read q).starts x) :
    atomPay a letter read q x s ((macroPart a letter read q).stop x s) =
      source a letter read q x s := by
  have hsB : s ∈ mbd a letter read q x := (mem_starts.1 hs).1
  have hshi : s < 2 ^ (D + 1) := (mem_starts.1 hs).2
  obtain ⟨htB, hst⟩ := stop_mem (A := macroPart a letter read q) (x := x) (p := s) hshi
  have hfree := fun {e : ℕ} (he : e ≤ q.lo) hte => ap_free (e := e) hs he hte
  rw [srcEnd_eq_pubEnd hsB] at hfree
  have hpow : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ, mul_comm]
  rw [source, ← macroPart_stop, srcEnd_eq_pubEnd hsB]
  generalize (macroPart a letter read q).stop x s = t at htB hst hfree ⊢
  cases h : nodeAt D t with
  | some w =>
    have hw := ap_mem_preHulls htB h
    have hw' := mem_preHulls.1 hw
    have hwt := nodeAt_eq_some_iff.1 h
    have hdw : dmid w = w.lo + w.hi := rfl
    have h1 := w.lo_lt_hi
    have h2 := w.hi_le_length
    have hle : pubEnd D s ≤ w.lo := by
      rw [← srcEnd_eq_pubEnd hsB]
      exact ap_srcEnd_le hsB hshi fun u hu hus =>
        hi_le_lo_of_dmid_lt (mem_preHulls.1 hu).1 hw'.1 (by omega)
    simp only [atomPay, h]
    rw [← hwt, srcEnd_dmid hw, freeProd_eq hx hle (by omega) (hfree (by omega) (by omega)),
      hullProd_eq hx hw'.1, wprod_split hle h1.le]
  | none =>
    have htop := ap_eq_top htB (by omega) h
    subst htop
    have h1 := q.lo_lt_hi
    have h2 := q.hi_le_length
    have hle : pubEnd D s ≤ q.lo := by
      rw [← srcEnd_eq_pubEnd hsB]
      exact ap_srcEnd_le hsB hshi fun u hu _ => (mem_preHulls.1 hu).2
    have htail : ∀ v : DyadicNode D, IsHull a letter read x v →
        ¬ (q.hi ≤ v.lo ∧ v.hi ≤ 2 ^ D) := fun v hv hc => by
      have := hq.2 v hv
      omega
    simp only [atomPay, h]
    rw [srcEnd_top, freeProd_eq hx hle (by omega) (hfree (by omega) (by omega)),
      hullProd_eq hx hq.1, freeProd_eq hx h2 le_rfl htail, wprod_split hle h1.le,
      wprod_split (hle.trans h1.le) h2]

/-- Two weighted pieces of total length at most `M` (Cauchy–Schwarz). -/
private theorem ap_two_piece {g h M : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) (hM : g + h ≤ M) :
    2 * (32 * Real.sqrt g + 8 * Real.sqrt h) ≤ 72 * Real.sqrt M := by
  have hM0 : 0 ≤ M := by linarith
  have hg2 := Real.sq_sqrt hg
  have hh2 := Real.sq_sqrt hh
  have hM2 := Real.sq_sqrt hM0
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [sq_nonneg (8 * Real.sqrt g - 32 * Real.sqrt h)]

/-- Three weighted pieces of total length at most `M / 2` (Cauchy–Schwarz). -/
private theorem ap_three_piece {g h t M : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hM : 2 * (g + h + t) ≤ M) :
    2 * (32 * Real.sqrt g + 8 * Real.sqrt h + 32 * Real.sqrt t) ≤ 72 * Real.sqrt M := by
  have hM0 : 0 ≤ M := by linarith
  have hg2 := Real.sq_sqrt hg
  have hh2 := Real.sq_sqrt hh
  have ht2 := Real.sq_sqrt ht
  have hM2 := Real.sq_sqrt hM0
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [sq_nonneg (8 * Real.sqrt g - 32 * Real.sqrt h),
    sq_nonneg (32 * Real.sqrt g - 32 * Real.sqrt t),
    sq_nonneg (32 * Real.sqrt h - 8 * Real.sqrt t)]

/-- On the doubled lattice a delimiter is at most twice its source end. -/
private theorem ap_le_twice_end {s : ℕ} (hs : s ∈ mbd a letter read q x) :
    s ≤ 2 * pubEnd D s := by
  rw [← srcEnd_eq_pubEnd hs]
  rcases mem_mbd.1 hs with rfl | rfl | ⟨u, hu, rfl⟩
  · rw [srcEnd_zero]
  · rw [srcEnd_top, pow_succ]
    omega
  · rw [srcEnd_dmid hu]
    have hd : dmid u = u.lo + u.hi := rfl
    have hlt := u.lo_lt_hi
    omega

/-- **The cost of a paid macroletter** is at most `72 (1 + A + C) √mass` at an actual atom: the
pieces' lengths add up to at most the mass (to at most half of it for the last atom, on the
doubled lattice), and Cauchy–Schwarz absorbs the output mask's factor two. -/
theorem payCost_le {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) {s : ℕ}
    (hs : s ∈ (macroPart a letter read q).starts x) :
    payCost q A C s ((macroPart a letter read q).stop x s) ≤
      72 * (1 + A + C) * Real.sqrt ((macroPart a letter read q).mass x s) := by
  have hsB : s ∈ mbd a letter read q x := (mem_starts.1 hs).1
  have hshi : s < 2 ^ (D + 1) := (mem_starts.1 hs).2
  obtain ⟨htB, hst⟩ := stop_mem (A := macroPart a letter read q) (x := x) (p := s) hshi
  have hM : (macroPart a letter read q).mass x s = (macroPart a letter read q).stop x s - s :=
    mass_of_mem (A := macroPart a letter read q) hsB
  have hspan := srcSpan_le_mass hs
  rw [srcEnd_eq_pubEnd hsB] at hspan
  have hK : 0 ≤ 1 + A + C := by linarith
  have hpow : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ, mul_comm]
  generalize (macroPart a letter read q).mass x s = M at hspan hM ⊢
  generalize (macroPart a letter read q).stop x s = t at htB hst hspan hM ⊢
  cases h : nodeAt D t with
  | some w =>
    have hw := ap_mem_preHulls htB h
    have hw' := mem_preHulls.1 hw
    have hwt := nodeAt_eq_some_iff.1 h
    have hdw : dmid w = w.lo + w.hi := rfl
    have hl := hi_eq w
    have hle : pubEnd D s ≤ w.lo := by
      rw [← srcEnd_eq_pubEnd hsB]
      exact ap_srcEnd_le hsB hshi fun u hu hus =>
        hi_le_lo_of_dmid_lt (mem_preHulls.1 hu).1 hw'.1 (by omega)
    rw [← hwt, srcEnd_dmid hw] at hspan
    have hsum : (w.lo - pubEnd D s) + len w ≤ M := by omega
    have hb := ap_two_piece (g := ((w.lo - pubEnd D s : ℕ) : ℝ)) (h := (len w : ℝ))
      (M := (M : ℝ)) (by positivity) (by positivity) (by exact_mod_cast hsum)
    simp only [payCost, h]
    convert mul_le_mul_of_nonneg_left hb hK using 1 <;> ring
  | none =>
    have htop := ap_eq_top htB (by omega) h
    subst htop
    have hl := hi_eq q
    have h2 := q.hi_le_length
    have hle : pubEnd D s ≤ q.lo := by
      rw [← srcEnd_eq_pubEnd hsB]
      exact ap_srcEnd_le hsB hshi fun u hu _ => (mem_preHulls.1 hu).2
    have he := ap_le_twice_end hsB
    have hsum : 2 * ((q.lo - pubEnd D s) + len q + (2 ^ D - q.hi)) ≤ M := by omega
    have hb := ap_three_piece (g := ((q.lo - pubEnd D s : ℕ) : ℝ)) (h := (len q : ℝ))
      (t := ((2 ^ D - q.hi : ℕ) : ℝ)) (M := (M : ℝ)) (by positivity) (by positivity)
      (by positivity) (by exact_mod_cast hsum)
    simp only [payCost, h]
    convert mul_le_mul_of_nonneg_left hb hK using 1 <;> ring

section Cost

variable [Finite S] [DecidableEq S] [Fintype X]

/-- **The paid macroletter of a public delimiter pair** has the public profile `payCost`. -/
theorem hasProfile_atomPay {A C : ℝ} (hA : DiagonalRootFamily W A) (hC : 0 ≤ C)
    (hF : ProjectedAbove V a C) (s t : ℕ) :
    HasProfile read (fun x => atomPay a letter read q x s t) (fun _ => payCost q A C s t) := by
  classical
  cases h : nodeAt D t with
  | some w =>
    have hlo : w.lo ≤ 2 ^ D := w.lo_lt_hi.le.trans w.hi_le_length
    have h1 := hasProfile_freeProd (a := a) (letter := letter) (read := read) hA hC hF
      (lo := pubEnd D s) hlo
    have h2 := hasProfile_hullProd (a := a) (letter := letter) (read := read) hA hC hF w
    have hf : (fun x => atomPay a letter read q x s t) = fun x =>
        freeProd a letter read D x (pubEnd D s) w.lo * hullProd a letter read x w := by
      funext x
      simp only [atomPay, h]
    rw [hf]
    refine ((h1.pair h2).output _ fun x y hxy => ?_).mono fun _ => ?_
    · simp only [Prod.mk.injEq] at hxy
      rw [hxy.1, hxy.2]
    · simp only [payCost, h, le_refl]
  | none =>
    have hlo : q.lo ≤ 2 ^ D := q.lo_lt_hi.le.trans q.hi_le_length
    have h1 := hasProfile_freeProd (a := a) (letter := letter) (read := read) hA hC hF
      (lo := pubEnd D s) hlo
    have h2 := hasProfile_hullProd (a := a) (letter := letter) (read := read) hA hC hF q
    have h3 := hasProfile_freeProd (D := D) (a := a) (letter := letter) (read := read) hA hC hF
      (lo := q.hi) (hi := 2 ^ D) le_rfl
    have hf : (fun x => atomPay a letter read q x s t) = fun x =>
        freeProd a letter read D x (pubEnd D s) q.lo * hullProd a letter read x q *
          freeProd a letter read D x q.hi (2 ^ D) := by
      funext x
      simp only [atomPay, h]
    rw [hf]
    refine (((h1.pair h2).pair h3).output _ fun x y hxy => ?_).mono fun _ => ?_
    · simp only [Prod.mk.injEq] at hxy
      rw [hxy.1.1, hxy.1.2, hxy.2]
    · simp only [payCost, h, le_refl]

end Cost

end MonoidProduct.BlockTriangular.Hulls
