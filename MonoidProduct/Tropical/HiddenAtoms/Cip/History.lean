import MonoidProduct.Tropical.HiddenAtoms.Cip.LeftSearch
import MonoidProduct.Tropical.HiddenAtoms.Cip.Average

set_option linter.style.header false

/-!
# Hidden colored inversion: the exact histories of a round

One non-base round of `hid:cip` (`square-root-products-and-optimization.tex`) on a
subhost `u = (a, b)`, as exact histories on the original physical filters.

* **Primary**: locate the atom `[s, t)` of the middle-quarter pivot tick; run the
  radius search from `[s, t)` with right end `b` (`rsearch`); on its fiber the radius
  end `v` is fixed, and the left search extends the band from `[s, v)` with left end
  `a` (`lsearch`).  The band outcome `primary = classify u x s` is a function of the
  three answers (`rsearch_det`, `lsearch_det`); after the output mask its profile is
  `pcost` (`hasProfile_primary`).
* **Auxiliary**: on the fiber of an erasure `[w, v)`, in each nonempty child one
  public uniform tick is located and the exact radius of its atom in the child is
  found by the radius search with the child's right end (`childSample`); the
  auxiliary label has profile `acost` (`hasProfile_auxiliary`).  A terminal outcome
  has no auxiliary call.
* `history`: the primary call followed by the auxiliary calls on its fibers, in the
  finite label encodings used by the promised recursion.

Both labels are built from located radius searches `locRad` (a locator call, then the
radius search from the located atom; `hasProfile_locRad`), whose answers determine the
band outcome (`primary_det`) and the child samples (`childSample_det`).
-/

namespace MonoidProduct.HiddenAtoms.Cip

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical.ExactHistory
open MonoidProduct.Tropical MonoidProduct.Tropical.PublicCellSeeds
open MonoidProduct.HiddenAtoms.NeighborOr (State valid rank subStarts qLen pivot sampleTick)
open MonoidProduct.ColoredInversion (CRecord)

variable {X P : Type} (A : Partition X P) (rec : ℕ × ℕ × P → CRecord ℝ)

/-! ## Costs -/

/-- **The primary profile** at the atom starting at `s`: twice (output mask) the
locator profile, the radius search profile and the left search profile. -/
noncomputable def pcost (c : ℝ) (u : State) (x : X) (s : ℕ) : ℝ :=
  2 * (c * Real.sqrt (A.mass x s) +
    cr * c * (Real.sqrt ((rad A rec u.2 x s - s : ℕ) : ℝ) + ovR A rec u.2 x s) +
    cr * c * (Real.sqrt ((rad A rec u.2 x s - bandL A rec u.1 (rad A rec u.2 x s) x : ℕ) : ℝ) +
      ovL A rec u.1 (rad A rec u.2 x s) x))

/-- **A child sample**: in the child `[lo, lo + m)`, the left end of the atom of a
public uniform tick and its exact radius end in the child. -/
noncomputable def childSample {N : ℕ} (lo m : ℕ) (σ : Seed N) (x : X) : ℕ × ℕ :=
  (A.start x (sampleTick σ lo m), rad A rec (lo + m) x (A.start x (sampleTick σ lo m)))

/-- The profile of one child sample: the locator profile and the radius search
profile in the child. -/
noncomputable def scost (c : ℝ) {N : ℕ} (lo m : ℕ) (σ : Seed N) (x : X) : ℝ :=
  c * Real.sqrt (A.mass x (sampleTick σ lo m)) +
    cr * c * (Real.sqrt ((rad A rec (lo + m) x (A.start x (sampleTick σ lo m)) -
        A.start x (sampleTick σ lo m) : ℕ) : ℝ) +
      ovR A rec (lo + m) x (A.start x (sampleTick σ lo m)))

/-- **The auxiliary label**: the child samples of an erasure (none for a terminal
outcome or an empty child). -/
noncomputable def auxiliary (u : State) (r : Fin (qLen u))
    (t : Seed (rank u) × Seed (rank u)) (x : X) : Option (ℕ × ℕ) × Option (ℕ × ℕ) :=
  match primary A rec u r x with
  | .term _ => (none, none)
  | .erase w v =>
    (if u.1 < w then some (childSample A rec u.1 (w - u.1) t.1 x) else none,
      if v < u.2 then some (childSample A rec v (u.2 - v) t.2 x) else none)

/-- **The auxiliary profile**: twice (output mask) the child sample profiles. -/
noncomputable def acost (c : ℝ) (u : State) (r : Fin (qLen u))
    (t : Seed (rank u) × Seed (rank u)) (x : X) : ℝ :=
  match primary A rec u r x with
  | .term _ => 0
  | .erase w v =>
    2 * ((if u.1 < w then scost A rec c u.1 (w - u.1) t.1 x else 0) +
      (if v < u.2 then scost A rec c v (u.2 - v) t.2 x else 0))

/-- **A located radius search**: the located atom of the tick `p` and the radius search
transcript from that atom with right end `b`. -/
noncomputable def locRad (b p : ℕ) (x : X) : (ℕ × ℕ × P) × ((Trop × Trop) × List (Entry P)) :=
  (A.locate x p, rsearch A rec (A.start x p) (A.stop x p - A.start x p) b x)

variable {A rec}

/-! ## Promises and determinacy -/

section Determinacy

variable {x y : X} {u : State} {p : ℕ}

/-- The atom of a tick of a valid subhost starts a radius search with the subhost's
right end. -/
theorem rprom_of (hu : valid A u x) (hp1 : u.1 ≤ p) (hp2 : p < u.2) :
    RProm A rec (A.start x p) (A.stop x p - A.start x p) u.2 x := by
  have hph := NeighborOr.lt_hi_of_valid hu hp2
  have hst := start_lt_stop (x := x) hph
  have hsb := start_mem (x := x) (NeighborOr.lo_le_of_valid hu hp1)
  have hadd : A.start x p + (A.stop x p - A.start x p) = A.stop x p :=
    Nat.add_sub_cancel' hst.le
  refine ⟨hsb, ?_, hu.2.2, Nat.sub_pos_of_lt hst, ?_, ?_⟩ <;> rw [hadd]
  · exact (stop_mem hph).1
  · exact stop_le hu.2.2 hp2
  · rw [← stop_start hph]
    exact compat_single hsb (start_le_self.trans_lt hph)

/-- After the radius search from the atom of a tick of a valid subhost, the band
`[s, rad)` starts a left search with the subhost's left end. -/
theorem lprom_of (hu : valid A u x) (hp1 : u.1 ≤ p) (hp2 : p < u.2) :
    LProm A rec (A.start x p) (rad A rec u.2 x (A.start x p)) u.1 x := by
  have hsb := start_mem (x := x) (NeighborOr.lo_le_of_valid hu hp1)
  obtain ⟨h1, -, h3, h4⟩ := rad_spec (rec := rec) hsb hu.2.2 (start_le_self.trans_lt hp2)
  exact ⟨hsb, h3, hu.2.1, NeighborOr.start_ge hu hp1, h1, h4⟩

/-- A located radius search determines the atom start and the right search result. -/
theorem rout_eq_of (hx : valid A u x) (hy : valid A u y) (hp1 : u.1 ≤ p) (hp2 : p < u.2)
    (h : locRad A rec u.2 p x = locRad A rec u.2 p y) :
    A.start x p = A.start y p ∧
      rout A rec u.2 x (A.start x p) = rout A rec u.2 y (A.start y p) := by
  have hs : A.start x p = A.start y p := congrArg (fun q => q.1.1) h
  have ht : A.stop x p = A.stop y p := congrArg (fun q => q.1.2.1) h
  have hr : rsearch A rec (A.start x p) (A.stop x p - A.start x p) u.2 x =
      rsearch A rec (A.start y p) (A.stop y p - A.start y p) u.2 y := congrArg Prod.snd h
  have hRx := rprom_of (rec := rec) hx hp1 hp2
  have hRy := rprom_of (rec := rec) hy hp1 hp2
  rw [← hs, ← ht] at hRy hr
  refine ⟨hs, ?_⟩
  rw [← hs]
  exact rsearch_det hRx hRy hr

/-- The left search transcript determines the left search result. -/
theorem lout_eq_of (hx : valid A u x) (hy : valid A u y) (hp1 : u.1 ≤ p) (hp2 : p < u.2)
    (hs : A.start x p = A.start y p)
    (hv : rad A rec u.2 x (A.start x p) = rad A rec u.2 y (A.start y p))
    (hl : lsearch A rec (A.start x p) (rad A rec u.2 x (A.start x p)) u.1 x =
      lsearch A rec (A.start y p) (rad A rec u.2 y (A.start y p)) u.1 y) :
    lout A rec u.1 (rad A rec u.2 x (A.start x p)) x =
      lout A rec u.1 (rad A rec u.2 y (A.start y p)) y := by
  have hLx := lprom_of (rec := rec) hx hp1 hp2
  have hLy := lprom_of (rec := rec) hy hp1 hp2
  rw [← hv] at hLy hl ⊢
  rw [← hs] at hLy hl
  exact lsearch_det hLx hLy hl

/-- **The primary outcome is determined** by the located radius search at the pivot and
the left search transcript. -/
theorem primary_det (hx : valid A u x) (hy : valid A u y) (r : Fin (qLen u))
    (h : locRad A rec u.2 (pivot u r) x = locRad A rec u.2 (pivot u r) y)
    (hl : lsearch A rec (A.start x (pivot u r)) (rad A rec u.2 x (A.start x (pivot u r))) u.1 x =
      lsearch A rec (A.start y (pivot u r)) (rad A rec u.2 y (A.start y (pivot u r))) u.1 y) :
    primary A rec u r x = primary A rec u r y := by
  obtain ⟨hp1, hp2⟩ := NeighborOr.pivot_mem u r
  obtain ⟨hs, hro⟩ := rout_eq_of hx hy hp1 hp2 h
  have hlo := lout_eq_of hx hy hp1 hp2 hs (congrArg Prod.fst hro) hl
  unfold primary classify
  rw [hro, hlo]

/-- **A child sample is determined** by the located radius search at its tick. -/
theorem childSample_det {N lo m : ℕ} (σ : Seed N) (hx : valid A (lo, lo + m) x)
    (hy : valid A (lo, lo + m) y) (hm : 0 < m)
    (h : locRad A rec (lo + m) (sampleTick σ lo m) x =
      locRad A rec (lo + m) (sampleTick σ lo m) y) :
    childSample A rec lo m σ x = childSample A rec lo m σ y := by
  obtain ⟨h1, h2⟩ := NeighborOr.sampleTick_mem σ (lo := lo) hm
  obtain ⟨hs, hro⟩ := rout_eq_of (u := (lo, lo + m)) hx hy h1 h2 h
  exact Prod.ext hs (congrArg Prod.fst hro)

/-- An optional child sample is determined by the optional located radius search. -/
theorem optChild_det (b : Prop) [Decidable b] {N lo m : ℕ} (σ : Seed N)
    (hx : b → valid A (lo, lo + m) x) (hy : b → valid A (lo, lo + m) y) (hm : b → 0 < m)
    (h : (if b then some (locRad A rec (lo + m) (sampleTick σ lo m) x) else none) =
      (if b then some (locRad A rec (lo + m) (sampleTick σ lo m) y) else none)) :
    (if b then some (childSample A rec lo m σ x) else none) =
      (if b then some (childSample A rec lo m σ y) else none) := by
  by_cases hb : b
  · simp only [hb, ↓reduceIte, Option.some.injEq] at h ⊢
    exact childSample_det σ (hx hb) (hy hb) (hm hb) h
  · simp only [hb, ↓reduceIte]

/-- The two children of an erasure are valid subhosts, as `[lo, lo + m)`. -/
theorem erase_children {r : Fin (qLen u)} {w v : ℕ} (hx : valid A u x)
    (hp : primary A rec u r x = .erase w v) :
    valid A (u.1, u.1 + (w - u.1)) x ∧ valid A (v, v + (u.2 - v)) x := by
  obtain ⟨-, -, h3, -, -, h6, h7, h8, -, -⟩ :=
    classify_erase hx (NeighborOr.start_pivot_mem hx r) hp
  rw [Nat.add_sub_cancel' h3, Nat.add_sub_cancel' h6]
  exact ⟨⟨h3, hx.2.1, h7⟩, ⟨h6, h8, hx.2.2⟩⟩

/-- **The auxiliary label is determined** on a fiber of an erasure by the optional
located radius searches of the two children. -/
theorem auxiliary_det {r : Fin (qLen u)} {t : Seed (rank u) × Seed (rank u)} {w v : ℕ}
    (hx : valid A u x) (hy : valid A u y) (hpx : primary A rec u r x = .erase w v)
    (hpy : primary A rec u r y = .erase w v)
    (h : ((if u.1 < w then
          some (locRad A rec (u.1 + (w - u.1)) (sampleTick t.1 u.1 (w - u.1)) x) else none),
        (if v < u.2 then
          some (locRad A rec (v + (u.2 - v)) (sampleTick t.2 v (u.2 - v)) x) else none)) =
      ((if u.1 < w then
          some (locRad A rec (u.1 + (w - u.1)) (sampleTick t.1 u.1 (w - u.1)) y) else none),
        (if v < u.2 then
          some (locRad A rec (v + (u.2 - v)) (sampleTick t.2 v (u.2 - v)) y) else none))) :
    auxiliary A rec u r t x = auxiliary A rec u r t y := by
  have hcx := erase_children hx hpx
  have hcy := erase_children hy hpy
  simp only [auxiliary, hpx, hpy]
  exact Prod.ext
    (optChild_det _ t.1 (fun _ => hcx.1) (fun _ => hcy.1) Nat.sub_pos_of_lt (congrArg Prod.fst h))
    (optChild_det _ t.2 (fun _ => hcx.2) (fun _ => hcy.2) Nat.sub_pos_of_lt (congrArg Prod.snd h))

end Determinacy

variable {I S : Type} [Fintype I] [DecidableEq S] [Fintype X] [DecidableEq P]

/-- Decidable equality of a located radius search, built stepwise (a direct search
for the pair of two optional ones exceeds the instance size limit). -/
noncomputable local instance locRadDecidableEq :
    DecidableEq ((ℕ × ℕ × P) × ((Trop × Trop) × List (Entry P))) :=
  haveI : DecidableEq (ℕ × ℕ × P) := inferInstance
  haveI : DecidableEq ((Trop × Trop) × List (Entry P)) := inferInstance
  inferInstance

/-! ## Profiles -/

/-- Equal outputs and a larger profile. -/
theorem hasProfile_congr' {Y O : Type} [Fintype Y] [DecidableEq O] {read : Y → I → S}
    {f g : Y → O} {c d : Y → ℝ} (h : HasProfile read f c) (hfg : ∀ y, f y = g y)
    (hcd : ∀ y, c y ≤ d y) : HasProfile read g d := by
  classical
  exact (h.ofKer fun x y => by rw [hfg x, hfg y]).mono hcd

/-- **A located radius search** at a tick of a valid subhost `[a, b)`: the locator call,
then on each fiber of its answer the radius search from the located atom with right
end `b`; the profiles add. -/
theorem hasProfile_locRad {read : X → I → S} {c : ℝ} (hloc : A.HasLocator read c)
    (hc : 0 ≤ c) {Y : Type} [Fintype Y] (e : Y → X) {a b p : ℕ}
    (hu : ∀ y, valid A (a, b) (e y)) (hp1 : a ≤ p) (hp2 : p < b) :
    HasProfile (fun y => read (e y)) (fun y => locRad A rec b p (e y))
      (fun y => c * Real.sqrt (A.mass (e y) p) +
        cr * c * (Real.sqrt ((rad A rec b (e y) (A.start (e y) p) - A.start (e y) p : ℕ) : ℝ) +
          ovR A rec b (e y) (A.start (e y) p))) := by
  classical
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · exact hasProfile_of_isEmpty _ _ _
  have hpl : A.lo ≤ p := (lo_le_of_mem (hu y₀).2.1).trans hp1
  have hph : p < A.hi := hp2.trans_le (le_hi_of_mem (hu y₀).2.2)
  have h1 : HasProfile (fun y => read (e y)) (fun y => A.locate (e y) p)
      (fun y => c * Real.sqrt (A.mass (e y) p)) := (hloc p hpl hph).comap e
  refine h1.seq (g := fun y => rsearch A rec (A.start (e y) p) (A.stop (e y) p - A.start (e y) p)
      b (e y))
    (d := fun y => cr * c * (Real.sqrt ((rad A rec b (e y) (A.start (e y) p) -
      A.start (e y) p : ℕ) : ℝ) + ovR A rec b (e y) (A.start (e y) p))) fun l => ?_
  have hs : ∀ z : {y // A.locate (e y) p = l}, A.start (e z.1) p = l.1 :=
    fun z => congrArg Prod.fst z.2
  have ht : ∀ z : {y // A.locate (e y) p = l}, A.stop (e z.1) p = l.2.1 :=
    fun z => congrArg (fun q => q.2.1) z.2
  have hR : ∀ z : {y // A.locate (e y) p = l}, RProm A rec l.1 (l.2.1 - l.1) b (e z.1) := by
    intro z
    have h := rprom_of (rec := rec) (u := (a, b)) (hu z.1) hp1 hp2
    rwa [hs z, ht z] at h
  have h2 := (hasProfile_rsearch hloc hc l.1 (l.2.1 - l.1) b).comap
    (fun z : {y // A.locate (e y) p = l} =>
      (⟨e z.1, hR z⟩ : {x // RProm A rec l.1 (l.2.1 - l.1) b x}))
  exact hasProfile_congr' h2 (fun z => by simp only [hs z, ht z]) (fun z => by
    simp only [hs z]
    exact le_rfl)

/-- **An optional child sample** of a valid child `[lo, lo + m)` (under a public
condition): the located radius search at the sampled tick. -/
theorem hasProfile_optChild {read : X → I → S} {c : ℝ} (hloc : A.HasLocator read c)
    (hc : 0 ≤ c) {Y : Type} [Fintype Y] (e : Y → X) (b : Prop) [Decidable b] {N lo m : ℕ}
    (σ : Seed N) (hu : b → ∀ y, valid A (lo, lo + m) (e y)) (hm : b → 0 < m) :
    HasProfile (fun y => read (e y))
      (fun y => if b then some (locRad A rec (lo + m) (sampleTick σ lo m) (e y)) else none)
      (fun y => if b then scost A rec c lo m σ (e y) else 0) := by
  classical
  by_cases hb : b
  · simp only [hb, ↓reduceIte]
    obtain ⟨h1, h2⟩ := NeighborOr.sampleTick_mem σ (lo := lo) (hm hb)
    exact (hasProfile_locRad hloc hc e (hu hb) h1 h2).ofKer fun _ _ => Option.some_inj.symm
  · simp only [hb, ↓reduceIte]
    exact HasProfile.const _ _ fun _ _ => rfl


/-- **The primary history**: the band outcome at a pivot has profile `pcost` at the
pivot atom. -/
theorem hasProfile_primary {read : X → I → S} {c : ℝ} (hloc : A.HasLocator read c)
    (hc : 0 ≤ c) (u : State) (r : Fin (qLen u)) :
    HasProfile (fun x : {x // valid A u x} => read x.1) (fun x => primary A rec u r x.1)
      (fun x => pcost A rec c u x.1 (A.start x.1 (pivot u r))) := by
  classical
  rcases isEmpty_or_nonempty {x // valid A u x} with hY | ⟨⟨x₀, hx₀⟩⟩
  · exact hasProfile_of_isEmpty _ _ _
  obtain ⟨hp1, hp2⟩ := NeighborOr.pivot_mem u r
  have hpl : A.lo ≤ pivot u r := (lo_le_of_mem hx₀.2.1).trans hp1
  have hph : pivot u r < A.hi := hp2.trans_le (le_hi_of_mem hx₀.2.2)
  have hmass : ∀ x : X, A.mass x (A.start x (pivot u r)) = A.mass x (pivot u r) :=
    fun _ => NeighborOr.mass_start_eq hpl hph
  have h12 := hasProfile_locRad (rec := rec) hloc hc (Subtype.val : {x // valid A u x} → X)
    (a := u.1) (b := u.2) (fun x => x.2) hp1 hp2
  have h123 := h12.seq
    (g := fun x => lsearch A rec (A.start x.1 (pivot u r))
      (rad A rec u.2 x.1 (A.start x.1 (pivot u r))) u.1 x.1)
    (d := fun x => cr * c * (Real.sqrt ((rad A rec u.2 x.1 (A.start x.1 (pivot u r)) -
        bandL A rec u.1 (rad A rec u.2 x.1 (A.start x.1 (pivot u r))) x.1 : ℕ) : ℝ) +
      ovL A rec u.1 (rad A rec u.2 x.1 (A.start x.1 (pivot u r))) x.1)) fun T => by
      rcases isEmpty_or_nonempty {x : {x // valid A u x} //
        locRad A rec u.2 (pivot u r) x.1 = T} with hZ | ⟨⟨z₀⟩⟩
      · exact hasProfile_of_isEmpty _ _ _
      have hE : ∀ z : {x : {x // valid A u x} // locRad A rec u.2 (pivot u r) x.1 = T},
          A.start z.1.1 (pivot u r) = A.start z₀.1.1 (pivot u r) ∧
            rout A rec u.2 z.1.1 (A.start z.1.1 (pivot u r)) =
              rout A rec u.2 z₀.1.1 (A.start z₀.1.1 (pivot u r)) :=
        fun z => rout_eq_of z.1.2 z₀.1.2 hp1 hp2 (z.2.trans z₀.2.symm)
      have hs := fun z => (hE z).1
      have hv : ∀ z : {x : {x // valid A u x} // locRad A rec u.2 (pivot u r) x.1 = T},
          rad A rec u.2 z.1.1 (A.start z.1.1 (pivot u r)) =
            rad A rec u.2 z₀.1.1 (A.start z₀.1.1 (pivot u r)) :=
        fun z => congrArg Prod.fst (hE z).2
      have hL : ∀ z : {x : {x // valid A u x} // locRad A rec u.2 (pivot u r) x.1 = T},
          LProm A rec (A.start z₀.1.1 (pivot u r))
            (rad A rec u.2 z₀.1.1 (A.start z₀.1.1 (pivot u r))) u.1 z.1.1 := by
        intro z
        have h := lprom_of (rec := rec) z.1.2 hp1 hp2
        rw [hv z, hs z] at h
        exact h
      have h3 := (hasProfile_lsearch hloc hc (A.start z₀.1.1 (pivot u r))
          (rad A rec u.2 z₀.1.1 (A.start z₀.1.1 (pivot u r))) u.1).comap
        (fun z : {x : {x // valid A u x} // locRad A rec u.2 (pivot u r) x.1 = T} =>
          (⟨z.1.1, hL z⟩ : {x // LProm A rec (A.start z₀.1.1 (pivot u r))
            (rad A rec u.2 z₀.1.1 (A.start z₀.1.1 (pivot u r))) u.1 x}))
      refine hasProfile_congr' h3 (fun z => ?_) (fun z => ?_)
      · simp only [hv z]
        simp only [hs z]
      · simp only [hv z]
        exact le_rfl
  have hout := h123.output (fun x => primary A rec u r x.1) fun x y h =>
    primary_det x.2 y.2 r (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact hout.mono fun x => le_of_eq (by simp only [pcost, hmass])

/-- **The auxiliary history** on a fiber of the primary outcome. -/
theorem hasProfile_auxiliary {read : X → I → S} {c : ℝ} (hloc : A.HasLocator read c)
    (hc : 0 ≤ c) (u : State) (r : Fin (qLen u)) (t : Seed (rank u) × Seed (rank u)) (a : Lab) :
    HasProfile (fun x : {x : {x // valid A u x} // primary A rec u r x.1 = a} => read x.1.1)
      (fun x => auxiliary A rec u r t x.1.1) (fun x => acost A rec c u r t x.1.1) := by
  classical
  cases a with
  | term b =>
    have hA : ∀ z : {x : {x // valid A u x} // primary A rec u r x.1 = .term b},
        auxiliary A rec u r t z.1.1 = (none, none) := fun z => by simp only [auxiliary, z.2]
    have hC : ∀ z : {x : {x // valid A u x} // primary A rec u r x.1 = .term b},
        acost A rec c u r t z.1.1 = 0 := fun z => by simp only [acost, z.2]
    exact hasProfile_congr' (HasProfile.const _ (fun _ => (none, none)) fun _ _ => rfl)
      (fun z => (hA z).symm) (fun z => (hC z).ge)
  | erase w v =>
    have hC : ∀ z : {x : {x // valid A u x} // primary A rec u r x.1 = .erase w v},
        acost A rec c u r t z.1.1 =
          2 * ((if u.1 < w then scost A rec c u.1 (w - u.1) t.1 z.1.1 else 0) +
            (if v < u.2 then scost A rec c v (u.2 - v) t.2 z.1.1 else 0)) :=
      fun z => by simp only [acost, z.2]
    have hpair := (hasProfile_optChild (rec := rec) hloc hc
        (fun z : {x : {x // valid A u x} // primary A rec u r x.1 = .erase w v} => z.1.1)
        (u.1 < w) t.1 (fun _ z => (erase_children z.1.2 z.2).1) Nat.sub_pos_of_lt).pair
      (hasProfile_optChild (rec := rec) hloc hc
        (fun z : {x : {x // valid A u x} // primary A rec u r x.1 = .erase w v} => z.1.1)
        (v < u.2) t.2 (fun _ z => (erase_children z.1.2 z.2).2) Nat.sub_pos_of_lt)
    have hout := hpair.output (fun z => auxiliary A rec u r t z.1.1) fun z z' h =>
      auxiliary_det z.1.2 z'.1.2 z.2 z'.2 h
    exact hout.mono fun z => (hC z).ge

variable (A rec) in
/-- The primary outcome on the inputs of a valid subhost. -/
noncomputable def primaryOn (u : State) (r : Fin (qLen u)) (x : {x // valid A u x}) : Lab :=
  primary A rec u r x.1

variable (A rec) in
/-- The auxiliary label on the inputs of a valid subhost. -/
noncomputable def auxOn (u : State) (r : Fin (qLen u)) (t : Seed (rank u) × Seed (rank u))
    (x : {x // valid A u x}) : Option (ℕ × ℕ) × Option (ℕ × ℕ) :=
  auxiliary A rec u r t x.1

/-- **The history of a round**: the primary call, then the auxiliary calls on each
fiber of its label, in the finite label encodings. -/
theorem history {read : X → I → S} {c : ℝ} (hloc : A.HasLocator read c) (hc : 0 ≤ c)
    (u : State) (r : Fin (qLen u)) (t : Seed (rank u) × Seed (rank u)) :
    HasProfile (fun x : {x // valid A u x} => read x.1)
      (fun x => (ExactHistory.FiniteRange.primaryLabel (primaryOn A rec u) r x,
        ExactHistory.FiniteRange.auxiliaryLabel (auxOn A rec u) r t x))
      (fun x => pcost A rec c u x.1 (A.start x.1 (pivot u r)) + acost A rec c u r t x.1) := by
  classical
  refine ((hasProfile_primary hloc hc u r).ofKer fun x y =>
    (ExactHistory.FiniteRange.encode_eq_iff (fun z : Fin (qLen u) × {x // valid A u x} =>
      primaryOn A rec u z.1 z.2) (r, x) (r, y)).symm).seq fun a => ?_
  have h := (hasProfile_auxiliary hloc hc u r t a.val).comap
    (fun z : {x : {x // valid A u x} //
        ExactHistory.FiniteRange.primaryLabel (primaryOn A rec u) r x = a} =>
      (⟨z.1, congrArg Subtype.val z.2⟩ :
        {x : {x // valid A u x} // primary A rec u r x.1 = a.val}))
  exact h.ofKer fun x y => (ExactHistory.FiniteRange.encode_eq_iff
    (fun z : Fin (qLen u) × (Seed (rank u) × Seed (rank u)) × {x // valid A u x} =>
      auxOn A rec u z.1 z.2.1 z.2.2) (r, t, x.1) (r, t, y.1)).symm

end MonoidProduct.HiddenAtoms.Cip
