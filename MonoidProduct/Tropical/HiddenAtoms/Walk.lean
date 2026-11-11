import MonoidProduct.Tropical.HiddenAtoms.Neighbors
import MonoidProduct.Tropical.ProfileCompose

set_option linter.style.header false

/-!
# Capped neighbour steps and bounded walks

The capped neighbour primitive in the proof of `mass:inflation` of
`square-root-products-and-optimization.tex`, built from the size-capped
scanner of the hidden-atom interface.

* `stepR x θ v`: the first scan of the window `[v, v + θ)` at scale `θ`.  At a
  boundary `v` it returns the atom starting at `v` exactly when that atom has
  mass `< 2θ`, and otherwise nothing (`stepR_eq`): a larger neighbour is never
  reported, so its payload is never part of an answer.
* `stepL x θ v`: the last scan of `[v - θ, v)`; it returns the atom ending at
  `v` exactly when its mass is `≤ 2θ` (`stepL_eq`).
* `walkR x θ n v`, `walkL x θ n v`: at most `n` successive steps, each from the
  boundary returned by the previous one, stopping at the first refusal.  The
  `k`-th atom of a right walk is the atom at `nextB^[k] v`
  (`walkR_get`); a walk stops early only at a host end or at an oversized atom
  (`walkR_stop`, `walkL_stop`).  Only relative steps across known boundaries
  are made; no atom ordinal is queried.
* `segment x θ n a`: the atoms reached from an atom `a` by both walks, in order.
  It is a run of consecutive genuine atoms starting at its first boundary
  (`segment_cert`).
* `hasProfile_walkR`, `hasProfile_walkL`, `HasProfile.seq`: with a scanner of
  coefficient `κ`, a walk of `n` steps at scale `θ` has the constant profile
  `n · κ √θ`, by exact-history composition on the fibers of the previous answer.
-/

namespace MonoidProduct.HiddenAtoms.Partition

open Finset QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory

variable {X P : Type} (A : Partition X P)

/-! ## Capped steps -/

/-- The capped right step at a boundary: first scan of `[v, v + θ)` at scale `θ`. -/
noncomputable def stepR (x : X) (θ : ℝ) (v : ℕ) : Option (ℕ × ℕ × P) :=
  A.firstIn x θ v (v + θ)

/-- The capped left step at a boundary: last scan of `[v - θ, v)` at scale `θ`. -/
noncomputable def stepL (x : X) (θ : ℝ) (v : ℕ) : Option (ℕ × ℕ × P) :=
  A.lastIn x θ (v - θ) v

variable {A} {x : X} {θ : ℝ} {v : ℕ}

theorem center_of_mem {s : ℕ} (hs : s ∈ A.starts x) :
    A.center x s = (s : ℝ) + (A.mass x s : ℝ) / 2 := by
  have hsb := (mem_starts.1 hs).1
  have hlt := lt_stop (x := x) (mem_starts.1 hs).2
  rw [center, mass_of_mem hsb, Nat.cast_sub hlt.le]
  ring

theorem mass_eq_nextB_sub (hv : v ∈ A.bd x) (hvh : v < A.hi) :
    (A.mass x v : ℝ) = (A.nextB x v : ℝ) - v := by
  rw [mass_of_mem hv]
  exact Nat.cast_sub (lt_nextB (x := x) hvh).le

/-- Atoms starting before a boundary have their center before it. -/
theorem center_lt_of_lt {s : ℕ} (hv : v ∈ A.bd x) (hs : s ∈ A.starts x) (hsv : s < v) :
    A.center x s < v := by
  have h1 := center_lt_stop hs
  have h2 : ((A.stop x s : ℕ) : ℝ) ≤ v := by exact_mod_cast stop_le hv hsv
  linarith

/-- Atoms starting after a boundary `v < hi` have their center beyond
`nextB v`. -/
theorem nextB_lt_center {s : ℕ} (hs : s ∈ A.starts x) (hvs : v < s) :
    (A.nextB x v : ℝ) < A.center x s := by
  have h1 := start_lt_center hs
  have h2 : ((A.nextB x v : ℕ) : ℝ) ≤ s := by exact_mod_cast nextB_le (mem_starts.1 hs).1 hvs
  linarith

/-- **The right step** reports the atom starting at the boundary `v` exactly
when its mass is below `2θ`. -/
theorem stepR_eq (hv : v ∈ A.bd x) :
    A.stepR x θ v =
      if v < A.hi ∧ (A.mass x v : ℝ) < 2 * θ then some (A.locate x v) else none := by
  by_cases hc : v < A.hi ∧ (A.mass x v : ℝ) < 2 * θ
  · simp only [hc, and_self, ↓reduceIte]
    have hs : v ∈ A.starts x := mem_starts.2 ⟨hv, hc.1⟩
    have hcv := center_of_mem hs
    have h0 : (0 : ℝ) ≤ A.mass x v := Nat.cast_nonneg _
    refine firstIn_eq_of (mem_candidates.2 ⟨hs, by rw [hcv]; linarith, by rw [hcv]; linarith,
      by linarith⟩) fun s hs' => ?_
    obtain ⟨hs', h1, -, -⟩ := mem_candidates.1 hs'
    by_contra hlt
    exact absurd h1 (not_le.2 (center_lt_of_lt hv hs' (not_le.1 hlt)))
  · simp only [hc, ↓reduceIte]
    refine firstIn_eq_none_iff.2 (eq_empty_iff_forall_notMem.2 fun s hs' => ?_)
    obtain ⟨hs, h1, h2, h3⟩ := mem_candidates.1 hs'
    rcases lt_trichotomy s v with hsv | rfl | hvs
    · exact absurd h1 (not_le.2 (center_lt_of_lt hv hs hsv))
    · exact hc ⟨(mem_starts.1 hs).2, by rw [center_of_mem hs] at h2; linarith⟩
    · have hvh : v < A.hi := hvs.trans (mem_starts.1 hs).2
      have h4 := nextB_lt_center hs hvs
      have h5 := mass_eq_nextB_sub hv hvh
      have h6 : (1 : ℝ) ≤ A.mass x v := by exact_mod_cast mass_pos (x := x) hvh
      have h7 : 2 * θ ≤ A.mass x v := by
        by_contra h8
        exact hc ⟨hvh, not_le.1 h8⟩
      have : (A.nextB x v : ℝ) ≥ v + θ := by
        rcases le_or_gt 0 θ with hθ | hθ <;> linarith
      linarith

/-- **The left step** reports the atom ending at the boundary `v` exactly when
its mass is at most `2θ`. -/
theorem stepL_eq (hv : v ∈ A.bd x) :
    A.stepL x θ v = if A.lo < v ∧ ((v - A.prevB x v : ℕ) : ℝ) ≤ 2 * θ then
      some (A.locate x (A.prevB x v)) else none := by
  by_cases hc : A.lo < v ∧ ((v - A.prevB x v : ℕ) : ℝ) ≤ 2 * θ
  · simp only [hc, and_self, ↓reduceIte]
    have hw := prevB_mem (A := A) (x := x) (b := v)
    have hwv := prevB_lt (x := x) hc.1
    have hws : A.prevB x v ∈ A.starts x := mem_starts.2 ⟨hw, hwv.trans_le (le_hi_of_mem hv)⟩
    have hnext := nextB_prevB hv hc.1
    have hm : A.mass x (A.prevB x v) = v - A.prevB x v := by
      rw [mass_of_mem hw]; exact congrArg (· - A.prevB x v) hnext
    have hcw := center_of_mem hws
    rw [hm, Nat.cast_sub hwv.le] at hcw
    have h2 := hc.2
    rw [Nat.cast_sub hwv.le] at h2
    refine lastIn_eq_of (mem_candidates.2 ⟨hws, ?_, ?_, ?_⟩) fun s hs' => ?_
    · rw [hcw]; linarith
    · rw [hcw]
      have : (A.prevB x v : ℝ) < v := by exact_mod_cast hwv
      linarith
    · rw [hm, Nat.cast_sub hwv.le]; linarith
    · obtain ⟨hs, -, h3, -⟩ := mem_candidates.1 hs'
      by_contra hlt
      have hlt := not_le.1 hlt
      rcases lt_or_ge s v with hsv | hvs
      · exact not_mem_between_prev (mem_starts.1 hs).1 hlt hsv
      · have := start_lt_center hs
        have : (v : ℝ) ≤ s := by exact_mod_cast hvs
        linarith
  · simp only [hc, ↓reduceIte]
    refine lastIn_eq_none_iff.2 (eq_empty_iff_forall_notMem.2 fun s hs' => ?_)
    obtain ⟨hs, h1, h2, h3⟩ := mem_candidates.1 hs'
    have hsb := (mem_starts.1 hs).1
    rcases lt_or_ge s v with hsv | hvs
    · have hlo : A.lo < v := (lo_le_of_mem hsb).trans_lt hsv
      have hws := le_prevB hsb hsv
      have hm2 : 2 * θ < ((v - A.prevB x v : ℕ) : ℝ) := by
        by_contra h8
        exact hc ⟨hlo, not_lt.1 h8⟩
      have hwv := prevB_lt (x := x) hlo
      rw [Nat.cast_sub hwv.le] at hm2
      rcases hws.lt_or_eq with hws | hws
      · -- an atom further left: its center is left of `prevB v`
        have := center_lt_of_lt (prevB_mem (b := v)) hs hws
        have h0 : (1 : ℝ) ≤ (v : ℝ) - A.prevB x v := by
          have : A.prevB x v + 1 ≤ v := hwv
          have : ((A.prevB x v + 1 : ℕ) : ℝ) ≤ v := by exact_mod_cast this
          push_cast at this
          linarith
        rcases le_or_gt 0 θ with hθ | hθ <;> linarith
      · -- the atom ending at `v`: too heavy for its center to be in the window
        subst hws
        have hws' : A.prevB x v ∈ A.starts x := hs
        have hcw := center_of_mem hws'
        have hm : A.mass x (A.prevB x v) = v - A.prevB x v := by
          rw [mass_of_mem hsb]; exact congrArg (· - A.prevB x v) (nextB_prevB hv hlo)
        rw [hm, Nat.cast_sub hwv.le] at hcw
        linarith
    · have := start_lt_center hs
      have : (v : ℝ) ≤ s := by exact_mod_cast hvs
      linarith

/-! ## Walks -/

variable (A) in
/-- At most `n` capped right steps, each from the right end of the previous atom. -/
noncomputable def walkR (x : X) (θ : ℝ) : ℕ → ℕ → List (ℕ × ℕ × P)
  | 0, _ => []
  | n + 1, v =>
    match A.stepR x θ v with
    | none => []
    | some w => w :: walkR x θ n w.2.1

variable (A) in
/-- At most `n` capped left steps, each from the left end of the previous atom. -/
noncomputable def walkL (x : X) (θ : ℝ) : ℕ → ℕ → List (ℕ × ℕ × P)
  | 0, _ => []
  | n + 1, v =>
    match A.stepL x θ v with
    | none => []
    | some w => w :: walkL x θ n w.1

theorem walkR_succ (n : ℕ) (hv : v ∈ A.bd x) :
    A.walkR x θ (n + 1) v = if v < A.hi ∧ (A.mass x v : ℝ) < 2 * θ then
      A.locate x v :: A.walkR x θ n (A.nextB x v) else [] := by
  rw [walkR, stepR_eq hv]
  split_ifs <;> rfl

theorem walkL_succ (n : ℕ) (hv : v ∈ A.bd x) :
    A.walkL x θ (n + 1) v = if A.lo < v ∧ ((v - A.prevB x v : ℕ) : ℝ) ≤ 2 * θ then
      A.locate x (A.prevB x v) :: A.walkL x θ n (A.prevB x v) else [] := by
  rw [walkL, stepL_eq hv]
  split_ifs with hc
  · have h1 : (A.locate x (A.prevB x v)).1 = A.prevB x v := start_of_mem prevB_mem
    simp only [h1]
  · rfl

theorem walkR_length_le (n : ℕ) (v : ℕ) : (A.walkR x θ n v).length ≤ n := by
  induction n generalizing v with
  | zero => simp [walkR]
  | succ n ih =>
    unfold walkR
    split
    · simp
    · simpa using ih _

theorem walkL_length_le (n : ℕ) (v : ℕ) : (A.walkL x θ n v).length ≤ n := by
  induction n generalizing v with
  | zero => simp [walkL]
  | succ n ih =>
    unfold walkL
    split
    · simp
    · simpa using ih _

/-- **The atoms of a right walk** are the successive atoms from `v`, each of
mass below `2θ`. -/
theorem walkR_get (n : ℕ) (hv : v ∈ A.bd x) (k : ℕ) (hk : k < (A.walkR x θ n v).length) :
    (A.walkR x θ n v)[k] = A.locate x ((A.nextB x)^[k] v) ∧ (A.nextB x)^[k] v < A.hi ∧
      (A.mass x ((A.nextB x)^[k] v) : ℝ) < 2 * θ := by
  induction n generalizing v k with
  | zero => simp [walkR] at hk
  | succ n ih =>
    have e := walkR_succ (A := A) (x := x) (θ := θ) n hv
    by_cases hc : v < A.hi ∧ (A.mass x v : ℝ) < 2 * θ
    · simp only [hc, and_self, ↓reduceIte] at e
      simp only [e] at hk ⊢
      cases k with
      | zero => exact ⟨rfl, hc.1, hc.2⟩
      | succ k =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
        simp only [List.getElem_cons_succ, Function.iterate_succ_apply]
        exact ih nextB_mem k hk
    · simp only [hc, ↓reduceIte] at e
      simp [e] at hk

/-- **A right walk stops early** only where a further step is refused: at the
host end or at an atom of mass at least `2θ`. -/
theorem walkR_stop (n : ℕ) (hv : v ∈ A.bd x) (hlen : (A.walkR x θ n v).length < n) :
    ¬ ((A.nextB x)^[(A.walkR x θ n v).length] v < A.hi ∧
      (A.mass x ((A.nextB x)^[(A.walkR x θ n v).length] v) : ℝ) < 2 * θ) := by
  induction n generalizing v with
  | zero => simp at hlen
  | succ n ih =>
    have e := walkR_succ (A := A) (x := x) (θ := θ) n hv
    by_cases hc : v < A.hi ∧ (A.mass x v : ℝ) < 2 * θ
    · simp only [hc, and_self, ↓reduceIte] at e
      simp only [e, List.length_cons, Function.iterate_succ_apply] at hlen ⊢
      exact ih nextB_mem (by omega)
    · simp only [hc, ↓reduceIte] at e
      simpa [e] using hc

/-- **The atoms of a left walk** are the successive atoms ending at `v`,
each of mass at most `2θ`. -/
theorem walkL_get (n : ℕ) (hv : v ∈ A.bd x) (k : ℕ) (hk : k < (A.walkL x θ n v).length) :
    (A.walkL x θ n v)[k] = A.locate x ((A.prevB x)^[k + 1] v) ∧ A.lo < (A.prevB x)^[k] v ∧
      (((A.prevB x)^[k] v - (A.prevB x)^[k + 1] v : ℕ) : ℝ) ≤ 2 * θ := by
  induction n generalizing v k with
  | zero => simp [walkL] at hk
  | succ n ih =>
    have e := walkL_succ (A := A) (x := x) (θ := θ) n hv
    by_cases hc : A.lo < v ∧ ((v - A.prevB x v : ℕ) : ℝ) ≤ 2 * θ
    · simp only [hc, and_self, ↓reduceIte] at e
      simp only [e] at hk ⊢
      cases k with
      | zero => exact ⟨rfl, hc.1, hc.2⟩
      | succ k =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
        simp only [List.getElem_cons_succ]
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        exact ih prevB_mem k hk
    · simp only [hc, ↓reduceIte] at e
      simp [e] at hk

/-- **A left walk stops early** only where a further step is refused. -/
theorem walkL_stop (n : ℕ) (hv : v ∈ A.bd x) (hlen : (A.walkL x θ n v).length < n) :
    ¬ (A.lo < (A.prevB x)^[(A.walkL x θ n v).length] v ∧
      (((A.prevB x)^[(A.walkL x θ n v).length] v -
        (A.prevB x)^[(A.walkL x θ n v).length + 1] v : ℕ) : ℝ) ≤ 2 * θ) := by
  induction n generalizing v with
  | zero => simp at hlen
  | succ n ih =>
    have e := walkL_succ (A := A) (x := x) (θ := θ) n hv
    by_cases hc : A.lo < v ∧ ((v - A.prevB x v : ℕ) : ℝ) ≤ 2 * θ
    · simp only [hc, and_self, ↓reduceIte] at e
      simp only [e, List.length_cons] at hlen ⊢
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ih prevB_mem (by omega)
    · simp only [hc, ↓reduceIte] at e
      simpa [e] using hc

/-! ## Segments -/

/-- Walking right from the `m`-th left neighbour returns to the boundary, as
long as the intermediate left neighbours are above `lo`. -/
theorem nextB_iter_prevB_iter {s : ℕ} (hs : s ∈ A.bd x) :
    ∀ m j, j ≤ m → (∀ i < m, A.lo < (A.prevB x)^[i] s) →
      (A.nextB x)^[j] ((A.prevB x)^[m] s) = (A.prevB x)^[m - j] s := by
  intro m j hjm hlo
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hm : m - j = (m - (j + 1)) + 1 := by omega
    rw [hm, Function.iterate_succ_apply']
    exact nextB_prevB (prevB_iter_mem _ hs) (hlo _ (by omega))

variable (A) in
/-- **A certified segment**: consecutive genuine atoms starting at the
boundary `b₀`. -/
def Cert (x : X) (seg : List (ℕ × ℕ × P)) (b₀ : ℕ) : Prop :=
  b₀ ∈ A.bd x ∧ ∀ k (hk : k < seg.length),
    seg[k] = A.locate x ((A.nextB x)^[k] b₀) ∧ (A.nextB x)^[k] b₀ < A.hi

variable (A) in
/-- The atoms reached from the atom `a` by a left walk and a right walk of at
most `n` steps each, in order. -/
noncomputable def segment (x : X) (θ : ℝ) (n : ℕ) (a : ℕ × ℕ × P) : List (ℕ × ℕ × P) :=
  (A.walkL x θ n a.1).reverse ++ a :: A.walkR x θ n a.2.1

/-- **Segments are certified**: they start at the left end of the left walk. -/
theorem segment_cert {s : ℕ} (hs : s ∈ A.starts x) (n : ℕ) :
    A.Cert x (A.segment x θ n (A.locate x s))
      ((A.prevB x)^[(A.walkL x θ n s).length] s) := by
  obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
  set L := (A.walkL x θ n s).length with hL
  have h1 : (A.locate x s).1 = s := start_of_mem hsb
  have h2 : (A.locate x s).2.1 = A.nextB x s := rfl
  have hlo : ∀ i < L, A.lo < (A.prevB x)^[i] s := fun i hi =>
    (walkL_get (θ := θ) n hsb i (by omega)).2.1
  have hback : (A.nextB x)^[L] ((A.prevB x)^[L] s) = s := by
    rw [nextB_iter_prevB_iter hsb L L le_rfl hlo, Nat.sub_self]
    rfl
  refine ⟨prevB_iter_mem _ hsb, fun k hk => ?_⟩
  simp only [segment, h1, h2, List.length_append, List.length_reverse, List.length_cons] at hk ⊢
  rcases lt_trichotomy k L with hkL | hkL | hkL
  · rw [List.getElem_append_left (by simpa using hkL), List.getElem_reverse]
    have hidx : (A.walkL x θ n s).length - 1 - k < (A.walkL x θ n s).length := by omega
    obtain ⟨e1, e2, -⟩ := walkL_get (θ := θ) n hsb _ hidx
    rw [e1, nextB_iter_prevB_iter hsb L k hkL.le hlo]
    have hidx' : (A.walkL x θ n s).length - 1 - k + 1 = L - k := by omega
    rw [hidx']
    refine ⟨rfl, ?_⟩
    have := hlo (L - k - 1) (by omega)
    have hpos : L - k = (L - k - 1) + 1 := by omega
    rw [hpos, Function.iterate_succ_apply']
    exact (prevB_lt this).trans_le (le_hi_of_mem (prevB_iter_mem _ hsb))
  · subst hkL
    have hlen : (A.walkL x θ n s).reverse.length ≤ L := by
      simp only [List.length_reverse]; omega
    rw [List.getElem_append_right hlen]
    have hidx : L - (A.walkL x θ n s).reverse.length = 0 := by
      simp only [List.length_reverse]; omega
    simp only [hidx, List.getElem_cons_zero, hback]
    exact ⟨trivial, hsh⟩
  · have hlen : (A.walkL x θ n s).reverse.length ≤ k := by
      simp only [List.length_reverse]; omega
    rw [List.getElem_append_right hlen]
    have hidx : k - (A.walkL x θ n s).reverse.length = (k - L - 1) + 1 := by
      simp only [List.length_reverse]; omega
    simp only [hidx, List.getElem_cons_succ]
    have hidx : k - L - 1 < (A.walkR x θ n (A.nextB x s)).length := by omega
    obtain ⟨e1, e2, -⟩ := walkR_get (θ := θ) n nextB_mem _ hidx
    have hiter : (A.nextB x)^[k] ((A.prevB x)^[L] s) =
        (A.nextB x)^[k - L - 1] (A.nextB x s) := by
      have : k = (k - L - 1) + 1 + L := by omega
      rw [this, Function.iterate_add_apply, hback, Function.iterate_succ_apply]
      congr 1
      omega
    rw [hiter]
    exact ⟨e1, e2⟩

/-! ## Profiles of walks -/

section Profiles

variable {I S : Type} [Fintype I] [DecidableEq S]

variable [Fintype X] [DecidableEq P]

/-- **A right walk** of `n` capped steps at scale `θ` has the constant profile
`n · κ √θ`, on any promise. -/
theorem hasProfile_walkR {read : X → I → S} {κ θ : ℝ} (h : A.HasScanner read κ) (hκ : 0 ≤ κ)
    (hθ : 0 < θ) (n : ℕ) {Y : Type} [Fintype Y] (e : Y → X) (v : ℕ) :
    HasProfile (fun y => read (e y)) (fun y => A.walkR (e y) θ n v)
      (fun _ => n * (κ * Real.sqrt θ)) := by
  classical
  induction n generalizing Y v with
  | zero =>
    simpa [walkR] using HasProfile.const (fun y => read (e y)) (fun _ => ([] : List (ℕ × ℕ × P)))
      fun _ _ => rfl
  | succ n ih =>
    have hstep : HasProfile (fun y => read (e y)) (fun y => A.stepR (e y) θ v)
        (fun _ => κ * Real.sqrt θ) := (h θ v (v + θ) hθ (by simp)).1.comap e
    let g : Y → List (ℕ × ℕ × P) := fun y =>
      match A.stepR (e y) θ v with
      | none => []
      | some w => A.walkR (e y) θ n w.2.1
    have hpair := hstep.seq (g := g) (d := fun _ => n * (κ * Real.sqrt θ)) fun o => by
      rcases o with _ | w
      · refine (HasProfile.const _ _ fun z₁ z₂ => ?_).mono fun _ => by positivity
        simp only [g, z₁.2, z₂.2]
      · have hg : (fun z : {y // A.stepR (e y) θ v = some w} => g z.1) =
            fun z => A.walkR (e z.1) θ n w.2.1 := by
          funext z
          simp only [g, z.2]
        rw [hg]
        exact ih (fun z : {y // A.stepR (e y) θ v = some w} => e z.1) w.2.1
    refine (hpair.ofKer fun y₁ y₂ => ?_).mono fun _ => by push_cast; linarith
    simp only [walkR]
    rcases h1 : A.stepR (e y₁) θ v with _ | w₁ <;> rcases h2 : A.stepR (e y₂) θ v with _ | w₂ <;>
      simp [g, h1, h2]

/-- **A left walk** of `n` capped steps at scale `θ` has the constant profile
`n · κ √θ`, on any promise. -/
theorem hasProfile_walkL {read : X → I → S} {κ θ : ℝ} (h : A.HasScanner read κ) (hκ : 0 ≤ κ)
    (hθ : 0 < θ) (n : ℕ) {Y : Type} [Fintype Y] (e : Y → X) (v : ℕ) :
    HasProfile (fun y => read (e y)) (fun y => A.walkL (e y) θ n v)
      (fun _ => n * (κ * Real.sqrt θ)) := by
  classical
  induction n generalizing Y v with
  | zero =>
    simpa [walkL] using HasProfile.const (fun y => read (e y)) (fun _ => ([] : List (ℕ × ℕ × P)))
      fun _ _ => rfl
  | succ n ih =>
    have hstep : HasProfile (fun y => read (e y)) (fun y => A.stepL (e y) θ v)
        (fun _ => κ * Real.sqrt θ) := (h θ (v - θ) v hθ (by simp)).2.comap e
    let g : Y → List (ℕ × ℕ × P) := fun y =>
      match A.stepL (e y) θ v with
      | none => []
      | some w => A.walkL (e y) θ n w.1
    have hpair := hstep.seq (g := g) (d := fun _ => n * (κ * Real.sqrt θ)) fun o => by
      rcases o with _ | w
      · refine (HasProfile.const _ _ fun z₁ z₂ => ?_).mono fun _ => by positivity
        simp only [g, z₁.2, z₂.2]
      · have hg : (fun z : {y // A.stepL (e y) θ v = some w} => g z.1) =
            fun z => A.walkL (e z.1) θ n w.1 := by
          funext z
          simp only [g, z.2]
        rw [hg]
        exact ih (fun z : {y // A.stepL (e y) θ v = some w} => e z.1) w.1
    refine (hpair.ofKer fun y₁ y₂ => ?_).mono fun _ => by push_cast; linarith
    simp only [walkL]
    rcases h1 : A.stepL (e y₁) θ v with _ | w₁ <;> rcases h2 : A.stepL (e y₂) θ v with _ | w₂ <;>
      simp [g, h1, h2]

end Profiles

end MonoidProduct.HiddenAtoms.Partition
