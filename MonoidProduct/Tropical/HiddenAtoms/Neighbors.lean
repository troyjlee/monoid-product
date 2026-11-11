import MonoidProduct.Tropical.HiddenAtoms.Interface

set_option linter.style.header false

/-!
# Neighbouring atoms and inflated coordinates

Semantics for `mass:inflation` of `square-root-products-and-optimization.tex`.
Atom ordinals are never used: the neighbours of an atom are reached by the
boundary maps

* `nextB x b`: the first boundary above `b` (the host end `hi` at or beyond it),
* `prevB x b`: the last boundary below `b` (the host end `lo` at or before it),

so the `k`-th neighbour on either side is an iterate, and iterating past a host
end stays there.  This is the manuscript's global endpoint padding
`x_t = lo` for `t ≤ 0` and `x_t = hi` for `t ≥ m`.

* `inflY x h b = ∑_{k=1}^h prevB^[k] b + b + ∑_{k=1}^h nextB^[k] b`, the inflated
  coordinate `y_i = ∑_{s=-h}^h x_{i+s}` of a boundary.  It is strictly increasing
  on boundaries (`inflY_lt`), lies between `(2h+1) · prevB^[h] b` and
  `(2h+1) · nextB^[h] b` (`inflY_bounds`), and the inflated mass of the atom
  starting at `s` is exactly the span of its `h`-neighbourhood,
  `inflY (nextB s) - inflY s = nextB^[h+1] s - prevB^[h] s` (`inflMass_eq`).
  In particular it is at least the atom's own mass and at least the mass of
  each neighbour within distance `h`, and the inflated host has mass at most
  `(2h+1)` times the base host (`inflY_hi_sub_lo_le`).
* `nbrAtom x h b r`: the base atom at offset `r - h` from the atom starting at
  `b`, as its `locate` triple, or the known sentinel `none` beyond the host.
* `inflate A h G u v`: the inflated partition.  Its host `[u, v)` is the pair of
  inflated host ends, which depends on the input; it is therefore defined on
  the promise `RootFiber A h u v` of inputs with these ends (the root context,
  prepared once).  Its atoms are `[inflY s, inflY (nextB s))` for the base atom
  starting at `s`, with payload `G (window of s)` (`inflate_locate`).
-/

namespace MonoidProduct.HiddenAtoms.Partition

open Finset

variable {X P : Type} (A : Partition X P)

/-! ## Next and previous boundaries -/

/-- The first boundary above `b`; the host end `hi` at or beyond it. -/
def nextB (x : X) (b : ℕ) : ℕ := A.stop x b

/-- The last boundary below `b`; the host end `lo` at or before it. -/
def prevB (x : X) (b : ℕ) : ℕ := if A.lo < b then A.start x (b - 1) else A.lo

variable {A} {x : X} {b c : ℕ}

theorem stop_of_hi_le (hb : A.hi ≤ b) : A.stop x b = A.hi := by
  refine le_antisymm stop_le_hi (le_min' _ _ _ fun e he => ?_)
  rcases mem_insert.1 he with rfl | he
  · exact le_rfl
  · exact absurd (le_hi_of_mem (mem_filter.1 he).1) (not_le.2 (hb.trans_lt (mem_filter.1 he).2))

theorem nextB_mem : A.nextB x b ∈ A.bd x := by
  rcases lt_or_ge b A.hi with hb | hb
  · exact (stop_mem hb).1
  · rw [nextB, stop_of_hi_le hb]
    exact A.hi_mem x

theorem nextB_le_hi : A.nextB x b ≤ A.hi := stop_le_hi

theorem lt_nextB (hb : b < A.hi) : b < A.nextB x b := lt_stop hb

theorem nextB_of_hi_le (hb : A.hi ≤ b) : A.nextB x b = A.hi := stop_of_hi_le hb

theorem nextB_le {e : ℕ} (he : e ∈ A.bd x) (hbe : b < e) : A.nextB x b ≤ e := stop_le he hbe

theorem nextB_mono : Monotone (A.nextB x) := by
  intro b c hbc
  change A.stop x b ≤ (insert A.hi ((A.bd x).filter (c < ·))).min' (insert_nonempty _ _)
  refine Finset.le_min' _ _ _ fun e he => ?_
  rcases mem_insert.1 he with rfl | he
  · exact nextB_le_hi
  · exact nextB_le (mem_filter.1 he).1 (hbc.trans_lt (mem_filter.1 he).2)

theorem le_nextB : b ≤ A.nextB x b ∨ A.hi ≤ b := by
  rcases lt_or_ge b A.hi with hb | hb
  · exact Or.inl (lt_nextB hb).le
  · exact Or.inr hb

theorem prevB_mem : A.prevB x b ∈ A.bd x := by
  unfold prevB
  split_ifs with hb
  · exact start_mem (by omega)
  · exact A.lo_mem x

theorem lo_le_prevB : A.lo ≤ A.prevB x b := lo_le_of_mem prevB_mem

theorem prevB_of_le_lo (hb : b ≤ A.lo) : A.prevB x b = A.lo := by
  simp [prevB, not_lt.2 hb]

theorem prevB_lt (hb : A.lo < b) : A.prevB x b < b := by
  simp only [prevB, hb, ↓reduceIte]
  exact start_le_self.trans_lt (by omega)

theorem prevB_le_self (hb : A.lo ≤ b) : A.prevB x b ≤ b := by
  rcases hb.lt_or_eq with hb | rfl
  · exact (prevB_lt hb).le
  · rw [prevB_of_le_lo le_rfl]

theorem le_prevB {e : ℕ} (he : e ∈ A.bd x) (heb : e < b) : e ≤ A.prevB x b := by
  have hlo : A.lo < b := (lo_le_of_mem he).trans_lt heb
  simp only [prevB, hlo, ↓reduceIte]
  exact le_start he (by omega)

theorem prevB_mono : Monotone (A.prevB x) := by
  intro b c hbc
  by_cases hb : A.lo < b
  · exact le_prevB prevB_mem ((prevB_lt hb).trans_le hbc)
  · rw [prevB_of_le_lo (not_lt.1 hb)]
    exact lo_le_prevB

/-- Stepping back from the next boundary returns to a boundary below `hi`. -/
theorem prevB_nextB (hb : b ∈ A.bd x) (hbh : b < A.hi) : A.prevB x (A.nextB x b) = b := by
  have h1 := lt_nextB (x := x) hbh
  have hlo : A.lo < A.nextB x b := (lo_le_of_mem hb).trans_lt h1
  simp only [prevB, hlo, ↓reduceIte]
  have := start_eq_start (A := A) (x := x) (p := b) (q := A.nextB x b - 1) (lo_le_of_mem hb)
    (by rw [start_of_mem hb]; omega) (by change _ < A.nextB x b; omega)
  rw [this, start_of_mem hb]

/-- Stepping forward from the previous boundary returns to a boundary above `lo`. -/
theorem nextB_prevB (hb : b ∈ A.bd x) (hbl : A.lo < b) : A.nextB x (A.prevB x b) = b := by
  have hlt := prevB_lt (x := x) hbl
  refine le_antisymm (nextB_le hb hlt) ?_
  by_contra hcon
  have hc := not_le.1 hcon
  have hh : A.prevB x b < A.hi := hlt.trans_le (le_hi_of_mem hb)
  have := le_prevB (x := x) (nextB_mem (b := A.prevB x b)) hc
  exact absurd (lt_nextB hh) (not_lt.2 this)

/-- No boundary lies strictly between `b` and `nextB b`. -/
theorem not_mem_between_next {e : ℕ} (he : e ∈ A.bd x) (h1 : b < e) (h2 : e < A.nextB x b) :
    False := absurd (nextB_le he h1) (not_le.2 h2)

/-- No boundary lies strictly between `prevB b` and `b`. -/
theorem not_mem_between_prev {e : ℕ} (he : e ∈ A.bd x) (h1 : A.prevB x b < e) (h2 : e < b) :
    False := absurd (le_prevB he h2) (not_le.2 h1)

/-! ## Iterates -/

theorem nextB_iter_mem (k : ℕ) (hb : b ∈ A.bd x) : (A.nextB x)^[k] b ∈ A.bd x := by
  cases k with
  | zero => exact hb
  | succ k => rw [Function.iterate_succ_apply']; exact nextB_mem

theorem prevB_iter_mem (k : ℕ) (hb : b ∈ A.bd x) : (A.prevB x)^[k] b ∈ A.bd x := by
  cases k with
  | zero => exact hb
  | succ k => rw [Function.iterate_succ_apply']; exact prevB_mem

/-- The neighbours to the right move away (or stay at `hi`). -/
theorem nextB_iter_le_succ (k : ℕ) (hb : b ∈ A.bd x) :
    (A.nextB x)^[k] b ≤ (A.nextB x)^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  rcases le_nextB (A := A) (x := x) (b := (A.nextB x)^[k] b) with h | h
  · exact h
  · rw [nextB_of_hi_le h]
    exact le_hi_of_mem (nextB_iter_mem k hb)

theorem prevB_iter_succ_le (k : ℕ) (hb : b ∈ A.bd x) :
    (A.prevB x)^[k + 1] b ≤ (A.prevB x)^[k] b := by
  rw [Function.iterate_succ_apply']
  exact prevB_le_self (lo_le_of_mem (prevB_iter_mem k hb))

theorem nextB_iter_mono_k {j k : ℕ} (hjk : j ≤ k) (hb : b ∈ A.bd x) :
    (A.nextB x)^[j] b ≤ (A.nextB x)^[k] b := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (nextB_iter_le_succ _ hb)

theorem prevB_iter_anti_k {j k : ℕ} (hjk : j ≤ k) (hb : b ∈ A.bd x) :
    (A.prevB x)^[k] b ≤ (A.prevB x)^[j] b := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact (prevB_iter_succ_le _ hb).trans ih

theorem prevB_iter_le_self (k : ℕ) (hb : b ∈ A.bd x) : (A.prevB x)^[k] b ≤ b :=
  prevB_iter_anti_k (Nat.zero_le k) hb

theorem self_le_nextB_iter (k : ℕ) (hb : b ∈ A.bd x) : b ≤ (A.nextB x)^[k] b :=
  nextB_iter_mono_k (Nat.zero_le k) hb

theorem nextB_iter_le_hi (k : ℕ) (hb : b ∈ A.bd x) : (A.nextB x)^[k] b ≤ A.hi :=
  le_hi_of_mem (nextB_iter_mem k hb)

theorem lo_le_prevB_iter (k : ℕ) (hb : b ∈ A.bd x) : A.lo ≤ (A.prevB x)^[k] b :=
  lo_le_of_mem (prevB_iter_mem k hb)

/-- One step back from the `(k+1)`-th right neighbour of a boundary below `hi`
is the `k`-th right neighbour of its successor. -/
theorem nextB_iter_succ (k : ℕ) : (A.nextB x)^[k + 1] b = (A.nextB x)^[k] (A.nextB x b) :=
  Function.iterate_succ_apply _ _ _

/-- The left neighbours of the next boundary are shifted by one. -/
theorem prevB_iter_nextB (k : ℕ) (hb : b ∈ A.bd x) (hbh : b < A.hi) :
    (A.prevB x)^[k + 1] (A.nextB x b) = (A.prevB x)^[k] b := by
  rw [Function.iterate_succ_apply, prevB_nextB hb hbh]

/-! ## Inflated coordinates -/

/-- **The inflated coordinate** `y = ∑_{s=-h}^{h} x_{i+s}` of a boundary, with
global endpoint padding. -/
def inflY (x : X) (h b : ℕ) : ℕ :=
  (∑ k ∈ range h, (A.prevB x)^[k + 1] b) + b + ∑ k ∈ range h, (A.nextB x)^[k + 1] b

variable (h : ℕ)

theorem inflY_mono : Monotone (A.inflY x h) := by
  intro b c hbc
  unfold inflY
  have hp : ∀ k, (A.prevB x)^[k] b ≤ (A.prevB x)^[k] c := fun k => prevB_mono.iterate k hbc
  have hn : ∀ k, (A.nextB x)^[k] b ≤ (A.nextB x)^[k] c := fun k => nextB_mono.iterate k hbc
  gcongr with k _ k _
  · exact hp _
  · exact hn _

/-- The inflated coordinate is strictly increasing. -/
theorem inflY_lt (hbc : b < c) : A.inflY x h b < A.inflY x h c := by
  unfold inflY
  have hp : ∀ k, (A.prevB x)^[k] b ≤ (A.prevB x)^[k] c := fun k => prevB_mono.iterate k hbc.le
  have hn : ∀ k, (A.nextB x)^[k] b ≤ (A.nextB x)^[k] c := fun k => nextB_mono.iterate k hbc.le
  have h1 : ∑ k ∈ range h, (A.prevB x)^[k + 1] b ≤ ∑ k ∈ range h, (A.prevB x)^[k + 1] c :=
    sum_le_sum fun k _ => hp _
  have h2 : ∑ k ∈ range h, (A.nextB x)^[k + 1] b ≤ ∑ k ∈ range h, (A.nextB x)^[k + 1] c :=
    sum_le_sum fun k _ => hn _
  omega

theorem inflY_injective : Function.Injective (A.inflY x h) := by
  intro b c hbc
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd hbc (inflY_lt h hlt).ne
  · exact absurd hbc (inflY_lt h hlt).ne'

/-- **Bounds by the outermost neighbours**:
`(2h+1) · prevB^[h] b ≤ inflY b ≤ (2h+1) · nextB^[h] b`. -/
theorem inflY_bounds (hb : b ∈ A.bd x) :
    (2 * h + 1) * (A.prevB x)^[h] b ≤ A.inflY x h b ∧
      A.inflY x h b ≤ (2 * h + 1) * (A.nextB x)^[h] b := by
  unfold inflY
  have hp : ∀ k ∈ range h, (A.prevB x)^[h] b ≤ (A.prevB x)^[k + 1] b := fun k hk =>
    prevB_iter_anti_k (Nat.succ_le_of_lt (mem_range.1 hk)) hb
  have hn : ∀ k ∈ range h, (A.nextB x)^[k + 1] b ≤ (A.nextB x)^[h] b := fun k hk =>
    nextB_iter_mono_k (Nat.succ_le_of_lt (mem_range.1 hk)) hb
  have h1 := card_nsmul_le_sum (range h) _ _ hp
  have h2 := sum_le_card_nsmul (range h) _ _ hn
  simp only [card_range, smul_eq_mul] at h1 h2
  have hp' : ∀ k ∈ range h, (A.prevB x)^[k + 1] b ≤ b := fun k _ => prevB_iter_le_self _ hb
  have hn' : ∀ k ∈ range h, b ≤ (A.nextB x)^[k + 1] b := fun k _ => self_le_nextB_iter _ hb
  have h1' := sum_le_card_nsmul (range h) _ _ hp'
  have h2' := card_nsmul_le_sum (range h) _ _ hn'
  simp only [card_range, smul_eq_mul] at h1' h2'
  have h3 := Nat.mul_le_mul_left h (prevB_iter_le_self h hb)
  have h4 := Nat.mul_le_mul_left h (self_le_nextB_iter h hb)
  have h5 := prevB_iter_le_self h hb
  have h6 := self_le_nextB_iter h hb
  constructor
  · rw [add_mul, one_mul, two_mul, add_mul]
    omega
  · rw [add_mul, one_mul, two_mul, add_mul]
    omega

/-- **The inflated mass is the span of the neighbourhood**: for the atom starting
at `s`, `inflY (nextB s) - inflY s = nextB^[h+1] s - prevB^[h] s`. -/
theorem inflMass_eq (hs : s ∈ A.bd x) (hsh : s < A.hi) :
    A.inflY x h (A.nextB x s) = A.inflY x h s + ((A.nextB x)^[h + 1] s - (A.prevB x)^[h] s) := by
  have hle : (A.prevB x)^[h] s ≤ (A.nextB x)^[h + 1] s :=
    (prevB_iter_le_self h hs).trans (self_le_nextB_iter (h + 1) hs)
  unfold inflY
  induction h with
  | zero =>
    simp only [range_zero, sum_empty, zero_add, add_zero, Function.iterate_zero, id,
      Function.iterate_one]
    have := lt_nextB (x := x) hsh
    omega
  | succ h ih =>
    have hle' : (A.prevB x)^[h] s ≤ (A.nextB x)^[h + 1] s :=
      (prevB_iter_le_self h hs).trans (self_le_nextB_iter (h + 1) hs)
    have ih := ih hle'
    rw [sum_range_succ, sum_range_succ (fun k => (A.nextB x)^[k + 1] (A.nextB x s)),
      sum_range_succ (fun k => (A.prevB x)^[k + 1] s),
      sum_range_succ (fun k => (A.nextB x)^[k + 1] s)]
    rw [prevB_iter_nextB h hs hsh, ← nextB_iter_succ (h + 1)]
    have a1 := prevB_iter_succ_le h hs
    have a2 := nextB_iter_le_succ (h + 1) hs
    omega

theorem prevB_iter_lo (k : ℕ) : (A.prevB x)^[k] A.lo = A.lo := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, prevB_of_le_lo le_rfl]

theorem nextB_iter_hi (k : ℕ) : (A.nextB x)^[k] A.hi = A.hi := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, nextB_of_hi_le le_rfl]

/-- Inflation does not shrink distances between boundaries. -/
theorem sub_le_inflY_sub (hbc : b ≤ c) : c - b ≤ A.inflY x h c - A.inflY x h b := by
  unfold inflY
  have hp : ∀ k, (A.prevB x)^[k] b ≤ (A.prevB x)^[k] c := fun k => prevB_mono.iterate k hbc
  have hn : ∀ k, (A.nextB x)^[k] b ≤ (A.nextB x)^[k] c := fun k => nextB_mono.iterate k hbc
  have h1 : ∑ k ∈ range h, (A.prevB x)^[k + 1] b ≤ ∑ k ∈ range h, (A.prevB x)^[k + 1] c :=
    sum_le_sum fun k _ => hp _
  have h2 : ∑ k ∈ range h, (A.nextB x)^[k + 1] b ≤ ∑ k ∈ range h, (A.nextB x)^[k + 1] c :=
    sum_le_sum fun k _ => hn _
  omega

/-- **The inflated host has mass between `L` and `(2h+1) L`.** -/
theorem inflY_host_bounds :
    A.hi - A.lo ≤ A.inflY x h A.hi - A.inflY x h A.lo ∧
      A.inflY x h A.hi ≤ A.inflY x h A.lo + (2 * h + 1) * (A.hi - A.lo) := by
  refine ⟨sub_le_inflY_sub h A.lo_le_hi, ?_⟩
  have h1 := (inflY_bounds (x := x) h (A.lo_mem x)).1
  have h2 := (inflY_bounds (x := x) h (A.hi_mem x)).2
  rw [prevB_iter_lo] at h1
  rw [nextB_iter_hi] at h2
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left (2 * h + 1) A.lo_le_hi
  omega

/-! ## The neighbourhood window -/

variable (A) in
/-- **The base atom at offset `r - h`** from the atom starting at `b`, as its
`locate` triple; `none` (the known sentinel) when that offset lies beyond the
host. -/
def nbrAtom (x : X) (h b : ℕ) (r : Fin (2 * h + 1)) : Option (ℕ × ℕ × P) :=
  if (r : ℕ) < h then
    (if (A.prevB x)^[h - r] b < (A.prevB x)^[h - r - 1] b then
      some (A.locate x ((A.prevB x)^[h - r] b)) else none)
  else
    (if (A.nextB x)^[r - h] b < A.hi then some (A.locate x ((A.nextB x)^[r - h] b)) else none)

/-! ## The inflated partition -/

variable (A) in
/-- The root context: the two inflated host ends. -/
def rootCtx (x : X) : ℕ × ℕ := (A.inflY x h A.lo, A.inflY x h A.hi)

variable (A) in
/-- The inputs with a given root context. -/
abbrev RootFiber (u v : ℕ) := {x : X // A.rootCtx h x = (u, v)}

variable (A) in
/-- The base boundary whose inflated coordinate is `y`. -/
def preY (x : X) (y : ℕ) : ℕ := ((A.bd x).filter fun b => A.inflY x h b = y).sup id

theorem preY_inflY (hb : b ∈ A.bd x) : A.preY h x (A.inflY x h b) = b := by
  have : (A.bd x).filter (fun e => A.inflY x h e = A.inflY x h b) = {b} := by
    ext e
    simp only [mem_filter, mem_singleton]
    exact ⟨fun he => inflY_injective h he.2, fun he => by subst he; exact ⟨hb, rfl⟩⟩
  rw [preY, this, sup_singleton, id]

variable (A) in
/-- **The inflated partition** on the inputs with root context `(u, v)`: the
atom `[inflY s, inflY (nextB s))` for each base atom `[s, nextB s)`, whose
payload is `G` of the base atoms at offsets `-h, …, h` (with sentinels). -/
def inflate {Q : Type} (G : (Fin (2 * h + 1) → Option (ℕ × ℕ × P)) → Q) (u v : ℕ)
    (huv : u ≤ v) : Partition (A.RootFiber h u v) Q where
  lo := u
  hi := v
  lo_le_hi := huv
  bd z := (A.bd z.1).image (A.inflY z.1 h)
  lo_mem z := mem_image.2 ⟨A.lo, A.lo_mem _, (Prod.mk.inj z.2).1⟩
  hi_mem z := mem_image.2 ⟨A.hi, A.hi_mem _, (Prod.mk.inj z.2).2⟩
  bd_subset z t ht := by
    obtain ⟨e, he, rfl⟩ := mem_image.1 ht
    have h1 := (Prod.mk.inj z.2).1
    have h2 := (Prod.mk.inj z.2).2
    have h3 := inflY_mono (A := A) (x := z.1) h (lo_le_of_mem he)
    have h4 := inflY_mono (A := A) (x := z.1) h (le_hi_of_mem he)
    exact mem_Icc.2 ⟨by omega, by omega⟩
  pay z y := G (A.nbrAtom z.1 h (A.preY h z.1 y))

section Inflate

variable {h}

variable {Q : Type} {G : (Fin (2 * h + 1) → Option (ℕ × ℕ × P)) → Q} {u v : ℕ} {huv : u ≤ v}
  {z : A.RootFiber h u v}

theorem inflate_lo_eq : A.inflY z.1 h A.lo = u := (Prod.mk.inj z.2).1

theorem inflate_hi_eq : A.inflY z.1 h A.hi = v := (Prod.mk.inj z.2).2

theorem mem_inflate_bd {y : ℕ} :
    y ∈ (A.inflate h G u v huv).bd z ↔ ∃ e ∈ A.bd z.1, A.inflY z.1 h e = y := by
  change y ∈ (A.bd z.1).image _ ↔ _
  rw [mem_image]

/-- **The inflated atom containing a tick** comes from the base atom whose
inflated span contains it. -/
theorem inflate_locate {s q : ℕ} (hs : s ∈ A.starts z.1) (h1 : A.inflY z.1 h s ≤ q)
    (h2 : q < A.inflY z.1 h (A.nextB z.1 s)) :
    (A.inflate h G u v huv).locate z q =
      (A.inflY z.1 h s, A.inflY z.1 h (A.nextB z.1 s), G (A.nbrAtom z.1 h s)) := by
  obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
  obtain ⟨hst, hsp⟩ := start_stop_eq_of (A := A.inflate h G u v huv) (x := z) (p := q)
    (mem_inflate_bd.2 ⟨s, hsb, rfl⟩) (mem_inflate_bd.2 ⟨_, nextB_mem, rfl⟩) h1 h2
    fun y hy hlt => by
      obtain ⟨e, he, rfl⟩ := mem_inflate_bd.1 hy
      have a1 : s < e := by
        by_contra hc
        exact absurd hlt.1 (not_lt.2 (inflY_mono h (not_lt.1 hc)))
      have a2 : e < A.nextB z.1 s := by
        by_contra hc
        exact absurd hlt.2 (not_lt.2 (inflY_mono h (not_lt.1 hc)))
      exact not_mem_between_next he a1 a2
  simp only [locate, hst, hsp]
  change (_, _, G (A.nbrAtom z.1 h (A.preY h z.1 (A.inflY z.1 h s)))) = _
  rw [preY_inflY h hsb]

/-- Every inflated tick lies in the inflated span of a base atom. -/
theorem exists_inflate_atom {q : ℕ} (hq : u ≤ q) (hq' : q < v) :
    ∃ s ∈ A.starts z.1, A.inflY z.1 h s ≤ q ∧ q < A.inflY z.1 h (A.nextB z.1 s) := by
  set F := (A.bd z.1).filter fun e => A.inflY z.1 h e ≤ q with hF
  have hne : F.Nonempty :=
    ⟨A.lo, mem_filter.2 ⟨A.lo_mem _, by rw [inflate_lo_eq]; exact hq⟩⟩
  have hsF := mem_filter.1 (max'_mem F hne)
  set s := F.max' hne
  have hsh : s < A.hi := by
    rcases (le_hi_of_mem hsF.1).lt_or_eq with h1 | h1
    · exact h1
    · have := hsF.2
      rw [h1, inflate_hi_eq] at this
      omega
  refine ⟨s, mem_starts.2 ⟨hsF.1, hsh⟩, hsF.2, ?_⟩
  by_contra hc
  have hmem : A.nextB z.1 s ∈ F := mem_filter.2 ⟨nextB_mem, not_lt.1 hc⟩
  exact absurd (le_max' F _ hmem) (not_le.2 (lt_nextB hsh))

theorem mem_inflate_starts {y : ℕ} :
    y ∈ (A.inflate h G u v huv).starts z ↔ ∃ s ∈ A.starts z.1, A.inflY z.1 h s = y := by
  rw [mem_starts, mem_inflate_bd]
  change (∃ e ∈ A.bd z.1, A.inflY z.1 h e = y) ∧ y < v ↔ _
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hlt⟩
    refine ⟨e, mem_starts.2 ⟨he, ?_⟩, rfl⟩
    by_contra hc
    have := inflY_mono (A := A) (x := z.1) h (not_lt.1 hc)
    rw [inflate_hi_eq] at this
    omega
  · rintro ⟨e, he, rfl⟩
    obtain ⟨heb, heh⟩ := mem_starts.1 he
    have := inflY_lt (A := A) (x := z.1) h heh
    rw [inflate_hi_eq] at this
    exact ⟨⟨e, heb, rfl⟩, this⟩

theorem inflate_stop_inflY {s : ℕ} (hs : s ∈ A.starts z.1) :
    (A.inflate h G u v huv).stop z (A.inflY z.1 h s) = A.inflY z.1 h (A.nextB z.1 s) := by
  have := inflate_locate (G := G) (huv := huv) (z := z) hs le_rfl
    (inflY_lt h (lt_nextB (mem_starts.1 hs).2))
  simp only [locate, Prod.mk.injEq] at this
  exact this.2.1

/-- The inflated mass of the atom starting at `inflY s` is the span of the
neighbourhood of `s`. -/
theorem inflate_mass {s : ℕ} (hs : s ∈ A.starts z.1) :
    (A.inflate h G u v huv).mass z (A.inflY z.1 h s) =
      (A.nextB z.1)^[h + 1] s - (A.prevB z.1)^[h] s := by
  obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
  rw [mass_of_mem (mem_inflate_bd.2 ⟨s, hsb, rfl⟩), inflate_stop_inflY hs,
    inflMass_eq h hsb hsh]
  omega

variable (A) in
/-- The base atom starting at `s` gives an inflated atom reported by a scan at
scale `R` of the window `[a, b)`. -/
def InflEligible (h : ℕ) (x : X) (R a b : ℝ) (s : ℕ) : Prop :=
  a ≤ ((A.inflY x h s : ℝ) + A.inflY x h (A.nextB x s)) / 2 ∧
    ((A.inflY x h s : ℝ) + A.inflY x h (A.nextB x s)) / 2 < b ∧
    (((A.nextB x)^[h + 1] s - (A.prevB x)^[h] s : ℕ) : ℝ) ≤ 2 * R

theorem inflate_eligible_iff {s : ℕ} (hs : s ∈ A.starts z.1) {R a b : ℝ} :
    (A.inflate h G u v huv).Eligible z R a b (A.inflY z.1 h s) ↔
      A.InflEligible h z.1 R a b s := by
  simp only [Eligible, center, inflate_stop_inflY hs, inflate_mass hs, InflEligible]

theorem mem_inflate_candidates {R a b : ℝ} {y : ℕ} :
    y ∈ (A.inflate h G u v huv).candidates z R a b ↔
      ∃ s ∈ A.starts z.1, A.InflEligible h z.1 R a b s ∧ A.inflY z.1 h s = y := by
  rw [mem_candidates, mem_inflate_starts]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, he⟩
    exact ⟨s, hs, (inflate_eligible_iff hs).1 he, rfl⟩
  · rintro ⟨s, hs, he, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, (inflate_eligible_iff hs).2 he⟩

/-- **The first inflated scan** reports the least eligible base atom. -/
theorem inflate_firstIn_eq {R a b : ℝ} {s : ℕ} (hs : s ∈ A.starts z.1)
    (he : A.InflEligible h z.1 R a b s)
    (hmin : ∀ s' ∈ A.starts z.1, A.InflEligible h z.1 R a b s' → s ≤ s') :
    (A.inflate h G u v huv).firstIn z R a b =
      some (A.inflY z.1 h s, A.inflY z.1 h (A.nextB z.1 s), G (A.nbrAtom z.1 h s)) := by
  rw [firstIn_eq_of (mem_inflate_candidates |>.2 ⟨s, hs, he, rfl⟩) fun y hy => ?_]
  · rw [inflate_locate hs le_rfl (inflY_lt h (lt_nextB (mem_starts.1 hs).2))]
  · obtain ⟨s', hs', he', rfl⟩ := (mem_inflate_candidates).1 hy
    exact inflY_mono h (hmin s' hs' he')

/-- **The last inflated scan** reports the greatest eligible base atom. -/
theorem inflate_lastIn_eq {R a b : ℝ} {s : ℕ} (hs : s ∈ A.starts z.1)
    (he : A.InflEligible h z.1 R a b s)
    (hmax : ∀ s' ∈ A.starts z.1, A.InflEligible h z.1 R a b s' → s' ≤ s) :
    (A.inflate h G u v huv).lastIn z R a b =
      some (A.inflY z.1 h s, A.inflY z.1 h (A.nextB z.1 s), G (A.nbrAtom z.1 h s)) := by
  rw [lastIn_eq_of (mem_inflate_candidates |>.2 ⟨s, hs, he, rfl⟩) fun y hy => ?_]
  · rw [inflate_locate hs le_rfl (inflY_lt h (lt_nextB (mem_starts.1 hs).2))]
  · obtain ⟨s', hs', he', rfl⟩ := (mem_inflate_candidates).1 hy
    exact inflY_mono h (hmax s' hs' he')

/-- No eligible base atom: both inflated scans report nothing. -/
theorem inflate_scan_none {R a b : ℝ}
    (hno : ∀ s ∈ A.starts z.1, ¬ A.InflEligible h z.1 R a b s) :
    (A.inflate h G u v huv).firstIn z R a b = none ∧
      (A.inflate h G u v huv).lastIn z R a b = none := by
  have : (A.inflate h G u v huv).candidates z R a b = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨s, hs, he, -⟩ := (mem_inflate_candidates).1 hy
    exact hno s hs he
  exact ⟨firstIn_eq_none_iff.2 this, lastIn_eq_none_iff.2 this⟩

end Inflate

end MonoidProduct.HiddenAtoms.Partition
