import MonoidProduct.Tropical.HiddenAtoms.Walk

set_option linter.style.header false

/-!
# Reading inflated atoms off an explored run of base atoms

A run of consecutive genuine base atoms (a certified segment, `Cert`) is public
data once it has been explored.  For the atom at position `c` of the run, the
boundaries `h` steps to its left and `h + 1` steps to its right, and the
`2h + 1` neighbouring atoms, can be read off the run itself, or are the known
host ends when the run reaches them (`leftBd`, `rightBd`, `leftAtom`,
`rightAtom`).  When all of them are available (`Known`), the run determines the
inflated endpoints and the window of that atom exactly:

* `decYs_eq`: `decYs = inflY s`;
* `decYt_eq`: `decYt = inflY (nextB s)`;
* `decW_eq`: `decW = nbrAtom s`,

where `s` is the atom's left end.  Everything here is a function of the run and
of the public host ends; nothing else about the input is consulted.
-/

namespace MonoidProduct.HiddenAtoms.Partition

open Finset

variable {X P : Type} (A : Partition X P)

/-- The boundaries of a run of atoms: the left ends, then the right end of the
last atom. -/
def segBounds (seg : List (ℕ × ℕ × P)) : List ℕ :=
  seg.map Prod.fst ++ (seg.getLast?.map fun a => a.2.1).toList

/-- The boundary `k` steps left of the atom at position `c`, if known. -/
def leftBd (seg : List (ℕ × ℕ × P)) (c k : ℕ) : Option ℕ :=
  if k ≤ c then (segBounds seg)[c - k]?
  else if (segBounds seg).head? = some A.lo then some A.lo else none

/-- The boundary `k` steps right of the left end of the atom at position `c`,
if known. -/
def rightBd (seg : List (ℕ × ℕ × P)) (c k : ℕ) : Option ℕ :=
  match (segBounds seg)[c + k]? with
  | some b => some b
  | none => if (segBounds seg).getLast? = some A.hi then some A.hi else none

/-- The atom `m ≥ 1` steps left of position `c` (`none` inside: beyond the
host), if known. -/
def leftAtom (seg : List (ℕ × ℕ × P)) (c m : ℕ) : Option (Option (ℕ × ℕ × P)) :=
  if m ≤ c then (seg[c - m]?).map some
  else if (segBounds seg).head? = some A.lo then some none else none

/-- The atom `o ≥ 0` steps right of position `c` (`none` inside: beyond the
host), if known. -/
def rightAtom (seg : List (ℕ × ℕ × P)) (c o : ℕ) : Option (Option (ℕ × ℕ × P)) :=
  match seg[c + o]? with
  | some w => some (some w)
  | none => if (segBounds seg).getLast? = some A.hi then some none else none

/-- The neighbourhood of the atom at position `c` is fully available. -/
def Known (h : ℕ) (seg : List (ℕ × ℕ × P)) (c : ℕ) : Prop :=
  c < seg.length ∧ (∀ k ≤ h, (A.leftBd seg c k).isSome) ∧
    ∀ k ≤ h + 1, (A.rightBd seg c k).isSome

/-- The decoded inflated left end of the atom at position `c`. -/
def decYs (h : ℕ) (seg : List (ℕ × ℕ × P)) (c : ℕ) : ℕ :=
  (∑ k ∈ range h, (A.leftBd seg c (k + 1)).getD 0) + (A.leftBd seg c 0).getD 0 +
    ∑ k ∈ range h, (A.rightBd seg c (k + 1)).getD 0

/-- The decoded inflated right end of the atom at position `c`. -/
def decYt (h : ℕ) (seg : List (ℕ × ℕ × P)) (c : ℕ) : ℕ :=
  (∑ k ∈ range h, (A.leftBd seg c k).getD 0) + (A.rightBd seg c 1).getD 0 +
    ∑ k ∈ range h, (A.rightBd seg c (k + 2)).getD 0

/-- The decoded window of the atom at position `c`. -/
def decW (h : ℕ) (seg : List (ℕ × ℕ × P)) (c : ℕ) : Fin (2 * h + 1) → Option (ℕ × ℕ × P) :=
  fun r => if (r : ℕ) < h then (A.leftAtom seg c (h - r)).getD none
    else (A.rightAtom seg c (r - h)).getD none

variable {A} {x : X} {seg : List (ℕ × ℕ × P)} {b₀ : ℕ}

/-! ## The boundaries of a certified run -/

theorem segBounds_length : (segBounds seg).length = seg.length + if seg = [] then 0 else 1 := by
  unfold segBounds
  rcases List.eq_nil_or_concat seg with rfl | ⟨l, a, rfl⟩ <;> simp

theorem Cert.fst_eq (hc : A.Cert x seg b₀) {k : ℕ} (hk : k < seg.length) :
    seg[k].1 = (A.nextB x)^[k] b₀ := by
  rw [(hc.2 k hk).1]
  exact start_of_mem (nextB_iter_mem k hc.1)

theorem Cert.snd_eq (hc : A.Cert x seg b₀) {k : ℕ} (hk : k < seg.length) :
    seg[k].2.1 = (A.nextB x)^[k + 1] b₀ := by
  rw [(hc.2 k hk).1, Function.iterate_succ_apply']
  rfl

theorem Cert.segBounds_get (hc : A.Cert x seg b₀) (hne : seg ≠ []) {k : ℕ}
    (hk : k ≤ seg.length) : (segBounds seg)[k]? = some ((A.nextB x)^[k] b₀) := by
  unfold segBounds
  rcases hk.lt_or_eq with hk | rfl
  · rw [List.getElem?_append_left (by simpa using hk), List.getElem?_map,
      List.getElem?_eq_getElem hk, Option.map_some, hc.fst_eq hk]
  · have hpos : 0 < seg.length := List.length_pos_iff.2 hne
    have hlast : seg.getLast? = some seg[seg.length - 1] := by
      rw [List.getLast?_eq_getElem?]
      exact List.getElem?_eq_getElem (by omega)
    rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self, hlast]
    simp only [Option.map_some, Option.toList_some, List.getElem?_cons_zero]
    rw [hc.snd_eq (by omega)]
    congr 2
    omega

theorem Cert.segBounds_get_none (hne : seg ≠ []) {k : ℕ} (hk : seg.length < k) :
    (segBounds seg)[k]? = none := by
  apply List.getElem?_eq_none
  rw [segBounds_length]
  simp [hne]
  omega

theorem Cert.head_segBounds (hc : A.Cert x seg b₀) (hne : seg ≠ []) :
    (segBounds seg).head? = some b₀ := by
  rw [List.head?_eq_getElem?, hc.segBounds_get hne (Nat.zero_le _)]
  rfl

theorem Cert.getLast_segBounds (hc : A.Cert x seg b₀) (hne : seg ≠ []) :
    (segBounds seg).getLast? = some ((A.nextB x)^[seg.length] b₀) := by
  rw [List.getLast?_eq_getElem?, segBounds_length]
  simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
  exact hc.segBounds_get hne le_rfl

/-- Walking back from the `c`-th successor of a run's first boundary. -/
theorem Cert.prevB_iter (hc : A.Cert x seg b₀) {c k : ℕ} (hcl : c < seg.length) (hkc : k ≤ c) :
    (A.prevB x)^[k] ((A.nextB x)^[c] b₀) = (A.nextB x)^[c - k] b₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have : c - k = (c - (k + 1)) + 1 := by omega
    rw [this, Function.iterate_succ_apply']
    exact prevB_nextB (nextB_iter_mem _ hc.1) (hc.2 _ (by omega)).2

/-! ## Truth of the decoded values -/

theorem Cert.leftBd_eq (hc : A.Cert x seg b₀) {c k : ℕ} (hcl : c < seg.length) {β : ℕ}
    (h : A.leftBd seg c k = some β) : β = (A.prevB x)^[k] ((A.nextB x)^[c] b₀) := by
  have hne : seg ≠ [] := List.ne_nil_of_length_pos (by omega)
  unfold leftBd at h
  split_ifs at h with hkc hlo
  · rw [hc.segBounds_get hne (by omega)] at h
    rw [hc.prevB_iter hcl hkc]
    exact (Option.some.inj h).symm
  · rw [hc.head_segBounds hne] at hlo
    obtain rfl := Option.some.inj hlo
    obtain rfl := Option.some.inj h
    have : k = (k - c) + c := by omega
    rw [this, Function.iterate_add_apply, hc.prevB_iter hcl le_rfl, Nat.sub_self,
      Function.iterate_zero_apply, prevB_iter_lo]

theorem Cert.rightBd_eq (hc : A.Cert x seg b₀) {c k : ℕ} (hcl : c < seg.length) {β : ℕ}
    (h : A.rightBd seg c k = some β) : β = (A.nextB x)^[k] ((A.nextB x)^[c] b₀) := by
  have hne : seg ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [← Function.iterate_add_apply, add_comm]
  unfold rightBd at h
  by_cases hck : c + k ≤ seg.length
  · rw [hc.segBounds_get hne hck] at h
    exact (Option.some.inj h).symm
  · rw [Cert.segBounds_get_none hne (by omega)] at h
    simp only at h
    split_ifs at h with hhi
    rw [hc.getLast_segBounds hne] at hhi
    obtain rfl := Option.some.inj h
    have : c + k = (c + k - seg.length) + seg.length := by omega
    rw [this, Function.iterate_add_apply, Option.some.inj hhi, nextB_iter_hi]

/-- The true atom `m ≥ 1` steps left of `s`, as in `nbrAtom`. -/
theorem Cert.leftAtom_eq (hc : A.Cert x seg b₀) {c m : ℕ} (hcl : c < seg.length) (hm : 1 ≤ m)
    {o : Option (ℕ × ℕ × P)} (h : A.leftAtom seg c m = some o) :
    o = if (A.prevB x)^[m] ((A.nextB x)^[c] b₀) < (A.prevB x)^[m - 1] ((A.nextB x)^[c] b₀)
      then some (A.locate x ((A.prevB x)^[m] ((A.nextB x)^[c] b₀))) else none := by
  have hne : seg ≠ [] := List.ne_nil_of_length_pos (by omega)
  unfold leftAtom at h
  split_ifs at h with hmc hlo
  · rw [List.getElem?_eq_getElem (by omega), Option.map_some] at h
    obtain rfl := Option.some.inj h
    rw [hc.prevB_iter hcl hmc, hc.prevB_iter hcl (by omega), (hc.2 _ (by omega)).1]
    have hlt : (A.nextB x)^[c - m] b₀ < (A.nextB x)^[c - (m - 1)] b₀ := by
      have : c - (m - 1) = (c - m) + 1 := by omega
      rw [this, Function.iterate_succ_apply']
      exact lt_nextB (hc.2 _ (by omega)).2
    simp [hlt]
  · rw [hc.head_segBounds hne] at hlo
    obtain rfl := Option.some.inj hlo
    obtain rfl := Option.some.inj h
    have e1 : (A.prevB x)^[m] ((A.nextB x)^[c] A.lo) = A.lo := by
      have : m = (m - c) + c := by omega
      rw [this, Function.iterate_add_apply, hc.prevB_iter hcl le_rfl, Nat.sub_self,
        Function.iterate_zero_apply, prevB_iter_lo]
    have e2 : (A.prevB x)^[m - 1] ((A.nextB x)^[c] A.lo) = A.lo := by
      have : m - 1 = (m - 1 - c) + c := by omega
      rw [this, Function.iterate_add_apply, hc.prevB_iter hcl le_rfl, Nat.sub_self,
        Function.iterate_zero_apply, prevB_iter_lo]
    simp [e1, e2]

/-- The true atom `o` steps right of `s`, as in `nbrAtom`. -/
theorem Cert.rightAtom_eq (hc : A.Cert x seg b₀) {c o : ℕ} (hcl : c < seg.length)
    {w : Option (ℕ × ℕ × P)} (h : A.rightAtom seg c o = some w) :
    w = if (A.nextB x)^[o] ((A.nextB x)^[c] b₀) < A.hi
      then some (A.locate x ((A.nextB x)^[o] ((A.nextB x)^[c] b₀))) else none := by
  have hne : seg ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [← Function.iterate_add_apply, add_comm o c]
  unfold rightAtom at h
  by_cases hco : c + o < seg.length
  · rw [List.getElem?_eq_getElem hco] at h
    obtain rfl := Option.some.inj h
    rw [(hc.2 _ hco).1]
    simp [(hc.2 _ hco).2]
  · rw [List.getElem?_eq_none (by omega)] at h
    simp only at h
    split_ifs at h with hhi
    rw [hc.getLast_segBounds hne] at hhi
    obtain rfl := Option.some.inj h
    have : c + o = (c + o - seg.length) + seg.length := by omega
    rw [this, Function.iterate_add_apply, Option.some.inj hhi, nextB_iter_hi]
    simp

/-! ## Decoding -/

variable (h : ℕ)

theorem Cert.start_mem (hc : A.Cert x seg b₀) {c : ℕ} (hcl : c < seg.length) :
    (A.nextB x)^[c] b₀ ∈ A.starts x :=
  mem_starts.2 ⟨nextB_iter_mem c hc.1, (hc.2 c hcl).2⟩

theorem getD_of_isSome {o : Option ℕ} {β : ℕ} (hs : o.isSome) (h : ∀ b, o = some b → b = β) :
    o.getD 0 = β := by
  obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.1 hs
  simp [h b rfl]

/-- **The decoded inflated left end is the true one.** -/
theorem Cert.decYs_eq (hc : A.Cert x seg b₀) {c : ℕ} (hk : A.Known h seg c) :
    A.decYs h seg c = A.inflY x h ((A.nextB x)^[c] b₀) := by
  obtain ⟨hcl, hl, hr⟩ := hk
  unfold decYs inflY
  rw [getD_of_isSome (hl 0 (Nat.zero_le _)) fun b hb => hc.leftBd_eq hcl hb]
  congr 1
  · congr 1
    exact sum_congr rfl fun k hk' =>
      getD_of_isSome (hl _ (by simp at hk'; omega)) fun b hb => hc.leftBd_eq hcl hb
  · exact sum_congr rfl fun k hk' =>
      getD_of_isSome (hr _ (by simp at hk'; omega)) fun b hb => hc.rightBd_eq hcl hb

/-- **The decoded inflated right end is the true one.** -/
theorem Cert.decYt_eq (hc : A.Cert x seg b₀) {c : ℕ} (hk : A.Known h seg c) :
    A.decYt h seg c = A.inflY x h (A.nextB x ((A.nextB x)^[c] b₀)) := by
  obtain ⟨hcl, hl, hr⟩ := hk
  have hs := hc.start_mem hcl
  unfold decYt inflY
  rw [getD_of_isSome (hr 1 (by omega)) fun b hb => hc.rightBd_eq hcl hb,
    Function.iterate_one]
  congr 1
  · congr 1
    exact sum_congr rfl fun k hk' => by
      rw [prevB_iter_nextB k (mem_starts.1 hs).1 (mem_starts.1 hs).2]
      exact getD_of_isSome (hl _ (by simp at hk'; omega)) fun b hb => hc.leftBd_eq hcl hb
  · exact sum_congr rfl fun k hk' => by
      rw [← Function.iterate_succ_apply]
      exact getD_of_isSome (hr _ (by simp at hk'; omega)) fun b hb => hc.rightBd_eq hcl hb

/-- **The decoded window is the true one.** -/
theorem Cert.decW_eq (hc : A.Cert x seg b₀) {c : ℕ} (hk : A.Known h seg c) :
    A.decW h seg c = A.nbrAtom x h ((A.nextB x)^[c] b₀) := by
  obtain ⟨hcl, hl, hr⟩ := hk
  have hne : seg ≠ [] := List.ne_nil_of_length_pos (by omega)
  funext r
  unfold decW nbrAtom
  by_cases hr' : (r : ℕ) < h
  · simp only [hr', ↓reduceIte]
    have hm : 1 ≤ h - r := by omega
    -- the left atom is available
    have hsome : (A.leftAtom seg c (h - r)).isSome := by
      unfold leftAtom
      split_ifs with hmc hlo
      · rw [List.getElem?_eq_getElem (by omega)]; rfl
      · rfl
      · exfalso
        have := hl (h - r) (by omega)
        unfold leftBd at this
        simp [hmc, hlo] at this
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hsome
    rw [ho, Option.getD_some, hc.leftAtom_eq hcl hm ho]
  · simp only [hr', ↓reduceIte]
    have hsome : (A.rightAtom seg c (r - h)).isSome := by
      unfold rightAtom
      rcases hco : seg[c + (r - h)]? with _ | w
      · simp only
        split_ifs with hhi
        · rfl
        · exfalso
          have := hr (r - h + 1) (by omega)
          unfold rightBd at this
          have hlen : seg.length ≤ c + (r - h) := by
            by_contra hlt
            rw [List.getElem?_eq_getElem (by omega)] at hco
            simp at hco
          rw [Cert.segBounds_get_none hne (by omega)] at this
          simp [hhi] at this
      · rfl
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hsome
    rw [hw, Option.getD_some, hc.rightAtom_eq hcl hw]

end MonoidProduct.HiddenAtoms.Partition
