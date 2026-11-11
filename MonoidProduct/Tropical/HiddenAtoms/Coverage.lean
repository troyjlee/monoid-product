import MonoidProduct.Tropical.HiddenAtoms.Decode

set_option linter.style.header false

/-!
# Coverage: explored segments know the neighbourhoods of light atoms

The coverage step in the proof of `mass:inflation` of
`square-root-products-and-optimization.tex`.  Take a target atom starting at
`s` whose `h`-neighbourhood (the atoms between the boundaries `prevB^[h] s` and
`nextB^[h+1] s`) spans less than `2θ`, and an anchor atom starting at `s₀`
within `h + 1` atoms of it on either side.  Then the segment explored from the
anchor by capped walks of `2h + 1` steps at scale `θ` contains the target, at
a position whose whole neighbourhood can be read off the segment or is a known
host end (`Known`):

* `known_of_anchor_left`: the anchor is `j ≤ h + 1` atoms left of the target;
* `known_of_anchor_right`: the anchor is `j ≤ h + 1` atoms right of the target.

The reason is that every atom of the neighbourhood is lighter than its span,
so the walks never refuse such an atom: they cover the atoms between anchor
and target (`walkR_covers`, `walkL_covers`), and a walk that stops before
reaching the end of the neighbourhood has stopped at a host end.
-/

namespace MonoidProduct.HiddenAtoms.Partition

variable {X P : Type} {A : Partition X P} {x : X}

/-! ## Iterates of the neighbour maps -/

/-- Any later boundary is reached by finitely many right steps. -/
theorem exists_nextB_iter {α β : ℕ} (hα : α ∈ A.bd x) (hβ : β ∈ A.bd x) (hαβ : α ≤ β) :
    ∃ k, (A.nextB x)^[k] α = β := by
  obtain ⟨d, hd⟩ : ∃ d, β - α = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing α with
  | _ d ih =>
    rcases hαβ.lt_or_eq with hlt | rfl
    · have h1 := lt_nextB (x := x) (hlt.trans_le (le_hi_of_mem hβ))
      have h2 := nextB_le hβ hlt
      obtain ⟨k, hk⟩ := ih (β - A.nextB x α) (by omega) nextB_mem h2 rfl
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
    · exact ⟨0, rfl⟩

/-- Walking back along genuine atoms. -/
theorem prevB_iter_nextB_iter' {b c k : ℕ} (hb : b ∈ A.bd x)
    (hlt : ∀ i < c, (A.nextB x)^[i] b < A.hi) (hkc : k ≤ c) :
    (A.prevB x)^[k] ((A.nextB x)^[c] b) = (A.nextB x)^[c - k] b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have : c - k = (c - (k + 1)) + 1 := by omega
    rw [this, Function.iterate_succ_apply']
    exact prevB_nextB (nextB_iter_mem _ hb) (hlt _ (by omega))

/-! ## Walks cover runs of light atoms -/

/-- A right walk covers every leading run of small atoms below `hi`. -/
theorem walkR_covers {θ : ℝ} {n m v : ℕ} (hv : v ∈ A.bd x) (hm : m ≤ n)
    (hsmall : ∀ i < m, (A.nextB x)^[i] v < A.hi ∧
      (A.mass x ((A.nextB x)^[i] v) : ℝ) < 2 * θ) :
    m ≤ (A.walkR x θ n v).length := by
  induction n generalizing m v with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      have h0 := hsmall 0 (Nat.succ_pos m)
      rw [Function.iterate_zero_apply] at h0
      rw [walkR_succ n hv]
      simp only [h0, and_self, ↓reduceIte, List.length_cons]
      have := ih (m := m) (v := A.nextB x v) nextB_mem (by omega) fun i hi => by
        have e : (A.nextB x)^[i + 1] v = (A.nextB x)^[i] (A.nextB x v) :=
          Function.iterate_succ_apply _ _ _
        rw [← e]
        exact hsmall (i + 1) (by omega)
      omega

/-- A left walk covers every leading run of small atoms above `lo`. -/
theorem walkL_covers {θ : ℝ} {n m v : ℕ} (hv : v ∈ A.bd x) (hm : m ≤ n)
    (hsmall : ∀ i < m, A.lo < (A.prevB x)^[i] v ∧
      (((A.prevB x)^[i] v - (A.prevB x)^[i + 1] v : ℕ) : ℝ) ≤ 2 * θ) :
    m ≤ (A.walkL x θ n v).length := by
  induction n generalizing m v with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      have h0 := hsmall 0 (Nat.succ_pos m)
      rw [Function.iterate_zero_apply, zero_add, Function.iterate_one] at h0
      rw [walkL_succ n hv]
      simp only [h0, and_self, ↓reduceIte, List.length_cons]
      have := ih (m := m) (v := A.prevB x v) prevB_mem (by omega) fun i hi => by
        have e1 : (A.prevB x)^[i + 1] v = (A.prevB x)^[i] (A.prevB x v) :=
          Function.iterate_succ_apply _ _ _
        have e2 : (A.prevB x)^[i + 1 + 1] v = (A.prevB x)^[i + 1] (A.prevB x v) :=
          Function.iterate_succ_apply _ _ _
        rw [← e1, ← e2]
        exact hsmall (i + 1) (by omega)
      omega

/-! ## Spans bound masses -/

/-- A difference of two points inside an interval is at most its length. -/
theorem cast_sub_lt_of_span {a b l r : ℕ} {θ : ℝ} (ha : l ≤ a) (hb : b ≤ r)
    (hspan : ((r - l : ℕ) : ℝ) < 2 * θ) : ((b - a : ℕ) : ℝ) < 2 * θ :=
  (Nat.cast_le.2 (by omega : b - a ≤ r - l)).trans_lt hspan

/-- An atom inside an interval of length `< 2θ` has mass `< 2θ`. -/
theorem mass_lt_of_span {e l r : ℕ} {θ : ℝ} (he : e ∈ A.bd x) (h1 : l ≤ e)
    (h2 : A.nextB x e ≤ r) (hspan : ((r - l : ℕ) : ℝ) < 2 * θ) :
    (A.mass x e : ℝ) < 2 * θ := by
  rw [mass_of_mem he]
  exact cast_sub_lt_of_span h1 h2 hspan

/-! ## Explored segments -/

/-- Walking right from the end of a left walk retraces it. -/
theorem nextB_iter_walkL {θ : ℝ} {n s i : ℕ} (hs : s ∈ A.bd x)
    (hi : i ≤ (A.walkL x θ n s).length) :
    (A.nextB x)^[i] ((A.prevB x)^[(A.walkL x θ n s).length] s) =
      (A.prevB x)^[(A.walkL x θ n s).length - i] s :=
  nextB_iter_prevB_iter hs _ i hi fun k hk => (walkL_get n hs k hk).2.1

/-- The length of the segment explored from an atom. -/
theorem segment_length {θ : ℝ} {n s : ℕ} (hs : s ∈ A.bd x) :
    (A.segment x θ n (A.locate x s)).length =
      (A.walkL x θ n s).length + 1 + (A.walkR x θ n (A.nextB x s)).length := by
  have h1 : (A.locate x s).1 = s := start_of_mem hs
  have h2 : (A.locate x s).2.1 = A.nextB x s := rfl
  simp only [segment, h1, h2, List.length_append, List.length_reverse, List.length_cons]
  omega

/-- A position of a certified run is known as soon as the run reaches `lo` when
some left boundary falls off its left end, and reaches `hi` when some right
boundary falls off its right end. -/
theorem Cert.known {h : ℕ} {seg : List (ℕ × ℕ × P)} {b₀ c : ℕ} (hc : A.Cert x seg b₀)
    (hcl : c < seg.length) (hl : c < h → b₀ = A.lo)
    (hr : seg.length < c + (h + 1) → (A.nextB x)^[seg.length] b₀ = A.hi) :
    A.Known h seg c := by
  have hne : seg ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨hcl, fun k hk => ?_, fun k hk => ?_⟩
  · unfold leftBd
    by_cases hkc : k ≤ c
    · simp only [hkc, ↓reduceIte, hc.segBounds_get hne (show c - k ≤ seg.length by omega),
        Option.isSome_some]
    · simp only [hkc, ↓reduceIte, hc.head_segBounds hne, hl (by omega), Option.isSome_some]
  · unfold rightBd
    by_cases hck : c + k ≤ seg.length
    · rw [hc.segBounds_get hne hck]
      rfl
    · rw [Cert.segBounds_get_none hne (by omega)]
      simp only [hc.getLast_segBounds hne, hr (by omega), ↓reduceIte, Option.isSome_some]

/-- **Known positions of an explored segment**: position `c` of the segment
explored from `s₀` is known if, whenever a needed left boundary falls off the
segment, the left walk stopped early at a step it would have accepted unless
at `lo`, and symmetrically on the right. -/
theorem known_segment {h n L R : ℕ} {θ : ℝ} {s₀ c : ℕ} (hs₀ : s₀ ∈ A.starts x)
    (hL : (A.walkL x θ n s₀).length = L) (hR : (A.walkR x θ n (A.nextB x s₀)).length = R)
    (hcl : c < L + 1 + R)
    (hl : c < h → L < n ∧ (((A.prevB x)^[L] s₀ - (A.prevB x)^[L + 1] s₀ : ℕ) : ℝ) ≤ 2 * θ)
    (hr : L + 1 + R < c + (h + 1) → R < n ∧
      (A.mass x ((A.nextB x)^[R + 1] s₀) : ℝ) < 2 * θ) :
    A.Known h (A.segment x θ n (A.locate x s₀)) c := by
  have hsb := (mem_starts.1 hs₀).1
  have hc := segment_cert (θ := θ) hs₀ n
  rw [hL] at hc
  have hlen := segment_length (θ := θ) (n := n) hsb
  rw [hL, hR] at hlen
  refine hc.known (by omega) (fun hch => ?_) (fun hch => ?_)
  · obtain ⟨hLn, hb⟩ := hl hch
    have hstop := walkL_stop n hsb (by omega : (A.walkL x θ n s₀).length < n)
    rw [hL] at hstop
    have : ¬ A.lo < (A.prevB x)^[L] s₀ := fun hlt => hstop ⟨hlt, hb⟩
    exact le_antisymm (not_lt.1 this) (lo_le_prevB_iter L hsb)
  · obtain ⟨hRn, hm⟩ := hr (by omega)
    have hstop := walkR_stop n (nextB_mem (b := s₀))
      (by omega : (A.walkR x θ n (A.nextB x s₀)).length < n)
    have e1 : (A.nextB x)^[R] (A.nextB x s₀) = (A.nextB x)^[R + 1] s₀ :=
      (Function.iterate_succ_apply _ _ _).symm
    rw [hR, e1] at hstop
    have hhi : ¬ (A.nextB x)^[R + 1] s₀ < A.hi := fun hlt => hstop ⟨hlt, hm⟩
    have hback := nextB_iter_walkL (θ := θ) (n := n) (i := L) hsb (by rw [hL])
    rw [hL, Nat.sub_self, Function.iterate_zero_apply] at hback
    have e2 : L + 1 + R = (R + 1) + L := by omega
    rw [hlen, e2, Function.iterate_add_apply, hback]
    exact le_antisymm (nextB_iter_le_hi _ hsb) (not_lt.1 hhi)

/-! ## Coverage -/

/-- **Coverage, anchor at or left of the target** (offset `-j`, `j ≤ h + 1`): if the
`h`-neighbourhood of `s` spans less than `2θ`, the segment explored from the anchor
by walks of `2h + 1` steps contains `s` at a position whose neighbourhood is known. -/
theorem known_of_anchor_left {h : ℕ} {θ : ℝ} {s s₀ j : ℕ} (hs : s ∈ A.starts x)
    (hs₀ : s₀ ∈ A.starts x) (hj : j ≤ h + 1) (hjs : (A.nextB x)^[j] s₀ = s)
    (hspan : (((A.nextB x)^[h + 1] s - (A.prevB x)^[h] s : ℕ) : ℝ) < 2 * θ) :
    ∃ c, A.Known h (A.segment x θ (2 * h + 1) (A.locate x s₀)) c ∧
      (A.nextB x)^[c] ((A.prevB x)^[(A.walkL x θ (2 * h + 1) s₀).length] s₀) = s := by
  obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
  have hs₀b := (mem_starts.1 hs₀).1
  obtain ⟨L, hL⟩ : ∃ L, (A.walkL x θ (2 * h + 1) s₀).length = L := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, (A.walkR x θ (2 * h + 1) (A.nextB x s₀)).length = R := ⟨_, rfl⟩
  -- the atoms from `s₀` up to `s` are genuine
  have hlt : ∀ i ≤ j, (A.nextB x)^[i] s₀ < A.hi := fun i hi =>
    (nextB_iter_mono_k hi hs₀b).trans_lt (hjs ▸ hsh)
  have hpn : ∀ i ≤ j, (A.prevB x)^[j - i] s = (A.nextB x)^[i] s₀ := fun i hi => by
    rw [← hjs, prevB_iter_nextB_iter' hs₀b (fun k hk => hlt k hk.le) (by omega : j - i ≤ j)]
    congr 1
    omega
  have hback : (A.prevB x)^[j] s = s₀ := by
    rw [← Nat.sub_zero j, hpn 0 (Nat.zero_le j)]
    rfl
  have hiter : ∀ i, (A.nextB x)^[i + j] s₀ = (A.nextB x)^[i] s := fun i => by
    rw [Function.iterate_add_apply, hjs]
  -- the neighbourhood of `s`, in right steps from `s₀`
  have hlow : ∀ i, j ≤ i + h → (A.prevB x)^[h] s ≤ (A.nextB x)^[i] s₀ := by
    intro i hi
    rcases le_total i j with hij | hji
    · rw [← hpn i hij]
      exact prevB_iter_anti_k (by omega) hsb
    · have e : i = (i - j) + j := by omega
      rw [e, hiter]
      exact (prevB_iter_le_self h hsb).trans (self_le_nextB_iter _ hsb)
  have hup : ∀ i, i ≤ j + h + 1 → (A.nextB x)^[i] s₀ ≤ (A.nextB x)^[h + 1] s := by
    intro i hi
    have := nextB_iter_mono_k (b := s₀) (x := x) (by omega : i ≤ (h + 1) + j) hs₀b
    rwa [hiter] at this
  have hatom : ∀ i, j ≤ i + h → i ≤ j + h →
      (A.mass x ((A.nextB x)^[i] s₀) : ℝ) < 2 * θ := fun i h1 h2 =>
    mass_lt_of_span (nextB_iter_mem i hs₀b) (hlow i h1)
      (by rw [← Function.iterate_succ_apply' (A.nextB x)]; exact hup (i + 1) (by omega)) hspan
  -- the right walk from `nextB s₀` reaches `s`
  have hcov : j ≤ R := by
    rw [← hR]
    refine walkR_covers nextB_mem (by omega) fun i hi => ?_
    have e : (A.nextB x)^[i] (A.nextB x s₀) = (A.nextB x)^[i + 1] s₀ :=
      (Function.iterate_succ_apply _ _ _).symm
    rw [e]
    exact ⟨hlt _ (by omega), hatom _ (by omega) (by omega)⟩
  refine ⟨L + j, known_segment hs₀ hL hR (by omega) (fun hch => ⟨by omega, ?_⟩)
    (fun hch => ⟨by omega, hatom _ (by omega) (by omega)⟩), ?_⟩
  · -- the left walk stopped early: the refused atom lies in the neighbourhood
    have e1 : (A.prevB x)^[L] s₀ = (A.prevB x)^[L + j] s := by
      rw [Function.iterate_add_apply (A.prevB x) L j, hback]
    have e2 : (A.prevB x)^[L + 1] s₀ = (A.prevB x)^[L + 1 + j] s := by
      rw [Function.iterate_add_apply (A.prevB x) (L + 1) j, hback]
    rw [e1, e2]
    exact (cast_sub_lt_of_span (prevB_iter_anti_k (by omega) hsb)
      ((prevB_iter_le_self _ hsb).trans (self_le_nextB_iter _ hsb)) hspan).le
  · rw [hL, add_comm, Function.iterate_add_apply]
    have hb := nextB_iter_walkL (θ := θ) (n := 2 * h + 1) (i := L) hs₀b (by rw [hL])
    rw [hL, Nat.sub_self, Function.iterate_zero_apply] at hb
    rw [hb, hjs]

/-- **Coverage, anchor right of the target** (offset `+j`, `j ≤ h + 1`). -/
theorem known_of_anchor_right {h : ℕ} {θ : ℝ} {s s₀ j : ℕ} (hs : s ∈ A.starts x)
    (hs₀ : s₀ ∈ A.starts x) (hj : j ≤ h + 1) (hjs : (A.nextB x)^[j] s = s₀)
    (hspan : (((A.nextB x)^[h + 1] s - (A.prevB x)^[h] s : ℕ) : ℝ) < 2 * θ) :
    ∃ c, A.Known h (A.segment x θ (2 * h + 1) (A.locate x s₀)) c ∧
      (A.nextB x)^[c] ((A.prevB x)^[(A.walkL x θ (2 * h + 1) s₀).length] s₀) = s := by
  have hsb := (mem_starts.1 hs).1
  obtain ⟨hs₀b, hs₀h⟩ := mem_starts.1 hs₀
  obtain ⟨L, hL⟩ : ∃ L, (A.walkL x θ (2 * h + 1) s₀).length = L := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, (A.walkR x θ (2 * h + 1) (A.nextB x s₀)).length = R := ⟨_, rfl⟩
  -- the atoms from `s` up to `s₀` are genuine
  have hlt : ∀ i ≤ j, (A.nextB x)^[i] s < A.hi := fun i hi =>
    (nextB_iter_mono_k hi hsb).trans_lt (hjs ▸ hs₀h)
  have hpn : ∀ i ≤ j, (A.prevB x)^[i] s₀ = (A.nextB x)^[j - i] s := fun i hi => by
    rw [← hjs]
    exact prevB_iter_nextB_iter' hsb (fun k hk => hlt k hk.le) hi
  have hiter : ∀ i, (A.nextB x)^[i] s₀ = (A.nextB x)^[i + j] s := fun i => by
    rw [Function.iterate_add_apply, hjs]
  have hlow : ∀ i, (A.prevB x)^[h] s ≤ (A.nextB x)^[i] s := fun i =>
    (prevB_iter_le_self h hsb).trans (self_le_nextB_iter i hsb)
  have hup : ∀ i ≤ h + 1, (A.nextB x)^[i] s ≤ (A.nextB x)^[h + 1] s := fun i hi =>
    nextB_iter_mono_k hi hsb
  -- the left walk from `s₀` reaches `s`
  have hcov : j ≤ L := by
    rw [← hL]
    refine walkL_covers hs₀b (by omega) fun i hi => ?_
    rw [hpn i hi.le, hpn (i + 1) (by omega)]
    have e : j - i = (j - (i + 1)) + 1 := by omega
    refine ⟨?_, (cast_sub_lt_of_span (hlow _) (hup _ (by omega)) hspan).le⟩
    rw [e, Function.iterate_succ_apply']
    exact (lo_le_of_mem (nextB_iter_mem _ hsb)).trans_lt (lt_nextB (hlt _ (by omega)))
  refine ⟨L - j, known_segment hs₀ hL hR (by omega) (fun hch => ⟨by omega, ?_⟩)
    (fun hch => ⟨by omega, ?_⟩), ?_⟩
  · -- the left walk stopped early: the refused atom lies in the neighbourhood
    have e1 : (A.prevB x)^[(L + 1 - j) + j] s₀ = (A.prevB x)^[L + 1 - j] s := by
      rw [Function.iterate_add_apply, hpn j le_rfl, Nat.sub_self]
      rfl
    have e2 : L + 1 - j + j = L + 1 := by omega
    rw [e2] at e1
    rw [e1]
    refine (cast_sub_lt_of_span (prevB_iter_anti_k (by omega) hsb) ?_ hspan).le
    exact (prevB_iter_le_self _ hs₀b).trans (hjs ▸ hup j hj)
  · -- the right walk stopped early: the refused atom lies in the neighbourhood
    rw [hiter]
    refine mass_lt_of_span (nextB_iter_mem _ hsb) (hlow _) ?_ hspan
    rw [← Function.iterate_succ_apply' (A.nextB x)]
    exact hup _ (by omega)
  · rw [nextB_iter_walkL (θ := θ) (n := 2 * h + 1) (i := L - j) hs₀b (by rw [hL]; omega), hL]
    have e : L - (L - j) = j := by omega
    rw [e, hpn j le_rfl, Nat.sub_self]
    rfl

end MonoidProduct.HiddenAtoms.Partition
