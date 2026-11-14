import MonoidProduct.Tropical.HiddenAtoms.DelimScan

set_option linter.style.header false

/-!
# The last capped scan from capped delimiter searches

The mirror image of `firstIn_eq_pick` (`DelimScan`): the reflected half of the size-capped
atom-center scanner in the proof of `alg:atom-access` of
`square-root-products-and-optimization.tex`.  It is proved directly rather than by reflection,
because reflection exchanges the closed and open ends of the window `[α, β)`.

* `lastIn_eq_pick`: the last scan of `[α, β)` is decided by three searches of a visible
  delimiter set `E`: `p`, the last element of `E` in `[β - m, β)`; `q`, the first one in
  `[β, β + m]`; and `o`, the last one in `[p - m, p)`.  It reports `[p, q)` if that pair passes
  the scan test, otherwise `[o, p)` if that pair passes, otherwise nothing.
-/

namespace MonoidProduct.HiddenAtoms.Partition

open Finset

variable {X P : Type} {A : Partition X P} {x : X}

/-- An atom `[s, t)` is a candidate of the last scan exactly when the pair `(s, t)` passes the
scan test. -/
private theorem dl_mem_candidates_iff {R α β : ℝ} {m : ℕ}
    (hm : ∀ k : ℕ, (k : ℝ) ≤ 2 * R ↔ k ≤ m) {s t : ℕ} (hs : s ∈ A.starts x)
    (ht : A.stop x s = t) : s ∈ A.candidates x R α β ↔ PairOK m α β (s, t) := by
  have hst : s < t := ht ▸ lt_stop (mem_starts.1 hs).2
  rw [mem_candidates, Eligible, center, mass_of_mem (mem_starts.1 hs).1, ht, hm, PairOK]
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨hst, by omega, h1, h2⟩
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨hs, h2, h3, by omega⟩

/-- The facts carried by a candidate `[s, t)` of the last scan. -/
private theorem dl_cand {R α β : ℝ} {m : ℕ} (hm : ∀ k : ℕ, (k : ℝ) ≤ 2 * R ↔ k ≤ m)
    {E : Finset ℕ} (hE : A.VisibleSet x m E) {s : ℕ} (hs : s ∈ A.candidates x R α β) :
    s ∈ A.starts x ∧ s ∈ E ∧ A.stop x s ∈ E ∧ PairOK m α β (s, A.stop x s) := by
  have hsS := (mem_candidates.1 hs).1
  have hok := (dl_mem_candidates_iff hm hsS rfl).1 hs
  have hmass : A.mass x s ≤ m := by
    rw [mass_of_mem (mem_starts.1 hsS).1]
    have := hok.2.1
    omega
  exact ⟨hsS, (hE.2.1 s hsS hmass).1, (hE.2.1 s hsS hmass).2, hok⟩

/-- No boundary lies strictly inside the atom starting at a boundary `s`. -/
private theorem dl_no_inside {s b : ℕ} (hs : s ∈ A.bd x) (hb : b ∈ A.bd x) (h1 : s < b)
    (h2 : b < A.stop x s) : False :=
  not_mem_of_lt_of_lt hb (by rw [start_of_mem hs]; exact h1) h2

/-- A candidate `[s, t)` reaching `β` is the pair `(p, q)` of the delimiter searches. -/
private theorem dl_pq_of_stop {R α β : ℝ} {m : ℕ} (hm : ∀ k : ℕ, (k : ℝ) ≤ 2 * R ↔ k ≤ m)
    {E : Finset ℕ} (hE : A.VisibleSet x m E) {p q : Option ℕ}
    (hp : IsMaxIn E (fun e => β - m ≤ (e : ℝ) ∧ (e : ℝ) < β) p)
    (hq : IsMinIn E (fun e => β ≤ (e : ℝ) ∧ (e : ℝ) ≤ β + m) q) {s : ℕ}
    (hs : s ∈ A.candidates x R α β) (hβ : β ≤ A.stop x s) :
    p = some s ∧ q = some (A.stop x s) := by
  obtain ⟨hsS, hsE, htE, hst, htm, -, hcβ⟩ := dl_cand hm hE hs
  have hsb := (mem_starts.1 hsS).1
  have hst' : (s : ℝ) < A.stop x s := by exact_mod_cast hst
  have htm' : (A.stop x s : ℝ) ≤ s + m := by exact_mod_cast htm
  have hsβ : (s : ℝ) < β := by simp only at hcβ; linarith
  constructor
  · cases p with
    | none => exact absurd ⟨by linarith, hsβ⟩ (hp s hsE)
    | some u =>
      obtain ⟨huE, ⟨-, huβ⟩, humax⟩ := hp
      have hsu := humax s hsE ⟨by linarith, hsβ⟩
      rcases hsu.lt_or_eq with hsu | rfl
      · exact (dl_no_inside hsb (hE.1 huE) hsu (by exact_mod_cast huβ.trans_le hβ)).elim
      · rfl
  · cases q with
    | none => exact absurd ⟨hβ, by linarith⟩ (hq _ htE)
    | some v =>
      obtain ⟨hvE, ⟨hβv, -⟩, hvmin⟩ := hq
      have hvt := hvmin _ htE ⟨hβ, by linarith⟩
      rcases hvt.lt_or_eq with hvt | rfl
      · exact (dl_no_inside hsb (hE.1 hvE) (by exact_mod_cast hsβ.trans_le hβv) hvt).elim
      · rfl

/-- If the first pair fails the scan test, every candidate of the last scan ends before `β`. -/
private theorem dl_stop_lt {R α β : ℝ} {m : ℕ} (hm : ∀ k : ℕ, (k : ℝ) ≤ 2 * R ↔ k ≤ m)
    {E : Finset ℕ} (hE : A.VisibleSet x m E) {p q : Option ℕ}
    (hp : IsMaxIn E (fun e => β - m ≤ (e : ℝ) ∧ (e : ℝ) < β) p)
    (hq : IsMinIn E (fun e => β ≤ (e : ℝ) ∧ (e : ℝ) ≤ β + m) q)
    (h1 : ¬ ∃ st, Option.map₂ Prod.mk p q = some st ∧ PairOK m α β st) {s : ℕ}
    (hs : s ∈ A.candidates x R α β) : (A.stop x s : ℝ) < β := by
  by_contra hlt
  obtain ⟨rfl, rfl⟩ := dl_pq_of_stop hm hE hp hq hs (not_lt.1 hlt)
  exact h1 ⟨_, rfl, (dl_cand hm hE hs).2.2.2⟩

/-- If the first pair fails the scan test, the last candidate `[s, t)` is the pair `(o, p)` of
the delimiter searches. -/
private theorem dl_op_of_last {R α β : ℝ} {m : ℕ} (hm : ∀ k : ℕ, (k : ℝ) ≤ 2 * R ↔ k ≤ m)
    (hαβ : β - α ≤ R) {E : Finset ℕ} (hE : A.VisibleSet x m E) {p o : Option ℕ}
    (hp : IsMaxIn E (fun e => β - m ≤ (e : ℝ) ∧ (e : ℝ) < β) p)
    (ho : ∀ u, p = some u → IsMaxIn E (fun e => u ≤ e + m ∧ e < u) o) {s : ℕ}
    (hs : s ∈ A.candidates x R α β) (hmax : ∀ s' ∈ A.candidates x R α β, s' ≤ s)
    (hlt : (A.stop x s : ℝ) < β) : p = some (A.stop x s) ∧ o = some s := by
  obtain ⟨hsS, hsE, htE, hst, htm, hαc, -⟩ := dl_cand hm hE hs
  simp only at hαc
  have hsb := (mem_starts.1 hsS).1
  have htb := hE.1 htE
  have hst' : (s : ℝ) < A.stop x s := by exact_mod_cast hst
  have hRm : R ≤ m := le_cap_of_pos hm (by omega)
  have hαm : β - m ≤ α := by linarith
  have htp : β - m ≤ (A.stop x s : ℝ) ∧ (A.stop x s : ℝ) < β := ⟨by linarith, hlt⟩
  -- `p` is the end `t` of the last candidate
  have hpt : p = some (A.stop x s) := by
    cases p with
    | none => exact absurd htp (hp _ htE)
    | some u =>
      obtain ⟨huE, ⟨-, huβ⟩, humax⟩ := hp
      have htu := humax _ htE htp
      rcases htu.lt_or_eq with htu | htu
      · exfalso
        -- the atom `[s₀, u)` ending at `u` would be a later candidate
        have hub := hE.1 huE
        have hlo : A.lo ≤ u - 1 := (lo_le_of_mem htb).trans (by omega)
        have hs₀b : A.start x (u - 1) ∈ A.bd x := start_mem hlo
        have hts₀ : A.stop x s ≤ A.start x (u - 1) := le_start htb (by omega)
        have hs₀u : A.start x (u - 1) < u := start_le_self.trans_lt (by omega)
        have hstop : A.stop x (A.start x (u - 1)) = u := by
          refine stop_eq_of hub hs₀u fun b hb hb' => ?_
          by_contra hbu
          exact absurd (le_start hb (by omega : b ≤ u - 1)) (not_le.2 hb')
        have hs₀S : A.start x (u - 1) ∈ A.starts x :=
          mem_starts.2 ⟨hs₀b, hs₀u.trans_le (le_hi_of_mem hub)⟩
        have hts₀' : (A.stop x s : ℝ) ≤ A.start x (u - 1) := by exact_mod_cast hts₀
        have hs₀u' : (A.start x (u - 1) : ℝ) < u := by exact_mod_cast hs₀u
        have hok : PairOK m α β (A.start x (u - 1), u) := by
          refine ⟨hs₀u, ?_, by simp only; linarith, by simp only; linarith⟩
          by_contra hmu
          have hmu' : (A.start x (u - 1) : ℝ) + m < u := by exact_mod_cast not_le.1 hmu
          linarith
        have := hmax _ ((dl_mem_candidates_iff hm hs₀S hstop).2 hok)
        omega
      · rw [htu]
  refine ⟨hpt, ?_⟩
  -- `o` is the start `s` of the last candidate
  have hso : A.stop x s ≤ s + m ∧ s < A.stop x s := ⟨htm, hst⟩
  have ho' := ho _ hpt
  cases o with
  | none => exact absurd hso (ho' s hsE)
  | some w =>
    obtain ⟨hwE, ⟨-, hwt⟩, hwmax⟩ := ho'
    have hsw := hwmax s hsE hso
    rcases hsw.lt_or_eq with hsw | rfl
    · exact (dl_no_inside hsb (hE.1 hwE) hsw hwt).elim
    · rfl

/-- `pick` reports a first pair that passes the scan test. -/
private theorem dl_pick_one {m : ℕ} {α β : ℝ} {o₂ : Option (ℕ × ℕ)} {st : ℕ × ℕ}
    (h : PairOK m α β st) : pick m α β (some st) o₂ = some st := by
  rw [pick, ite_eq_left ⟨st, rfl, h⟩]

/-- `pick` reports a second pair that passes the scan test when the first one fails. -/
private theorem dl_pick_two {m : ℕ} {α β : ℝ} {o₁ : Option (ℕ × ℕ)} {st : ℕ × ℕ}
    (h1 : ¬ ∃ st, o₁ = some st ∧ PairOK m α β st) (h : PairOK m α β st) :
    pick m α β o₁ (some st) = some st := by
  rw [pick, ite_eq_right h1, ite_eq_left ⟨st, rfl, h⟩]

/-- `pick` reports nothing when both pairs fail the scan test. -/
private theorem dl_pick_none {m : ℕ} {α β : ℝ} {o₁ o₂ : Option (ℕ × ℕ)}
    (h1 : ¬ ∃ st, o₁ = some st ∧ PairOK m α β st)
    (h2 : ¬ ∃ st, o₂ = some st ∧ PairOK m α β st) : pick m α β o₁ o₂ = none := by
  rw [pick, ite_eq_right h1, ite_eq_right h2]

/-- **The last scan from three capped delimiter searches** (`alg:atom-access`).  Let `E` be a
visible delimiter set at the mass cap `m` of `R`, and let `p` be the last element of `E` in
`[β - m, β)`, `q` the first one in `[β, β + m]` and, when `p` exists, `o` the last one in
`[p - m, p)`.  For a window of length at most `R`, the last scan reports the atom `[p, q)` if
that pair passes the scan test, otherwise the atom `[o, p)` if that pair passes, and otherwise
nothing; a reported atom carries its own payload. -/
theorem lastIn_eq_pick {R α β : ℝ} {m : ℕ} (hm : ∀ k : ℕ, (k : ℝ) ≤ 2 * R ↔ k ≤ m)
    (hαβ : β - α ≤ R) {E : Finset ℕ} (hE : A.VisibleSet x m E) {p q o : Option ℕ}
    (hp : IsMaxIn E (fun e => β - m ≤ (e : ℝ) ∧ (e : ℝ) < β) p)
    (hq : IsMinIn E (fun e => β ≤ (e : ℝ) ∧ (e : ℝ) ≤ β + m) q)
    (ho : ∀ u, p = some u → IsMaxIn E (fun e => u ≤ e + m ∧ e < u) o) :
    A.lastIn x R α β =
      (pick m α β (Option.map₂ Prod.mk p q) (Option.map₂ Prod.mk o p)).map
        fun st => (st.1, st.2, A.pay x st.1) := by
  by_cases h1 : ∃ st, Option.map₂ Prod.mk p q = some st ∧ PairOK m α β st
  · -- the first pair passes: `[p, q)` is the last candidate
    obtain ⟨⟨u, v⟩, hpq, hok⟩ := h1
    obtain ⟨rfl, rfl⟩ : p = some u ∧ q = some v := by
      cases p <;> cases q <;> simp_all
    rw [Option.map₂_some_some, dl_pick_one hok, Option.map_some]
    obtain ⟨huE, ⟨hu1, hu2⟩, humax⟩ := hp
    obtain ⟨hvE, ⟨hv1, hv2⟩, hvmin⟩ := hq
    have hatom := hE.consecutive huE hvE hok.1 hok.2.1 fun e he ⟨he1, he2⟩ => by
      have he1' : (u : ℝ) < e := by exact_mod_cast he1
      have he2' : (e : ℝ) < v := by exact_mod_cast he2
      rcases lt_or_ge (e : ℝ) β with h | h
      · exact absurd (humax e he ⟨by linarith, h⟩) (not_le.2 he1)
      · exact absurd (hvmin e he ⟨h, by linarith⟩) (not_le.2 he2)
    have huC := (dl_mem_candidates_iff hm hatom.1 hatom.2).2 hok
    rw [lastIn_eq_of huC fun s' hs' => ?_, locate, start_of_mem (mem_starts.1 hatom.1).1,
      hatom.2]
    -- a later atom starts at or after `q ≥ β`, so its center is not below `β`
    by_contra hlt
    have hvs : v ≤ s' := hatom.2 ▸ stop_le (mem_starts.1 (mem_candidates.1 hs').1).1 (not_le.1 hlt)
    obtain ⟨hs'S, -, -, hok'⟩ := dl_cand hm hE hs'
    have := hok'.2.2.2
    have hvs' : (v : ℝ) ≤ s' := by exact_mod_cast hvs
    have hst' : (s' : ℝ) < A.stop x s' := by exact_mod_cast hok'.1
    simp only at this
    linarith
  by_cases h2 : ∃ st, Option.map₂ Prod.mk o p = some st ∧ PairOK m α β st
  · -- only the second pair passes: `[o, p)` is the last candidate
    obtain ⟨⟨w, u⟩, hop, hok⟩ := h2
    obtain ⟨rfl, rfl⟩ : o = some w ∧ p = some u := by
      cases o <;> cases p <;> simp_all
    rw [Option.map₂_some_some, dl_pick_two h1 hok, Option.map_some]
    obtain ⟨hwE, -, hwmax⟩ := ho u rfl
    obtain ⟨huE, ⟨hu1, -⟩, humax⟩ := id hp
    have hatom := hE.consecutive hwE huE hok.1 hok.2.1 fun e he ⟨he1, he2⟩ =>
      absurd (hwmax e he ⟨by have := hok.2.1; omega, he2⟩) (not_le.2 he1)
    have hwC := (dl_mem_candidates_iff hm hatom.1 hatom.2).2 hok
    rw [lastIn_eq_of hwC fun s' hs' => ?_, locate, start_of_mem (mem_starts.1 hatom.1).1,
      hatom.2]
    -- a later candidate would end in `(p, β)`, against the maximality of `p`
    by_contra hlt
    have hus : u ≤ s' := hatom.2 ▸ stop_le (mem_starts.1 (mem_candidates.1 hs').1).1 (not_le.1 hlt)
    obtain ⟨-, -, ht'E, hok'⟩ := dl_cand hm hE hs'
    have ht'β := dl_stop_lt hm hE hp hq h1 hs'
    have hut : (u : ℝ) < A.stop x s' := by exact_mod_cast hus.trans_lt hok'.1
    have := humax _ ht'E ⟨by linarith, ht'β⟩
    have := hok'.1
    omega
  · -- neither pair passes: there is no candidate
    rw [dl_pick_none h1 h2, Option.map_none, lastIn_eq_none_iff]
    by_contra hne
    have hC := nonempty_iff_ne_empty.2 hne
    have hsC := max'_mem _ hC
    have hmax : ∀ s' ∈ A.candidates x R α β, s' ≤ (A.candidates x R α β).max' hC :=
      fun s' hs' => le_max' _ _ hs'
    obtain ⟨hpt, hos⟩ := dl_op_of_last hm hαβ hE hp ho hsC hmax (dl_stop_lt hm hE hp hq h1 hsC)
    exact h2 ⟨_, by rw [hpt, hos, Option.map₂_some_some], (dl_cand hm hE hsC).2.2.2⟩

end MonoidProduct.HiddenAtoms.Partition
