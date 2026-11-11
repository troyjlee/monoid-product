import MonoidProduct.Tropical.HiddenAtoms.Interface
import MonoidProduct.Tropical.ProfileCompose

set_option linter.style.header false

/-!
# A size-capped scanner gives the containing-atom locator

In the strong hidden-atom interface `hid:strong-interface` of
`square-root-products-and-optimization.tex`, the size-capped center scanner is
assumed in addition to the containing-atom locator.  The locator is in fact a
consequence of the scanner, with a universal constant:
`HasScanner.hasLocator` turns a scanner with coefficient `κ` into a locator with
coefficient `16 κ`, on the same physical oracle.

## The search

Fix a host tick `q`, and let `[s, t)` be its atom, of mass `d`.  Stage
`k = 0, 1, …` works at the public scale `R = 2 ^ k` and makes two scans around the
real point `q + 1/2` (`probe`): the last atom with center in
`[q + 1/2 - R, q + 1/2)` and the first atom with center in `[q + 1/2, q + 1/2 + R)`,
both with mass at most `2R`.  A reported atom `[s', t')` with `s' ≤ q < t'` is the
atom of `q` (`eq_locate_of_covers`).  The search stops at the first stage where
one of the two reported atoms contains `q`; later stages make no call
(`stage`).

* As soon as `d ≤ 2R`, one of the two scans reports the atom of `q`
  (`hits_of_mass_le`): if its center is left of `q + 1/2` it is the last
  eligible atom on the left, otherwise the first eligible atom on the right.
* Hence a stage `k` is reached only when `2 ^ k ≤ d` (`two_pow_le_mass`), and the
  stages actually reached cost at most `2κ ∑_{2^k ≤ d} √(2^k) ≤ 8κ√d`
  (`sum_stageCost_le`, from `sum_sqrt_two_pow_le`).
* The horizon `hi - lo + 1` is public, and the search succeeds before it.

## Composition

`HasProfile.seq` (in `ProfileCompose`) is one exact-history step without
finiteness of the first output type.  The history of
the search (`history`) has the profile of the stages it actually selects
(`hasProfile_history`): on each fiber of the earlier history the next stage is
either constant or the two scans at the public scale.  The located atom is a
function of the history, and the final output mask doubles its profile.
-/

namespace MonoidProduct.HiddenAtoms

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory Finset

/-! ## Geometric sums over doubling scales -/

/-- The square roots of the doubling scales sum to at most four times the last. -/
theorem sum_sqrt_two_pow_le (K : ℕ) :
    ∑ k ∈ range (K + 1), Real.sqrt (2 ^ k) ≤ 4 * Real.sqrt (2 ^ K) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [sum_range_succ]
    have ha := Real.sqrt_nonneg ((2 : ℝ) ^ K)
    have hb := Real.sqrt_nonneg ((2 : ℝ) ^ (K + 1))
    have ha2 := Real.sq_sqrt (pow_nonneg zero_le_two K : (0 : ℝ) ≤ 2 ^ K)
    have hb2 : Real.sqrt (2 ^ (K + 1)) ^ 2 = 2 * 2 ^ K := by
      rw [Real.sq_sqrt (by positivity), pow_succ, mul_comm]
    have hpos : (0 : ℝ) < 2 ^ K := pow_pos two_pos K
    have key : 4 * Real.sqrt (2 ^ K) ≤ 3 * Real.sqrt (2 ^ (K + 1)) := by nlinarith
    linarith

/-- The square roots of the doubling scales up to `m` sum to at most `4 √m`. -/
theorem sum_sqrt_two_pow_le_of_le {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    ∑ k ∈ range n, (if 2 ^ k ≤ m then Real.sqrt (2 ^ k) else 0) ≤ 4 * Real.sqrt m := by
  rw [← sum_filter]
  calc ∑ k ∈ range n with 2 ^ k ≤ m, Real.sqrt (2 ^ k)
      ≤ ∑ k ∈ range (Nat.log 2 m + 1), Real.sqrt (2 ^ k) := by
        refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => Real.sqrt_nonneg _
        rw [mem_filter] at hk
        exact mem_range.2 (Nat.lt_succ_of_le ((Nat.le_log_iff_pow_le one_lt_two hm).2 hk.2))
    _ ≤ 4 * Real.sqrt (2 ^ Nat.log 2 m) := sum_sqrt_two_pow_le _
    _ ≤ 4 * Real.sqrt m := by
        gcongr
        exact_mod_cast Nat.pow_log_le_self 2 hm

namespace Partition

variable {X P : Type} (A : Partition X P)

/-! ## The doubling search -/

/-- **The two scans of stage `k`** around the tick `q`, at the scale `2 ^ k`: the
last atom with center in `[q + 1/2 - 2^k, q + 1/2)` and the first atom with center
in `[q + 1/2, q + 1/2 + 2^k)`, both with mass at most `2 · 2^k`. -/
noncomputable def probe (x : X) (q k : ℕ) : Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P) :=
  (A.lastIn x (2 ^ k) ((q : ℝ) + 1 / 2 - 2 ^ k) ((q : ℝ) + 1 / 2),
    A.firstIn x (2 ^ k) ((q : ℝ) + 1 / 2) ((q : ℝ) + 1 / 2 + 2 ^ k))

/-- A reported atom `[s', t')` contains the tick `q`. -/
def Covers (q : ℕ) (o : Option (ℕ × ℕ × P)) : Prop :=
  ∃ w, o = some w ∧ w.1 ≤ q ∧ q < w.2.1

/-- One of the two scans of stage `k` reports an atom containing `q`. -/
def Hits (x : X) (q k : ℕ) : Prop :=
  Covers q (A.probe x q k).1 ∨ Covers q (A.probe x q k).2

/-- Some stage before `n` reports an atom containing `q`. -/
def Found (x : X) (q n : ℕ) : Prop := ∃ k < n, A.Hits x q k

open Classical in
/-- The output of stage `k`: a known constant (no call) once the atom of `q` has
been found, otherwise the two scans. -/
noncomputable def stage (x : X) (q k : ℕ) : Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P) :=
  if A.Found x q k then (none, none) else A.probe x q k

/-- The retained history of the first `n` stages. -/
noncomputable def history (x : X) (q n : ℕ) : List (Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P)) :=
  (List.range n).map (A.stage x q)

open Classical in
/-- The cost of stage `k`: two scans at the scale `2 ^ k`, or nothing once found. -/
noncomputable def stageCost (κ : ℝ) (x : X) (q k : ℕ) : ℝ :=
  if A.Found x q k then 0 else 2 * (κ * Real.sqrt (2 ^ k))

variable {A} {x y : X} {q : ℕ}

/-- Every tick of a genuine atom has that atom. -/
theorem locate_eq_of_mem_starts {s : ℕ} (hs : s ∈ A.starts x) (h1 : A.start x s ≤ q)
    (h2 : q < A.stop x s) : A.locate x q = A.locate x s := by
  obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
  have e1 := start_eq_start (lo_le_of_mem hsb) h1 h2
  have e2 := stop_eq_stop hsh h1 h2
  simp only [locate, e1, e2]

/-- **A reported atom containing `q` is the atom of `q`.** -/
theorem eq_locate_of_covers {R a b : ℝ} {w : ℕ × ℕ × P}
    (hw : ∃ s ∈ A.candidates x R a b, w = A.locate x s) (h1 : w.1 ≤ q) (h2 : q < w.2.1) :
    w = A.locate x q := by
  obtain ⟨s, hs, rfl⟩ := hw
  exact (locate_eq_of_mem_starts (candidates_subset hs) h1 h2).symm

/-- Two inputs with the same scans at a stage that hits have the same atom at `q`. -/
theorem locate_eq_of_hits {k : ℕ} (hx : A.Hits x q k) (hxy : A.probe x q k = A.probe y q k) :
    A.locate x q = A.locate y q := by
  rcases hx with ⟨w, hw, h1, h2⟩ | ⟨w, hw, h1, h2⟩
  · have hw' : (A.probe y q k).1 = some w := by rw [← hxy]; exact hw
    simp only [probe] at hw hw'
    exact (eq_locate_of_covers (lastIn_eq_some hw) h1 h2).symm.trans
      (eq_locate_of_covers (lastIn_eq_some hw') h1 h2)
  · have hw' : (A.probe y q k).2 = some w := by rw [← hxy]; exact hw
    simp only [probe] at hw hw'
    exact (eq_locate_of_covers (firstIn_eq_some hw) h1 h2).symm.trans
      (eq_locate_of_covers (firstIn_eq_some hw') h1 h2)

/-- **A stage at a large enough scale finds the atom**: if the atom of `q` has mass
at most `2 · 2^k`, one of the two scans of stage `k` reports it. -/
theorem hits_of_mass_le (hq : A.lo ≤ q) (hq' : q < A.hi) {k : ℕ}
    (hm : A.mass x q ≤ 2 * 2 ^ k) : A.Hits x q k := by
  have hsb : A.start x q ∈ A.bd x := start_mem hq
  have hsq : A.start x q ≤ q := start_le_self
  have hqt : q < A.stop x q := lt_stop hq'
  have hss : A.start x q ∈ A.starts x := mem_starts.2 ⟨hsb, hsq.trans_lt hq'⟩
  have hst : A.stop x (A.start x q) = A.stop x q := stop_start hq'
  have hc1 : (A.locate x (A.start x q)).1 ≤ q := by
    change A.start x (A.start x q) ≤ q
    rw [start_of_mem hsb]
    exact hsq
  have hc2 : q < (A.locate x (A.start x q)).2.1 := by
    change q < A.stop x (A.start x q)
    rw [hst]
    exact hqt
  have hms : A.mass x (A.start x q) = A.stop x q - A.start x q := by
    rw [mass_of_mem hsb, hst]
  have hmR : (A.mass x (A.start x q) : ℝ) ≤ 2 * 2 ^ k := by
    rw [hms]
    exact_mod_cast hm
  have hmR' : (A.stop x q : ℝ) - A.start x q ≤ 2 * 2 ^ k := by
    rw [hms, Nat.cast_sub (hsq.trans hqt.le)] at hmR
    exact hmR
  have hcen : A.center x (A.start x q) = ((A.start x q : ℝ) + A.stop x q) / 2 := by
    rw [center, hst]
  have hsqR : (A.start x q : ℝ) ≤ q := by exact_mod_cast hsq
  have hqtR : (q : ℝ) + 1 ≤ A.stop x q := by exact_mod_cast hqt
  unfold Hits Covers
  by_cases hz : A.center x (A.start x q) < q + 1 / 2
  · refine Or.inl ⟨_, ?_, hc1, hc2⟩
    have hmem : A.start x q ∈
        A.candidates x (2 ^ k) ((q : ℝ) + 1 / 2 - 2 ^ k) ((q : ℝ) + 1 / 2) :=
      mem_candidates.2 ⟨hss, by rw [hcen]; linarith, hz, hmR⟩
    refine lastIn_eq_of hmem fun s' hs' => ?_
    obtain ⟨hs'1, -, hs'2, -⟩ := mem_candidates.1 hs'
    have h3 := start_lt_center hs'1
    have h4 : s' ≤ q := by
      by_contra h5
      have h6 : (q : ℝ) + 1 ≤ s' := by exact_mod_cast not_le.1 h5
      linarith
    exact le_start (mem_starts.1 hs'1).1 h4
  · refine Or.inr ⟨_, ?_, hc1, hc2⟩
    have hz' : (q : ℝ) + 1 / 2 ≤ A.center x (A.start x q) := not_lt.1 hz
    have hmem : A.start x q ∈
        A.candidates x (2 ^ k) ((q : ℝ) + 1 / 2) ((q : ℝ) + 1 / 2 + 2 ^ k) :=
      mem_candidates.2 ⟨hss, hz', by rw [hcen]; linarith, hmR⟩
    refine firstIn_eq_of hmem fun s' hs' => ?_
    obtain ⟨hs'1, hs'2, -, -⟩ := mem_candidates.1 hs'
    exact le_of_le_center hsb hs'1 (by linarith)

theorem not_found_zero : ¬ A.Found x q 0 := fun ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _)

theorem found_succ {n : ℕ} : A.Found x q (n + 1) ↔ A.Found x q n ∨ A.Hits x q n := by
  constructor
  · rintro ⟨k, hk, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact Or.inl ⟨k, hk, h⟩
    · exact Or.inr h
  · rintro (⟨k, hk, h⟩ | h)
    · exact ⟨k, hk.trans (Nat.lt_succ_self n), h⟩
    · exact ⟨n, Nat.lt_succ_self n, h⟩

/-- A successful search has a first successful stage. -/
theorem exists_first {n : ℕ} (h : A.Found x q n) :
    ∃ k < n, ¬ A.Found x q k ∧ A.Hits x q k := by
  induction n with
  | zero => exact absurd h not_found_zero
  | succ n ih =>
    by_cases hn : A.Found x q n
    · obtain ⟨k, hk, hk'⟩ := ih hn
      exact ⟨k, hk.trans (Nat.lt_succ_self n), hk'⟩
    · exact ⟨n, Nat.lt_succ_self n, hn, (found_succ.1 h).resolve_left hn⟩

/-- Whether the atom was found before stage `n` is determined by the history. -/
theorem found_congr {n : ℕ} (h : ∀ k < n, A.stage x q k = A.stage y q k) :
    A.Found x q n ↔ A.Found y q n := by
  induction n with
  | zero => exact ⟨fun h => absurd h not_found_zero, fun h => absurd h not_found_zero⟩
  | succ n ih =>
    have ih' := ih fun k hk => h k (hk.trans (Nat.lt_succ_self n))
    rw [found_succ, found_succ]
    by_cases hn : A.Found x q n
    · exact ⟨fun _ => Or.inl (ih'.1 hn), fun _ => Or.inl hn⟩
    · have hn' : ¬ A.Found y q n := fun h' => hn (ih'.2 h')
      have hs := h n (Nat.lt_succ_self n)
      simp only [stage, hn, hn', ↓reduceIte] at hs
      simp only [hn, hn', false_or, Hits, hs]

theorem history_eq_iff {n : ℕ} :
    A.history x q n = A.history y q n ↔ ∀ k < n, A.stage x q k = A.stage y q k := by
  simp only [history, List.map_inj_left, List.mem_range]

/-- **A stage is reached only at a scale not above the mass.** -/
theorem two_pow_le_mass (hq : A.lo ≤ q) (hq' : q < A.hi) {k : ℕ} (h : ¬ A.Found x q k) :
    2 ^ k ≤ A.mass x q := by
  cases k with
  | zero =>
    rw [pow_zero]
    exact mass_pos hq'
  | succ k =>
    have hk : ¬ A.Hits x q k := fun h' => h (found_succ.2 (Or.inr h'))
    by_contra hlt
    rw [pow_succ] at hlt
    exact hk (hits_of_mass_le hq hq' (by omega))

theorem stageCost_le {κ : ℝ} (hκ : 0 ≤ κ) (hq : A.lo ≤ q) (hq' : q < A.hi) (k : ℕ) :
    A.stageCost κ x q k ≤
      if 2 ^ k ≤ A.mass x q then 2 * (κ * Real.sqrt (2 ^ k)) else 0 := by
  have h0 : 0 ≤ 2 * (κ * Real.sqrt (2 ^ k)) := by positivity
  unfold stageCost
  by_cases hF : A.Found x q k
  · simp only [hF, ↓reduceIte]
    split_ifs
    exacts [h0, le_rfl]
  · simp only [hF, ↓reduceIte, two_pow_le_mass hq hq' hF, le_refl]

/-- **The stages actually reached cost at most `8 κ √d`** in total. -/
theorem sum_stageCost_le {κ : ℝ} (hκ : 0 ≤ κ) (hq : A.lo ≤ q) (hq' : q < A.hi) (n : ℕ) :
    ∑ k ∈ range n, A.stageCost κ x q k ≤ 8 * κ * Real.sqrt (A.mass x q) := by
  have hm : A.mass x q ≠ 0 := (mass_pos hq').ne'
  calc ∑ k ∈ range n, A.stageCost κ x q k
      ≤ ∑ k ∈ range n, (if 2 ^ k ≤ A.mass x q then 2 * (κ * Real.sqrt (2 ^ k)) else 0) :=
        sum_le_sum fun k _ => stageCost_le hκ hq hq' k
    _ = 2 * κ * ∑ k ∈ range n, (if 2 ^ k ≤ A.mass x q then Real.sqrt (2 ^ k) else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
    _ ≤ 2 * κ * (4 * Real.sqrt (A.mass x q)) :=
        mul_le_mul_of_nonneg_left (sum_sqrt_two_pow_le_of_le hm n) (by linarith)
    _ = 8 * κ * Real.sqrt (A.mass x q) := by ring

/-! ## Composition -/

variable {I S : Type} [Fintype I] [DecidableEq S] [Fintype X] [DecidableEq P]

/-- Decidable equality of search histories.  Unaided instance search exceeds its size
bound on this type. -/
local instance instDecidableEqHistory :
    DecidableEq (List (Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P))) :=
  @instDecidableEqList _ inferInstance

/-- On every fiber of the earlier history, a stage is either constant (the atom
was already found) or the two scans at the public scale. -/
theorem hasProfile_stage {read : X → I → S} {κ : ℝ} (h : A.HasScanner read κ) (q n : ℕ)
    (H : List (Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P))) :
    HasProfile (fun z : {x // A.history x q n = H} => read z.1) (fun z => A.stage z.1 q n)
      (fun z => A.stageCost κ z.1 q n) := by
  classical
  rcases isEmpty_or_nonempty {x // A.history x q n = H} with hE | ⟨⟨z₀, hz₀⟩⟩
  · exact hasProfile_of_isEmpty _ _ _
  have hF (z : {x // A.history x q n = H}) : A.Found z.1 q n ↔ A.Found z₀ q n :=
    found_congr (history_eq_iff.1 (z.2.trans hz₀.symm))
  by_cases h0 : A.Found z₀ q n
  · refine (HasProfile.const _ _ fun z w => ?_).mono fun z => ?_
    · simp only [stage, (hF z).2 h0, (hF w).2 h0, ↓reduceIte]
    · simp only [stageCost, (hF z).2 h0, ↓reduceIte, le_refl]
  · have hn (z : {x // A.history x q n = H}) : ¬ A.Found z.1 q n := fun h' => h0 ((hF z).1 h')
    have hR : (0 : ℝ) < 2 ^ n := by positivity
    have hl := (h (2 ^ n) ((q : ℝ) + 1 / 2 - 2 ^ n) ((q : ℝ) + 1 / 2) hR (by linarith)).2
    have hf := (h (2 ^ n) ((q : ℝ) + 1 / 2) ((q : ℝ) + 1 / 2 + 2 ^ n) hR (by linarith)).1
    have hp := (hl.comap (Subtype.val : {x // A.history x q n = H} → X)).pair
      (hf.comap (Subtype.val : {x // A.history x q n = H} → X))
    refine (hp.ofKer fun z w => ?_).mono fun z => ?_
    · simp only [stage, hn z, hn w, ↓reduceIte, probe]
    · simp only [stageCost, hn z, ↓reduceIte]
      linarith

/-- **The history of the search** has, at every input, the sum of the profiles of
the stages that input actually reaches. -/
theorem hasProfile_history {read : X → I → S} {κ : ℝ} (h : A.HasScanner read κ) (q n : ℕ) :
    HasProfile read (fun x => A.history x q n)
      (fun x => ∑ k ∈ range n, A.stageCost κ x q k) := by
  classical
  induction n with
  | zero =>
    exact (HasProfile.const read (fun x => A.history x q 0) fun _ _ => rfl).mono fun _ => by simp
  | succ n ih =>
    refine ((ih.seq (g := fun x => A.stage x q n) (d := fun x => A.stageCost κ x q n)
      (hasProfile_stage h q n)).ofKer fun x y => ?_).mono fun x => ?_
    · rw [Prod.mk.injEq, history_eq_iff, history_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact h1 k hk
        · exact h2
      · intro h'
        exact ⟨fun k hk => h' k (hk.trans (Nat.lt_succ_self n)), h' n (Nat.lt_succ_self n)⟩
    · simp only [sum_range_succ, le_refl]

/-- **A size-capped scanner gives the containing-atom locator.**  If both scans
of every public window of length at most `R` cost `κ √R`, then the atom containing
any public host tick, with its endpoints and payload, costs `16 κ √d` at every input
whose atom there has mass `d`, on the same physical oracle.  The proof is a
doubling search over the scales `2 ^ k`, stopped at the first scale whose scans
report the atom. -/
theorem HasScanner.hasLocator {read : X → I → S} {κ : ℝ} (h : A.HasScanner read κ)
    (hκ : 0 ≤ κ) : A.HasLocator read (16 * κ) := by
  classical
  intro q hq hq'
  have hdet : ∀ x y, A.history x q (A.hi - A.lo + 1) = A.history y q (A.hi - A.lo + 1) →
      A.locate x q = A.locate y q := by
    intro x y hxy
    have hst := history_eq_iff.1 hxy
    have hT : A.Found x q (A.hi - A.lo + 1) := by
      refine ⟨A.hi - A.lo, Nat.lt_succ_self _, hits_of_mass_le hq hq' ?_⟩
      have h1 : A.mass x q ≤ A.hi - A.lo := by
        have := lo_le_start (x := x) hq
        have := stop_le_hi (A := A) (x := x) (p := q)
        rw [mass]
        omega
      have h2 : A.hi - A.lo < 2 ^ (A.hi - A.lo) := Nat.lt_two_pow_self
      omega
    obtain ⟨k, hk, hnk, hhk⟩ := exists_first hT
    have hny : ¬ A.Found y q k := fun h' =>
      hnk ((found_congr fun j hj => hst j (hj.trans hk)).2 h')
    have hs := hst k hk
    simp only [stage, hnk, hny, ↓reduceIte] at hs
    exact locate_eq_of_hits hhk hs
  refine ((hasProfile_history h q _).output _ hdet).mono fun x => ?_
  have := sum_stageCost_le (x := x) hκ hq hq' (A.hi - A.lo + 1)
  linarith

end Partition

end MonoidProduct.HiddenAtoms
