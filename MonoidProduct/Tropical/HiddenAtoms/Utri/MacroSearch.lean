import MonoidProduct.Tropical.HiddenAtoms.Utri.Sources

set_option linter.style.header false

/-!
# The doubling search for the macro-atom of a point

The search part of `hid:macro-locator` of `square-root-products-and-optimization.tex`, for
pure letters of width `k + 4`, assuming the full products of pure width `k + 3`.  Throughout,
`q` is a fixed node, the last hull of the inputs considered (`IsLastHull`), and `p` a host
tick.

* `round A L τ q p r x`: at scale `R = 2^r`, the last hull midpoint in the left window
  `[max lo (p + 1 - R), min (p + 1) (nmid q))` and the first in the right window
  `[p + 1, min (p + 1 + R) (nmid q))`, among hulls of length at most `2R` (height at most
  `r + 1`), by `lastMid` and `firstMid`.  Clipping at `q`'s midpoint excludes `q` and keeps
  every hull left of `q`.
* `Done A q p r o`: each side found a midpoint, or its window reaches the sentinel (the host's
  left end on the left, `q`'s midpoint on the right).  `leftEnd`, `rightEnd`: the found
  midpoints, or the sentinels `lo` and `hi`.
* `search A L τ q p r x`: the transcript of the rounds from scale `2^r` up to the first
  decisive one (and at most up to scale `2^D`); `firstDone` is the index of its last round
  (`getLast_search`), and it is at most any decisive round (`firstDone_le_of_done`).  The
  correctness of the rounds is `MacroRound`.
* `hasProfile_search`: round `j` costs `800 accConst C (1 + K) c √(2^(j+1))` (two midpoint
  scans), and the transcript has the profile `5000 accConst C (1 + K) c √(2^firstDone)` at
  every input: the round costs sum geometrically up to the input's last round.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.ExactHistory

section Semantics

variable {k D : ℕ} {X P : Type} (A : Partition X P) (L : ℕ × ℕ × P → TMat (k + 4)) (τ : ℝ)
  (q : DyadicNode D)

/-- The left end of the left search window at scale `2^r`. -/
def leftLo (p r : ℕ) : ℕ := max A.lo (p + 1 - 2 ^ r)

/-- The right end of the left search window: midpoints at most `p` and below `q`'s midpoint
(the window is empty when this falls below its left end). -/
def leftHi (p r : ℕ) : ℕ := max (leftLo A p r) (min (p + 1) (nmid A q))

/-- The right end of the right search window `[p + 1, rightHi)`: midpoints above `p`, within
distance `2^r`, below `q`'s midpoint. -/
def rightHi (p r : ℕ) : ℕ := max (p + 1) (min (p + 1 + 2 ^ r) (nmid A q))

/-- **One round of the search** at scale `2^r`: the last hull midpoint at most `p` and the
first above `p`, within distance `2^r` and below `q`'s midpoint, among hulls of height at most
`r + 1`. -/
noncomputable def round (p r : ℕ) (x : X) : Option (DyadicNode D) × Option (DyadicNode D) :=
  (lastMid A L τ x (leftLo A p r) (leftHi A q p r) (r + 1),
    firstMid A L τ x (p + 1) (rightHi A q p r) (r + 1))

/-- **A decisive round**: each side found a midpoint, or its window reaches the sentinel. -/
def Done (p r : ℕ) (o : Option (DyadicNode D) × Option (DyadicNode D)) : Prop :=
  (o.1.isSome = true ∨ p + 1 ≤ A.lo + 2 ^ r) ∧ (o.2.isSome = true ∨ nmid A q ≤ p + 1 + 2 ^ r)

instance (p r : ℕ) (o : Option (DyadicNode D) × Option (DyadicNode D)) :
    Decidable (Done A q p r o) := by
  unfold Done
  infer_instance

/-- The left macro boundary named by a round: the found midpoint, or the host's left end. -/
def leftEnd (o : Option (DyadicNode D) × Option (DyadicNode D)) : ℕ := o.1.elim A.lo (nmid A)

/-- The right macro boundary named by a round: the found midpoint, or the host's right end. -/
def rightEnd (o : Option (DyadicNode D) × Option (DyadicNode D)) : ℕ := o.2.elim A.hi (nmid A)

/-- **The doubling search** from scale `2^r`: the transcript of the rounds up to the first
decisive one, and at most up to scale `2^D`. -/
noncomputable def search (p r : ℕ) (x : X) :
    List (Option (DyadicNode D) × Option (DyadicNode D)) :=
  round A L τ q p r x ::
    (if Done A q p r (round A L τ q p r x) ∨ D ≤ r then [] else search p (r + 1) x)
termination_by D - r

/-- The index of the last round of the search from scale `1`. -/
noncomputable def firstDone (p : ℕ) (x : X) : ℕ := (search A L τ q p 0 x).length - 1

variable {A L τ q} {x : X}

/-- The transcript from scale `2^r`: its last round is at index `r + length - 1`, which is at
most `max r D` and at most any decisive round from `r` on. -/
private theorem ms_spec (p r : ℕ) (x : X) :
    (search A L τ q p r x).getLast? =
      some (round A L τ q p (r + (search A L τ q p r x).length - 1) x) ∧
    r + (search A L τ q p r x).length - 1 ≤ max r D ∧
    ∀ j, r ≤ j → Done A q p j (round A L τ q p j x) →
      r + (search A L τ q p r x).length - 1 ≤ j := by
  rw [search.eq_1]
  split_ifs with h
  · refine ⟨by simp, by simp, fun j hj _ => by simpa using hj⟩
  · obtain ⟨ih₁, ih₂, ih₃⟩ := ms_spec p (r + 1) x
    have hne : search A L τ q p (r + 1) x ≠ [] := by rw [search.eq_1]; simp
    obtain ⟨b, l, hbl⟩ := List.exists_cons_of_ne_nil hne
    have hlen : (search A L τ q p (r + 1) x).length ≠ 0 := by simpa using hne
    have e : r + (round A L τ q p r x :: search A L τ q p (r + 1) x).length - 1 =
        r + 1 + (search A L τ q p (r + 1) x).length - 1 := by
      simp only [List.length_cons]; omega
    rw [e]
    refine ⟨?_, ?_, fun j hj hd => ?_⟩
    · rw [hbl, List.getLast?_cons_cons, ← hbl, ih₁]
    · have : ¬ D ≤ r := fun h' => h (Or.inr h')
      have := le_max_iff.1 ih₂
      omega
    · rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact absurd (Or.inl hd) h
      · exact ih₃ j hj hd
termination_by D - r
decreasing_by omega

/-- **The last round of the transcript** is the round at `firstDone`. -/
theorem getLast_search (p : ℕ) (h : search A L τ q p 0 x ≠ []) :
    (search A L τ q p 0 x).getLast h = round A L τ q p (firstDone A L τ q p x) x := by
  have := (ms_spec (A := A) (L := L) (τ := τ) (q := q) p 0 x).1
  rw [List.getLast?_eq_some_getLast h, zero_add] at this
  exact Option.some_injective _ this

theorem firstDone_le (p : ℕ) : firstDone A L τ q p x ≤ D := by
  have := (ms_spec (A := A) (L := L) (τ := τ) (q := q) p 0 x).2.1
  rw [zero_add, Nat.zero_max] at this
  exact this

/-- The search stops no later than any decisive round. -/
theorem firstDone_le_of_done {p r : ℕ} (h : Done A q p r (round A L τ q p r x)) :
    firstDone A L τ q p x ≤ r := by
  have := (ms_spec (A := A) (L := L) (τ := τ) (q := q) p 0 x).2.2 r (Nat.zero_le r) h
  rw [zero_add] at this
  exact this

end Semantics

section Cost

variable {k D : ℕ} {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I] [DecidableEq S]
  {A : Partition X P} {read : X → I → S} {c K C : ℝ} {L : ℕ × ℕ × P → TMat (k + 4)}

/-- **One round** costs two midpoint scans at height `r + 1`. -/
theorem hasProfile_round (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ) (q : DyadicNode D)
    {p : ℕ} (hp : A.lo ≤ p) (hpD : p < A.lo + 2 ^ D) (r : ℕ) :
    HasProfile read (round A L τ q p r)
      (fun _ => 800 * accConst C * (1 + K) * c * Real.sqrt ((2 : ℝ) ^ (r + 1))) := by
  classical
  have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
  have hq := nhi_le_of_le (A := A) q
  have hq' := nhi_eq (A := A) q
  have hm : nmid A q ≤ A.lo + 2 ^ D := by unfold nmid; omega
  refine ((hasProfile_lastMid hP hC hc hK hS hL τ (a := leftLo A p r) (b := leftHi A q p r)
    (h := r + 1) ?_ ?_ ?_ ?_).pair (hasProfile_firstMid hP hC hc hK hS hL τ (a := p + 1)
    (b := rightHi A q p r) (h := r + 1) ?_ ?_ ?_ ?_)).mono fun _ => le_of_eq (by ring)
  all_goals (try simp only [rightHi, leftHi, leftLo]); omega

/-- The transcript from scale `2^r` costs the rounds it runs. -/
private theorem ms_hasProfile_from (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hK : 0 ≤ K) (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ)
    (q : DyadicNode D) {p : ℕ} (hp : A.lo ≤ p) (hpD : p < A.lo + 2 ^ D) (r : ℕ) :
    HasProfile read (search A L τ q p r)
      (fun x => ∑ j ∈ Ico r (r + (search A L τ q p r x).length),
        800 * accConst C * (1 + K) * c * Real.sqrt ((2 : ℝ) ^ (j + 1))) := by
  classical
  have hseq := (hasProfile_round hP hC hc hK hS hL τ q hp hpD r).seq
    (g := fun x => if Done A q p r (round A L τ q p r x) ∨ D ≤ r then []
      else search A L τ q p (r + 1) x)
    (d := fun x => if Done A q p r (round A L τ q p r x) ∨ D ≤ r then 0
      else ∑ j ∈ Ico (r + 1) (r + 1 + (search A L τ q p (r + 1) x).length),
        800 * accConst C * (1 + K) * c * Real.sqrt ((2 : ℝ) ^ (j + 1))) fun o => by
    by_cases ho : Done A q p r o ∨ D ≤ r
    · refine (HasProfile.const _ _ fun z z' => by
        simp only [z.2, z'.2, ho, ↓reduceIte]).mono fun z => ?_
      simp only [z.2, ho, ↓reduceIte, le_refl]
    · have hD : ¬ D ≤ r := fun h => ho (Or.inr h)
      have ih := ms_hasProfile_from hP hC hc hK hS hL τ q hp hpD (r + 1)
      refine ((ih.comap Subtype.val).ofKer fun z z' => ?_).mono fun z => ?_
      · simp only [z.2, z'.2, ho, ↓reduceIte]
      · simp only [z.2, ho, ↓reduceIte, le_refl]
  refine (hseq.ofKer fun x y => ?_).mono fun x => ?_
  · rw [search.eq_1 A L τ q p r x, search.eq_1 A L τ q p r y, List.cons.injEq, Prod.mk.injEq]
  · rw [search.eq_1 A L τ q p r x]
    split_ifs with h
    · simp
    · rw [List.length_cons, show r + ((search A L τ q p (r + 1) x).length + 1) =
          r + 1 + (search A L τ q p (r + 1) x).length by ring,
        Finset.sum_eq_sum_Ico_succ_bot (show r < r + 1 + (search A L τ q p (r + 1) x).length
          by omega)]
termination_by D - r
decreasing_by omega

/-- The round costs sum geometrically: `∑_{j ≤ n} 800 √(2^(j+1)) ≤ 5000 √(2^n)`. -/
private theorem ms_geom (n : ℕ) :
    ∑ j ∈ range (n + 1), 800 * Real.sqrt ((2 : ℝ) ^ (j + 1)) ≤
      5000 * Real.sqrt ((2 : ℝ) ^ n) := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg (2 : ℝ)
  induction n with
  | zero => simp; nlinarith
  | succ n ih =>
    rw [sum_range_succ]
    have e1 : Real.sqrt ((2 : ℝ) ^ (n + 1 + 1)) = 2 * Real.sqrt ((2 : ℝ) ^ n) := by
      rw [pow_succ, pow_succ, mul_assoc, Real.sqrt_mul (by positivity),
        show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring
    have e2 : Real.sqrt ((2 : ℝ) ^ (n + 1)) = Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ n) := by
      rw [pow_succ, Real.sqrt_mul (by positivity)]
      ring
    have h3 : (1.32 : ℝ) ≤ Real.sqrt 2 := by nlinarith
    have h4 := Real.sqrt_nonneg ((2 : ℝ) ^ n)
    rw [e1, e2]
    nlinarith

/-- **The doubling search** has the profile of its last scale. -/
theorem hasProfile_search (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ) (q : DyadicNode D)
    {p : ℕ} (hp : A.lo ≤ p) (hpD : p < A.lo + 2 ^ D) :
    HasProfile read (search A L τ q p 0)
      (fun x => 5000 * accConst C * (1 + K) * c *
        Real.sqrt ((2 : ℝ) ^ firstDone A L τ q p x)) := by
  classical
  have hA : 0 ≤ accConst C * (1 + K) * c :=
    mul_nonneg (mul_nonneg (accConst_nonneg hC) (by linarith)) hc
  refine (ms_hasProfile_from hP hC hc hK hS hL τ q hp hpD 0).mono fun x => ?_
  have hpos : 0 < (search A L τ q p 0 x).length := by rw [search.eq_1]; simp
  obtain ⟨n, hn⟩ : ∃ n, (search A L τ q p 0 x).length = n + 1 :=
    ⟨(search A L τ q p 0 x).length - 1, by omega⟩
  have hfd : firstDone A L τ q p x = n := by unfold firstDone; omega
  rw [hfd, hn, zero_add, ← range_eq_Ico]
  calc ∑ j ∈ range (n + 1), 800 * accConst C * (1 + K) * c * Real.sqrt ((2 : ℝ) ^ (j + 1))
      = accConst C * (1 + K) * c * ∑ j ∈ range (n + 1), 800 * Real.sqrt ((2 : ℝ) ^ (j + 1)) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ accConst C * (1 + K) * c * (5000 * Real.sqrt ((2 : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_left (ms_geom n) hA
    _ = _ := by ring

end Cost

end MonoidProduct.HiddenAtoms.Unitriangular
