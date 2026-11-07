import MonoidProduct.Infix.SuccessorSearch
import MonoidProduct.Infix.SuccessorWindowBounds
import MonoidProduct.Infix.CappedQueryRestriction

/-!
# Concrete stopped geometric successor windows

Each window is an actual verified minimum-finding quantum trial on exactly its
physical coordinates. Pullback embeds its query factors into the whole word,
and stopped preparation composition retains histories and expected costs.
-/
namespace MonoidProduct.Infix.SuccessorWindows
open QuantumQueryComplexity CappedQueryStopped CappedQueryStopped.Preparation
open SuccessorWindowBounds
variable {σ : Type} [Fintype σ] [DecidableEq σ]
variable {n : ℕ}

/-- A dyadic prefix of the suffix beginning at `start`, truncated at the word end. -/
def width (n start j : ℕ) : ℕ := min (2 ^ j) (n - start)

/-- Embed a logical window coordinate into its physical word coordinate. -/
def embed (start : ℕ) (hs : start ≤ n) (j : ℕ) (i : Fin (width n start j)) : Fin n :=
  ⟨start + i, by have := i.isLt; have : width n start j ≤ n - start := min_le_right _ _; omega⟩

/-- Window coordinate embedding is injective. -/
theorem embed_injective (start : ℕ) (hs : start ≤ n) (j : ℕ) :
    Function.Injective (embed start hs j) := by
  intro i k h
  have hval := congrArg Fin.val h
  simp only [embed, Fin.mk.injEq] at hval
  apply Fin.ext
  omega

/-- Restrict a physical indexed predicate to a window. -/
def windowPredicate (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n) (j : ℕ) :
    Fin (width n start j) → σ → Bool := fun i => p (embed start hs j i)

/-- One concrete verified minimum trial on the window, with physical output positions. -/
noncomputable def window (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n) (j : ℕ) :
    Preparation (Fin n) σ (Option (Fin n)) :=
  if h : 0 < width n start j then
    ((Preparation.ofTrial (SuccessorSearch.minimum h (windowPredicate p start hs j))).pullback
      (embed start hs j)).relabel (Option.map (embed start hs j))
  else Preparation.never

private theorem option_embed_injective (start : ℕ) (hs : start ≤ n) (j : ℕ) :
    Function.Injective (Option.map (embed start hs j)) :=
  Option.map_injective (embed_injective start hs j)

/-- Logical and physical output probabilities agree exactly in a nonempty window. -/
theorem window_prob (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n) (j : ℕ)
    (hw : 0 < width n start j) (x : Fin n → σ) (o : Option (Fin (width n start j))) :
    (window p start hs j).prob x (o.map (embed start hs j)) =
      (SuccessorSearch.minimum hw (windowPredicate p start hs j)).pr
        (x ∘ embed start hs j) o := by
  rw [window, dif_pos hw, relabel_prob_of_injective _ _ (option_embed_injective start hs j),
    pullback_prob, ofTrial_prob]

/-- A window costs at most its verified minimum cap, hence `4718593√(2ʲ)`. -/
theorem window_cost (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n) (j : ℕ)
    (x : Fin n → σ) : (window p start hs j).cost x ≤ 4718593 * scale j := by
  by_cases hw : 0 < width n start j
  · rw [window, dif_pos hw]
    change ((SuccessorSearch.minimum hw (windowPredicate p start hs j)).q : ℝ) ≤ _
    have hc := SuccessorSearch.minimum_cap hw (windowPredicate p start hs j)
    have hwidth : (width n start j : ℝ) ≤ (2 : ℝ) ^ j := by
      exact_mod_cast min_le_left (2 ^ j) (n - start)
    exact hc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hwidth) (by norm_num))
  · rw [window, dif_neg hw]
    change (0 : ℝ) ≤ 4718593 * scale j
    have := scale_pos j
    positivity

/-- A positive-probability return lies in the window and satisfies its physical predicate. -/
theorem window_support (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n) (j : ℕ)
    (x : Fin n → σ) (i : Fin n)
    (hi : 0 < (window p start hs j).prob x (some i)) :
    start ≤ (i : ℕ) ∧ (i : ℕ) < start + width n start j ∧ p i (x i) = true := by
  by_cases hw : 0 < width n start j
  · rw [window, dif_pos hw, relabel_prob] at hi
    obtain ⟨o, _, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi.ne'
    split_ifs at ho with he
    · cases o with
      | none => simp at he
      | some k =>
        have hek : embed start hs j k = i := Option.some.inj he
        have hp : p i (x i) = true := by
          by_contra h
          have hf : p i (x i) = false := by cases hb : p i (x i) <;> simp_all
          rw [pullback_prob, ofTrial_prob] at ho
          have hz := SuccessorSearch.minimum_verified hw (windowPredicate p start hs j)
            (x ∘ embed start hs j) k (by simpa [windowPredicate, hek] using hf)
          exact ho hz
        have heval := congrArg Fin.val hek
        change start + (k : ℕ) = (i : ℕ) at heval
        exact ⟨by omega, by have := k.isLt; omega, hp⟩
    · exact (ho rfl).elim
  · rw [window, dif_neg hw, never_prob] at hi
    simp at hi

/-- Empty prefixes of the marked suffix produce no checked return. -/
theorem window_empty (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n) (j : ℕ)
    (x : Fin n → σ)
    (he : ∀ i : Fin n, start ≤ (i : ℕ) → (i : ℕ) < start + width n start j → p i (x i) = false) :
    (window p start hs j).prob x none = 1 := by
  by_cases hw : 0 < width n start j
  · have h := window_prob p start hs j hw x none
    simp only [Option.map_none] at h
    rw [h]
    apply SuccessorSearch.minimum_empty
    intro k
    exact he (embed start hs j k) (by simp [embed]) (by
      change start + (k : ℕ) < start + width n start j
      omega)
  · simp [window, hw, never_prob]

/-- A true first successor lying in a window is returned there with high probability. -/
theorem window_correct (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n) (j : ℕ)
    (x : Fin n → σ) (i : Fin n) (hstart : start ≤ (i : ℕ))
    (hin : (i : ℕ) < start + width n start j) (hi : p i (x i) = true)
    (hfirst : ∀ k : Fin n, start ≤ (k : ℕ) → k < i → p k (x k) = false) :
    1 - (1 / 6561 : ℝ) ≤ (window p start hs j).prob x (some i) := by
  have hw : 0 < width n start j := by omega
  let k : Fin (width n start j) := ⟨(i : ℕ) - start, by omega⟩
  have hek : embed start hs j k = i := Fin.ext (by dsimp [embed, k]; omega)
  have hmin : SuccessorSearch.firstMarked (windowPredicate p start hs j)
      (x ∘ embed start hs j) = some k := by
    apply SuccessorSearch.firstMarked_eq_some
    · simpa [windowPredicate, hek] using hi
    · intro l hl
      apply hfirst (embed start hs j l) (by simp [embed])
      change start + (l : ℕ) < (i : ℕ)
      have hkl : (l : ℕ) < (k : ℕ) := hl
      dsimp [k] at hkl
      omega
  have hp := SuccessorSearch.minimum_correct hw (windowPredicate p start hs j)
    (x ∘ embed start hs j) k hmin
  have he := window_prob p start hs j hw x (some k)
  rw [← he] at hp
  simpa only [Option.map_some, hek] using hp

/-- Consecutive windows stop at the first checked candidate, retaining full histories. -/
noncomputable def run (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n) (j : ℕ) :
    ℕ → Preparation (Fin n) σ (Option (Fin n))
  | 0 => Preparation.never
  | d + 1 => (window p start hs j).orElse (run p start hs (j + 1) d)

/-- Its expected cost is precisely the geometric stopped recurrence. -/
theorem run_cost (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n)
    (j d : ℕ) (x : Fin n → σ) :
    (run p start hs j d).cost x = stopped (fun t => (window p start hs t).cost x)
      (fun t => (window p start hs t).prob x none) j d := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    change (window p start hs j).cost x + (window p start hs j).prob x none *
      (run p start hs (j + 1) d).cost x = _
    rw [ih]
    rfl

/-- A checked window containing the true successor fails to return any mark
with probability at most `1/6561`. -/
theorem window_failure (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n) (j : ℕ)
    (x : Fin n → σ) (i : Fin n) (hstart : start ≤ (i : ℕ))
    (hin : (i : ℕ) < start + width n start j) (hi : p i (x i) = true)
    (hfirst : ∀ k : Fin n, start ≤ (k : ℕ) → k < i → p k (x k) = false) :
    (window p start hs j).prob x none ≤ 1 / 6561 := by
  have hc := window_correct p start hs j x i hstart hin hi hfirst
  have hsum := (window p start hs j).sum_prob x
  rw [Fintype.sum_option] at hsum
  have hle : (window p start hs j).prob x (some i) ≤
      ∑ k, (window p start hs j).prob x (some k) :=
    Finset.single_le_sum (fun k _ => (window p start hs j).prob_nonneg x (some k))
      (Finset.mem_univ i)
  linarith

/-- The finite schedule reaches the entire suffix. -/
def count (n start : ℕ) : ℕ := Nat.clog 2 (n - start) + 1

/-- All physical successor-window preparations, stopped on the first checked return. -/
noncomputable def successor (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n) :
    Preparation (Fin n) σ (Option (Fin n)) := run p start hs 0 (count n start)

/-- A ceiling-log dyadic scale is within a factor two of its physical distance. -/
theorem pow_clog_le_twice {d : ℕ} (hd : 0 < d) : 2 ^ Nat.clog 2 d ≤ 2 * d := by
  by_cases hd1 : d = 1
  · simp [hd1, Nat.clog_one_right]
  · have hdp : 1 < d := by omega
    have hp := Nat.pow_pred_clog_lt_self (b := 2) (by omega) hdp
    simp only [Nat.pred_eq_sub_one] at hp
    have hc := Nat.clog_pos (b := 2) (by omega) hdp
    have he : Nat.clog 2 d = (Nat.clog 2 d - 1) + 1 := by omega
    rw [he, pow_succ]
    omega

/-- Root scale at the first containing window is at most twice the root distance. -/
theorem scale_clog_le {d : ℕ} (hd : 0 < d) : scale (Nat.clog 2 d) ≤ 2 * Real.sqrt (d : ℝ) := by
  have hp : (2 : ℝ) ^ Nat.clog 2 d ≤ 2 * (d : ℝ) := by exact_mod_cast pow_clog_le_twice hd
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 d by positivity)
  have hd' := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
  unfold scale
  nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ Nat.clog 2 d), Real.sqrt_nonneg (d : ℝ)]

/-- Every scale at or beyond the ceiling log of a successor's distance contains it. -/
theorem successor_in_window (start : ℕ) (hs : start ≤ n) (i : Fin n)
    (hstart : start ≤ (i : ℕ)) (j : ℕ)
    (hj : Nat.clog 2 ((i : ℕ) - start + 1) ≤ j) :
    (i : ℕ) < start + width n start j := by
  have hp : (i : ℕ) - start + 1 ≤ 2 ^ j := (Nat.clog_le_iff_le_pow (by omega)).mp hj
  have hi := i.isLt
  unfold width
  omega

/-- The concrete successor preparation has expected cost proportional to the
root distance to the true next marked position. -/
theorem successor_cost_of_exists (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n)
    (x : Fin n → σ) (i : Fin n) (hstart : start ≤ (i : ℕ)) (hi : p i (x i) = true)
    (hfirst : ∀ k : Fin n, start ≤ (k : ℕ) → k < i → p k (x k) = false) :
    (successor p start hs).cost x ≤
      47185930 * Real.sqrt (((i : ℕ) - start + 1 : ℕ) : ℝ) := by
  let j := Nat.clog 2 ((i : ℕ) - start + 1)
  have hj : j ≤ count n start := by
    have hdist : (i : ℕ) - start + 1 ≤ n - start := by have := i.isLt; omega
    have h := Nat.clog_mono_right 2 hdist
    unfold count
    dsimp [j]
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
  unfold successor
  rw [run_cost, hd]
  have hsmall (t : ℕ) (ht : j ≤ t) : (window p start hs t).prob x none ≤ 1 / 6561 :=
    window_failure p start hs t x i hstart (successor_in_window start hs i hstart t ht) hi hfirst
  have hc := stopped_at_useful_scale (fun t => (window p start hs t).cost x)
    (fun t => (window p start hs t).prob x none) 4718593 (by norm_num)
    (fun t => (window p start hs t).cost_nonneg x) (fun t => window_cost p start hs t x)
    (fun t => (window p start hs t).prob_nonneg x none)
    (fun t => (window p start hs t).prob_le_one x none) j d hsmall
  have hr := scale_clog_le (show 0 < (i : ℕ) - start + 1 by omega)
  change scale j ≤ _ at hr
  nlinarith

/-- Even without a successor, the finite scan costs at most a constant times
the square root of the artificial endpoint distance `n-start+1`. -/
theorem successor_cost_of_empty (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n)
    (x : Fin n → σ) :
    (successor p start hs).cost x ≤ 56623116 * Real.sqrt ((n - start + 1 : ℕ) : ℝ) := by
  unfold successor
  rw [run_cost]
  have hc := stopped_prefix (fun t => (window p start hs t).cost x)
    (fun t => (window p start hs t).prob x none) 4718593 (by norm_num)
    (fun t => (window p start hs t).cost_nonneg x) (fun t => window_cost p start hs t x)
    (fun t => (window p start hs t).prob_nonneg x none)
    (fun t => (window p start hs t).prob_le_one x none) 0 (count n start)
  simp only [zero_add] at hc
  have hscale : scale (count n start) ≤ 4 * Real.sqrt ((n - start + 1 : ℕ) : ℝ) := by
    by_cases hz : n - start = 0
    · simp [count, hz, Nat.clog_zero_right, scale]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    · have hb := scale_clog_le (Nat.pos_of_ne_zero hz)
      have hd := scale_doubling (Nat.clog 2 (n - start))
      have hm := Real.sqrt_le_sqrt (show ((n - start : ℕ) : ℝ) ≤ (n - start + 1 : ℕ) by
        exact_mod_cast (show n - start ≤ n - start + 1 by omega))
      change scale (count n start) ≤ _ at hd
      linarith
  have h0 := scale_pos 0
  nlinarith

private theorem some_zero_of_none_one (P : Preparation (Fin n) σ (Option (Fin n)))
    (x : Fin n → σ) (h : P.prob x none = 1) (i : Fin n) : P.prob x (some i) = 0 := by
  have hs := P.sum_prob x
  rw [Fintype.sum_option, h] at hs
  have hi := Finset.single_le_sum (fun k _ => P.prob_nonneg x (some k)) (Finset.mem_univ i)
  have hn := P.prob_nonneg x (some i)
  linarith

/-- Windows known to be empty can be omitted from the output probability law. -/
theorem run_skip_empty (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n)
    (x : Fin n → σ) (j u d : ℕ) (i : Fin n)
    (he : ∀ t, j ≤ t → t < j + u → (window p start hs t).prob x none = 1) :
    (run p start hs j (u + d)).prob x (some i) =
      (run p start hs (j + u) d).prob x (some i) := by
  induction u generalizing j with
  | zero => simp
  | succ u ih =>
    have hj := he j le_rfl (by omega)
    have hz := some_zero_of_none_one _ x hj i
    rw [show u + 1 + d = (u + d) + 1 by omega, run, orElse_prob]
    simp only [Option.some_ne_none, ite_false, hz, hj, zero_add, one_mul]
    rw [ih (j + 1) (fun t h₁ h₂ => he t (by omega) (by omega))]
    congr 2
    omega

/-- The complete procedure returns the true first successor with probability
at least `1−1/6561`. Earlier empty windows cannot terminate it prematurely. -/
theorem successor_correct (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n)
    (x : Fin n → σ) (i : Fin n) (hstart : start ≤ (i : ℕ)) (hi : p i (x i) = true)
    (hfirst : ∀ k : Fin n, start ≤ (k : ℕ) → k < i → p k (x k) = false) :
    1 - (1 / 6561 : ℝ) ≤ (successor p start hs).prob x (some i) := by
  let j := Nat.clog 2 ((i : ℕ) - start + 1)
  have hj : j + 1 ≤ count n start := by
    have hdist : (i : ℕ) - start + 1 ≤ n - start := by have := i.isLt; omega
    have h := Nat.clog_mono_right 2 hdist
    unfold count
    dsimp [j]
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
  have he : ∀ t, 0 ≤ t → t < 0 + j → (window p start hs t).prob x none = 1 := by
    intro t _ ht
    apply window_empty
    intro k hk hkw
    apply hfirst k hk
    have hp : 2 ^ t < (i : ℕ) - start + 1 := Nat.pow_lt_of_lt_clog (by simpa [j] using ht)
    have hw : width n start t ≤ 2 ^ t := min_le_left _ _
    change (k : ℕ) < (i : ℕ)
    omega
  unfold successor
  rw [hd, show j + 1 + d = j + (d + 1) by omega, run_skip_empty p start hs x 0 j (d + 1) i he]
  simp only [zero_add, run, orElse_prob, Option.some_ne_none, ite_false]
  have hc := window_correct p start hs j x i hstart
    (successor_in_window start hs i hstart j le_rfl) hi hfirst
  have hp := mul_nonneg ((window p start hs j).prob_nonneg x none)
    ((run p start hs (j + 1) d).prob_nonneg x (some i))
  linarith

/-- Expected root distance of a returned candidate, zero on failure. -/
noncomputable def distanceReward (start : ℕ)
    (P : Preparation (Fin n) σ (Option (Fin n))) (x : Fin n → σ) : ℝ :=
  ∑ i, P.prob x (some i) * Real.sqrt (((i : ℕ) - start + 1 : ℕ) : ℝ)

/-- The root-distance reward is nonnegative. -/
theorem distanceReward_nonneg (start : ℕ)
    (P : Preparation (Fin n) σ (Option (Fin n))) (x : Fin n → σ) :
    0 ≤ distanceReward start P x :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (P.prob_nonneg x (some i)) (Real.sqrt_nonneg _))

/-- Even an incorrect checked candidate lies inside its output window, so its
expected root-distance verification charge is at most that window's root size. -/
theorem window_reward (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n)
    (j : ℕ) (x : Fin n → σ) : distanceReward start (window p start hs j) x ≤ scale j := by
  have hpoint (i : Fin n) : (window p start hs j).prob x (some i) *
      Real.sqrt (((i : ℕ) - start + 1 : ℕ) : ℝ) ≤
      (window p start hs j).prob x (some i) * scale j := by
    by_cases hz : (window p start hs j).prob x (some i) = 0
    · simp [hz]
    · have hp : 0 < (window p start hs j).prob x (some i) :=
        lt_of_le_of_ne ((window p start hs j).prob_nonneg x (some i)) (Ne.symm hz)
      obtain ⟨hlo, hhi, -⟩ := window_support p start hs j x i hp
      have hw : width n start j ≤ 2 ^ j := min_le_left _ _
      have hd : ((i : ℕ) - start + 1 : ℕ) ≤ 2 ^ j := by omega
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hp)
      apply Real.sqrt_le_sqrt
      exact_mod_cast hd
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  have hmass := (window p start hs j).sum_prob x
  rw [Fintype.sum_option] at hmass
  have hpn := (window p start hs j).prob_nonneg x none
  have hm : (∑ i, (window p start hs j).prob x (some i)) ≤ 1 := by linarith
  rw [← Finset.sum_mul] at hsum
  exact hsum.trans (by simpa using mul_le_mul_of_nonneg_right hm (le_of_lt (scale_pos j)))

/-- The expected returned-distance reward follows the same stopped recurrence
as the query cost; failure itself has zero reward. -/
theorem run_reward (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n)
    (j d : ℕ) (x : Fin n → σ) :
    distanceReward start (run p start hs j d) x =
      stopped (fun t => distanceReward start (window p start hs t) x)
        (fun t => (window p start hs t).prob x none) j d := by
  induction d generalizing j with
  | zero => simp [run, distanceReward, never_prob, stopped]
  | succ d ih =>
    rw [run, stopped, ← ih]
    unfold distanceReward
    simp only [orElse_prob, Option.some_ne_none, ite_false, add_mul, Finset.sum_add_distrib,
      mul_assoc, Finset.mul_sum]

/-- Returned-pair root length, including erroneous checked candidates, has the
same `O(√distance)` expectation as preparation work. -/
theorem successor_reward_of_exists (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n)
    (x : Fin n → σ) (i : Fin n) (hstart : start ≤ (i : ℕ)) (hi : p i (x i) = true)
    (hfirst : ∀ k : Fin n, start ≤ (k : ℕ) → k < i → p k (x k) = false) :
    distanceReward start (successor p start hs) x ≤
      10 * Real.sqrt (((i : ℕ) - start + 1 : ℕ) : ℝ) := by
  let j := Nat.clog 2 ((i : ℕ) - start + 1)
  have hj : j ≤ count n start := by
    have hdist : (i : ℕ) - start + 1 ≤ n - start := by have := i.isLt; omega
    have h := Nat.clog_mono_right 2 hdist
    unfold count
    dsimp [j]
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
  unfold successor
  rw [run_reward, hd]
  have hsmall (t : ℕ) (ht : j ≤ t) : (window p start hs t).prob x none ≤ 1 / 6561 :=
    window_failure p start hs t x i hstart (successor_in_window start hs i hstart t ht) hi hfirst
  have hc := stopped_at_useful_scale (fun t => distanceReward start (window p start hs t) x)
    (fun t => (window p start hs t).prob x none) 1 (by norm_num)
    (fun t => distanceReward_nonneg start (window p start hs t) x)
    (fun t => by simpa using window_reward p start hs t x)
    (fun t => (window p start hs t).prob_nonneg x none)
    (fun t => (window p start hs t).prob_le_one x none) j d hsmall
  have hr := scale_clog_le (show 0 < (i : ℕ) - start + 1 by omega)
  change scale j ≤ _ at hr
  nlinarith

/-- Every checked return is physically marked and lies after the requested start. -/
theorem run_verified (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n)
    (j d : ℕ) (x : Fin n → σ) (i : Fin n)
    (hbad : (i : ℕ) < start ∨ p i (x i) = false) :
    (run p start hs j d).prob x (some i) = 0 := by
  induction d generalizing j with
  | zero => simp [run, never_prob]
  | succ d ih =>
    have hz : (window p start hs j).prob x (some i) = 0 := by
      apply le_antisymm _ ((window p start hs j).prob_nonneg x (some i))
      by_contra h
      have hp : 0 < (window p start hs j).prob x (some i) := by linarith
      obtain ⟨hlo, -, hp⟩ := window_support p start hs j x i hp
      rcases hbad with hbad | hbad
      · omega
      · rw [hbad] at hp
        contradiction
    rw [run, orElse_prob, hz, ih]
    simp

/-- If no marked successor exists, all finite windows are exhausted and the
procedure returns `none` with certainty. -/
theorem run_empty (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n)
    (j d : ℕ) (x : Fin n → σ)
    (hempty : ∀ i : Fin n, start ≤ (i : ℕ) → p i (x i) = false) :
    (run p start hs j d).prob x none = 1 := by
  induction d generalizing j with
  | zero => simp [run, never_prob]
  | succ d ih =>
    have he := window_empty p start hs j x (fun i hi _ => hempty i hi)
    rw [run, orElse_prob, he, ih]
    simp

/-- No successor means no returned-distance verification charge. -/
theorem successor_reward_empty (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n)
    (x : Fin n → σ) (hempty : ∀ i : Fin n, start ≤ (i : ℕ) → p i (x i) = false) :
    distanceReward start (successor p start hs) x = 0 := by
  have he := run_empty p start hs 0 (count n start) x hempty
  apply Finset.sum_eq_zero
  intro i _
  have hz := some_zero_of_none_one (successor p start hs) x he i
  simp [hz]

/-- A returned pair includes its two endpoints, adding one to the successor
distance used above. This is its expected square-root verification length. -/
noncomputable def pairReward (start : ℕ)
    (P : Preparation (Fin n) σ (Option (Fin n))) (x : Fin n → σ) : ℝ :=
  ∑ i, P.prob x (some i) * Real.sqrt (((i : ℕ) - start + 2 : ℕ) : ℝ)

/-- Counting both pair endpoints increases the root-distance charge by at most two. -/
theorem pairReward_le_twice (start : ℕ)
    (P : Preparation (Fin n) σ (Option (Fin n))) (x : Fin n → σ) :
    pairReward start P x ≤ 2 * distanceReward start P x := by
  unfold pairReward distanceReward
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h₁ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) ((i : ℕ) - start + 1))
  have h₂ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) ((i : ℕ) - start + 2))
  have hs : Real.sqrt (((i : ℕ) - start + 2 : ℕ) : ℝ) ≤
      2 * Real.sqrt (((i : ℕ) - start + 1 : ℕ) : ℝ) := by
    have hp₁ := Real.sqrt_nonneg (((i : ℕ) - start + 1 : ℕ) : ℝ)
    have hp₂ := Real.sqrt_nonneg (((i : ℕ) - start + 2 : ℕ) : ℝ)
    push_cast at h₁ h₂ hp₁ hp₂ ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) ((i : ℕ) - start)]

  have h := mul_le_mul_of_nonneg_left hs (P.prob_nonneg x (some i))
  nlinarith

/-- Expected verification length of all returned pairs, valid or invalid,
is bounded by twenty times the root true-successor distance. -/
theorem successor_pairReward_of_exists (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n)
    (x : Fin n → σ) (i : Fin n) (hstart : start ≤ (i : ℕ)) (hi : p i (x i) = true)
    (hfirst : ∀ k : Fin n, start ≤ (k : ℕ) → k < i → p k (x k) = false) :
    pairReward start (successor p start hs) x ≤
      20 * Real.sqrt (((i : ℕ) - start + 1 : ℕ) : ℝ) := by
  have h := pairReward_le_twice start (successor p start hs) x
  have hr := successor_reward_of_exists p start hs x i hstart hi hfirst
  linarith

/-- No successor incurs zero pair verification charge. -/
theorem successor_pairReward_empty (p : Fin n → σ → Bool) (start : ℕ) (hs : start ≤ n)
    (x : Fin n → σ) (hempty : ∀ i : Fin n, start ≤ (i : ℕ) → p i (x i) = false) :
    pairReward start (successor p start hs) x = 0 := by
  have h := pairReward_le_twice start (successor p start hs) x
  rw [successor_reward_empty p start hs x hempty] at h
  have hnon : 0 ≤ pairReward start (successor p start hs) x :=
    Finset.sum_nonneg (fun i _ => mul_nonneg ((successor p start hs).prob_nonneg x (some i))
      (Real.sqrt_nonneg _))
  linarith

end MonoidProduct.Infix.SuccessorWindows
