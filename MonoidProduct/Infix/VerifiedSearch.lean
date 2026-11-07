import QuantumQueryComplexity.Quantum.Amplitude.Search
import QuantumQueryComplexity.Quantum.FirstOf
import Mathlib.Tactic

/-!
# Verified geometrically staged marked search

The trials here are the existing native-input-oracle amplitude-amplification
algorithms, not abstract success assumptions. The compiled `OTrial.firstOf`
has a deterministic cap; `stoppedCost` records the expected cost of the
operational version that stops after its first successful trial. Relating that
operational version to a coherent active-query circuit is a separate interface.
-/
set_option synthInstance.maxSize 100000

namespace MonoidProduct.Infix.VerifiedSearch
open QuantumQueryComplexity

/-- A single verified amplitude-amplification trial at geometric scale `j`. -/
noncomputable def trial {n : ℕ} (hn : 0 < n) (j : ℕ) : OTrial (Fin n) Bool (Fin n) where
  W := _
  alg := searchAlg hn (2 ^ j) (by positivity)
  q := searchBudget (2 ^ j)

/-- Eight independent repetitions lower useful-stage failure below `2⁻¹⁰`. -/
noncomputable def stage {n : ℕ} (hn : 0 < n) (j : ℕ) : OTrial (Fin n) Bool (Fin n) :=
  OTrial.firstOf (List.replicate 8 (trial hn j))

/-- Exactly `64·2ʲ` native queries suffice for one compiled stage. -/
theorem stage_cap {n : ℕ} (hn : 0 < n) (j : ℕ) : (stage hn j).q = 64 * 2 ^ j := by
  simp [stage, OTrial.firstOf_q, trial, searchBudget]
  omega

/-- First-success composition preserves zero probability of invalid returns. -/
theorem firstOf_verified {ι σ O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype O] [DecidableEq O]
    (a : ι → σ) (o : O) (ts : List (OTrial ι σ O))
    (h : ∀ t ∈ ts, t.pr a (some o) = 0) :
    (OTrial.firstOf ts).pr a (some o) = 0 := by
  induction ts with
  | nil => exact OTrial.pr_never_some a o
  | cons t ts ih =>
    rw [OTrial.firstOf, OTrial.pr_orElse_some, h t (by simp), ih (by
      intro t ht; exact h t (by simp [ht]))]
    ring

/-- First-success composition preserves exact uniformity among marked outputs. -/
theorem firstOf_uniform {ι σ O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype O] [DecidableEq O]
    (a : ι → σ) (o : O) (r : ℝ) (ts : List (OTrial ι σ O))
    (h : ∀ t ∈ ts, r * t.pr a (some o) = 1 - t.pr a none) :
    r * (OTrial.firstOf ts).pr a (some o) = 1 - (OTrial.firstOf ts).pr a none := by
  induction ts with
  | nil => simp [OTrial.firstOf, OTrial.pr_never_some, OTrial.pr_never_none]
  | cons t ts ih =>
    have ht := h t (by simp)
    have hs := ih (by intro t ht; exact h t (by simp [ht]))
    rw [OTrial.firstOf, OTrial.pr_orElse_some, OTrial.pr_orElse_none]
    nlinarith [congrArg (fun z => t.pr a none * z) hs]

/-- Every stage returns only physically verified marked positions. -/
theorem stage_verified {n : ℕ} (hn : 0 < n) (j : ℕ) (x : Fin n → Bool)
    (i : Fin n) (hi : x i = false) : (stage hn j).pr x (some i) = 0 := by
  apply firstOf_verified
  intro t ht
  have he : t = trial hn j := List.eq_of_mem_replicate ht
  subst t
  exact searchAlg_prob_some_of_unmarked hn (by positivity) x hi

/-- Conditional on a successful stage, each marked position is equally likely. -/
theorem stage_uniform {n : ℕ} (hn : 0 < n) (j : ℕ) (x : Fin n → Bool)
    (i : Fin n) (hi : x i = true) :
    (markedCount x : ℝ) * (stage hn j).pr x (some i) = 1 - (stage hn j).pr x none := by
  apply firstOf_uniform
  intro t ht
  have he : t = trial hn j := List.eq_of_mem_replicate ht
  subst t
  exact markedCount_mul_searchAlg_prob_some hn (by positivity) x hi

/-- A useful stage fails with probability at most `1/6561`, below `2⁻¹⁰`. -/
theorem stage_failure {n : ℕ} (hn : 0 < n) (j : ℕ) (x : Fin n → Bool)
    {k : ℕ} (hk : 0 < k) (hkr : k ≤ markedCount x)
    (huse : 1 ≤ (2 : ℝ) ^ j * Real.sqrt ((k : ℝ) / n)) :
    (stage hn j).pr x none ≤ (1 / 6561 : ℝ) := by
  have hs := two_thirds_le_searchReturnProb hn (m := 2 ^ j) (by positivity) x hk hkr
    (by exact_mod_cast huse)
  have hf : (trial hn j).pr x none ≤ (1 / 3 : ℝ) := by
    change 2 / 3 ≤ 1 - (trial hn j).pr x none at hs
    linarith
  rw [stage, OTrial.pr_firstOf_none, List.map_replicate, List.prod_replicate]
  have hp := pow_le_pow_left₀ ((trial hn j).pr_nonneg x none) hf 8
  norm_num at hp ⊢
  exact hp

/-- A finite list of successive geometric search stages. -/
noncomputable def stages {n : ℕ} (hn : 0 < n) (j : ℕ) : ℕ → List (OTrial (Fin n) Bool (Fin n))
  | 0 => []
  | k + 1 => stage hn j :: stages hn (j + 1) k

/-- The compiled finite search returns the first verified mark. -/
noncomputable def search {n : ℕ} (hn : 0 < n) (N : ℕ) : OTrial (Fin n) Bool (Fin n) :=
  OTrial.firstOf (stages hn 0 N)

/-- Expected query charge of stopping a list of independent trials at the first
success. This is not the fixed query count of the `firstOf` compiler. -/
noncomputable def stoppedCost {ι σ O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype O] [DecidableEq O] (a : ι → σ) :
    List (OTrial ι σ O) → ℝ
  | [] => 0
  | t :: ts => (t.q : ℝ) + t.pr a none * stoppedCost a ts

/-- The stopped expected charge is nonnegative. -/
theorem stoppedCost_nonneg {ι σ O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype O] [DecidableEq O] (a : ι → σ)
    (ts : List (OTrial ι σ O)) : 0 ≤ stoppedCost a ts := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih =>
    exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (t.pr_nonneg a none) ih)

/-- Total cap of a consecutive run of geometric stages, in exact telescoping form. -/
theorem stages_cap {n : ℕ} (hn : 0 < n) (j k : ℕ) :
    (OTrial.firstOf (stages hn j k)).q + 64 * 2 ^ j = 64 * 2 ^ (j + k) := by
  induction k generalizing j with
  | zero => simp [stages, OTrial.firstOf, OTrial.never]
  | succ k ih =>
    have h := ih (j + 1)
    change (stage hn j).q + (OTrial.firstOf (stages hn (j + 1) k)).q +
      64 * 2 ^ j = _
    rw [stage_cap]
    rw [show j + 1 + k = j + (k + 1) by omega, pow_succ] at h
    omega

/-- The stopped expected cost never exceeds the deterministic compiled cap. -/
theorem stoppedCost_le_cap {ι σ O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype O] [DecidableEq O] (a : ι → σ)
    (ts : List (OTrial ι σ O)) : stoppedCost a ts ≤ (OTrial.firstOf ts).q := by
  induction ts with
  | nil => simp [stoppedCost, OTrial.firstOf, OTrial.never]
  | cons t ts ih =>
    change (t.q : ℝ) + t.pr a none * stoppedCost a ts ≤
      ((t.q + (OTrial.firstOf ts).q : ℕ) : ℝ)
    push_cast
    have h := mul_le_mul_of_nonneg_right (t.pr_le_one a none) (stoppedCost_nonneg a ts)
    linarith

private lemma useful_succ {n k j : ℕ}
    (h : 1 ≤ (2 : ℝ) ^ j * Real.sqrt ((k : ℝ) / n)) :
    1 ≤ (2 : ℝ) ^ (j + 1) * Real.sqrt ((k : ℝ) / n) := by
  rw [pow_succ]
  nlinarith

/-- After reaching a useful scale, each additional stage multiplies no-return
probability by at most `1/6561`. This is a theorem about the compiled algorithm. -/
theorem stages_failure {n : ℕ} (hn : 0 < n) (j d : ℕ) (x : Fin n → Bool)
    {k : ℕ} (hk : 0 < k) (hkr : k ≤ markedCount x)
    (huse : 1 ≤ (2 : ℝ) ^ j * Real.sqrt ((k : ℝ) / n)) :
    (OTrial.firstOf (stages hn j d)).pr x none ≤ (1 / 6561 : ℝ) ^ d := by
  induction d generalizing j with
  | zero => simp [stages, OTrial.firstOf, OTrial.pr_never_none]
  | succ d ih =>
    rw [stages, OTrial.firstOf, OTrial.pr_orElse_none]
    have ht := stage_failure hn j x hk hkr huse
    have hi := ih (j + 1) (useful_succ huse)
    calc
      _ ≤ (1 / 6561 : ℝ) * (1 / 6561 : ℝ) ^ d :=
        mul_le_mul ht hi ((OTrial.firstOf _).pr_nonneg x none) (by norm_num)
      _ = _ := by ring

/-- After the useful scale, the stopped expected charge has a geometric bound
independent of the number of remaining stages. -/
theorem stages_stoppedCost {n : ℕ} (hn : 0 < n) (j d : ℕ) (x : Fin n → Bool)
    {k : ℕ} (hk : 0 < k) (hkr : k ≤ markedCount x)
    (huse : 1 ≤ (2 : ℝ) ^ j * Real.sqrt ((k : ℝ) / n)) :
    stoppedCost x (stages hn j d) ≤ 128 * (2 : ℝ) ^ j := by
  induction d generalizing j with
  | zero => simp [stages, stoppedCost]
  | succ d ih =>
    rw [stages, stoppedCost, stage_cap]
    push_cast
    have ht := stage_failure hn j x hk hkr huse
    have hi := ih (j + 1) (useful_succ huse)
    have hp := mul_le_mul ht hi (stoppedCost_nonneg x _) (by norm_num : (0 : ℝ) ≤ 1 / 6561)
    rw [pow_succ] at hp
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]

/-- Successive stage lists split at any selected scale. -/
theorem stages_add {n : ℕ} (hn : 0 < n) (j u d : ℕ) :
    stages hn j (u + d) = stages hn j u ++ stages hn (j + u) d := by
  induction u generalizing j with
  | zero => simp [stages]
  | succ u ih =>
    simp only [show u + 1 + d = (u + d) + 1 by omega, stages, ih, List.cons_append]
    simp [Nat.add_comm, Nat.add_left_comm]

/-- First-success failure probabilities multiply across concatenated stage lists. -/
theorem firstOf_append_failure {ι σ O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype O] [DecidableEq O]
    (a : ι → σ) (ts us : List (OTrial ι σ O)) :
    (OTrial.firstOf (ts ++ us)).pr a none =
      (OTrial.firstOf ts).pr a none * (OTrial.firstOf us).pr a none := by
  simp [OTrial.pr_firstOf_none, List.map_append, List.prod_append]

/-- The expected stopped charge splits into prefix work plus the suffix charge
weighted by prefix failure. -/
theorem stoppedCost_append {ι σ O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype O] [DecidableEq O]
    (a : ι → σ) (ts us : List (OTrial ι σ O)) :
    stoppedCost a (ts ++ us) = stoppedCost a ts +
      (OTrial.firstOf ts).pr a none * stoppedCost a us := by
  induction ts with
  | nil => simp [stoppedCost, OTrial.firstOf, OTrial.pr_never_none]
  | cons t ts ih =>
    simp only [List.cons_append, stoppedCost, OTrial.firstOf, OTrial.pr_orElse_none, ih]
    ring

/-- From the initial scale, reaching a useful scale `j` costs at most `192·2ʲ`
in expected stopped queries, regardless of how many later stages are retained. -/
theorem search_stoppedCost_at_scale {n : ℕ} (hn : 0 < n) (j d : ℕ)
    (x : Fin n → Bool) {k : ℕ} (hk : 0 < k) (hkr : k ≤ markedCount x)
    (huse : 1 ≤ (2 : ℝ) ^ j * Real.sqrt ((k : ℝ) / n)) :
    stoppedCost x (stages hn 0 (j + d)) ≤ 192 * (2 : ℝ) ^ j := by
  rw [stages_add, stoppedCost_append, zero_add]
  have hb := stoppedCost_le_cap x (stages hn 0 j)
  have hc := stages_cap hn 0 j
  have hc' : ((OTrial.firstOf (stages hn 0 j)).q : ℝ) ≤ 64 * (2 : ℝ) ^ j := by
    exact_mod_cast (show (OTrial.firstOf (stages hn 0 j)).q ≤ 64 * 2 ^ j by simpa using Nat.le.intro hc)
  have ht := stages_stoppedCost hn j d x hk hkr huse
  have hp := mul_le_mul_of_nonneg_right ((OTrial.firstOf (stages hn 0 j)).pr_le_one x none)
    (stoppedCost_nonneg x (stages hn j d))
  linarith

/-- Only failures after the useful scale are needed to bound the no-return tail. -/
theorem search_failure_at_scale {n : ℕ} (hn : 0 < n) (j d : ℕ)
    (x : Fin n → Bool) {k : ℕ} (hk : 0 < k) (hkr : k ≤ markedCount x)
    (huse : 1 ≤ (2 : ℝ) ^ j * Real.sqrt ((k : ℝ) / n)) :
    (search hn (j + d)).pr x none ≤ (1 / 6561 : ℝ) ^ d := by
  rw [search, stages_add, firstOf_append_failure, zero_add]
  have h := mul_le_mul_of_nonneg_right ((OTrial.firstOf (stages hn 0 j)).pr_le_one x none)
    ((OTrial.firstOf (stages hn j d)).pr_nonneg x none)
  have ht := stages_failure hn j d x hk hkr huse
  linarith

/-- Every stage in the list satisfies the same verified-output guarantee. -/
theorem stages_verified {n : ℕ} (hn : 0 < n) (j d : ℕ) (x : Fin n → Bool)
    (i : Fin n) (hi : x i = false) :
    ∀ t ∈ stages hn j d, t.pr x (some i) = 0 := by
  induction d generalizing j with
  | zero => simp [stages]
  | succ d ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact stage_verified hn j x i hi
    · exact ih (j + 1) t ht

/-- Every stage in the list satisfies the same exact marked uniformity. -/
theorem stages_uniform {n : ℕ} (hn : 0 < n) (j d : ℕ) (x : Fin n → Bool)
    (i : Fin n) (hi : x i = true) :
    ∀ t ∈ stages hn j d, (markedCount x : ℝ) * t.pr x (some i) = 1 - t.pr x none := by
  induction d generalizing j with
  | zero => simp [stages]
  | succ d ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact stage_uniform hn j x i hi
    · exact ih (j + 1) t ht

/-- The full compiled search never returns an unmarked position. -/
theorem search_verified {n : ℕ} (hn : 0 < n) (N : ℕ) (x : Fin n → Bool)
    (i : Fin n) (hi : x i = false) : (search hn N).pr x (some i) = 0 :=
  firstOf_verified x i _ (stages_verified hn 0 N x i hi)

/-- The full compiled search is exactly uniform among marked positions on success. -/
theorem search_uniform {n : ℕ} (hn : 0 < n) (N : ℕ) (x : Fin n → Bool)
    (i : Fin n) (hi : x i = true) :
    (markedCount x : ℝ) * (search hn N).pr x (some i) = 1 - (search hn N).pr x none :=
  firstOf_uniform x i _ _ (stages_uniform hn 0 N x i hi)

/-- First useful geometric scale for a promised positive mark count. This
integer definition is used only in analysis, not by the search algorithm. -/
def usefulScale (n k : ℕ) : ℕ := Nat.log 4 (n / k) + 1

/-- Count-independent final stage count: four extra stages beyond full search. -/
def cutoff (n : ℕ) : ℕ := Nat.log 4 n + 5

private lemma two_pow_sq (j : ℕ) : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- The selected analysis scale satisfies the actual amplitude-amplification
success condition without knowing the true mark count. -/
theorem usefulScale_works {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    1 ≤ (2 : ℝ) ^ usefulScale n k * Real.sqrt ((k : ℝ) / n) := by
  have hd : n / k < 4 ^ usefulScale n k := Nat.lt_pow_succ_log_self (by norm_num) _
  have hm := Nat.mod_lt n hk
  have he := Nat.div_add_mod n k
  have hnat : n ≤ 4 ^ usefulScale n k * k := by nlinarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hreal : (n : ℝ) ≤ (4 : ℝ) ^ usefulScale n k * k := by exact_mod_cast hnat
  have hr : 1 ≤ ((2 : ℝ) ^ usefulScale n k) ^ 2 * ((k : ℝ) / n) := by
    rw [two_pow_sq, ← mul_div_assoc]
    exact (le_div_iff₀ hn').2 (by simpa using hreal)
  calc
    1 ≤ Real.sqrt (((2 : ℝ) ^ usefulScale n k) ^ 2 * ((k : ℝ) / n)) :=
      Real.one_le_sqrt.2 hr
    _ = (2 : ℝ) ^ usefulScale n k * Real.sqrt ((k : ℝ) / n) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- The useful analysis scale is within a factor two of the optimal root scale. -/
theorem usefulScale_le {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (2 : ℝ) ^ usefulScale n k ≤ 2 * Real.sqrt ((n : ℝ) / k) := by
  have hdiv : n / k ≠ 0 := Nat.ne_of_gt (Nat.div_pos hkn hk)
  have hp := Nat.pow_log_le_self 4 hdiv
  have hm := Nat.div_mul_le_self n k
  have hnat : 4 ^ Nat.log 4 (n / k) * k ≤ n := by nlinarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : (4 : ℝ) ^ Nat.log 4 (n / k) ≤ (n : ℝ) / k :=
    (le_div_iff₀ hk').2 (by exact_mod_cast hnat)
  have hs := Real.sq_sqrt (show 0 ≤ (n : ℝ) / k by positivity)
  have he := two_pow_sq (Nat.log 4 (n / k))
  have ha : (2 : ℝ) ^ Nat.log 4 (n / k) ≤ Real.sqrt ((n : ℝ) / k) := by
    nlinarith [Real.sqrt_nonneg ((n : ℝ) / k),
      pow_pos (by norm_num : (0 : ℝ) < 2) (Nat.log 4 (n / k))]
  unfold usefulScale
  rw [pow_succ]
  linarith

/-- The count-independent cutoff includes at least four useful stages. -/
theorem usefulScale_add_four_le_cutoff (n k : ℕ) :
    usefulScale n k + 4 ≤ cutoff n := by
  have h := Nat.log_mono_right (Nat.div_le_self n k) (b := 4)
  unfold usefulScale cutoff
  omega

/-- The actual compiled search has a deterministic `2048√n` native-query cap. -/
theorem search_cutoff_cap {n : ℕ} (hn : 0 < n) :
    ((search hn (cutoff n)).q : ℝ) ≤ 2048 * Real.sqrt (n : ℝ) := by
  have hc := stages_cap hn 0 (cutoff n)
  have hcap : ((search hn (cutoff n)).q : ℝ) ≤ 64 * (2 : ℝ) ^ cutoff n := by
    exact_mod_cast (show (search hn (cutoff n)).q ≤ 64 * 2 ^ cutoff n by
      simpa [search] using Nat.le.intro hc)
  have hu := usefulScale_le (n := n) (k := 1) (by omega) (by omega)
  simp only [Nat.cast_one, div_one] at hu
  have he : cutoff n = usefulScale n 1 + 4 := by simp [cutoff, usefulScale]
  rw [he, pow_add] at hcap
  norm_num at hcap
  rw [he]
  nlinarith

/-- Density-sensitive expected stopped cost for any promised number of marks.
Only the analysis uses `k`; the algorithm's cutoff depends on `n` alone. -/
theorem search_cutoff_stoppedCost {n : ℕ} (hn : 0 < n) (x : Fin n → Bool)
    {k : ℕ} (hk : 0 < k) (hkr : k ≤ markedCount x) (hkn : k ≤ n) :
    stoppedCost x (stages hn 0 (cutoff n)) ≤ 384 * Real.sqrt ((n : ℝ) / k) := by
  have hj := usefulScale_add_four_le_cutoff n k
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show usefulScale n k ≤ cutoff n by omega)
  rw [hd]
  have h := search_stoppedCost_at_scale hn (usefulScale n k) d x hk hkr
    (usefulScale_works hn hk)
  have hu := usefulScale_le hk hkn
  linarith

/-- The number of useful remaining stages grows logarithmically with density:
the mark count plus one is bounded by a power of four of that stage count. -/
theorem density_le_remaining_power {n k d : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hd : cutoff n = usefulScale n k + d) : k + 1 ≤ 4 ^ (d - 1) := by
  have hdiv : n / k ≠ 0 := Nat.ne_of_gt (Nat.div_pos hkn hk)
  have hlo := Nat.pow_log_le_self 4 hdiv
  have hmul := Nat.div_mul_le_self n k
  have hnlo : 4 ^ Nat.log 4 (n / k) * k ≤ n := by nlinarith
  have hnhi := Nat.lt_pow_succ_log_self (b := 4) (by norm_num) n
  have hlog := Nat.log_mono_right (Nat.div_le_self n k) (b := 4)
  have hd4 : 4 ≤ d := by unfold cutoff usefulScale at hd; omega
  have hexp : Nat.log 4 n + 1 ≤ Nat.log 4 (n / k) + (d - 1) := by
    unfold cutoff usefulScale at hd
    omega
  have hpow : 4 ^ (Nat.log 4 n + 1) ≤ 4 ^ (Nat.log 4 (n / k) + (d - 1)) := by
    exact Nat.pow_le_pow_right (by omega) hexp
  rw [pow_add (4 : ℕ) (Nat.log 4 (n / k)) (d - 1)] at hpow
  have hless : 4 ^ Nat.log 4 (n / k) * k <
      4 ^ Nat.log 4 (n / k) * 4 ^ (d - 1) := lt_of_le_of_lt hnlo (lt_of_lt_of_le hnhi hpow)
  have hklt : k < 4 ^ (d - 1) := (Nat.mul_lt_mul_left (by positivity)).mp hless
  omega

private lemma geometric_polynomial_tail {d k : ℕ} (hd : 0 < d)
    (hk : k + 1 ≤ 4 ^ (d - 1)) :
    (1 / 6561 : ℝ) ^ d * ((k : ℝ) + 1) ^ 2 ≤ 1 / 6561 := by
  have hk' : (k : ℝ) + 1 ≤ (4 : ℝ) ^ (d - 1) := by exact_mod_cast hk
  have hsq : ((k : ℝ) + 1) ^ 2 ≤ (16 : ℝ) ^ (d - 1) := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) hk' 2
    convert h using 1
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hprod := mul_le_mul_of_nonneg_left hsq
    (by positivity : (0 : ℝ) ≤ (1 / 6561 : ℝ) ^ d)
  have he : d = (d - 1) + 1 := by omega
  have hpow : ((1 / 6561 : ℝ) * 16) ^ (d - 1) ≤ 1 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (1 / 6561 : ℝ) * 16)
      (by norm_num : (1 / 6561 : ℝ) * 16 ≤ 1) (d - 1)
    simpa using h
  have hid : (1 / 6561 : ℝ) ^ d * (16 : ℝ) ^ (d - 1) =
      (1 / 6561 : ℝ) * ((1 / 6561 : ℝ) * 16) ^ (d - 1) := by
    rw [mul_pow]
    conv_lhs => lhs; rw [he, pow_succ]
    ring
  rw [hid] at hprod
  nlinarith

/-- The actual count-independent compiled search has a polynomial no-return
tail: at most `1/(6561(k+1)²)` whenever at least `k≥1` marks exist. -/
theorem search_cutoff_failure {n : ℕ} (hn : 0 < n) (x : Fin n → Bool)
    {k : ℕ} (hk : 0 < k) (hkr : k ≤ markedCount x) (hkn : k ≤ n) :
    (search hn (cutoff n)).pr x none ≤ 1 / (6561 * ((k : ℝ) + 1) ^ 2) := by
  have hj := usefulScale_add_four_le_cutoff n k
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show usefulScale n k ≤ cutoff n by omega)
  have hdpos : 0 < d := by omega
  have ht := search_failure_at_scale hn (usefulScale n k) d x hk hkr
    (usefulScale_works hn hk)
  rw [← hd] at ht
  have hp := geometric_polynomial_tail hdpos (density_le_remaining_power hk hkn hd)
  have hmul := mul_le_mul_of_nonneg_right ht
    (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 2)
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 6561 * ((k : ℝ) + 1) ^ 2)).2
  nlinarith

/-- Every Boolean input has at most `n` marked positions. -/
theorem markedCount_le (n : ℕ) (x : Fin n → Bool) : markedCount x ≤ n := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- The promised-density bound specialized to the actual positive mark count. -/
theorem search_cutoff_stoppedCost_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → Bool)
    (hr : 0 < markedCount x) :
    stoppedCost x (stages hn 0 (cutoff n)) ≤
      768 * Real.sqrt ((n : ℝ) / ((markedCount x : ℝ) + 1)) := by
  have h := search_cutoff_stoppedCost hn x hr le_rfl (markedCount_le n x)
  have hr' : (0 : ℝ) < markedCount x := by exact_mod_cast hr
  have hrat : (n : ℝ) / markedCount x ≤ 4 * ((n : ℝ) / ((markedCount x : ℝ) + 1)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hr' (by positivity)).2
    have hn' : (0 : ℝ) ≤ n := by positivity
    have hr1 : (1 : ℝ) ≤ markedCount x := by exact_mod_cast hr
    nlinarith
  have hs₁ := Real.sq_sqrt (show 0 ≤ (n : ℝ) / markedCount x by positivity)
  have hs₂ := Real.sq_sqrt
    (show 0 ≤ (n : ℝ) / ((markedCount x : ℝ) + 1) by positivity)
  have hs : Real.sqrt ((n : ℝ) / markedCount x) ≤
      2 * Real.sqrt ((n : ℝ) / ((markedCount x : ℝ) + 1)) := by
    nlinarith [Real.sqrt_nonneg ((n : ℝ) / markedCount x),
      Real.sqrt_nonneg ((n : ℝ) / ((markedCount x : ℝ) + 1))]
  linarith

/-- The expected stopped charge has the required root profile on every input,
including inputs with no marks. -/
theorem search_cutoff_expected {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    stoppedCost x (stages hn 0 (cutoff n)) ≤
      2048 * Real.sqrt ((n : ℝ) / ((markedCount x : ℝ) + 1)) := by
  by_cases hr : markedCount x = 0
  · have hc := (stoppedCost_le_cap x (stages hn 0 (cutoff n))).trans (search_cutoff_cap hn)
    simpa [hr] using hc
  · have hc := search_cutoff_stoppedCost_of_pos hn x (Nat.pos_of_ne_zero hr)
    have hs := Real.sqrt_nonneg ((n : ℝ) / ((markedCount x : ℝ) + 1))
    linarith

/-- With no marked positions, the compiled search returns `none` surely. -/
theorem search_no_marks {n : ℕ} (hn : 0 < n) (N : ℕ) (x : Fin n → Bool)
    (hr : markedCount x = 0) : (search hn N).pr x none = 1 := by
  have hx (i : Fin n) : x i = false := by
    by_contra hi
    have ht : x i = true := by cases h : x i <;> simp_all
    have hmem : i ∈ Finset.univ.filter (fun j => x j = true) := by simp [ht]
    have hp := Finset.card_pos.mpr ⟨i, hmem⟩
    change 0 < markedCount x at hp
    omega
  have hs := (search hn N).sum_pr x
  rw [Fintype.sum_option] at hs
  have hz : ∑ i, (search hn N).pr x (some i) = 0 :=
    Finset.sum_eq_zero (fun i _ => search_verified hn N x i (hx i))
  linarith

/-- Complete verified search guarantees derived from the concrete existing
amplitude-amplification algorithm. The expected cost is the stopped-list charge,
not the fixed-cap cost of the compiled `firstOf` representation. -/
theorem verified_search_guarantees {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    ((search hn (cutoff n)).q : ℝ) ≤ 2048 * Real.sqrt (n : ℝ) ∧
    stoppedCost x (stages hn 0 (cutoff n)) ≤
      2048 * Real.sqrt ((n : ℝ) / ((markedCount x : ℝ) + 1)) ∧
    (∀ i, x i = false → (search hn (cutoff n)).pr x (some i) = 0) ∧
    (∀ i, x i = true → (markedCount x : ℝ) * (search hn (cutoff n)).pr x (some i) =
      1 - (search hn (cutoff n)).pr x none) ∧
    (0 < markedCount x → (search hn (cutoff n)).pr x none ≤
      1 / (6561 * ((markedCount x : ℝ) + 1) ^ 2)) := by
  refine ⟨search_cutoff_cap hn, search_cutoff_expected hn x,
    fun i hi => search_verified hn _ x i hi, fun i hi => search_uniform hn _ x i hi, ?_⟩
  intro hr
  exact search_cutoff_failure hn x hr le_rfl (markedCount_le n x)

end MonoidProduct.Infix.VerifiedSearch
