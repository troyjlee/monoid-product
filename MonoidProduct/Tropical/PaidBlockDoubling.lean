import MonoidProduct.Tropical.PaidBlockLocatorRound
import MonoidProduct.Tropical.DyadicGapsBounds

set_option linter.style.header false

/-! # Finite adaptive paid boundary doubling
The program captures only public tree geometry, a pivot, and a retained cut.
Every attempted radius executes the original two searches, with their full
traces, and the first pair of present boundaries stops further queries.
-/
namespace MonoidProduct.DyadicNode.PaidBlockLocator

/-- The original round at radius `2 ^ t`, with integer-safe pivot `c + 1`. -/
def doublingRound (L c cut t : ℕ) := round L (c - 2 ^ t) c (c + 2 ^ t + 1) cut

/-- Both paid searches have supplied a boundary. -/
def complete {L : ℕ} (v : Option (Boundary L) × Option (Boundary L)) : Bool :=
  v.1.isSome && v.2.isSome

/-- Finite adaptive iteration. Fuel is public, and no hull list or hidden
cardinality is supplied. A successful round is returned without further queries. -/
def doublingFrom (L c cut t : ℕ) : ℕ →
    NodeProgram L (Option (Boundary L) × Option (Boundary L))
  | 0 => .pure (none, none)
  | fuel + 1 => NodeProgram.bind (doublingRound L c cut t) fun v =>
      if complete v then .pure v else doublingFrom L c cut (t + 1) fuel

/-- Public finite horizon: radii `1,...,2 ^ L` suffice for any in-root pivot. -/
def doubling (L c cut : ℕ) := doublingFrom L c cut 0 (L + 1)

/-- Exact adaptive execution preserves the complete trace of every attempted
round, including repeated calls to an original source node. -/
theorem run_doublingFrom_succ {L : ℕ} (test : DyadicNode L → Bool)
    (c cut t fuel : ℕ) :
    NodeProgram.run test (doublingFrom L c cut t (fuel + 1)) =
      let r := NodeProgram.run test (doublingRound L c cut t)
      if complete r.1 then r else
        let s := NodeProgram.run test (doublingFrom L c cut (t + 1) fuel)
        (s.1, r.2 ++ s.2) := by
  simp only [doublingFrom, NodeProgram.run_bind]
  split <;> simp_all [NodeProgram.run]

/-- At radius `2 ^ L`, both answers are present purely because both public
sentinels are in range. No semantic promise on the marking oracle is needed. -/
theorem final_round_complete {L : ℕ} (test : DyadicNode L → Bool)
    (c cut : ℕ) (hc : c ≤ 2 ^ L) :
    complete (NodeProgram.run test (doublingRound L c cut L)).1 = true := by
  rw [doublingRound, run_round]
  have ha : c - 2 ^ L = 0 := Nat.sub_eq_zero_of_le hc
  have hb : 2 ^ L ≤ c + 2 ^ L + 1 := by omega
  simp only [complete, ha]
  cases MidpointHullSearch.search true test 0 (min c cut) (4 * (c + 2 ^ L + 1)) <;>
    cases MidpointHullSearch.search false test c (min (c + 2 ^ L + 1) cut) (4 * (c + 2 ^ L + 1)) <;>
    simp_all [leftResult, rightResult]

/-- An actual round has charge at most `224 sqrt(2 ^ t)`. The factor allows
both integer endpoint rounding and clipping at the left root endpoint. -/
theorem doublingRound_sqrt_bound {L : ℕ} (test : DyadicNode L → Bool)
    (c cut t : ℕ) :
    (((NodeProgram.run test (doublingRound L c cut t)).2).map
      (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
      224 * Real.sqrt ((2 : ℝ)^t) := by
  have h := round_sqrt_bound test (c-2 ^ t) c (c + 2 ^ t + 1) cut
    (Nat.sub_le _ _) (Nat.le_add_right c (2 ^ t + 1))
  have hp : 1 ≤ (2 : ℕ)^t := Nat.one_le_pow t 2 (by omega)
  have hn : c + 2 ^ t + 1-(c-2 ^ t) ≤ 4 * 2 ^ t := by omega
  have hs := Real.sqrt_le_sqrt (Nat.cast_le.mpr hn :
    ((c + 2 ^ t + 1-(c-2 ^ t) : ℕ) : ℝ) ≤ (4 * 2 ^ t : ℕ))
  have he : Real.sqrt ((4 * 2 ^ t : ℕ) : ℝ) = 2 * Real.sqrt ((2 : ℝ)^t) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num [Real.sqrt_eq_iff_eq_sq]
  rw [he] at hs
  change _ ≤ _ at h
  exact h.trans (by nlinarith)

/-- If a specified future round succeeds within the fuel, the adaptive
execution succeeds. This is a termination proof for the actual program. -/
theorem doublingFrom_complete {L : ℕ} (test : DyadicNode L → Bool)
    (c cut t fuel : ℕ) (k : ℕ) (hk : k < fuel)
    (hs : complete (NodeProgram.run test (doublingRound L c cut (t + k))).1 = true) :
    complete (NodeProgram.run test (doublingFrom L c cut t fuel)).1 = true := by
  induction fuel generalizing t k with
  | zero => omega
  | succ fuel ih =>
      rw [run_doublingFrom_succ]
      dsimp only
      split
      · assumption
      · rename_i hf
        cases k with
        | zero => exact False.elim (hf (by simpa using hs))
        | succ k =>
            exact ih (t + 1) k (by omega) (by simpa [Nat.add_assoc, Nat.add_comm,
              Nat.add_left_comm] using hs)

/-- Public tree height supplies sufficient fuel for every in-root pivot,
independently of all hidden hull counts and oracle answers. -/
theorem doubling_complete {L : ℕ} (test : DyadicNode L → Bool)
    (c cut : ℕ) (hc : c ≤ 2 ^ L) :
    complete (NodeProgram.run test (doubling L c cut)).1 = true := by
  exact doublingFrom_complete test c cut 0 (L + 1) L (by omega)
    (by simpa using final_round_complete test c cut hc)

/-- The full accumulated original-node trace is bounded by the geometric
sum over all public radii that could be attempted; early stopping only saves cost. -/
theorem doublingFrom_sqrt_sum {L : ℕ} (test : DyadicNode L → Bool)
    (c cut t fuel : ℕ) :
    (((NodeProgram.run test (doublingFrom L c cut t fuel)).2).map
      (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
      224 * ∑ j ∈ Finset.range fuel, Real.sqrt ((2 : ℝ) ^ (t + j)) := by
  induction fuel generalizing t with
  | zero => simp [doublingFrom, NodeProgram.run]
  | succ fuel ih =>
      rw [run_doublingFrom_succ]
      dsimp only
      have hr := doublingRound_sqrt_bound test c cut t
      have hi := ih (t + 1)
      have hsum : (∑ j ∈ Finset.range (fuel + 1), Real.sqrt ((2 : ℝ) ^ (t + j))) =
          Real.sqrt ((2 : ℝ)^t) + ∑ j ∈ Finset.range fuel, Real.sqrt ((2 : ℝ) ^ (t + 1 + j)) := by
        rw [Finset.sum_range_succ']
        simp [Nat.add_left_comm, add_comm]
      rw [hsum]
      split
      · have hn : 0 ≤ ∑ j ∈ Finset.range fuel, Real.sqrt ((2 : ℝ) ^ (t + 1 + j)) :=
          Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
        nlinarith
      · simp only [List.map_append, List.sum_append]
        linarith

/-- A successful round makes every larger public fuel observationally
identical, including the entire ordered trace, to truncation at that round. -/
theorem run_doublingFrom_truncate {L : ℕ} (test : DyadicNode L → Bool)
    (c cut t k fuel : ℕ) (hk : k < fuel)
    (hs : complete (NodeProgram.run test (doublingRound L c cut (t + k))).1 = true) :
    NodeProgram.run test (doublingFrom L c cut t fuel) =
      NodeProgram.run test (doublingFrom L c cut t (k + 1)) := by
  induction k generalizing t fuel with
  | zero =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have hh : complete (NodeProgram.run test (doublingRound L c cut t)).1 = true :=
            by simpa using hs
          simp only [run_doublingFrom_succ, hh, ↓reduceIte]
  | succ k ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          rw [run_doublingFrom_succ, run_doublingFrom_succ]
          dsimp only
          split
          · rfl
          · rw [ih (t + 1) fuel (by omega) (by simpa [Nat.add_assoc,
                Nat.add_comm, Nat.add_left_comm] using hs)]

/-- A complete adaptive run returns precisely the first complete round.
Every earlier radius failed, and no later radius is paid. -/
theorem doublingFrom_first_success {L : ℕ} (test : DyadicNode L → Bool)
    (c cut t fuel : ℕ)
    (hs : complete (NodeProgram.run test (doublingFrom L c cut t fuel)).1 = true) :
    ∃ k < fuel,
      complete (NodeProgram.run test (doublingRound L c cut (t + k))).1 = true ∧
      (∀ j < k, complete (NodeProgram.run test (doublingRound L c cut (t + j))).1 = false) ∧
      (NodeProgram.run test (doublingFrom L c cut t fuel)).1 =
        (NodeProgram.run test (doublingRound L c cut (t + k))).1 := by
  induction fuel generalizing t with
  | zero => simp [doublingFrom, NodeProgram.run, complete] at hs
  | succ fuel ih =>
      rw [run_doublingFrom_succ] at hs ⊢
      dsimp only at hs ⊢
      split at hs
      · rename_i hh
        simp only [hh, ↓reduceIte]
        exact ⟨0, by omega, by simpa using hh, by simp, by simp⟩
      · rename_i hh
        simp only [hh, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨k, hk, hcomplete, hprior, hout⟩ := ih (t + 1) hs
        refine ⟨k + 1, by omega, ?_, ?_, ?_⟩
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomplete
        · intro j hj
          cases j with
          | zero => simpa using Bool.eq_false_iff.mpr hh
          | succ j =>
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (hprior j (by omega))
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hout

/-- Any successful radius gives an inputwise cost bound for the actual
full-horizon program, not a replacement trace or an assumed cost envelope. -/
theorem doubling_sqrt_bound_of_success {L : ℕ} (test : DyadicNode L → Bool)
    (c cut T : ℕ) (hT : T ≤ L)
    (hs : complete (NodeProgram.run test (doublingRound L c cut T)).1 = true) :
    (((NodeProgram.run test (doubling L c cut)).2).map
      (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
      896 * Real.sqrt ((2 : ℝ)^T) := by
  unfold doubling
  rw [run_doublingFrom_truncate test c cut 0 T (L + 1) (by omega) (by simpa using hs)]
  have h := doublingFrom_sqrt_sum test c cut 0 (T + 1)
  simp only [Nat.zero_add] at h
  have hg := MonoidProduct.sum_sqrt_two_pow_le T
  exact h.trans (by nlinarith)

/-- Summing the actual adaptive trace costs at most `896 sqrt(2 ^ L)`
using the public horizon, without suppressing repeated calls. -/
theorem doubling_sqrt_bound {L : ℕ} (test : DyadicNode L → Bool)
    (c cut : ℕ) :
    (((NodeProgram.run test (doubling L c cut)).2).map
      (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
      896 * Real.sqrt ((2 : ℝ)^L) := by
  have h := doublingFrom_sqrt_sum test c cut 0 (L + 1)
  simp only [Nat.zero_add] at h
  have hg := MonoidProduct.sum_sqrt_two_pow_le L
  exact h.trans (by nlinarith)

/-- Clamp a geometrically sufficient exponent to the public tree horizon.
At the horizon both sentinels are available, while clamping can only reduce
radius. This transports geometric mass bounds to the actual adaptive program. -/
theorem exists_success_radius_le_mass {L : ℕ} (test : DyadicNode L → Bool)
    (c cut : ℕ) (hc : c ≤ 2 ^ L) (D : ℝ)
    (hex : ∃ t : ℕ, D ≤ (2 : ℝ) ^ t ∧ (2 : ℝ) ^ t ≤ 4 * D)
    (hcomplete : ∀ t : ℕ, D ≤ (2 : ℝ) ^ t →
      complete (NodeProgram.run test (doublingRound L c cut t)).1 = true) :
    ∃ T ≤ L, complete (NodeProgram.run test (doublingRound L c cut T)).1 = true ∧
      (2 : ℝ) ^ T ≤ 4 * D := by
  obtain ⟨t, hlo, hhi⟩ := hex
  by_cases ht : t ≤ L
  · exact ⟨t, ht, hcomplete t hlo, hhi⟩
  · refine ⟨L, le_rfl, final_round_complete test c cut hc, ?_⟩
    have hp : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ t := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact hp.trans hhi

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory

/-- Exact-history composition of the actual adaptive run. Each input may
have its own successful radius, and the profile retains that inputwise bound. -/
theorem doubling_profile_of_success {L : ℕ} {I σ X : Type}
    [Fintype I] [DecidableEq σ] [Fintype X] {read : X → I → σ}
    (test : X → DyadicNode L → Bool) (c cut : ℕ) (T : X → ℕ)
    (hT : ∀ x, T x ≤ L)
    (hs : ∀ x, complete (NodeProgram.run (test x) (doublingRound L c cut (T x))).1 = true)
    (C : ℝ) (hC : 0 ≤ C)
    (hnode : NodeProgram.LocalProfiles read (doubling L c cut) test
      (fun u _ => C * Real.sqrt (u.positions.card : ℝ))) :
    HasProfile read (fun x => (NodeProgram.run (test x) (doubling L c cut)).1)
      (fun x => 1792 * C * Real.sqrt ((2 : ℝ) ^ (T x))) := by
  classical
  have h := NodeProgram.profile_run_bound (doubling L c cut) test
    (fun u _ => C * Real.sqrt (u.positions.card : ℝ)) hnode
    (fun x => C * (896 * Real.sqrt ((2 : ℝ) ^ (T x)))) (fun x => by
      rw [List.sum_map_mul_left]
      exact mul_le_mul_of_nonneg_left
        (doubling_sqrt_bound_of_success (test x) c cut (T x) (hT x) (hs x)) hC)
  exact h.mono fun _ => le_of_eq (by ring)

/-- A successful radius at most four times a supplied mass gives the explicit
`3584 C sqrt(D)` profile. Radius success and its geometric mass bound remain
separate hypotheses here; no global cost hypothesis is assumed. -/
theorem doubling_profile_of_mass_radius {L : ℕ} {I σ X : Type}
    [Fintype I] [DecidableEq σ] [Fintype X] {read : X → I → σ}
    (test : X → DyadicNode L → Bool) (c cut : ℕ) (T : X → ℕ) (D : X → ℝ)
    (hT : ∀ x, T x ≤ L)
    (hs : ∀ x, complete (NodeProgram.run (test x) (doublingRound L c cut (T x))).1 = true)
    (_hD : ∀ x, 0 ≤ D x) (hbound : ∀ x, (2 : ℝ) ^ (T x) ≤ 4 * D x)
    (C : ℝ) (hC : 0 ≤ C)
    (hnode : NodeProgram.LocalProfiles read (doubling L c cut) test
      (fun u _ => C * Real.sqrt (u.positions.card : ℝ))) :
    HasProfile read (fun x => (NodeProgram.run (test x) (doubling L c cut)).1)
      (fun x => 3584 * C * Real.sqrt (D x)) := by
  classical
  apply (doubling_profile_of_success test c cut T hT hs C hC hnode).mono
  intro x
  have h := Real.sqrt_le_sqrt (hbound x)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at h
  have hfour : Real.sqrt (4:ℝ) = 2 := by norm_num [Real.sqrt_eq_iff_eq_sq]
  rw [hfour] at h
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1792*C by positivity)]

end MonoidProduct.DyadicNode.PaidBlockLocator
