import MonoidProduct.Tropical.DyadicMidpointSearch

set_option linter.style.header false

/-!
# Instrumented capped midpoint programs and geometric charges

The finite program executes one original-tree whole-window search and two
endpoint-crossing scans. Its final comparison is public computation on at
most three returned nodes. Every Boolean marking observation appears as an
explicit `NodeProgram.query`, and every call is retained with multiplicity.
The total square-root node-size charge is `16√|window| + 20√R`, hence at most
`56√W` for the manuscript cap `R=4W`. These are exact-oracle geometric bounds,
not paid quantum saturation costs or compiler-runtime bounds.
-/

namespace MonoidProduct.DyadicNode.MidpointHullSearch

open WindowHullSearch

variable {L : ℕ}

/-- Select the instrumented whole-window search in the requested direction. -/
def wholeProgram (last : Bool) (L a b : ℕ) : NodeProgram L (Option (DyadicNode L)) :=
  if last then lastCoverProgram L a b else firstCoverProgram L a b

/-- The ordered whole-window call list, including the descending child tests. -/
def wholeTrace (last : Bool) (test : DyadicNode L → Bool) (a b : ℕ) : List (DyadicNode L) :=
  if last then lastCoverTrace test a b else firstCoverTrace test a b

/-- Direction selection preserves both the exact whole-window result and trace. -/
theorem run_wholeProgram (last : Bool) (test : DyadicNode L → Bool) (a b : ℕ) :
    NodeProgram.run test (wholeProgram last L a b) =
      (whole last test a b, wholeTrace last test a b) := by
  cases last
  · exact run_firstCoverProgram test a b
  · exact run_lastCoverProgram test a b

/-- The complete exact-node midpoint program. No test function is captured
inside the program; control flow sees only explicit oracle answers. -/
def program (last : Bool) (L a b R : ℕ) : NodeProgram L (Option (DyadicNode L)) :=
  NodeProgram.bind (wholeProgram last L a b) fun middle =>
    NodeProgram.bind (crossingProgram L a R) fun left =>
      NodeProgram.bind (crossingProgram L b R) fun right =>
        .pure (selectMin (fitsTest a b R) (key last)
          (middle.toList ++ left.toList ++ right.toList))

/-- The full midpoint schedule retains repeated calls across all three scans. -/
def trace (last : Bool) (test : DyadicNode L → Bool) (a b R : ℕ) : List (DyadicNode L) :=
  wholeTrace last test a b ++ crossingTestTrace test a R ++ crossingTestTrace test b R

/-- The instrumented program agrees exactly with both the canonical search
output and its multiplicity-aware ordered call trace. -/
theorem run_program (last : Bool) (test : DyadicNode L → Bool) (a b R : ℕ) :
    NodeProgram.run test (program last L a b R) =
      (search last test a b R, trace last test a b R) := by
  simp [program, NodeProgram.run_bind, run_wholeProgram, run_crossingProgram,
    NodeProgram.run, search, candidates, trace, List.append_assoc]

/-- Actual program success has the intrinsic canonical midpoint specification. -/
theorem program_eq_some_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (last : Bool) (a b R : ℕ) (hwidth : b - a ≤ R) (u : DyadicNode L) :
    (NodeProgram.run test (program last L a b R)).1 = some u ↔
      Extreme last S a b R u := by
  rw [run_program]
  exact search_eq_some_iff test hexact hmono hleaf last a b R hwidth u

/-- The whole-window phase in either direction has charge at most sixteen
times the square root of the number of original positions in the window. -/
theorem wholeTrace_sqrt_bound (last : Bool) (test : DyadicNode L → Bool) (a b : ℕ) :
    ((wholeTrace last test a b).map (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
      16 * Real.sqrt ((window L a b).card : ℝ) := by
  cases last
  · exact firstCoverTrace_sqrt_bound test a b
  · exact lastCoverTrace_sqrt_bound test a b

/-- Every midpoint call is charged, including repeats between whole-window
and crossing phases; the cap need not satisfy the correctness hypothesis. -/
theorem trace_sqrt_bound (last : Bool) (test : DyadicNode L → Bool) (a b R : ℕ) :
    ((trace last test a b R).map (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
      16 * Real.sqrt ((window L a b).card : ℝ) + 20 * Real.sqrt R := by
  have hm := wholeTrace_sqrt_bound last test a b
  have ha : ((crossingTestTrace test a R).map
      (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤ 10 * Real.sqrt R := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      crossingTestTrace_sqrt_bound test a R
  have hb : ((crossingTestTrace test b R).map
      (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤ 10 * Real.sqrt R := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      crossingTestTrace_sqrt_bound test b R
  simp only [trace, List.map_append, List.sum_append]
  linarith

/-- A clipped original-position window has no more positions than its public
natural length, even if its right endpoint is beyond the original word. -/
theorem card_window_le (L a b : ℕ) : (window L a b).card ≤ b - a := by
  have hsub : (window L a b).image Fin.val ⊆ Finset.Ico a b := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_Ico.mpr (mem_window.mp hj)
  have hc := Finset.card_le_card hsub
  simpa only [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] using hc

/-- Public-length form of the midpoint charge, valid also for out-of-bounds
endpoints because the original window is intersected with the word. -/
theorem trace_sqrt_length_bound (last : Bool) (test : DyadicNode L → Bool) (a b R : ℕ) :
    ((trace last test a b R).map (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
      16 * Real.sqrt ((b - a : ℕ) : ℝ) + 20 * Real.sqrt R := by
  have hc := trace_sqrt_bound last test a b R
  have hw := Real.sqrt_le_sqrt (Nat.cast_le.mpr (card_window_le L a b) :
    ((window L a b).card : ℝ) ≤ (b - a : ℕ))
  linarith

/-- With cap `4W`, the actual interpreted program has square-root node-size
charge at most `56√W`. The oracle's paid saturation factor is not supplied. -/
theorem program_four_width_sqrt_bound (last : Bool) (test : DyadicNode L → Bool) (a b : ℕ) :
    (((NodeProgram.run test (program last L a b (4 * (b - a)))).2).map
      (fun u => Real.sqrt (u.positions.card : ℝ))).sum ≤
        56 * Real.sqrt ((b - a : ℕ) : ℝ) := by
  rw [run_program]
  have h := trace_sqrt_length_bound last test a b (4 * (b - a))
  have hs : Real.sqrt ((4 * (b - a) : ℕ) : ℝ) = 2 * Real.sqrt ((b - a : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (4 : ℕ))]
    norm_num only [Nat.cast_ofNat]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hs] at h
  linarith

end MonoidProduct.DyadicNode.MidpointHullSearch
