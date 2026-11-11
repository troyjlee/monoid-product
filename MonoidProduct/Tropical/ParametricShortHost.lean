import MonoidProduct.Tropical.ParametricTerminationBlocks
import MonoidProduct.Tropical.ParametricPaidHistoryFullBlocks
import MonoidProduct.Tropical.ParametricPaidHistory
import MonoidProduct.Tropical.PaidShortHost
import MonoidProduct.Tropical.PaidRetainedHosts

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Exhaustive paid original-cell transcripts for short retained hosts. -/
namespace MonoidProduct.DyadicNode.ParametricShortHost
open Tropical Tropical.LocalQuery Tropical.ExactHistory PaidBlockLocator
open ParametricPaidHistoryFullBlocks PaidAuxiliaryCalls Tropical.NeighborBlockGeometry
open Tropical.NeighborAuxiliaryLedger PaidPrimaryHistory Tropical.NeighborLocalAlgorithm
open Tropical.LocalQuery.WidthParametricPayload
variable {k L m lo : ℕ} {S X : Type} [Fintype S] [DecidableEq S]
  [Fintype X] [DecidableEq X]
variable (H : SmallerOutput S k)

/-- A cell retains actual discovered endpoints and the validated original
block payload; failed endpoint discovery is kept as an explicit rejection. -/
abbrev Record (L : ℕ) := Option ((Boundary L × Boundary L) × Output H L)

/-- Execute the original containing-block locator at a public cell, then
validate precisely its returned descriptor using the retained last hull. -/
noncomputable def atCell (letter : S → TMat (k + 4)) (τ : ℝ) (q : DyadicNode L)
    (c : ℕ) (x : Fin (2 ^ L) → S) : Record H L :=
  match (NodeProgram.run (fun u => saturationBit τ (u.product letter x))
    (doubling L c q.lo)).1 with
  | (some a, some b) => some ((a, b), output H letter τ q (a, b) x)
  | _ => none

/-- Every public cell is queried in order; repeated containing blocks remain
repeated paid records, rather than receiving a hidden-index lookup for free. -/
noncomputable def history (letter : S → TMat (k + 4)) (τ : ℝ) (q : DyadicNode L)
    (lo m : ℕ) (x : Fin (2 ^ L) → S) : List (Record H L) :=
  (List.finRange m).map (fun j => atCell H letter τ q (lo + j.val) x)



variable {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (G : PaidAuxiliaryCalls.RetainedHost (fun x => Saturated letter (read x) τ) h lo m)

include hL hq h G

/-- The executable public-cell output is exactly its original containing
block descriptor and fully validated payload. -/
theorem atCell_eq (j : Fin m) (x : X) :
    atCell H letter τ q (lo + j.val) (read x) =
      some (descriptor (Saturated letter (read x) τ) (h x)
          (PaidShortHost.RetainedHost.index G j x),
        output H letter τ q
          (descriptor (Saturated letter (read x) τ) (h x) (PaidShortHost.RetainedHost.index G j x))
          (read x)) := by
  have he := doubling_eq_physical_boundaries
    (fun u => saturationBit τ (u.product letter (read x)))
    (saturationBit_product_eq_true letter (read x) τ) (saturated_hereditary hL (read x) τ)
    (not_saturated_leaf hL (read x) τ) (hq x) (h x)
    (c := lo + j.val) (PaidShortHost.RetainedHost.index_lt G j x) (by
      simpa only [Nat.cast_add] using PaidShortHost.RetainedHost.contains G j x)
  simp only [atCell, he, descriptor]

open Classical in
/-- Every literal cell call has actual locator and validation factors, bounded
by `14672 C sqrt(m)` because its whole block belongs to the retained host. -/
theorem supported_atCell (j : Fin m) :
    HasSupportedDual read (fun x => atCell H letter τ q (lo + j.val) (read x)) Set.univ
      (14672 * H.coefficient * Real.sqrt (m : ℝ)) := by
  classical
  have hf := supported_locator_payload H hL read τ q hq h (lo + j.val)
    (PaidShortHost.RetainedHost.index G j) (PaidShortHost.RetainedHost.index_lt G j)
    (fun x => by simpa only [Nat.cast_add] using PaidShortHost.RetainedHost.contains G j x)
  have he := hf.ofKer (g := fun x => atCell H letter τ q (lo + j.val) (read x))
    (fun x y => by rw [atCell_eq H hL read τ q hq h G j x,
      atCell_eq H hL read τ q hq h G j y]; simp only [Option.some.injEq])
  apply he.mono (fun x => ?_) (fun _ => Set.subset_univ _)
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (PaidShortHost.RetainedHost.mass_le G j x))
  exact mul_nonneg (by norm_num) H.nonneg

open Classical in
/-- Exhaustive paid cell records cost at most `m · 14672 C sqrt(m)`. Repeated
blocks are charged again; no hidden deduplication or free lookup is used. -/
theorem supported_history :
    HasSupportedDual read (fun x => history H letter τ q lo m (read x)) Set.univ
      ((m : ℝ) * (14672 * H.coefficient * Real.sqrt (m : ℝ))) := by
  classical
  have hh := supported_list (fun j x => atCell H letter τ q (lo + (j : Fin m).val) (read x))
    (fun _ => 14672 * H.coefficient * Real.sqrt (m : ℝ)) Set.univ
    (List.finRange m) (fun j _ => supported_atCell H hL read τ q hq h G j)
  simpa only [history, List.map_const', List.length_finRange, List.sum_replicate,
    nsmul_eq_mul] using hh

open Classical in
/-- Short retained hosts have an explicit square-root terminal preparation
bound, with factors constructed by actual original-cell discovery. -/
theorem supported_short_history (hm : m ≤ 16) :
    HasSupportedDual read (fun x => history H letter τ q lo m (read x)) Set.univ
      (234752 * H.coefficient * Real.sqrt (m : ℝ)) := by
  apply (supported_history H hL read τ q hq h G).cost_mono
  have hK := H.nonneg
  have hs := Real.sqrt_nonneg (m : ℝ)
  have hn : (m : ℝ) ≤ 16 := by exact_mod_cast hm
  nlinarith [mul_le_mul_of_nonneg_right hn
    (show 0 ≤ 14672 * H.coefficient * Real.sqrt (m : ℝ) by positivity)]

/-- Every genuine original block is represented in the actual paid cell
transcript, including the rightmost block's final validator branch. -/
theorem history_covers (x : X) (i : ℕ)
    (hi : (G.host x).left ≤ i ∧ i < (G.host x).right) :
    some (descriptor (Saturated letter (read x) τ) (h x) i,
      output H letter τ q (descriptor (Saturated letter (read x) τ) (h x) i) (read x)) ∈
        history H letter τ q lo m (read x) := by
  obtain ⟨j, hj⟩ := PaidShortHost.RetainedHost.covers G x i hi
  apply List.mem_map.mpr
  refine ⟨j, List.mem_finRange j, ?_⟩
  rw [atCell_eq H hL read τ q hq h G, hj]

/-- Membership in the executable transcript is exactly membership among
original host blocks, allowing repeated records for repeated containing cells. -/
theorem mem_history_iff (x : X) (r : Record H L) :
    r ∈ history H letter τ q lo m (read x) ↔
      ∃ i, (G.host x).left ≤ i ∧ i < (G.host x).right ∧
        r = some (descriptor (Saturated letter (read x) τ) (h x) i,
          output H letter τ q (descriptor (Saturated letter (read x) τ) (h x) i) (read x)) := by
  constructor
  · intro hr
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hr
    have hm := PaidShortHost.RetainedHost.index_mem G j x
    exact ⟨PaidShortHost.RetainedHost.index G j x, hm.1, hm.2,
      hj.symm.trans (atCell_eq H hL read τ q hq h G j x)⟩
  · rintro ⟨i, hl, hr, rfl⟩
    exact history_covers H hL read τ q hq h G x i ⟨hl, hr⟩

omit hL hq in
/-- Equality of literal right and left boundary labels is exactly adjacency
of original block ordinals. In particular, duplicate same-block records never
create a false edge. -/
theorem descriptor_adjacent (x : X) (i j : ℕ)
    (hi : i < hullCount (Saturated letter (read x) τ))
    (hj : j < hullCount (Saturated letter (read x) τ)) :
    (descriptor (Saturated letter (read x) τ) (h x) i).2 =
      (descriptor (Saturated letter (read x) τ) (h x) j).1 ↔ i + 1 = j := by
  constructor
  · intro he
    have hc : (G.cuts x).cut (i + 1) = (G.cuts x).cut j := by
      rw [PaidRetainedHosts.cut_eq_boundary (h x) (G.cuts x) (by omega),
        PaidRetainedHosts.cut_eq_boundary (h x) (G.cuts x) (by omega)]
      exact congrArg (fun a : Boundary L => a.coordinate / 2) he
    have hb := h x
    have hi' : i + 1 ≤ hullCount (Saturated letter (read x) τ) - 1 + 1 := by omega
    have hj' : j ≤ hullCount (Saturated letter (read x) τ) - 1 + 1 := by omega
    have h1 := cut_lt (G.cuts x) hi' hj'
    have h2 := cut_lt (G.cuts x) hj' hi'
    rw [hc] at h1 h2
    simp only [lt_self_iff_false, false_iff] at h1 h2
    omega
  · intro he
    change physicalBoundary _ _ (i + 1) = physicalBoundary _ _ j
    rw [he]

omit hL read hq h G q in
/-- The terminal predicate reads only accepted cell records. Edges join
matching original boundaries, never two copies of one block or a cross-gap pair. -/
def flag (τ : ℝ) (rs : List (Record H L)) : Prop :=
  (∃ d z, some (d, z) ∈ rs ∧ ParametricTerminationBlocks.vertex H τ z) ∨
  (∃ d e z w, some (d, z) ∈ rs ∧ some (e, w) ∈ rs ∧
    d.2 = e.1 ∧ ParametricTerminationBlocks.edge H τ z w)

/-- The exhaustive paid terminal predicate is exactly the vertex and adjacent
edge OR on the original induced host, including its final block. -/
theorem flag_correct (x : X) :
    flag H τ (history H letter τ q lo m (read x)) ↔
      NeighborPotential.pathFlag (G.host x).left (G.host x).right
        (fun i => ParametricTerminationBlocks.vertex H τ
          (output H letter τ q (descriptor (Saturated letter (read x) τ) (h x) i) (read x)))
        (fun i => ParametricTerminationBlocks.edge H τ
          (output H letter τ q (descriptor (Saturated letter (read x) τ) (h x) i) (read x))
          (output H letter τ q (descriptor (Saturated letter (read x) τ) (h x) (i + 1))
            (read x))) := by
  constructor
  · rintro (⟨d, z, hm, hv⟩ | ⟨d, e, z, w, hm, hn, he, hv⟩)
    · obtain ⟨i, hl, hr, hi⟩ := (mem_history_iff H hL read τ q hq h G x _).mp hm
      have hz := congrArg Prod.snd (Option.some.inj hi)
      dsimp only at hz
      exact Or.inl ⟨i, hl, hr, by simpa only [hz] using hv⟩
    · obtain ⟨i, hl, hr, hi⟩ := (mem_history_iff H hL read τ q hq h G x _).mp hm
      obtain ⟨j, jl, jr, hj⟩ := (mem_history_iff H hL read τ q hq h G x _).mp hn
      have hd := congrArg Prod.fst (Option.some.inj hi)
      have hd' := congrArg Prod.fst (Option.some.inj hj)
      have hz := congrArg Prod.snd (Option.some.inj hi)
      have hw := congrArg Prod.snd (Option.some.inj hj)
      dsimp only at hd hd' hz hw
      have hb := (G.host x).bounded
      have hc := h x
      have ha := (descriptor_adjacent read τ h G x i j (by omega) (by omega)).mp
        (by simpa only [← hd, ← hd'] using he)
      subst j
      exact Or.inr ⟨i, hl, jr, by simpa only [hz, hw] using hv⟩
  · rintro (⟨i, hl, hr, hv⟩ | ⟨i, hl, hr, hv⟩)
    · exact Or.inl ⟨_, _, history_covers H hL read τ q hq h G x i ⟨hl, hr⟩, hv⟩
    · exact Or.inr ⟨_, _, _, _,
        history_covers H hL read τ q hq h G x i ⟨hl, by omega⟩,
        history_covers H hL read τ q hq h G x (i + 1) ⟨by omega, hr⟩, rfl, hv⟩

omit hL read hq h G q in
/-- The total Boolean terminal decision is computed from paid records alone. -/
noncomputable def terminalBit (τ : ℝ) (rs : List (Record H L)) : Bool := by
  classical
  exact decide (flag H τ rs)

/-- The Boolean output decides exactly the original host's induced-path OR. -/
theorem terminalBit_correct (x : X) :
    terminalBit H τ (history H letter τ q lo m (read x)) = true ↔
      NeighborPotential.pathFlag (G.host x).left (G.host x).right
        (fun i => ParametricTerminationBlocks.vertex H τ
          (output H letter τ q (descriptor (Saturated letter (read x) τ) (h x) i) (read x)))
        (fun i => ParametricTerminationBlocks.edge H τ
          (output H letter τ q (descriptor (Saturated letter (read x) τ) (h x) i) (read x))
          (output H letter τ q (descriptor (Saturated letter (read x) τ) (h x) (i + 1))
            (read x))) := by
  classical
  simp only [terminalBit, decide_eq_true_eq]
  exact flag_correct H hL read τ q hq h G x

open Classical in
/-- The exact short-host terminal bit retained alongside all executed cell
records has the same explicit square-root cost and no postprocessing mask. -/
theorem supported_terminal (hm : m ≤ 16) :
    HasSupportedDual read
      (fun x => (history H letter τ q lo m (read x),
        terminalBit H τ (history H letter τ q lo m (read x)))) Set.univ
      (234752 * H.coefficient * Real.sqrt (m : ℝ)) := by
  classical
  apply (supported_short_history H hL read τ q hq h G hm).ofKer
  intro x y
  constructor
  · intro he
    exact Prod.ext he (congrArg (terminalBit H τ) he)
  · exact congrArg Prod.fst

end MonoidProduct.DyadicNode.ParametricShortHost
