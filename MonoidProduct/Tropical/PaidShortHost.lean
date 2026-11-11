import MonoidProduct.Tropical.PaidTermination
import MonoidProduct.Tropical.PaidRetainedHosts

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Exhaustive paid original-cell transcripts for short retained hosts. -/
namespace MonoidProduct.DyadicNode.PaidShortHost
open Tropical Tropical.LocalQuery Tropical.ExactHistory PaidBlockLocator
open PaidAllDescriptorPayload PaidAuxiliaryCalls Tropical.NeighborBlockGeometry
open Tropical.NeighborAuxiliaryLedger PaidPrimaryHistory Tropical.NeighborLocalAlgorithm
variable {L m lo : ℕ} {S X : Type} [Fintype S] [DecidableEq S]
  [Fintype X] [DecidableEq X]

/-- A cell retains actual discovered endpoints and the validated original
block payload; failed endpoint discovery is kept as an explicit rejection. -/
abbrev Record (L : ℕ) := Option ((Boundary L × Boundary L) × Output L)

/-- Execute the original containing-block locator at a public cell, then
validate precisely its returned descriptor using the retained last hull. -/
noncomputable def atCell (letter : S → TMat 4) (τ : ℝ) (q : DyadicNode L)
    (c : ℕ) (x : Fin (2 ^ L) → S) : Record L :=
  match (NodeProgram.run (fun u => saturationBit τ (u.product letter x))
    (doubling L c q.lo)).1 with
  | (some a, some b) => some ((a, b), output letter τ q (a, b) x)
  | _ => none

/-- Every public cell is queried in order; repeated containing blocks remain
repeated paid records, rather than receiving a hidden-index lookup for free. -/
noncomputable def history (letter : S → TMat 4) (τ : ℝ) (q : DyadicNode L)
    (lo m : ℕ) (x : Fin (2 ^ L) → S) : List (Record L) :=
  (List.finRange m).map (fun j => atCell letter τ q (lo + j.val) x)

namespace RetainedHost
variable {P : X → DyadicNode L → Prop} {h : ∀ x, 0 < hullCount (P x)}
    (G : PaidAuxiliaryCalls.RetainedHost P h lo m)

/-- Transport a literal public host cell into its original induced host. -/
def cell (j : Fin m) (x : X) : (G.host x).Cell := Fin.cast (G.length_eq x).symm j

/-- The hidden block index is a proof-side specification of the public cell
locator, not an input to the transcript construction. -/
noncomputable def index (j : Fin m) (x : X) : ℕ :=
  ((G.cuts x).block (G.host x).ordered (G.host x).bounded (cell G j x)).val

/-- The specified cell block is one of the original blocks in this host. -/
theorem index_mem (j : Fin m) (x : X) :
    (G.host x).left ≤ index G j x ∧ index G j x < (G.host x).right := by
  have hs := (G.cuts x).block_spec (G.host x).ordered (G.host x).bounded (cell G j x)
  exact ⟨hs.1, hs.2.1⟩

/-- The correctness-side block index belongs to the full original partition. -/
theorem index_lt (j : Fin m) (x : X) : index G j x < hullCount (P x) := by
  have := index_mem G j x
  have := (G.host x).bounded
  have := h x
  omega

/-- The block really contains the queried public fixed-lattice cell. -/
theorem contains (j : Fin m) (x : X) :
    (lo + j.val + 1 : ℝ) ∈ (physicalFamily (P x) (h x)).logicalBlock (index G j x) := by
  have hs := ((G.cuts x).block_spec (G.host x).ordered (G.host x).bounded (cell G j x)).2.2
  simpa only [index, cell, Fin.val_cast, G.left_eq x, Nat.cast_add, Nat.cast_one] using hs

/-- The mass of every queried block is bounded by the retained host length. -/
theorem mass_le (j : Fin m) (x : X) :
    (physicalFamily (P x) (h x)).mass (index G j x) ≤ (m : ℝ) := by
  have hs := (G.cuts x).block_spec (G.host x).ordered (G.host x).bounded (cell G j x)
  have he := (G.cuts x).cellMass_eq (G.host x).ordered (G.host x).bounded
    ((G.cuts x).block (G.host x).ordered (G.host x).bounded (cell G j x)) hs.1 hs.2.1
  have hb := NeighborSampling.cellMass_le
    ((G.cuts x).block (G.host x).ordered (G.host x).bounded)
    ((G.cuts x).block (G.host x).ordered (G.host x).bounded (cell G j x))
  rw [he, G.length_eq x] at hb
  exact hb

/-- Every original block in the host contains a public enumerated cell, so
exhaustive cell discovery covers all blocks without hidden-index queries. -/
theorem covers (x : X) (i : ℕ)
    (hi : (G.host x).left ≤ i ∧ i < (G.host x).right) :
    ∃ j : Fin m, index G j x = i := by
  have hc := h x
  have hb := (G.host x).bounded
  have il : i ≤ hullCount (P x) - 1 + 1 := by omega
  have ir : i + 1 ≤ hullCount (P x) - 1 + 1 := by omega
  have hl := (G.cuts x).mono hi.1 il
  have hr := (G.cuts x).mono (by omega : i + 1 ≤ (G.host x).right) hb
  have hs := (cut_lt (G.cuts x) il ir).mpr (by omega : i < i + 1)
  let j : Fin m := ⟨(G.cuts x).cut i - (G.cuts x).cut (G.host x).left, by
    have := G.length_eq x
    omega⟩
  refine ⟨j, ?_⟩
  have he := ((G.cuts x).block_eq_iff (G.host x).ordered (G.host x).bounded
    (cell G j x) ⟨i, by omega⟩).mpr ?_
  · exact congrArg Fin.val he
  · simp only [cell, Fin.val_cast]
    dsimp only [j]
    exact ⟨hi.1, hi.2, by omega, by omega⟩

end RetainedHost

variable {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (G : PaidAuxiliaryCalls.RetainedHost (fun x => Saturated letter (read x) τ) h lo m)

include hL hq h G

/-- The executable public-cell output is exactly its original containing
block descriptor and fully validated payload. -/
theorem atCell_eq (j : Fin m) (x : X) :
    atCell letter τ q (lo + j.val) (read x) =
      some (descriptor (Saturated letter (read x) τ) (h x) (RetainedHost.index G j x),
        output letter τ q
          (descriptor (Saturated letter (read x) τ) (h x) (RetainedHost.index G j x))
          (read x)) := by
  have he := doubling_eq_physical_boundaries
    (fun u => saturationBit τ (u.product letter (read x)))
    (saturationBit_product_eq_true letter (read x) τ) (saturated_hereditary hL (read x) τ)
    (not_saturated_leaf hL (read x) τ) (hq x) (h x)
    (c := lo + j.val) (RetainedHost.index_lt G j x) (by
      simpa only [Nat.cast_add] using RetainedHost.contains G j x)
  simp only [atCell, he, descriptor]

open Classical in
/-- Every literal cell call has actual locator and validation factors, bounded
by `14672 C₃ sqrt(m)` because its whole block belongs to the retained host. -/
theorem supported_atCell (j : Fin m) :
    HasSupportedDual read (fun x => atCell letter τ q (lo + j.val) (read x)) Set.univ
      (14672 * WidthThree.fullDualConstant * Real.sqrt (m : ℝ)) := by
  classical
  have hf := supported_locator_payload hL read τ q hq h (lo + j.val)
    (RetainedHost.index G j) (RetainedHost.index_lt G j)
    (fun x => by simpa only [Nat.cast_add] using RetainedHost.contains G j x)
  have he := hf.ofKer (g := fun x => atCell letter τ q (lo + j.val) (read x))
    (fun x y => by rw [atCell_eq hL read τ q hq h G j x,
      atCell_eq hL read τ q hq h G j y]; simp only [Option.some.injEq])
  apply he.mono (fun x => ?_) (fun _ => Set.subset_univ _)
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (RetainedHost.mass_le G j x))
  exact mul_nonneg (by norm_num) WidthThree.fullDualConstant_nonneg

open Classical in
/-- Exhaustive paid cell records cost at most `m · 14672 C₃ sqrt(m)`. Repeated
blocks are charged again; no hidden deduplication or free lookup is used. -/
theorem supported_history :
    HasSupportedDual read (fun x => history letter τ q lo m (read x)) Set.univ
      ((m : ℝ) * (14672 * WidthThree.fullDualConstant * Real.sqrt (m : ℝ))) := by
  classical
  have hh := supported_list (fun j x => atCell letter τ q (lo + (j : Fin m).val) (read x))
    (fun _ => 14672 * WidthThree.fullDualConstant * Real.sqrt (m : ℝ)) Set.univ
    (List.finRange m) (fun j _ => supported_atCell hL read τ q hq h G j)
  simpa only [history, List.map_const', List.length_finRange, List.sum_replicate,
    nsmul_eq_mul] using hh

open Classical in
/-- Short retained hosts have an explicit square-root terminal preparation
bound, with factors constructed by actual original-cell discovery. -/
theorem supported_short_history (hm : m ≤ 16) :
    HasSupportedDual read (fun x => history letter τ q lo m (read x)) Set.univ
      (234752 * WidthThree.fullDualConstant * Real.sqrt (m : ℝ)) := by
  apply (supported_history hL read τ q hq h G).cost_mono
  have hK := WidthThree.fullDualConstant_nonneg
  have hs := Real.sqrt_nonneg (m : ℝ)
  have hn : (m : ℝ) ≤ 16 := by exact_mod_cast hm
  nlinarith [mul_le_mul_of_nonneg_right hn
    (show 0 ≤ 14672 * WidthThree.fullDualConstant * Real.sqrt (m : ℝ) by positivity)]

/-- Every genuine original block is represented in the actual paid cell
transcript, including the rightmost block's final validator branch. -/
theorem history_covers (x : X) (i : ℕ)
    (hi : (G.host x).left ≤ i ∧ i < (G.host x).right) :
    some (descriptor (Saturated letter (read x) τ) (h x) i,
      output letter τ q (descriptor (Saturated letter (read x) τ) (h x) i) (read x)) ∈
        history letter τ q lo m (read x) := by
  obtain ⟨j, hj⟩ := RetainedHost.covers G x i hi
  apply List.mem_map.mpr
  refine ⟨j, List.mem_finRange j, ?_⟩
  rw [atCell_eq hL read τ q hq h G, hj]

/-- Membership in the executable transcript is exactly membership among
original host blocks, allowing repeated records for repeated containing cells. -/
theorem mem_history_iff (x : X) (r : Record L) :
    r ∈ history letter τ q lo m (read x) ↔
      ∃ i, (G.host x).left ≤ i ∧ i < (G.host x).right ∧
        r = some (descriptor (Saturated letter (read x) τ) (h x) i,
          output letter τ q (descriptor (Saturated letter (read x) τ) (h x) i) (read x)) := by
  constructor
  · intro hr
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hr
    have hm := RetainedHost.index_mem G j x
    exact ⟨RetainedHost.index G j x, hm.1, hm.2,
      hj.symm.trans (atCell_eq hL read τ q hq h G j x)⟩
  · rintro ⟨i, hl, hr, rfl⟩
    exact history_covers hL read τ q hq h G x i ⟨hl, hr⟩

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
def flag (τ : ℝ) (rs : List (Record L)) : Prop :=
  (∃ d z, some (d, z) ∈ rs ∧ PaidTermination.vertex τ z) ∨
  (∃ d e z w, some (d, z) ∈ rs ∧ some (e, w) ∈ rs ∧
    d.2 = e.1 ∧ PaidTermination.edge τ z w)

/-- The exhaustive paid terminal predicate is exactly the vertex and adjacent
edge OR on the original induced host, including its final block. -/
theorem flag_correct (x : X) :
    flag τ (history letter τ q lo m (read x)) ↔
      NeighborPotential.pathFlag (G.host x).left (G.host x).right
        (fun i => PaidTermination.vertex τ
          (output letter τ q (descriptor (Saturated letter (read x) τ) (h x) i) (read x)))
        (fun i => PaidTermination.edge τ
          (output letter τ q (descriptor (Saturated letter (read x) τ) (h x) i) (read x))
          (output letter τ q (descriptor (Saturated letter (read x) τ) (h x) (i + 1))
            (read x))) := by
  constructor
  · rintro (⟨d, z, hm, hv⟩ | ⟨d, e, z, w, hm, hn, he, hv⟩)
    · obtain ⟨i, hl, hr, hi⟩ := (mem_history_iff hL read τ q hq h G x _).mp hm
      have hz := congrArg Prod.snd (Option.some.inj hi)
      dsimp only at hz
      exact Or.inl ⟨i, hl, hr, by simpa only [hz] using hv⟩
    · obtain ⟨i, hl, hr, hi⟩ := (mem_history_iff hL read τ q hq h G x _).mp hm
      obtain ⟨j, jl, jr, hj⟩ := (mem_history_iff hL read τ q hq h G x _).mp hn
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
    · exact Or.inl ⟨_, _, history_covers hL read τ q hq h G x i ⟨hl, hr⟩, hv⟩
    · exact Or.inr ⟨_, _, _, _,
        history_covers hL read τ q hq h G x i ⟨hl, by omega⟩,
        history_covers hL read τ q hq h G x (i + 1) ⟨by omega, hr⟩, rfl, hv⟩

omit hL read hq h G q in
/-- The total Boolean terminal decision is computed from paid records alone. -/
noncomputable def terminalBit (τ : ℝ) (rs : List (Record L)) : Bool := by
  classical
  exact decide (flag τ rs)

/-- The Boolean output decides exactly the original host's induced-path OR. -/
theorem terminalBit_correct (x : X) :
    terminalBit τ (history letter τ q lo m (read x)) = true ↔
      NeighborPotential.pathFlag (G.host x).left (G.host x).right
        (fun i => PaidTermination.vertex τ
          (output letter τ q (descriptor (Saturated letter (read x) τ) (h x) i) (read x)))
        (fun i => PaidTermination.edge τ
          (output letter τ q (descriptor (Saturated letter (read x) τ) (h x) i) (read x))
          (output letter τ q (descriptor (Saturated letter (read x) τ) (h x) (i + 1))
            (read x))) := by
  classical
  simp only [terminalBit, decide_eq_true_eq]
  exact flag_correct hL read τ q hq h G x

open Classical in
/-- The exact short-host terminal bit retained alongside all executed cell
records has the same explicit square-root cost and no postprocessing mask. -/
theorem supported_terminal (hm : m ≤ 16) :
    HasSupportedDual read
      (fun x => (history letter τ q lo m (read x),
        terminalBit τ (history letter τ q lo m (read x)))) Set.univ
      (234752 * WidthThree.fullDualConstant * Real.sqrt (m : ℝ)) := by
  classical
  apply (supported_short_history hL read τ q hq h G hm).ofKer
  intro x y
  constructor
  · intro he
    exact Prod.ext he (congrArg (terminalBit τ) he)
  · exact congrArg Prod.fst

end MonoidProduct.DyadicNode.PaidShortHost
