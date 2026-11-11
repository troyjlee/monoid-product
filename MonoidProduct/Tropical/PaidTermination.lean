import MonoidProduct.Tropical.PaidAllDescriptorPayload
import MonoidProduct.Tropical.NeighborLocalAlgorithm

set_option linter.style.header false

/-! # Concrete termination tests on paid original-block payloads

These readouts use only retained data. Correctness refers to original interval
products, not to possibly saturated aggregate gaps. This is the terminal and
erasure interface of `constant.tex`, `lem:ut-hidden-or`, not a query recurrence.
-/
namespace MonoidProduct.DyadicNode.PaidTermination
open Tropical.LocalQuery Tropical Tropical.CappedProduct PaidAllDescriptorPayload
open PaidBlockLocator PaidPrimaryHistory PaidBlockValidation PaidValidationMass
open Tropical.NeighborPrimaryHistory Tropical.NeighborPotential
variable {L : ℕ}

/-- Read the retained table matrix, rejecting an unaccepted rich validator or
an absent final payload. No word, locator, or hidden ordinal is consulted. -/
noncomputable def matrix : Output L → Option (TMat 4)
  | .inl none => none
  | .inl (some ⟨_, r, t⟩) => if r.2 = none then none else some t.matrix
  | .inr ⟨_, none⟩ => none
  | .inr ⟨_, some d⟩ => some d.2.matrix

/-- The full top-entry test on an accepted original-block table. -/
def vertex (τ : ℝ) (z : Output L) : Prop :=
  ∃ M, matrix z = some M ∧ (τ : Trop) < M 0 3

/-- The neighbor test reads only proper entries of two accepted tables and
one common strictly interior state. -/
def edge (τ : ℝ) (z w : Output L) : Prop :=
  ∃ M N, matrix z = some M ∧ matrix w = some N ∧
    ∃ t : Fin 4, 0 < t ∧ t < 3 ∧ (τ : Trop) < M 0 t + N t 3

/-- Absent unknown-block payloads cannot terminate positively. -/
theorem reject_vertex (τ : ℝ) : ¬ vertex τ (.inl none : Output L) := by
  simp [vertex, matrix]

/-- Absent final-block payloads cannot supply either side of a neighbor edge. -/
theorem reject_final_edge (τ : ℝ) (n : ℕ) (z : Output L) :
    ¬ edge τ (.inr ⟨n, none⟩) z ∧ ¬ edge τ z (.inr ⟨n, none⟩) := by
  simp [edge, matrix]

variable {σ : Type} [Fintype σ] [DecidableEq σ]

set_option backward.isDefEq.respectTransparency false in
/-- A genuine nonfinal descriptor reads the actual complete original block
table; validator acceptance follows from intrinsic hull minimality. -/
theorem matrix_nonfinal {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (q : DyadicNode L) (x : Fin (2 ^ L) → σ)
    (h : 0 < hullCount (Saturated letter x τ)) {i : ℕ}
    (hi : i < hullCount (Saturated letter x τ) - 1) :
    let p := predecessor (Saturated letter x τ) h i
    let u := physicalHull (Saturated letter x τ) h i
    let hv := intrinsic_valid hL τ x h (by omega : i < hullCount (Saturated letter x τ))
    matrix (output letter τ q (descriptor (Saturated letter x τ) h i) x) =
      some (PaidBlockTables.table letter τ (cut p) u hv.1.1 hv.1.2 x).matrix := by
  classical
  dsimp only
  have hn : (descriptor (Saturated letter x τ) h i).2 ≠ .right := by
    simp [descriptor, physicalBoundary, hi]
  rw [output, ite_eq_right hn, PaidDescriptorPayload.output_descriptor hL τ x h hi]
  have ha := (PaidRichValidation.accepted_iff hL τ _ _ x).mpr
    (intrinsic_valid hL τ x h (by omega : i < hullCount (Saturated letter x τ)))
  simp only [matrix, PaidBlockTables.richWithTable]
  rw [ite_eq_right ha]

/-- The genuine final descriptor reads the complete suffix table supplied by
the paid final validator, including the one-block case. -/
theorem matrix_final {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → σ) (h : 0 < hullCount (Saturated letter x τ))
    (q : DyadicNode L) (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q) :
    let p := predecessor (Saturated letter x τ) h (hullCount (Saturated letter x τ) - 1)
    let hv := final_valid_of_last hL τ x h q hq
    matrix (output letter τ q
      (descriptor (Saturated letter x τ) h (hullCount (Saturated letter x τ) - 1)) x) =
      some (PaidCanonical.Context.finalTable letter τ (cut p) q hv.1.1.1 hv.1.1.2 x).matrix := by
  dsimp only
  rw [(final_descriptor_correct hL τ x h q hq).1]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The nonfinal readout is the capped product of its actual original
predecessor-cut to hull-end interval, with correctness and acceptance derived. -/
theorem nonfinal_correct {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (q : DyadicNode L) (x : Fin (2 ^ L) → σ)
    (h : 0 < hullCount (Saturated letter x τ)) {i : ℕ}
    (hi : i < hullCount (Saturated letter x τ) - 1) :
    let p := predecessor (Saturated letter x τ) h i
    let u := physicalHull (Saturated letter x τ) h i
    let hv := intrinsic_valid hL τ x h (by omega : i < hullCount (Saturated letter x τ))
    matrix (output letter τ q (descriptor (Saturated letter x τ) h i) x) =
      some (cappedLinProd τ letter (u.hi - cut p)
        (intervalWord x (cut p) (u.hi - cut p)
          (by
            have hc : cut p ≤ u.lo := hv.1.2
            have := u.lo_lt_hi
            have := u.hi_le_length
            omega))) := by
  dsimp only
  rw [matrix_nonfinal hL τ q x h hi]
  have hv := intrinsic_valid hL τ x h (by omega : i < hullCount (Saturated letter x τ))
  exact congrArg some (PaidBlockTables.table_valid hL τ _ _ hv.1.1 hv.1.2 x
    hv.2.2.2 hv.2.2.1).1

set_option backward.isDefEq.respectTransparency false in
/-- The final readout is the actual original suffix product, without an
assumed validation or table-correctness premise. -/
theorem final_correct {letter : σ → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → σ) (h : 0 < hullCount (Saturated letter x τ))
    (q : DyadicNode L) (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q) :
    let p := predecessor (Saturated letter x τ) h (hullCount (Saturated letter x τ) - 1)
    let hv := final_valid_of_last hL τ x h q hq
    matrix (output letter τ q
      (descriptor (Saturated letter x τ) h (hullCount (Saturated letter x τ) - 1)) x) =
      some (cappedLinProd τ letter (2 ^ L - cut p)
        (intervalWord x (cut p) (2 ^ L - cut p)
          (by
            have hc : cut p ≤ q.lo := hv.1.1.2
            have := q.lo_lt_hi
            have := q.hi_le_length
            omega))) := by
  dsimp only
  rw [matrix_final hL τ x h q hq]
  exact congrArg some (final_descriptor_correct hL τ x h q hq).2.1

omit [Fintype σ] [DecidableEq σ] in
/-- A correct retained table supplies its actual capped original product. -/
theorem matrix_of_valid {n : ℕ} {letter : σ → TMat 4} {τ : ℝ}
    {x : Fin n → σ} {z : Output L} {R : RetainedTable 2 n}
    (hz : matrix z = some R.matrix) (hR : R.Valid τ letter x) :
    matrix z = some (cappedLinProd τ letter n x) := by rw [hz, hR.1]

omit [Fintype σ] [DecidableEq σ] in
/-- Capping preserves the actual original-product vertex threshold, including
negative thresholds. No saturation premise for aggregate gaps is used. -/
theorem vertex_correct {n : ℕ} {letter : σ → TMat 4}
    (hL : ∀ s, IsUtri (letter s)) {τ : ℝ} {x : Fin n → σ} {z : Output L}
    (hz : matrix z = some (cappedLinProd τ letter n x)) :
    vertex τ z ↔ (τ : Trop) < linProd letter n x 0 3 := by
  constructor
  · rintro ⟨M, hM, ht⟩
    have he := Option.some.inj (hz.symm.trans hM)
    rw [← he] at ht
    exact (cappedLinProd_top_gt_iff hL τ n x).mp ht
  · intro ht
    exact ⟨_, hz, (cappedLinProd_top_gt_iff hL τ n x).mpr ht⟩

omit [Fintype σ] [DecidableEq σ] in
/-- Proper retained entries give precisely the true original-word neighbor
cross test; the two blocks may have unrelated lengths. -/
theorem edge_correct {n m : ℕ} {letter : σ → TMat 4}
    (hL : ∀ s, IsUtri (letter s)) {τ : ℝ} {x : Fin n → σ} {y : Fin m → σ}
    {z w : Output L}
    (hz : matrix z = some (cappedLinProd τ letter n x))
    (hw : matrix w = some (cappedLinProd τ letter m y)) :
    edge τ z w ↔ ∃ t : Fin 4, 0 < t ∧ t < 3 ∧
      (τ : Trop) < linProd letter n x 0 t + linProd letter m y t 3 := by
  have he (t : Fin 4) (h0 : 0 < t) (h3 : t < 3) :
      cappedLinProd τ letter n x 0 t + cappedLinProd τ letter m y t 3 =
        linProd letter n x 0 t + linProd letter m y t 3 := by
    rw [cappedLinProd_eq_cap hL, cappedLinProd_eq_cap hL,
      cap_proper τ _ 0 t (by intro h; have := h.2; change t = 3 at this; omega),
      cap_proper τ _ t 3 (by rintro ⟨h, _⟩; exact (ne_of_gt h0) h)]
  constructor
  · rintro ⟨M, N, hM, hN, t, h0, h3, ht⟩
    have eM := Option.some.inj (hz.symm.trans hM)
    have eN := Option.some.inj (hw.symm.trans hN)
    rw [← eM, ← eN, he t h0 h3] at ht
    exact ⟨t, h0, h3, ht⟩
  · rintro ⟨t, h0, h3, ht⟩
    exact ⟨_, _, hz, hw, t, h0, h3, by rwa [he t h0 h3]⟩

/-- Total Boolean terminal decision, evaluated solely on the paid history.
Missing or rejected payloads cannot create a positive vertex or edge. -/
noncomputable def terminalBit {D : Type} (τ : ℝ)
    (h : DescriptorHistory D (Output L)) : Bool := by
  classical
  exact decide (terminal (vertex τ) (edge τ) h)

/-- The Boolean decision is exactly the concrete vertex and incident-edge OR. -/
theorem terminalBit_correct {D : Type} (τ : ℝ)
    (h : DescriptorHistory D (Output L)) :
    terminalBit τ h = true ↔ terminal (vertex τ) (edge τ) h := by
  classical
  simp only [terminalBit, decide_eq_true_eq]

open Classical in
/-- Retaining the terminal bit beside an already paid exact history costs no
additional queries and preserves its original support and inputwise profile. -/
theorem supported_terminal {X I S D : Type} [Fintype X] [Fintype I]
    [DecidableEq S] (read : X → I → S) (τ : ℝ)
    (history : X → DescriptorHistory D (Output L)) (support : X → Set I) (cost : X → ℝ)
    (h : ExactHistory.HasSupportedProfile read history support cost) :
    ExactHistory.HasSupportedProfile read (fun x => (history x, terminalBit τ (history x)))
      support cost := by
  apply h.ofKer
  intro x y
  constructor
  · intro he
    exact Prod.ext he (congrArg (terminalBit τ) he)
  · exact congrArg Prod.fst

/-- Equal complete paid histories have identical concrete terminal decisions,
regardless of differing hidden ordinals on the two inputs. -/
theorem shared_terminal {D : Type} (τ : ℝ) {a b : DescriptorHistory D (Output L)}
    (h : a = b) : terminal (vertex τ) (edge τ) a ↔ terminal (vertex τ) (edge τ) b := by
  rw [h]

/-- After the concrete vertex and both present neighbor tests fail, erasure
leaves exactly the two induced original paths, with no new cross-gap edge. -/
theorem original_path_erase {X : Type} {B : ℕ} {D : Type}
    (τ : ℝ) (descriptor : X → D) (lo hi : ℕ) (pivot : X → Fin B)
    (payload : X → ℕ → Output L) (x : X)
    (hl : lo ≤ (pivot x).val) (hr : (pivot x).val < hi)
    (hn : ¬ terminal (vertex τ) (edge τ)
      (descriptorHistory descriptor lo hi pivot payload x)) :
    pathFlag lo hi (fun i => vertex τ (payload x i))
      (fun i => edge τ (payload x i) (payload x (i + 1))) ↔
    pathFlag lo (pivot x) (fun i => vertex τ (payload x i))
      (fun i => edge τ (payload x i) (payload x (i + 1))) ∨
    pathFlag ((pivot x).val + 1) hi (fun i => vertex τ (payload x i))
      (fun i => edge τ (payload x i) (payload x (i + 1))) :=
  path_erase lo hi pivot payload (vertex τ) (edge τ) x hl hr hn

/-- The physical child hosts are a pure readout of literal descriptor
coordinates retained by the actual paid history. -/
def childHosts (host : NeighborLocalAlgorithm.State)
    (d : Boundary L × Boundary L) : NeighborLocalAlgorithm.State × NeighborLocalAlgorithm.State :=
  NeighborLocalAlgorithm.children host (d.1.coordinate / 2, d.2.coordinate / 2)

/-- Sharing actual paid histories fixes both physical children and the terminal
flag, even when a descriptor has different original ordinals on two inputs. -/
theorem shared_children_and_terminal (host : NeighborLocalAlgorithm.State) (τ : ℝ)
    {a b : DescriptorHistory (Boundary L × Boundary L) (Output L)} (h : a = b) :
    childHosts host a.1.1.1 = childHosts host b.1.1.1 ∧
      (terminal (vertex τ) (edge τ) a ↔ terminal (vertex τ) (edge τ) b) := by
  cases h
  exact ⟨rfl, Iff.rfl⟩

end MonoidProduct.DyadicNode.PaidTermination
