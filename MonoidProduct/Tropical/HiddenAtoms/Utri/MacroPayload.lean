import MonoidProduct.Tropical.HiddenAtoms.Utri.Sources
import MonoidProduct.Tropical.HiddenAtoms.Utri.Gaps

set_option linter.style.header false

/-!
# The paid capped source word of a macro-atom

The payload part of `hid:macro-locator` of `square-root-products-and-optimization.tex`, for
pure letters of width `k + 4`, assuming the full products of pure width `k + 3`.  The
macro-atom of a point is named by its two incident boundaries (`MacroSearch`): `lft` is the
hull at its left boundary (`none` for the host's left end) and `rgt` the hull at its right
boundary (`none` for the host's right end, where the last source ends with the excluded last
hull `q` and the tail).

* `nodeSpan A v x`: the paid whole-atom span of a node's word at the node's own scale
  (`winSpan`); on a hull it is the hull's actual span `[f, e)` (`winSpan_hull`).
* `srcLeft`: the left end of the source's gap, the end `e` of the left hull's span (or the
  host's left end); `gapRight`: the start `f` of the right hull's span (of `q`'s for the last
  macro-atom); `tailLeft`: the end of `q`'s span.  Each is clamped into a public range fixed
  by the boundary nodes, so the gap lengths, hence the costs, are bounded independently of the
  input; on actual inputs the clamps are inactive.
* `payload A L τ q lft rgt x`: the capped gap word (`gapCap`) times the capped hull word of the
  right hull (`hullCap`), and for the last macro-atom times the capped hull word of `q` and
  the capped word of the hull-free tail.  All gap calls use whole-atom intervals.
* `hasProfile_payload`: the spans (`4 K c √|H|` each), then on every fiber of the spans the
  gap and hull words (`gapCap`, `hullCap`); the profile `payCost` depends only on the boundary
  nodes.  Its correctness and the bound of `payCost` are `MacroWords`.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.CappedProduct MonoidProduct.Tropical.ExactHistory

section Semantics

variable {k D : ℕ} {X P : Type} (A : Partition X P) (L : ℕ × ℕ × P → TMat (k + 4)) (τ : ℝ)
  (q : DyadicNode D)

/-- The paid whole-atom span of a node's word at the node's own scale. -/
noncomputable def nodeSpan (v : DyadicNode D) (x : X) : Option State :=
  winSpan A (len v) (nlo A v) (nhi A v) x

/-- The left end of a source's gap: the end of the left hull's span, at least the hull's left
end, or the host's left end. -/
noncomputable def srcLeft (lft : Option (DyadicNode D)) (x : X) : ℕ :=
  match lft with
  | none => A.lo
  | some v => max (nlo A v) (((nodeSpan A v x).map Prod.snd).getD (nlo A v))

/-- The right end of a source's gap: the start of the span of the right hull (of `q` for the
last macro-atom), clamped into `[srcLeft, nhi]`. -/
noncomputable def gapRight (lft rgt : Option (DyadicNode D)) (x : X) : ℕ :=
  max (srcLeft A lft x)
    (min (nhi A (rgt.getD q))
      (((nodeSpan A (rgt.getD q) x).map Prod.fst).getD (nhi A (rgt.getD q))))

/-- The left end of the tail after `q`: the end of `q`'s span, clamped into `[nlo q, hi]`. -/
noncomputable def tailLeft (x : X) : ℕ :=
  min A.hi (max (nlo A q) (((nodeSpan A q x).map Prod.snd).getD A.hi))

/-- **The paid capped source word** from the incident boundaries: the capped gap word up to
the right hull times the capped hull word, and for the last macro-atom the capped gap word up
to `q`, the capped hull word of `q` and the capped tail word. -/
noncomputable def payload (lft rgt : Option (DyadicNode D)) (x : X) : TMat (k + 4) :=
  match rgt with
  | some w => mul τ (gapCap A L τ D (srcLeft A lft x) (gapRight A q lft rgt x) x)
      ((hullCap A L τ w x).getD (tone (k + 4)))
  | none => mul τ (mul τ (gapCap A L τ D (srcLeft A lft x) (gapRight A q lft rgt x) x)
      ((hullCap A L τ q x).getD (tone (k + 4)))) (gapCap A L τ D (tailLeft A q x) A.hi x)

/-- **The profile of the payload**, given the boundary nodes, for the coefficients `a` (paid
words) and `κ` (scans). -/
noncomputable def payCost (a κ : ℝ) (lft rgt : Option (DyadicNode D)) : ℝ :=
  2 * (4 * κ * lft.elim 0 (fun v => Real.sqrt (len v)) +
    4 * κ * Real.sqrt (len (rgt.getD q)) +
    32 * a * Real.sqrt ((nhi A (rgt.getD q) - lft.elim A.lo (nlo A) : ℕ) : ℝ) +
    6 * a * Real.sqrt (len (rgt.getD q)) +
    rgt.elim (32 * a * Real.sqrt ((A.hi - nlo A q : ℕ) : ℝ)) fun _ => 0)

end Semantics

section Bounds

variable {D : ℕ} {X P : Type} {A : Partition X P}

/-- The end of a paid span lies in the host. -/
private theorem mp_snd_mem {v : DyadicNode D} {x : X} {w : State}
    (h : nodeSpan A v x = some w) : A.lo ≤ w.2 ∧ w.2 ≤ A.hi :=
  mem_Icc.1 (A.bd_subset x (winSpan_valid h).1.2.2)

private theorem mp_lo_le_elim (lft : Option (DyadicNode D)) : A.lo ≤ lft.elim A.lo (nlo A) := by
  cases lft with
  | none => exact le_rfl
  | some v => exact Nat.le_add_right _ _

/-- The left end of a gap lies between the left boundary node and the end of the tree. -/
private theorem mp_srcLeft (hD : A.hi ≤ A.lo + 2 ^ D) (lft : Option (DyadicNode D)) (x : X) :
    lft.elim A.lo (nlo A) ≤ srcLeft A lft x ∧ srcLeft A lft x ≤ A.lo + 2 ^ D := by
  cases lft with
  | none => exact ⟨le_rfl, Nat.le_add_right _ _⟩
  | some v =>
    have h1 := nlo_lt_nhi (A := A) v
    have h2 := nhi_le_of_le (A := A) v
    rcases hs : nodeSpan A v x with _ | w
    · simp only [srcLeft, hs, Option.elim, Option.map_none, Option.getD_none]
      omega
    · have := mp_snd_mem hs
      simp only [srcLeft, hs, Option.elim, Option.map_some, Option.getD_some]
      omega

/-- The right end of a gap: after its left end, inside the tree, and the gap is bounded by
the boundary nodes. -/
private theorem mp_gapRight (hD : A.hi ≤ A.lo + 2 ^ D) (q : DyadicNode D)
    (lft rgt : Option (DyadicNode D)) (x : X) :
    srcLeft A lft x ≤ gapRight A q lft rgt x ∧ gapRight A q lft rgt x ≤ A.lo + 2 ^ D ∧
      gapRight A q lft rgt x - srcLeft A lft x ≤
        nhi A (rgt.getD q) - lft.elim A.lo (nlo A) := by
  have h1 := mp_srcLeft hD lft x
  have h2 := nhi_le_of_le (A := A) (rgt.getD q)
  unfold gapRight
  omega

/-- The left end of the tail lies in the host, after `q`'s left end unless it is the host's
right end. -/
private theorem mp_tailLeft (q : DyadicNode D) (x : X) :
    A.lo ≤ tailLeft A q x ∧ tailLeft A q x ≤ A.hi ∧ A.hi - tailLeft A q x ≤ A.hi - nlo A q := by
  have h0 : A.lo ≤ nlo A q := Nat.le_add_right _ _
  have h1 := A.lo_le_hi
  unfold tailLeft
  omega

end Bounds

section Cost

variable {k D : ℕ} {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I] [DecidableEq S]
  {A : Partition X P} {read : X → I → S} {c K C : ℝ} {L : ℕ × ℕ × P → TMat (k + 4)}

/-- The paid span of a node: two scans at the node's own scale. -/
private theorem mp_hasProfile_nodeSpan (hS : A.HasStrongInterface read c K) (v : DyadicNode D) :
    HasProfile read (nodeSpan A v) (fun _ => 4 * (K * c) * Real.sqrt (len v)) := by
  have hR : (0 : ℝ) < ((len v : ℕ) : ℝ) := by exact_mod_cast len_pos v
  have hab : ((nhi A v : ℕ) : ℝ) - ((nlo A v : ℕ) : ℝ) ≤ ((len v : ℕ) : ℝ) := by
    rw [nhi_eq v]
    push_cast
    linarith
  exact hasProfile_winSpan hS hR hab

/-- On a fiber of `F`, a gap word whose ends are functions of `F`, with a uniform bound on its
length. -/
private theorem mp_gap_fiber (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ) {α : Type}
    [DecidableEq α] {F : X → α} (s : α) (g₁ g₂ : X → ℕ)
    (hconst : ∀ x y, F x = F y → g₁ x = g₁ y ∧ g₂ x = g₂ y)
    (hlo : ∀ x, A.lo ≤ g₁ x) (hg : ∀ x, g₁ x ≤ g₂ x) (hD : ∀ x, g₂ x ≤ A.lo + 2 ^ D) {B : ℕ}
    (hB : ∀ x, g₂ x - g₁ x ≤ B) :
    HasProfile (fun z : {x // F x = s} => read z.1)
      (fun z => gapCap A L τ D (g₁ z.1) (g₂ z.1) z.1)
      (fun _ => 32 * (accConst C * (1 + K) * c) * Real.sqrt (B : ℝ)) := by
  classical
  rcases isEmpty_or_nonempty {x // F x = s} with hZ | ⟨⟨z₀⟩⟩
  · exact Partition.hasProfile_of_isEmpty _ _ _
  have hz : ∀ z : {x // F x = s}, g₁ z.1 = g₁ z₀.1 ∧ g₂ z.1 = g₂ z₀.1 := fun z =>
    hconst _ _ (z.2.trans z₀.2.symm)
  have hfun : (fun z : {x // F x = s} => gapCap A L τ D (g₁ z.1) (g₂ z.1) z.1) =
      fun z => gapCap A L τ D (g₁ z₀.1) (g₂ z₀.1) z.1 := funext fun z => by
    rw [(hz z).1, (hz z).2]
  rw [hfun]
  refine ((hasProfile_gapCap (D := D) hP hC hc hK hS hL τ (hlo _) (hg _) (hD _)).comap
    Subtype.val).mono fun _ => ?_
  have hA : 0 ≤ accConst C * (1 + K) * c :=
    mul_nonneg (mul_nonneg (accConst_nonneg hC) (by linarith)) hc
  have hs : Real.sqrt ((g₂ z₀.1 - g₁ z₀.1 : ℕ) : ℝ) ≤ Real.sqrt (B : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hB _)
  have := mul_le_mul_of_nonneg_left hs hA
  linarith

/-- On a fiber of `F`, the tail word of the last macro-atom (nothing for the others). -/
private theorem mp_tail_fiber (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hK : 0 ≤ K) (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ)
    (q : DyadicNode D) (hD : A.hi ≤ A.lo + 2 ^ D) (rgt : Option (DyadicNode D)) {α : Type}
    [DecidableEq α] {F : X → α} (s : α)
    (hconst : rgt = none → ∀ x y, F x = F y → tailLeft A q x = tailLeft A q y) :
    HasProfile (fun z : {x // F x = s} => read z.1)
      (fun z => rgt.elim (some (gapCap A L τ D (tailLeft A q z.1) A.hi z.1)) fun _ => none)
      (fun _ => rgt.elim (32 * (accConst C * (1 + K) * c) *
        Real.sqrt ((A.hi - nlo A q : ℕ) : ℝ)) fun _ => 0) := by
  classical
  cases rgt with
  | some w => exact HasProfile.const _ _ fun _ _ => by simp
  | none =>
    refine (mp_gap_fiber hP hC hc hK hS hL τ (F := F) s (tailLeft A q) (fun _ => A.hi)
      (fun x y h => ⟨hconst rfl x y h, rfl⟩) (fun x => (mp_tailLeft q x).1)
      (fun x => (mp_tailLeft q x).2.1) (fun _ => hD) (fun x => (mp_tailLeft q x).2.2)).ofKer
      fun z z' => ?_
    simp

/-- **The paid capped source word**: two spans, then the gap and hull words on every fiber of
the spans. -/
theorem hasProfile_payload (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ) (q : DyadicNode D)
    (hD : A.hi ≤ A.lo + 2 ^ D) (lft rgt : Option (DyadicNode D)) :
    HasProfile read (payload A L τ q lft rgt)
      (fun _ => payCost A q (accConst C * (1 + K) * c) (K * c) lft rgt) := by
  classical
  have hSp : HasProfile read
      (fun x => (lft.map fun v => nodeSpan A v x, nodeSpan A (rgt.getD q) x))
      (fun _ => 4 * (K * c) * lft.elim 0 (fun v => Real.sqrt (len v)) +
        4 * (K * c) * Real.sqrt (len (rgt.getD q))) := by
    refine HasProfile.pair ?_ (mp_hasProfile_nodeSpan hS _)
    cases lft with
    | none => exact (HasProfile.const _ _ fun _ _ => by simp).mono fun _ => by simp
    | some v => exact (mp_hasProfile_nodeSpan hS v).ofKer fun x y => by simp
  have hcon : ∀ x y, (lft.map fun v => nodeSpan A v x, nodeSpan A (rgt.getD q) x) =
      (lft.map fun v => nodeSpan A v y, nodeSpan A (rgt.getD q) y) →
      srcLeft A lft x = srcLeft A lft y ∧ gapRight A q lft rgt x = gapRight A q lft rgt y ∧
        nodeSpan A (rgt.getD q) x = nodeSpan A (rgt.getD q) y := by
    intro x y h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hs : srcLeft A lft x = srcLeft A lft y := by
      cases lft with
      | none => rfl
      | some v =>
        simp only [Option.map_some, Option.some.injEq] at h1
        simp only [srcLeft, h1]
    refine ⟨hs, ?_, h2⟩
    simp only [gapRight, hs, h2]
  let : DecidableEq (TMat (k + 4) × Option (TMat (k + 4))) := inferInstance
  let : DecidableEq ((TMat (k + 4) × Option (TMat (k + 4))) × Option (TMat (k + 4))) :=
    inferInstance
  have hseq := hSp.seq
    (g := fun x => ((gapCap A L τ D (srcLeft A lft x) (gapRight A q lft rgt x) x,
      hullCap A L τ (rgt.getD q) x),
      rgt.elim (some (gapCap A L τ D (tailLeft A q x) A.hi x)) fun _ => none))
    (d := fun _ => (32 * (accConst C * (1 + K) * c) *
      Real.sqrt ((nhi A (rgt.getD q) - lft.elim A.lo (nlo A) : ℕ) : ℝ) +
      6 * accConst C * (1 + K) * c * Real.sqrt (len (rgt.getD q))) +
      rgt.elim (32 * (accConst C * (1 + K) * c) * Real.sqrt ((A.hi - nlo A q : ℕ) : ℝ))
        fun _ => 0)
    fun s => ((mp_gap_fiber hP hC hc hK hS hL τ s (srcLeft A lft) (gapRight A q lft rgt)
      (fun x y h => ⟨(hcon x y h).1, (hcon x y h).2.1⟩)
      (fun x => (mp_lo_le_elim lft).trans (mp_srcLeft hD lft x).1)
      (fun x => (mp_gapRight hD q lft rgt x).1) (fun x => (mp_gapRight hD q lft rgt x).2.1)
      (fun x => (mp_gapRight hD q lft rgt x).2.2)).pair
      ((hasProfile_hullCap hP hC hc hK hS hL τ (rgt.getD q)).comap Subtype.val)).pair
      (mp_tail_fiber hP hC hc hK hS hL τ q hD rgt s fun hr x y h => by
        have h' := (hcon x y h).2.2
        simp only [hr, Option.getD_none] at h'
        simp only [tailLeft, h'])
  have hout := hseq.output (payload A L τ q lft rgt) fun x y hxy => by
    obtain ⟨-, h2⟩ := Prod.mk.inj hxy
    obtain ⟨h21, h22⟩ := Prod.mk.inj h2
    obtain ⟨hgap, hhull⟩ := Prod.mk.inj h21
    cases rgt with
    | some w =>
      simp only [Option.getD_some] at hhull
      simp only [payload, hgap, hhull]
    | none =>
      simp only [Option.getD_none] at hhull
      simp only [Option.elim, Option.some.injEq] at h22
      simp only [payload, hgap, hhull, h22]
  refine hout.mono fun _ => le_of_eq ?_
  simp only [payCost]
  ring

end Cost


end MonoidProduct.HiddenAtoms.Unitriangular
