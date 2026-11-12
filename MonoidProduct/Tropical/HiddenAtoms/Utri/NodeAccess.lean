import MonoidProduct.Tropical.HiddenAtoms.Utri.Dyadic
import MonoidProduct.Tropical.HiddenAtoms.Utri.Completion

set_option linter.style.header false

/-!
# Paid words of windows, saturation tests, and capped hull words

The access part of `hid:node-geometry` of `square-root-products-and-optimization.tex`, for
pure letters of width `k + 4`, assuming the full products of pure width `k + 3`
(`PureBound (k + 3) C`) on every strong hidden-atom interface.

* `winSpan A R a b x`: the whole-atom span from the first to the last atom reported by the
  size-capped scans of the window `[a, b)` at scale `R`; `winProper` is the erased-top
  product of that span.  Both are functions of the input computed by an explicit
  procedure, so they are defined on every input.  Every span is a whole-atom subhost of
  length below `b - a + 2R` (`winSpan_valid`), and when every atom centered in the window has
  mass at most `2R` the scans are exact: the span is that of the window's word and
  `winProper` is its proper word (`winProper_eq_some`).
* `hasProfile_winProper`: the two scans (`K c √R` each) and, on every fiber of their answers,
  two products of width `k + 3` on the span (`C (1 + K) c √(3R)` each) determine the proper
  word (`HasProfile.output` doubles the sum); the profile is `accConst C (1 + K) c √R` with
  `accConst C = 4 + 8C`.
* `hasProfile_nodeSat`: the saturation test of a node at its own scale, a function of its
  paid proper word (profile `2 accConst C (1 + K) c √|Q|`).  A saturated node has two atoms,
  so its scans are exact; a node with at most one reported atom is unsaturated whatever the
  scans miss.
* `hullCap`: the proper words of a node and of its two children at the node's scale,
  combined by `hull_cap_eq`.  On a hull it is the capped word of the hull (`hullCap_eq`):
  every atom of a hull, in particular a single large atom of a child, has mass below
  `2 |H|`.  The profile is `6 accConst C (1 + K) c √|H|` (`hasProfile_hullCap`).
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.PureOptimizationSplit MonoidProduct.Tropical.CappedProduct
open MonoidProduct.Tropical.ExactHistory

/-! ## Paid spans and proper words of windows -/

section Span

variable {X P : Type} (A : Partition X P)

/-- The whole-atom span from the first to the last of two scan answers. -/
def scanSpan : Option (ℕ × ℕ × P) → Option (ℕ × ℕ × P) → Option State
  | some f, some l => some (f.1, l.2.1)
  | _, _ => none

/-- **The paid span of a window** at scale `R`: from the first to the last atom reported by
the size-capped scans of `[a, b)`. -/
noncomputable def winSpan (R a b : ℝ) (x : X) : Option State :=
  scanSpan (A.firstIn x R a b) (A.lastIn x R a b)

/-- **The paid proper word of a window** at scale `R`: the erased-top product of its paid
span. -/
noncomputable def winProper {k : ℕ} (L : ℕ × ℕ × P → TMat (k + 2)) (R a b : ℝ) (x : X) :
    Option (TMat (k + 2)) :=
  (winSpan A R a b x).map fun w => eraseTop (hprod A L w x)

variable {A} {x : X} {R a b : ℝ}

private theorem na_candidates_subset : A.candidates x R a b ⊆ cStarts A x a b := by
  intro s hs
  obtain ⟨hs, h1, h2, -⟩ := mem_candidates.1 hs
  exact mem_cStarts.2 ⟨hs, h1, h2⟩

private theorem na_candidates_eq (h : ∀ s ∈ cStarts A x a b, (A.mass x s : ℝ) ≤ 2 * R) :
    A.candidates x R a b = cStarts A x a b := by
  refine Subset.antisymm na_candidates_subset fun s hs => ?_
  obtain ⟨hs', h1, h2⟩ := mem_cStarts.1 hs
  exact mem_candidates.2 ⟨hs', h1, h2, h s hs⟩

private theorem na_winSpan_of_nonempty (h : (A.candidates x R a b).Nonempty) :
    winSpan A R a b x =
      some ((A.candidates x R a b).min' h, A.stop x ((A.candidates x R a b).max' h)) := by
  unfold winSpan
  rw [firstIn_eq_of (min'_mem _ h) fun s hs => min'_le _ _ hs,
    lastIn_eq_of (max'_mem _ h) fun s hs => le_max' _ _ hs]
  simp only [scanSpan, locate, start_of_mem (mem_starts.1 (candidates_subset (min'_mem _ h))).1]

private theorem na_winSpan_of_empty (h : A.candidates x R a b = ∅) :
    winSpan A R a b x = none := by
  unfold winSpan
  rw [firstIn_eq_none_iff.2 h]
  rfl

private theorem na_nonempty_of_winSpan {w : State} (h : winSpan A R a b x = some w) :
    (A.candidates x R a b).Nonempty := by
  by_contra hne
  rw [na_winSpan_of_empty (not_nonempty_iff_eq_empty.1 hne)] at h
  exact absurd h (by simp)

/-- Every paid span is a whole-atom subhost of length below `b - a + 2R`. -/
theorem winSpan_valid {w : State} (h : winSpan A R a b x = some w) :
    valid A w x ∧ (rank w : ℝ) < b - a + 2 * R := by
  have hne := na_nonempty_of_winSpan h
  rw [na_winSpan_of_nonempty hne, Option.some.injEq] at h
  subst h
  obtain ⟨hs, hs1, -, hs3⟩ := mem_candidates.1 (min'_mem _ hne)
  obtain ⟨hs', -, hs'2, hs'3⟩ := mem_candidates.1 (max'_mem _ hne)
  have hss' := min'_le _ _ (max'_mem _ hne)
  have hst := stop_mem (x := x) (mem_starts.1 hs').2
  have hle := hss'.trans hst.2.le
  refine ⟨⟨hle, (mem_starts.1 hs).1, hst.1⟩, ?_⟩
  have e1 := center_sub_start hs
  have e2 := stop_sub_center hs'
  change ((_ - _ : ℕ) : ℝ) < _
  rw [Nat.cast_sub hle]
  linarith

theorem winSpan_eq_none (he : cStarts A x a b = ∅) : winSpan A R a b x = none := by
  exact na_winSpan_of_empty (subset_empty.1 (he ▸ na_candidates_subset))

/-- **Exact scans**: when every atom centered in the window has mass at most `2R`, the paid
span is the span of the window's word. -/
theorem winSpan_eq_some (h : ∀ s ∈ cStarts A x a b, (A.mass x s : ℝ) ≤ 2 * R)
    (hne : (cStarts A x a b).Nonempty) :
    winSpan A R a b x =
      some ((cStarts A x a b).min' hne, A.stop x ((cStarts A x a b).max' hne)) := by
  have hc := na_candidates_eq h
  have hne' : (A.candidates x R a b).Nonempty := hc ▸ hne
  rw [na_winSpan_of_nonempty hne', Partition.min'_congr hc hne' hne,
    Partition.max'_congr hc hne' hne]

theorem winProper_eq_none {k : ℕ} (L : ℕ × ℕ × P → TMat (k + 2)) (he : cStarts A x a b = ∅) :
    winProper A L R a b x = none := by
  rw [winProper, winSpan_eq_none he, Option.map_none]

/-- **Exact proper words**: under the mass cap, the paid proper word is the proper word of
the window's word. -/
theorem winProper_eq_some {k : ℕ} (L : ℕ × ℕ × P → TMat (k + 2))
    (h : ∀ s ∈ cStarts A x a b, (A.mass x s : ℝ) ≤ 2 * R) (hne : (cStarts A x a b).Nonempty) :
    winProper A L R a b x = some (eraseTop (cprod A L a b x)) := by
  rw [winProper, winSpan_eq_some h hne, Option.map_some, cprod_eq_hprod_span L hne]

end Span

/-! ## Costs -/

/-- The coefficient of paid window words. -/
def accConst (C : ℝ) : ℝ := 4 + 8 * C

theorem accConst_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ accConst C := by
  unfold accConst
  linarith

section Cost

variable {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I] [DecidableEq S]
  {A : Partition X P} {read : X → I → S} {c K C : ℝ}

/-- **The paid span** is a function of two scans. -/
theorem hasProfile_winSpan (hS : A.HasStrongInterface read c K) {R a b : ℝ} (hR : 0 < R)
    (hab : b - a ≤ R) :
    HasProfile read (winSpan A R a b) (fun _ => 4 * (K * c) * Real.sqrt R) := by
  classical
  obtain ⟨h1, h2⟩ := hS.2 R a b hR hab
  refine ((h1.pair h2).output (winSpan A R a b) fun x y hxy => ?_).mono
    fun _ => le_of_eq (by ring)
  obtain ⟨hf, hl⟩ := Prod.mk.inj hxy
  simp only [winSpan, hf, hl]

/-- **The paid proper word of a window**: two scans, then two products of width `k + 1` on
the span. -/
theorem hasProfile_winProper {k : ℕ} (hP : PureBound (k + 1) C) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hK : 0 ≤ K) (hS : A.HasStrongInterface read c K) {L : ℕ × ℕ × P → TMat (k + 2)}
    (hL : ∀ w, IsPure (L w)) {R a b : ℝ} (hR : 0 < R) (hab : b - a ≤ R) :
    HasProfile read (winProper A L R a b) (fun _ => accConst C * (1 + K) * c * Real.sqrt R) := by
  classical
  have hLu : ∀ w, IsUtri (L w) := fun w => (hL w).toIsUtri
  have hL₁ : ∀ w, IsPure (leadingPrincipal (L w)) := fun w => (hL w).leadingPrincipal
  have hL₂ : ∀ w, IsPure (trailingPrincipal (L w)) := fun w => (hL w).trailingPrincipal
  let : DecidableEq (Option (TMat (k + 1) × TMat (k + 1))) := inferInstance
  obtain ⟨h1, h2⟩ := hS.2 R a b hR hab
  let f : X → Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P) := fun x =>
    (A.firstIn x R a b, A.lastIn x R a b)
  let H : State → X → TMat (k + 1) × TMat (k + 1) := fun w x =>
    (hprod A (fun v => leadingPrincipal (L v)) w x,
      hprod A (fun v => trailingPrincipal (L v)) w x)
  let g : X → Option (TMat (k + 1) × TMat (k + 1)) := fun x =>
    (winSpan A R a b x).map fun w => H w x
  have hB : 0 ≤ C * (1 + K) * c := by positivity
  have hfib : ∀ p, HasProfile (fun z : {x // f x = p} => read z.1) (fun z => g z.1)
      (fun _ => 4 * C * (1 + K) * c * Real.sqrt R) := by
    intro p
    rcases isEmpty_or_nonempty {x // f x = p} with hZ | ⟨⟨z₀, hz₀⟩⟩
    · exact Partition.hasProfile_of_isEmpty _ _ _
    have hw : ∀ z : {x // f x = p}, winSpan A R a b z.1 = scanSpan p.1 p.2 := fun z =>
      congrArg (fun q : Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P) => scanSpan q.1 q.2) z.2
    rcases hsp : scanSpan p.1 p.2 with _ | w
    · refine (HasProfile.const _ _ fun z z' => ?_).mono fun _ => by positivity
      simp only [g, hw, hsp, Option.map_none]
    · have hval : ∀ z : {x // f x = p}, valid A w z.1 := fun z =>
        (winSpan_valid ((hw z).trans hsp)).1
      have hrank : (rank w : ℝ) < b - a + 2 * R :=
        (winSpan_valid ((hw ⟨z₀, hz₀⟩).trans hsp)).2
      have hpr := (completion_hprod_comap hP hc hK hS hL₁ (fun z : {x // f x = p} => z.1) w
        hval).pair (completion_hprod_comap hP hc hK hS hL₂ (fun z : {x // f x = p} => z.1) w
        hval)
      refine (hpr.ofKer fun z z' => ?_).mono fun _ => ?_
      · simp only [g, hw, hsp, Option.map_some, Option.some.injEq, H]
      · have h3 : Real.sqrt (rank w) ≤ 2 * Real.sqrt R := by
          rw [← Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt R)]
          apply Real.sqrt_le_sqrt
          have := Real.mul_self_sqrt hR.le
          nlinarith
        have := mul_le_mul_of_nonneg_left h3 hB
        linarith
  have hseq := (h1.pair h2).seq (g := g) (d := fun _ => 4 * C * (1 + K) * c * Real.sqrt R) hfib
  have hout := hseq.output (winProper A L R a b) fun x y hxy => by
    obtain ⟨hf, hg⟩ := Prod.mk.inj hxy
    have hws : winSpan A R a b x = winSpan A R a b y :=
      congrArg (fun q : Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P) => scanSpan q.1 q.2) hf
    unfold winProper
    rcases hx : winSpan A R a b x with _ | w
    · rw [← hws, hx]
      rfl
    · rw [← hws, hx]
      simp only [g] at hg
      rw [← hws, hx] at hg
      simp only [Option.map_some, Option.some.injEq, H, Prod.mk.injEq] at hg ⊢
      refine eraseTop_eq_of_principals (isUtri_hprod hLu w x) (isUtri_hprod hLu w y) ?_ ?_
      · rw [leadingPrincipal_hprod hLu, leadingPrincipal_hprod hLu]
        exact hg.1
      · rw [trailingPrincipal_hprod hLu, trailingPrincipal_hprod hLu]
        exact hg.2
  refine hout.mono fun _ => ?_
  have : 0 ≤ c * Real.sqrt R := by positivity
  unfold accConst
  nlinarith

end Cost

/-! ## Saturation tests -/

section Nodes

variable {k D : ℕ} {X P : Type} {A : Partition X P} {L : ℕ × ℕ × P → TMat (k + 4)} {τ : ℝ}
  {x : X}

/-- **The saturation test reads the paid proper word**: a saturated node has exact scans,
and a node whose paid word is saturated is saturated. -/
theorem nodeSat_iff_winProper (hL : ∀ w, IsPure (L w)) (u : DyadicNode D) :
    NodeSat A L τ x u ↔
      ∃ M, winProper A L (len u) (nlo A u) (nhi A u) x = some M ∧ Sat τ M := by
  by_cases h2 : 2 ≤ (nStarts A x u).card
  · have hne : (nStarts A x u).Nonempty := card_pos.1 (by omega)
    have hcap : ∀ s ∈ cStarts A x (nlo A u) (nhi A u),
        (A.mass x s : ℝ) ≤ 2 * ((len u : ℕ) : ℝ) := fun s hs => by
      exact_mod_cast (mass_lt_of_two_le_card h2 hs).le
    rw [winProper_eq_some L hcap hne]
    simp only [Option.some.injEq, exists_eq_left', sat_eraseTop]
    rfl
  · refine ⟨fun hu => absurd (two_le_card_of_nodeSat hL hu) h2, ?_⟩
    rintro ⟨M, hM, hsat⟩
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hM
    have hne := na_nonempty_of_winSpan hw
    have hle : (A.candidates x (len u) (nlo A u) (nhi A u)).card ≤ 1 :=
      (card_le_card na_candidates_subset).trans (by unfold nStarts at h2; omega)
    obtain ⟨s, hs⟩ := card_eq_one.1 (le_antisymm hle (card_pos.2 hne))
    have hmin : (A.candidates x (len u) (nlo A u) (nhi A u)).min' hne = s :=
      mem_singleton.1 (hs ▸ min'_mem _ hne)
    have hmax : (A.candidates x (len u) (nlo A u) (nhi A u)).max' hne = s :=
      mem_singleton.1 (hs ▸ max'_mem _ hne)
    rw [na_winSpan_of_nonempty hne, hmin, hmax, Option.some.injEq] at hw
    subst hw
    have hsS : s ∈ A.starts x := candidates_subset (hs ▸ mem_singleton_self s)
    rw [sat_eraseTop, hprod_atom L hsS] at hsat
    exact (not_sat_of_isPure (hL _) τ hsat).elim

/-- **The paid word of a hull's span**: the scans of a hull at its own scale are exact. -/
theorem winSpan_hull (hL : ∀ w, IsPure (L w)) {u : DyadicNode D} (hu : IsHull A L τ x u)
    (hne : (nStarts A x u).Nonempty) :
    winSpan A (len u) (nlo A u) (nhi A u) x =
      some ((nStarts A x u).min' hne, A.stop x ((nStarts A x u).max' hne)) := by
  have hsat := ((isHull_iff_children hL u).1 hu).1
  exact winSpan_eq_some (fun s hs => by exact_mod_cast (mass_lt_of_nodeSat hL hsat hs).le) hne

open Classical in
/-- **The paid capped word of a node read as a hull**: the proper words of the node and of
its two children at the node's scale, with the capped interior cross of the children as top
entry. -/
noncomputable def hullCap (A : Partition X P) (L : ℕ × ℕ × P → TMat (k + 4)) (τ : ℝ)
    (u : DyadicNode D) (x : X) : Option (TMat (k + 4)) :=
  if h : 0 < u.height then
    match winProper A L (len u) (nlo A u) (nhi A u) x,
      winProper A L (len u) (nlo A (u.left h)) (nhi A (u.left h)) x,
      winProper A L (len u) (nlo A (u.right h)) (nhi A (u.right h)) x with
    | some M, some Ml, some Mr => some fun i j =>
        if i = 0 ∧ j = Fin.last (k + 3) then
          capValue τ ((Finset.Ioo 0 (Fin.last (k + 3))).sup fun t =>
            Ml 0 t + Mr t (Fin.last (k + 3)))
        else M i j
    | _, _, _ => none
  else none

/-- **On a hull, the paid capped word is the capped word of the hull.** -/
theorem hullCap_eq (hL : ∀ w, IsPure (L w)) {u : DyadicNode D} (hu : IsHull A L τ x u) :
    hullCap A L τ u x = some (cap τ (nprod A L u x)) := by
  have hsat := ((isHull_iff_children hL u).1 hu).1
  have h := hull_height_pos hL hu
  obtain ⟨hl, hr⟩ := hull_children_nonempty hL hu h
  have hcap : ∀ v : DyadicNode D, nStarts A x v ⊆ nStarts A x u →
      ∀ s ∈ cStarts A x (nlo A v) (nhi A v), (A.mass x s : ℝ) ≤ 2 * ((len u : ℕ) : ℝ) :=
    fun v hv s hs => by exact_mod_cast (mass_lt_of_nodeSat hL hsat (hv hs)).le
  have hsplit := nStarts_split (A := A) (x := x) u h
  have hM := winProper_eq_some L (hcap u subset_rfl) (hull_nonempty hL hu)
  have hMl := winProper_eq_some L (hcap (u.left h) (hsplit ▸ subset_union_left)) hl
  have hMr := winProper_eq_some L (hcap (u.right h) (hsplit ▸ subset_union_right)) hr
  rw [hull_cap_eq hL hu h]
  simp only [hullCap, h, ↓reduceDIte, hM, hMl, hMr, Option.some.injEq]
  funext i j
  split_ifs with hij
  · congr 1
    refine Finset.sup_congr rfl fun t ht => ?_
    rw [mem_Ioo] at ht
    rw [eraseTop_proper _ 0 t fun h' => ht.2.ne h'.2,
      eraseTop_proper _ t _ fun h' => ht.1.ne' h'.1]
    rfl
  · exact eraseTop_proper _ i j hij

end Nodes

section NodeCost

variable {k D : ℕ} {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I] [DecidableEq S]
  {A : Partition X P} {read : X → I → S} {c K C : ℝ} {L : ℕ × ℕ × P → TMat (k + 4)}

open Classical in
/-- **The paid saturation test of a node** at its own scale (`hid:node-geometry`). -/
theorem hasProfile_nodeSat (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ) (u : DyadicNode D) :
    HasProfile read (fun x => decide (NodeSat A L τ x u))
      (fun _ => 2 * accConst C * (1 + K) * c * Real.sqrt (len u)) := by
  have hR : (0 : ℝ) < ((len u : ℕ) : ℝ) := by exact_mod_cast len_pos u
  have hab : ((nhi A u : ℕ) : ℝ) - ((nlo A u : ℕ) : ℝ) ≤ ((len u : ℕ) : ℝ) := by
    rw [nhi_eq u]
    push_cast
    linarith
  have h := hasProfile_winProper (k := k + 2) hP hC hc hK hS hL hR hab
  refine (h.output (fun x => decide (NodeSat A L τ x u)) fun x y hxy => ?_).mono
    fun _ => le_of_eq (by ring)
  exact decide_eq_decide.2 (by rw [nodeSat_iff_winProper hL, nodeSat_iff_winProper hL, hxy])

/-- **The paid capped word of a hull** (`hid:node-geometry`). -/
theorem hasProfile_hullCap (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ) (u : DyadicNode D) :
    HasProfile read (hullCap A L τ u)
      (fun _ => 6 * accConst C * (1 + K) * c * Real.sqrt (len u)) := by
  let := Classical.decEq I
  let := Classical.decEq X
  let : DecidableEq (TMat (k + 2 + 2)) := inferInstance
  have hA := accConst_nonneg hC
  by_cases h : 0 < u.height
  · have hR : (0 : ℝ) < ((len u : ℕ) : ℝ) := by exact_mod_cast len_pos u
    have hwin : ∀ v : DyadicNode D, len v ≤ len u →
        HasProfile read (winProper A L (len u) (nlo A v) (nhi A v))
          (fun _ => accConst C * (1 + K) * c * Real.sqrt (len u)) := fun v hv =>
      hasProfile_winProper (k := k + 2) hP hC hc hK hS hL hR (by
        have hv' : ((len v : ℕ) : ℝ) ≤ ((len u : ℕ) : ℝ) := by exact_mod_cast hv
        rw [nhi_eq v]
        push_cast
        linarith)
    obtain ⟨hl, hr⟩ := len_child u h
    have h3 := (hwin u le_rfl).pair ((hwin (u.left h) (by omega)).pair
      (hwin (u.right h) (by omega)))
    refine (h3.output (hullCap A L τ u) fun x y hxy => ?_).mono fun _ => le_of_eq (by ring)
    simp only [Prod.mk.injEq] at hxy
    simp only [hullCap, h, ↓reduceDIte, hxy.1, hxy.2.1, hxy.2.2]
  · refine (HasProfile.const read _ fun x y => ?_).mono fun _ => by positivity
    simp only [hullCap, h, ↓reduceDIte]

end NodeCost

end MonoidProduct.HiddenAtoms.Unitriangular
