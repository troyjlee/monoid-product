import MonoidProduct.Tropical.HiddenAtoms.Anchors
import MonoidProduct.Tropical.HiddenAtoms.ScannerLocator
import MonoidProduct.Tropical.HiddenAtoms.RootPrep

set_option linter.style.header false

/-!
# Fixed-neighbourhood closure by mass inflation

`mass:inflation` of `square-root-products-and-optimization.tex`.  A base
partition `A` with a scanner of coefficient `κ` (and a locator of coefficient
`c`), a radius `h`, and derived records `G` of the `2h + 1` base atoms around
each atom (with sentinels beyond the host) give the inflated partition
`A.inflate h G u v` on each root fiber `(u, v)`.

* `explore x h R p`: the exploration history at a base point `p` and scale `R`:
  the two anchor scans and, from each returned anchor, a left and a right walk
  of `2h + 1` capped steps at scale `2R`.  Every call is a base scan at a public
  scale; the walks move across known boundaries only.  `hasProfile_explore`:
  constant profile `2κ√(4R) + 4(2h+1)κ√(2R)`.
* `outFirst`, `outLast`: public decoding of a history.  Among the atoms whose
  neighbourhood is fully known in one of the two explored runs, keep those
  whose decoded inflated atom is eligible and report the first (last) one.
* `inflate_firstIn_eq_out`, `inflate_lastIn_eq_out`: on every input of the root
  fiber the inflated scans equal the decoded exploration at
  `p = max a u / (2h+1)` (resp. `min b v / (2h+1)`): every reported atom is a
  genuine eligible inflated atom (`mem_pool`), and the first (last) eligible one
  is always reported (`mem_pool_of_covered`, from `covered_first`,
  `covered_last`).  A larger neighbour is never reported, hence its payload is
  never part of an answer.
* `inflate_hasScanner`: the inflated scanner with coefficient `(24h + 20) κ`;
  `inflate_hasLocator`: the inflated locator with coefficient
  `16 (24h + 20) κ`, from the general `HasScanner.hasLocator`;
  `inflate_hasStrongInterface`.  All on the original physical source map
  `read ∘ Subtype.val`.
* `massInflation`: the statement of `mass:inflation`: the root context costs
  `4hc√L` (`HasLocator.hasProfile_rootCtx`), the inflated host has mass between
  `L` and `(2h+1)L`, and every root fiber carries the strong interface.
  Whole-atom restrictions then follow from `HasStrongInterface.restrict`, with
  the same global padding (inflated atoms keep their global neighbourhoods).
-/

namespace MonoidProduct.HiddenAtoms.Partition

open Finset QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory

variable {X P : Type} {A : Partition X P}

/-! ## The exploration history -/

variable (A) in
/-- The two walks of `2h + 1` capped steps at scale `2R` from an anchor. -/
noncomputable def anchorWalks (x : X) (h : ℕ) (R : ℝ) :
    Option (ℕ × ℕ × P) → List (ℕ × ℕ × P) × List (ℕ × ℕ × P)
  | none => ([], [])
  | some a => (A.walkL x (2 * R) (2 * h + 1) a.1, A.walkR x (2 * R) (2 * h + 1) a.2.1)

variable (A) in
/-- **The exploration history** at the base point `p`, scale `R`. -/
noncomputable def explore (x : X) (h : ℕ) (R p : ℝ) :
    (Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P)) ×
      ((List (ℕ × ℕ × P) × List (ℕ × ℕ × P)) × (List (ℕ × ℕ × P) × List (ℕ × ℕ × P))) :=
  ((A.anchorF x R p, A.anchorL x R p),
    (A.anchorWalks x h R (A.anchorF x R p), A.anchorWalks x h R (A.anchorL x R p)))

/-- The explored run around an anchor, from the retained walks. -/
def segOf (o : Option (ℕ × ℕ × P)) (w : List (ℕ × ℕ × P) × List (ℕ × ℕ × P)) :
    List (ℕ × ℕ × P) :=
  match o with
  | none => []
  | some a => w.1.reverse ++ a :: w.2

variable {Q : Type}

open Classical in
variable (A) in
/-- The decoded inflated atoms of a run, for the positions with a known
neighbourhood. -/
noncomputable def candData (h : ℕ) (G : (Fin (2 * h + 1) → Option (ℕ × ℕ × P)) → Q)
    (seg : List (ℕ × ℕ × P)) : List (ℕ × ℕ × Q) :=
  (List.range seg.length).filterMap fun c =>
    if A.Known h seg c then some (A.decYs h seg c, A.decYt h seg c, G (A.decW h seg c))
    else none

/-- A decoded inflated atom `(y, y', _)` is reported by a scan at scale `R` of
`[a, b)`. -/
def DecElig (R a b : ℝ) (t : ℕ × ℕ × Q) : Prop :=
  a ≤ ((t.1 : ℝ) + t.2.1) / 2 ∧ ((t.1 : ℝ) + t.2.1) / 2 < b ∧ ((t.2.1 - t.1 : ℕ) : ℝ) ≤ 2 * R

open Classical in
variable (A) in
/-- The eligible decoded inflated atoms of a history. -/
noncomputable def pool (h : ℕ) (G : (Fin (2 * h + 1) → Option (ℕ × ℕ × P)) → Q) (R a b : ℝ)
    (H : (Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P)) ×
      ((List (ℕ × ℕ × P) × List (ℕ × ℕ × P)) × (List (ℕ × ℕ × P) × List (ℕ × ℕ × P)))) :
    List (ℕ × ℕ × Q) :=
  (A.candData h G (segOf H.1.1 H.2.1) ++ A.candData h G (segOf H.1.2 H.2.2)).filter
    fun t => decide (DecElig R a b t)

variable (A) in
/-- The decoded first inflated scan. -/
noncomputable def outFirst (h : ℕ) (G : (Fin (2 * h + 1) → Option (ℕ × ℕ × P)) → Q)
    (R a b : ℝ) (H : (Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P)) ×
      ((List (ℕ × ℕ × P) × List (ℕ × ℕ × P)) × (List (ℕ × ℕ × P) × List (ℕ × ℕ × P)))) :
    Option (ℕ × ℕ × Q) :=
  (A.pool h G R a b H).argmin (·.1)

variable (A) in
/-- The decoded last inflated scan. -/
noncomputable def outLast (h : ℕ) (G : (Fin (2 * h + 1) → Option (ℕ × ℕ × P)) → Q)
    (R a b : ℝ) (H : (Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P)) ×
      ((List (ℕ × ℕ × P) × List (ℕ × ℕ × P)) × (List (ℕ × ℕ × P) × List (ℕ × ℕ × P)))) :
    Option (ℕ × ℕ × Q) :=
  (A.pool h G R a b H).argmax (·.1)

/-! ## Soundness and completeness of the decoding -/

variable {x : X} {h : ℕ} {G : (Fin (2 * h + 1) → Option (ℕ × ℕ × P)) → Q}

/-- The inflated triple of the base atom starting at `s`. -/
abbrev inflTriple (A : Partition X P) (x : X) (h : ℕ)
    (G : (Fin (2 * h + 1) → Option (ℕ × ℕ × P)) → Q) (s : ℕ) : ℕ × ℕ × Q :=
  (A.inflY x h s, A.inflY x h (A.nextB x s), G (A.nbrAtom x h s))

theorem segOf_some {R : ℝ} {s₀ : ℕ} :
    segOf (some (A.locate x s₀)) (A.anchorWalks x h R (some (A.locate x s₀))) =
      A.segment x (2 * R) (2 * h + 1) (A.locate x s₀) := rfl

theorem decElig_iff {R a b : ℝ} {s : ℕ} (hs : s ∈ A.starts x) :
    DecElig R a b (A.inflTriple x h G s) ↔ A.InflEligible h x R a b s := by
  have e := inflMass_eq h (mem_starts.1 hs).1 (mem_starts.1 hs).2
  have : A.inflY x h (A.nextB x s) - A.inflY x h s =
      (A.nextB x)^[h + 1] s - (A.prevB x)^[h] s := by omega
  simp only [DecElig, InflEligible, this]

/-- Positions with a known neighbourhood in a certified run decode to genuine
inflated atoms. -/
theorem mem_candData {seg : List (ℕ × ℕ × P)} {b₀ : ℕ} (hc : A.Cert x seg b₀)
    {t : ℕ × ℕ × Q} (ht : t ∈ A.candData h G seg) :
    ∃ s ∈ A.starts x, t = A.inflTriple x h G s := by
  classical
  unfold candData at ht
  obtain ⟨c, -, hct⟩ := List.mem_filterMap.1 ht
  split_ifs at hct with hk
  obtain rfl := Option.some.inj hct
  refine ⟨_, hc.start_mem hk.1, ?_⟩
  rw [hc.decYs_eq h hk, hc.decYt_eq h hk, hc.decW_eq h hk]

theorem candData_of_known {seg : List (ℕ × ℕ × P)} {b₀ : ℕ} (hc : A.Cert x seg b₀) {c : ℕ}
    (hk : A.Known h seg c) :
    A.inflTriple x h G ((A.nextB x)^[c] b₀) ∈ A.candData h G seg := by
  classical
  unfold candData
  refine List.mem_filterMap.2 ⟨c, List.mem_range.2 hk.1, ?_⟩
  simp only [hk, ↓reduceIte]
  rw [hc.decYs_eq h hk, hc.decYt_eq h hk, hc.decW_eq h hk]

theorem anchor_cases {o : Option (ℕ × ℕ × P)} {R p : ℝ}
    (ho : o = A.anchorF x R p ∨ o = A.anchorL x R p) :
    o = none ∨ ∃ s₀ ∈ A.starts x, o = some (A.locate x s₀) := by
  rcases o with _ | w
  · exact Or.inl rfl
  · right
    rcases ho with ho | ho
    · obtain ⟨s, hs, rfl⟩ := firstIn_eq_some ho.symm
      exact ⟨s, candidates_subset hs, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := lastIn_eq_some ho.symm
      exact ⟨s, candidates_subset hs, rfl⟩

theorem mem_candData_anchor {o : Option (ℕ × ℕ × P)} {R p : ℝ}
    (ho : o = A.anchorF x R p ∨ o = A.anchorL x R p) {t : ℕ × ℕ × Q}
    (ht : t ∈ A.candData h G (segOf o (A.anchorWalks x h R o))) :
    ∃ s ∈ A.starts x, t = A.inflTriple x h G s := by
  rcases anchor_cases ho with rfl | ⟨s₀, hs₀, rfl⟩
  · simp [segOf, candData] at ht
  · rw [segOf_some] at ht
    exact mem_candData (segment_cert hs₀ _) ht

/-- **Soundness**: every decoded atom of the pool is a genuine eligible
inflated atom. -/
theorem mem_pool {R a b p : ℝ} {t : ℕ × ℕ × Q} (ht : t ∈ A.pool h G R a b (A.explore x h R p)) :
    ∃ s ∈ A.starts x, A.InflEligible h x R a b s ∧ t = A.inflTriple x h G s := by
  classical
  unfold pool at ht
  rw [List.mem_filter, decide_eq_true_iff] at ht
  obtain ⟨ht, hel⟩ := ht
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ A.starts x, t = A.inflTriple x h G s := by
    rcases List.mem_append.1 ht with ht | ht
    · exact mem_candData_anchor (Or.inl rfl) ht
    · exact mem_candData_anchor (Or.inr rfl) ht
  exact ⟨s, hs, (decElig_iff hs).1 hel, rfl⟩

/-- **Completeness**: a covered eligible atom is in the pool. -/
theorem mem_pool_of_covered {R a b p : ℝ} {s : ℕ} (hs : s ∈ A.starts x)
    (he : A.InflEligible h x R a b s)
    (hcov : ∃ s₀ ∈ A.starts x, (A.anchorF x R p = some (A.locate x s₀) ∨
      A.anchorL x R p = some (A.locate x s₀)) ∧
      ∃ c, A.Known h (A.segment x (2 * R) (2 * h + 1) (A.locate x s₀)) c ∧
        (A.nextB x)^[c] ((A.prevB x)^[(A.walkL x (2 * R) (2 * h + 1) s₀).length] s₀) = s) :
    A.inflTriple x h G s ∈ A.pool h G R a b (A.explore x h R p) := by
  classical
  obtain ⟨s₀, hs₀, hanc, c, hk, hc⟩ := hcov
  have hmem := candData_of_known (G := G) (segment_cert (θ := 2 * R) hs₀ (2 * h + 1)) hk
  rw [hc] at hmem
  unfold pool
  rw [List.mem_filter, decide_eq_true_iff]
  refine ⟨List.mem_append.2 ?_, (decElig_iff hs).2 he⟩
  rcases hanc with hF | hF
  · left
    change _ ∈ A.candData h G (segOf (A.anchorF x R p) (A.anchorWalks x h R (A.anchorF x R p)))
    rw [hF, segOf_some]
    exact hmem
  · right
    change _ ∈ A.candData h G (segOf (A.anchorL x R p) (A.anchorWalks x h R (A.anchorL x R p)))
    rw [hF, segOf_some]
    exact hmem

/-! ## The inflated scans are the decoded explorations -/

section Scans

variable {u v : ℕ} {huv : u ≤ v}

/-- **The first inflated scan** is the decoded exploration at
`p = max a u / (2h+1)`, on every input of the root fiber. -/
theorem inflate_firstIn_eq_out (z : A.RootFiber h u v) {R a b : ℝ} (hR : 0 < R)
    (hab : b - a ≤ R) :
    (A.inflate h G u v huv).firstIn z R a b =
      A.outFirst h G R a b (A.explore z.1 h R (max a u / ((2 * h + 1 : ℕ) : ℝ))) := by
  classical
  have hC : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) := by positivity
  have hp : max a (u : ℝ) / ((2 * h + 1 : ℕ) : ℝ) * ((2 * h + 1 : ℕ) : ℝ) =
      max a (A.inflY z.1 h A.lo : ℝ) := by
    rw [inflate_lo_eq, div_mul_cancel₀ _ hC.ne']
  set F := (A.starts z.1).filter (A.InflEligible h z.1 R a b)
  by_cases hne : F.Nonempty
  · have hsF := mem_filter.1 (min'_mem F hne)
    have hmin : ∀ s' ∈ A.starts z.1, A.InflEligible h z.1 R a b s' → F.min' hne ≤ s' :=
      fun s' h1 h2 => min'_le F s' (mem_filter.2 ⟨h1, h2⟩)
    rw [inflate_firstIn_eq hsF.1 hsF.2 hmin]
    have hmem := mem_pool_of_covered (G := G) hsF.1 hsF.2
      (covered_first h hR hab hp hsF.1 hsF.2 hmin)
    obtain ⟨m, hm⟩ : ∃ m, A.outFirst h G R a b
        (A.explore z.1 h R (max a u / ((2 * h + 1 : ℕ) : ℝ))) = some m := by
      refine Option.ne_none_iff_exists'.1 ?_
      rw [outFirst, Ne, List.argmin_eq_none]
      exact List.ne_nil_of_mem hmem
    rw [hm]
    obtain ⟨s', hs', he', rfl⟩ := mem_pool (List.argmin_mem hm)
    have hle : A.inflY z.1 h s' ≤ A.inflY z.1 h (F.min' hne) :=
      List.le_of_mem_argmin (f := fun t : ℕ × ℕ × Q => t.1) hmem hm
    have h1 := hmin s' hs' he'
    have : s' = F.min' hne := by
      by_contra hne'
      exact absurd hle (not_le.2 (inflY_lt h (lt_of_le_of_ne h1 (Ne.symm hne'))))
    rw [this]
  · have hno : ∀ s ∈ A.starts z.1, ¬ A.InflEligible h z.1 R a b s :=
      fun s h1 h2 => hne ⟨s, mem_filter.2 ⟨h1, h2⟩⟩
    rw [(inflate_scan_none hno).1, eq_comm, outFirst, List.argmin_eq_none,
      List.eq_nil_iff_forall_not_mem]
    intro t ht
    obtain ⟨s, hs, he, -⟩ := mem_pool ht
    exact hno s hs he

/-- **The last inflated scan** is the decoded exploration at
`p = min b v / (2h+1)`, on every input of the root fiber. -/
theorem inflate_lastIn_eq_out (z : A.RootFiber h u v) {R a b : ℝ} (hR : 0 < R)
    (hab : b - a ≤ R) :
    (A.inflate h G u v huv).lastIn z R a b =
      A.outLast h G R a b (A.explore z.1 h R (min b v / ((2 * h + 1 : ℕ) : ℝ))) := by
  classical
  have hC : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) := by positivity
  have hp : min b (v : ℝ) / ((2 * h + 1 : ℕ) : ℝ) * ((2 * h + 1 : ℕ) : ℝ) =
      min b (A.inflY z.1 h A.hi : ℝ) := by
    rw [inflate_hi_eq, div_mul_cancel₀ _ hC.ne']
  set F := (A.starts z.1).filter (A.InflEligible h z.1 R a b)
  by_cases hne : F.Nonempty
  · have hsF := mem_filter.1 (max'_mem F hne)
    have hmax : ∀ s' ∈ A.starts z.1, A.InflEligible h z.1 R a b s' → s' ≤ F.max' hne :=
      fun s' h1 h2 => le_max' F s' (mem_filter.2 ⟨h1, h2⟩)
    rw [inflate_lastIn_eq hsF.1 hsF.2 hmax]
    have hmem := mem_pool_of_covered (G := G) hsF.1 hsF.2
      (covered_last h hR hab hp hsF.1 hsF.2 hmax)
    obtain ⟨m, hm⟩ : ∃ m, A.outLast h G R a b
        (A.explore z.1 h R (min b v / ((2 * h + 1 : ℕ) : ℝ))) = some m := by
      refine Option.ne_none_iff_exists'.1 ?_
      rw [outLast, Ne, List.argmax_eq_none]
      exact List.ne_nil_of_mem hmem
    rw [hm]
    obtain ⟨s', hs', he', rfl⟩ := mem_pool (List.argmax_mem hm)
    have hle : A.inflY z.1 h (F.max' hne) ≤ A.inflY z.1 h s' :=
      List.le_of_mem_argmax (f := fun t : ℕ × ℕ × Q => t.1) hmem hm
    have h1 := hmax s' hs' he'
    have : s' = F.max' hne := by
      by_contra hne'
      exact absurd hle (not_le.2 (inflY_lt h (lt_of_le_of_ne h1 hne')))
    rw [this]
  · have hno : ∀ s ∈ A.starts z.1, ¬ A.InflEligible h z.1 R a b s :=
      fun s h1 h2 => hne ⟨s, mem_filter.2 ⟨h1, h2⟩⟩
    rw [(inflate_scan_none hno).2, eq_comm, outLast, List.argmax_eq_none,
      List.eq_nil_iff_forall_not_mem]
    intro t ht
    obtain ⟨s, hs, he, -⟩ := mem_pool ht
    exact hno s hs he

end Scans

/-! ## Profiles -/

section Profiles

variable {I S : Type} [Fintype I] [DecidableEq S] [Fintype X] [DecidableEq P]

/-- Decidable equality of walk pairs, assembled in small steps (direct instance
search exceeds its size limit on these types). -/
instance instDecidableEqWalkPairs :
    DecidableEq ((List (ℕ × ℕ × P) × List (ℕ × ℕ × P)) × (List (ℕ × ℕ × P) × List (ℕ × ℕ × P))) :=
  @instDecidableEqProd _ _ inferInstance inferInstance

/-- Decidable equality of exploration histories, assembled in small steps. -/
instance instDecidableEqExplore :
    DecidableEq ((Option (ℕ × ℕ × P) × Option (ℕ × ℕ × P)) ×
      ((List (ℕ × ℕ × P) × List (ℕ × ℕ × P)) × (List (ℕ × ℕ × P) × List (ℕ × ℕ × P)))) :=
  @instDecidableEqProd _ _ inferInstance instDecidableEqWalkPairs

omit [DecidableEq P] in
theorem hasProfile_anchorWalks [DecidableEq P] {read : X → I → S} {κ R : ℝ}
    (hsc : A.HasScanner read κ) (hκ : 0 ≤ κ) (hR : 0 < R) (h : ℕ) (o : Option (ℕ × ℕ × P))
    {Y : Type} [Fintype Y] (e : Y → X) :
    HasProfile (fun y => read (e y)) (fun y => A.anchorWalks (e y) h R o)
      (fun _ => ((2 * h + 1 : ℕ) : ℝ) * (κ * Real.sqrt (2 * R)) +
        ((2 * h + 1 : ℕ) : ℝ) * (κ * Real.sqrt (2 * R))) := by
  classical
  rcases o with _ | w
  · exact (HasProfile.const _ _ fun _ _ => rfl).mono fun _ => by positivity
  · exact (hasProfile_walkL hsc hκ (by positivity) (2 * h + 1) e w.1).pair
      (hasProfile_walkR hsc hκ (by positivity) (2 * h + 1) e w.2.1)

/-- **The exploration history has a constant profile**:
`2κ√(4R) + 4(2h+1)κ√(2R)`, on any promise. -/
theorem hasProfile_explore {read : X → I → S} {κ R : ℝ} (hsc : A.HasScanner read κ)
    (hκ : 0 ≤ κ) (hR : 0 < R) (h : ℕ) (p : ℝ) {Y : Type} [Fintype Y] (e : Y → X) :
    HasProfile (fun y => read (e y)) (fun y => A.explore (e y) h R p)
      (fun _ => 2 * (κ * Real.sqrt (4 * R)) +
        4 * (((2 * h + 1 : ℕ) : ℝ) * (κ * Real.sqrt (2 * R)))) := by
  classical
  have hF : HasProfile (fun y => read (e y)) (fun y => A.anchorF (e y) R p)
      (fun _ => κ * Real.sqrt (4 * R)) :=
    (hsc (4 * R) p (p + 4 * R) (by positivity) (by linarith)).1.comap e
  have hL : HasProfile (fun y => read (e y)) (fun y => A.anchorL (e y) R p)
      (fun _ => κ * Real.sqrt (4 * R)) :=
    (hsc (4 * R) (p - 4 * R) p (by positivity) (by linarith)).2.comap e
  let g : Y → (List (ℕ × ℕ × P) × List (ℕ × ℕ × P)) × (List (ℕ × ℕ × P) × List (ℕ × ℕ × P)) :=
    fun y => (A.anchorWalks (e y) h R (A.anchorF (e y) R p),
      A.anchorWalks (e y) h R (A.anchorL (e y) R p))
  set W : ℝ := ((2 * h + 1 : ℕ) : ℝ) * (κ * Real.sqrt (2 * R)) with hW
  have hall := (hF.pair hL).seq (g := g) (d := fun _ => (W + W) + (W + W)) fun o => by
    obtain ⟨oF, oL⟩ := o
    have hg : (fun z : {y // (A.anchorF (e y) R p, A.anchorL (e y) R p) = (oF, oL)} => g z.1) =
        fun z => (A.anchorWalks (e z.1) h R oF, A.anchorWalks (e z.1) h R oL) := by
      funext z
      obtain ⟨h1, h2⟩ := Prod.mk.inj z.2
      simp only [g, h1, h2]
    rw [hg]
    exact (hasProfile_anchorWalks hsc hκ hR h oF
      fun z : {y // (A.anchorF (e y) R p, A.anchorL (e y) R p) = (oF, oL)} => e z.1).pair
      (hasProfile_anchorWalks hsc hκ hR h oL
        fun z : {y // (A.anchorF (e y) R p, A.anchorL (e y) R p) = (oF, oL)} => e z.1)
  exact hall.mono fun _ => le_of_eq (by ring)

theorem explore_bound {κ R : ℝ} (hκ : 0 ≤ κ) (h : ℕ) :
    2 * (2 * (κ * Real.sqrt (4 * R)) + 4 * (((2 * h + 1 : ℕ) : ℝ) * (κ * Real.sqrt (2 * R)))) ≤
      (24 * h + 20) * κ * Real.sqrt R := by
  have h4 : Real.sqrt (4 * R) = 2 * Real.sqrt R := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt (2 * R) ≤ 3 / 2 * Real.sqrt R := by
    rw [Real.sqrt_mul (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 3 / 2 := Real.sqrt_sq (by norm_num)
  have hs := Real.sqrt_nonneg R
  have hks : 0 ≤ κ * Real.sqrt R := mul_nonneg hκ hs
  rw [h4]
  push_cast
  have : κ * Real.sqrt (2 * R) ≤ κ * (3 / 2 * Real.sqrt R) := mul_le_mul_of_nonneg_left h2 hκ
  nlinarith

variable [DecidableEq Q]

/-- **The inflated scanner**, with coefficient `(24h + 20) κ`, on the original
physical source map. -/
theorem inflate_hasScanner {read : X → I → S} {κ : ℝ} (hsc : A.HasScanner read κ)
    (hκ : 0 ≤ κ) (h : ℕ) (G : (Fin (2 * h + 1) → Option (ℕ × ℕ × P)) → Q) (u v : ℕ)
    (huv : u ≤ v) :
    (A.inflate h G u v huv).HasScanner (fun z => read z.1) ((24 * h + 20) * κ) := by
  classical
  intro R a b hR hab
  refine ⟨?_, ?_⟩
  · have hE := hasProfile_explore hsc hκ hR h (max a u / ((2 * h + 1 : ℕ) : ℝ))
      (Subtype.val : A.RootFiber h u v → X)
    have hout := hE.output (fun z => A.outFirst h G R a b
      (A.explore z.1 h R (max a u / ((2 * h + 1 : ℕ) : ℝ))))
      fun z₁ z₂ e => congrArg (A.outFirst h G R a b) e
    have hfun : (fun z : A.RootFiber h u v => (A.inflate h G u v huv).firstIn z R a b) =
        fun z => A.outFirst h G R a b (A.explore z.1 h R (max a u / ((2 * h + 1 : ℕ) : ℝ))) :=
      funext fun z => inflate_firstIn_eq_out z hR hab
    rw [hfun]
    exact hout.mono fun _ => explore_bound hκ h
  · have hE := hasProfile_explore hsc hκ hR h (min b v / ((2 * h + 1 : ℕ) : ℝ))
      (Subtype.val : A.RootFiber h u v → X)
    have hout := hE.output (fun z => A.outLast h G R a b
      (A.explore z.1 h R (min b v / ((2 * h + 1 : ℕ) : ℝ))))
      fun z₁ z₂ e => congrArg (A.outLast h G R a b) e
    have hfun : (fun z : A.RootFiber h u v => (A.inflate h G u v huv).lastIn z R a b) =
        fun z => A.outLast h G R a b (A.explore z.1 h R (min b v / ((2 * h + 1 : ℕ) : ℝ))) :=
      funext fun z => inflate_lastIn_eq_out z hR hab
    rw [hfun]
    exact hout.mono fun _ => explore_bound hκ h

/-- **The inflated containing locator**, with profile `16 (24h + 20) κ √d'` at
an input whose inflated atom has mass `d'`. -/
theorem inflate_hasLocator {read : X → I → S} {κ : ℝ} (hsc : A.HasScanner read κ)
    (hκ : 0 ≤ κ) (h : ℕ) (G : (Fin (2 * h + 1) → Option (ℕ × ℕ × P)) → Q) (u v : ℕ)
    (huv : u ≤ v) :
    (A.inflate h G u v huv).HasLocator (fun z => read z.1) (16 * ((24 * h + 20) * κ)) :=
  (inflate_hasScanner hsc hκ h G u v huv).hasLocator (by positivity)

/-- **The inflated partition has the strong interface** with locator coefficient
`16 (24h + 20) κ` and scanner coefficient `(24h + 20) κ`. -/
theorem inflate_hasStrongInterface {read : X → I → S} {κ : ℝ} (hsc : A.HasScanner read κ)
    (hκ : 0 ≤ κ) (h : ℕ) (G : (Fin (2 * h + 1) → Option (ℕ × ℕ × P)) → Q) (u v : ℕ)
    (huv : u ≤ v) :
    (A.inflate h G u v huv).HasStrongInterface (fun z => read z.1)
      (16 * ((24 * h + 20) * κ)) (1 / 16) := by
  refine ⟨inflate_hasLocator hsc hκ h G u v huv, ?_⟩
  have e : (1 / 16 : ℝ) * (16 * ((24 * h + 20) * κ)) = (24 * h + 20) * κ := by ring
  rw [e]
  exact inflate_hasScanner hsc hκ h G u v huv

/-- **`mass:inflation` (fixed-neighbourhood closure).**  Let a base partition
have the containing locator with coefficient `c` and the size-capped scanner
with coefficient `κ`, fix a radius `h` and derived records `G` of the base atoms
at offsets `-h, …, h` (sentinel `none` beyond the host).  Then:

* the root context (the inflated host ends) has profile `4 h c √L` on the
  original oracle, `L = hi - lo`;
* the inflated host has mass between `L` and `(2h + 1) L`;
* on each root fiber, the inflated partition, whose atoms carry the derived
  records in the same order, has the strong hidden-atom interface with
  coefficients depending only on `h`, `c`, `κ`, on the original source map. -/
theorem massInflation {read : X → I → S} {c κ : ℝ} (hloc : A.HasLocator read c)
    (hsc : A.HasScanner read κ) (hc : 0 ≤ c) (hκ : 0 ≤ κ) (h : ℕ)
    (G : (Fin (2 * h + 1) → Option (ℕ × ℕ × P)) → Q) :
    HasProfile read (fun x => A.rootCtx h x)
        (fun _ => 4 * h * c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ)) ∧
      (∀ x, A.hi - A.lo ≤ A.inflY x h A.hi - A.inflY x h A.lo ∧
        A.inflY x h A.hi ≤ A.inflY x h A.lo + (2 * h + 1) * (A.hi - A.lo)) ∧
      ∀ u v (huv : u ≤ v), (A.inflate h G u v huv).HasStrongInterface (fun z => read z.1)
        (16 * ((24 * h + 20) * κ)) (1 / 16) :=
  ⟨hloc.hasProfile_rootCtx hc h, fun _ => inflY_host_bounds h,
    fun u v huv => inflate_hasStrongInterface hsc hκ h G u v huv⟩

end Profiles

end MonoidProduct.HiddenAtoms.Partition
