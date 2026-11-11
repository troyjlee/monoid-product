import MonoidProduct.Tropical.Block.Green

set_option linter.style.header false

/-!
# Stream patterns

The objects of `alg:stream-reduction` in
`square-root-products-and-optimization.tex`.  Fix a block configuration and a
`J`-class (named by a representative `a`), and an entry `(s, t)` with
`blk s < blk t`.  A word `Z₀ ⋯ Z_{m-1}` of macroletters is read through:

* `orderedObjective g = max_{j₁ < ⋯ < j_t} ∑_r g_r(j_r)`
  (`alg:ordered-objective`), `-∞` when no index tuple exists;
* `window Z j`: the letters at positions `j - k, …, j + k` (`k` the number of
  blocks), with the sentinel `none` outside the word; `readWindow` reads it at
  a relative offset;
* `Pattern cfg`: a finite type, depending only on the configuration, of
  *stream patterns*: the number of clusters, the cluster lengths, the ordinary
  states before and after each selected entry, a representative of the `R`-
  and `L`-label of each internal gap, and whether the prefix and suffix gaps
  are empty.  `Pattern.Valid a s t` collects the conditions that involve the
  pattern alone, including the fixed Boolean tests of the internal gaps
  against the endpoint table;
* `stream a s t p r first last W`: the stream of cluster `r`.  It is a function
  of one window `W` and of the prepared first and last diagonal labels only:
  it places the cluster at the window's centre (shifted by the cluster's
  start `cstart r`, `alg:cluster-shift`), sums the selected entries, and
  checks the gap-label and sentinel requirements on the letters just before
  and just after the cluster.  A missing letter or a failed requirement gives
  `-∞`.

Selected letters that are adjacent inside a cluster must share the state
between them (identity evolution, `Pattern.Valid.adj`).  When a gap consists of
one letter, the label test after the earlier cluster and the label test before
the later cluster are both made on that letter.
-/

namespace MonoidProduct.BlockTriangular

open QuantumQueryComplexity Finset

noncomputable section

variable {cfg : BlockConfig}

/-! ## Ordered objectives -/

/-- **`alg:ordered-objective`**: `max_{j₁ < ⋯ < j_t} ∑_r g_r(j_r)` over strictly
increasing index tuples; the maximum of the empty set is `-∞`. -/
def orderedObjective {t m : ℕ} (g : Fin t → Fin m → Trop) : Trop :=
  (univ.filter fun j : Fin t → Fin m => StrictMono j).sup fun j => ∑ r, g r (j r)

lemma le_orderedObjective {t m : ℕ} (g : Fin t → Fin m → Trop) {j : Fin t → Fin m}
    (hj : StrictMono j) : ∑ r, g r (j r) ≤ orderedObjective g :=
  Finset.le_sup (f := fun j : Fin t → Fin m => ∑ r, g r (j r)) (mem_filter.2 ⟨mem_univ _, hj⟩)

lemma orderedObjective_le {t m : ℕ} {g : Fin t → Fin m → Trop} {b : Trop}
    (h : ∀ j : Fin t → Fin m, StrictMono j → ∑ r, g r (j r) ≤ b) : orderedObjective g ≤ b :=
  Finset.sup_le fun j hj => h j (mem_filter.1 hj).2

/-! ## Letters around a position -/

/-- The letter at an integer position, or the sentinel `none` outside the word. -/
def letterAt {m : ℕ} (Z : Fin m → BlockLetter cfg) (i : ℤ) : Option (BlockLetter cfg) :=
  if h : 0 ≤ i ∧ i < m then some (Z ⟨i.toNat, by omega⟩) else none

/-- **The window of radius `k`** around position `j`: offset `o` holds the
letter at position `j + o - k`, or the sentinel. -/
def window {m : ℕ} (Z : Fin m → BlockLetter cfg) (j : ℕ) :
    Fin (2 * cfg.k + 1) → Option (BlockLetter cfg) :=
  fun o => letterAt Z ((j : ℤ) + o - cfg.k)

/-- Read a window at the offset `q` from its centre (`none` beyond the
radius). -/
def readWindow (W : Fin (2 * cfg.k + 1) → Option (BlockLetter cfg)) (q : ℤ) :
    Option (BlockLetter cfg) :=
  if h : -(cfg.k : ℤ) ≤ q ∧ q ≤ cfg.k then W ⟨(q + cfg.k).toNat, by omega⟩ else none

/-- Inside the radius, a window reads the word. -/
lemma readWindow_window {m : ℕ} (Z : Fin m → BlockLetter cfg) (j : ℕ) {q : ℤ}
    (h1 : -(cfg.k : ℤ) ≤ q) (h2 : q ≤ cfg.k) :
    readWindow (window Z j) q = letterAt Z (j + q) := by
  rw [readWindow, dite_eq_left ⟨h1, h2⟩, window]
  congr 1
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]
  ring

/-- The entry of an optional letter; the sentinel has no entries. -/
def optEntry (o : Option (BlockLetter cfg)) (i j : Fin cfg.d) : Trop := o.elim ⊥ fun X => X.mat i j

@[simp] lemma optEntry_none (i j : Fin cfg.d) :
    optEntry (none : Option (BlockLetter cfg)) i j = ⊥ :=
  rfl

@[simp] lemma optEntry_some (X : BlockLetter cfg) (i j : Fin cfg.d) :
    optEntry (some X) i j = X.mat i j := rfl

/-! ## Block-diagonal matrices of diagonal tuples -/

/-- The block-diagonal max-plus matrix of a diagonal tuple. -/
def diagMat (z : cfg.Diag) : TMat cfg.d := (BlockLetter.build z fun _ _ => ⊥).mat

/-- Off the diagonal blocks a block-diagonal matrix is `-∞`. -/
lemma diagMat_eq_bot_of_blk_ne (z : cfg.Diag) {i j : Fin cfg.d} (h : cfg.blk i ≠ cfg.blk j) :
    diagMat z i j = ⊥ := by
  rcases lt_or_gt_of_ne h with h | h
  · exact BlockLetter.build_mat_of_lt _ _ h
  · exact (BlockLetter.build _ _).mat_eq_bot h

/-- **Same-block entries of a letter are read off its diagonal tuple.** -/
lemma mat_eq_diagMat (X : BlockLetter cfg) {i j : Fin cfg.d} (h : cfg.blk i = cfg.blk j) :
    X.mat i j = diagMat (BlockLetter.diagHom X) i j := by
  have hlt : ¬ cfg.blk i < cfg.blk j := by rw [h]; exact lt_irrefl _
  conv_lhs => rw [← BlockLetter.build_diagHom X]
  change BlockLetter.buildEntry (BlockLetter.diagHom X) X.mat i j
    = BlockLetter.buildEntry (BlockLetter.diagHom X) (fun _ _ => ⊥) i j
  rw [BlockLetter.buildEntry, BlockLetter.buildEntry, ite_eq_right hlt, ite_eq_right hlt]

/-! ## Patterns -/

/-- **A stream pattern.**  `nc` clusters; cluster `r` has `len r` selected
letters; selection `q` (numbered across clusters) uses the entry from state
`src q` to state `dst q`; the gap after cluster `r` has first letter in the
`R`-class of `gapR r` and last letter in the `L`-class of `gapL r`; `pre`
and `suf` say whether the prefix and suffix gaps are empty.  Indices beyond
the pattern's own sizes are ignored. -/
structure Pattern (cfg : BlockConfig) where
  /-- The number of clusters. -/
  nc : Fin cfg.k
  /-- The cluster lengths. -/
  len : Fin cfg.k → Fin cfg.k
  /-- The state before each selected entry. -/
  src : Fin cfg.k → Fin cfg.d
  /-- The state after each selected entry. -/
  dst : Fin cfg.k → Fin cfg.d
  /-- A representative of the `R`-label of the first letter of each internal gap. -/
  gapR : Fin cfg.k → cfg.Diag
  /-- A representative of the `L`-label of the last letter of each internal gap. -/
  gapL : Fin cfg.k → cfg.Diag
  /-- The prefix gap is empty. -/
  pre : Bool
  /-- The suffix gap is empty. -/
  suf : Bool

namespace Pattern

instance : Finite (Pattern cfg) :=
  Finite.of_injective
    (fun p : Pattern cfg => (p.nc, p.len, p.src, p.dst, p.gapR, p.gapL, p.pre, p.suf))
    (fun p q h => by
      cases p
      cases q
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      subst h1 h2 h3 h4 h5 h6 h7 h8
      rfl)

/-- **The pattern type is finite**, of a size depending only on the
configuration. -/
instance : Fintype (Pattern cfg) := Fintype.ofFinite _

variable (p : Pattern cfg)

/-- The length of cluster `r`. -/
def clen (r : ℕ) : ℕ := if h : r < cfg.k then (p.len ⟨r, h⟩ : ℕ) else 0

/-- The index of the first selection of cluster `r`: the earlier lengths' sum
(`σ_r` of `alg:cluster-shift`). -/
def cstart (r : ℕ) : ℕ := ∑ r' ∈ range r, p.clen r'

/-- The number of selected entries. -/
def nsel : ℕ := p.cstart p.nc

/-- The state before selection `q`. -/
def selSrc (q : ℕ) : Fin cfg.d := if h : q < cfg.k then p.src ⟨q, h⟩ else p.src ⟨0, cfg.k_pos⟩

/-- The state after selection `q`. -/
def selDst (q : ℕ) : Fin cfg.d := if h : q < cfg.k then p.dst ⟨q, h⟩ else p.dst ⟨0, cfg.k_pos⟩

/-- The `R`-label representative of the gap after cluster `r`. -/
def rlab (r : ℕ) : cfg.Diag := if h : r < cfg.k then p.gapR ⟨r, h⟩ else 1

/-- The `L`-label representative of the gap after cluster `r`. -/
def llab (r : ℕ) : cfg.Diag := if h : r < cfg.k then p.gapL ⟨r, h⟩ else 1

lemma cstart_succ (r : ℕ) : p.cstart (r + 1) = p.cstart r + p.clen r := by
  rw [cstart, cstart, sum_range_succ]

lemma cstart_mono {r r' : ℕ} (h : r ≤ r') : p.cstart r ≤ p.cstart r' :=
  sum_le_sum_of_subset (range_subset_range.2 h)

/-- **The conditions on a pattern alone**, for the class of `a` and the entry
`(s, t)`:
* at least one cluster, fewer than `k` selections, nonempty clusters;
* every selected entry strictly raises the block;
* identity evolution between adjacent selections of one cluster;
* the fixed Boolean test of each internal gap: its endpoint table entry exists
  and its diagonal block allows the move from the state after the earlier
  cluster to the state before the later one;
* an empty prefix starts at `s`, an empty suffix ends at `t`. -/
structure Valid (a : cfg.Diag) (s t : Fin cfg.d) : Prop where
  nc_pos : 1 ≤ (p.nc : ℕ)
  nsel_lt : p.nsel < cfg.k
  clen_pos : ∀ r < (p.nc : ℕ), 1 ≤ p.clen r
  strict : ∀ q < p.nsel, cfg.blk (p.selSrc q) < cfg.blk (p.selDst q)
  adj : ∀ r < (p.nc : ℕ), ∀ e, e + 1 < p.clen r →
    p.selDst (p.cstart r + e) = p.selSrc (p.cstart r + e + 1)
  gap : ∀ r, r + 1 < (p.nc : ℕ) → ∃ z, endpoint a (rightIdeal (p.rlab r)) (leftIdeal (p.llab r))
    = some z ∧ diagMat z (p.selDst (p.cstart (r + 1) - 1)) (p.selSrc (p.cstart (r + 1))) = 0
  pre_eq : p.pre = true → s = p.selSrc 0
  suf_eq : p.suf = true → p.selDst (p.nsel - 1) = t

/-- The requirement on the letter `o` just before cluster `r`: the left
sentinel for an empty prefix; a real letter whose `L`-label, with the prepared
`R`-label of the first letter, passes the prefix test for a nonempty prefix;
a real letter with the gap's `L`-label for a later cluster. -/
def PredOK (a : cfg.Diag) (s : Fin cfg.d) (r : ℕ) (first : cfg.Diag)
    (o : Option (BlockLetter cfg)) : Prop :=
  if r = 0 then
    (if p.pre then o = none else ∃ X, o = some X ∧ ∃ z,
      endpoint a (rightIdeal first) (leftIdeal (BlockLetter.diagHom X)) = some z ∧
        diagMat z s (p.selSrc 0) = 0)
  else ∃ X, o = some X ∧ leftIdeal (BlockLetter.diagHom X) = leftIdeal (p.llab (r - 1))

/-- The requirement on the letter `o` just after cluster `r`: the right
sentinel for an empty suffix; a real letter whose `R`-label, with the prepared
`L`-label of the last letter, passes the suffix test for a nonempty suffix; a
real letter with the gap's `R`-label for an earlier cluster. -/
def SuccOK (a : cfg.Diag) (t : Fin cfg.d) (r : ℕ) (last : cfg.Diag)
    (o : Option (BlockLetter cfg)) : Prop :=
  if r + 1 = (p.nc : ℕ) then
    (if p.suf then o = none else ∃ X, o = some X ∧ ∃ z,
      endpoint a (rightIdeal (BlockLetter.diagHom X)) (leftIdeal last) = some z ∧
        diagMat z (p.selDst (p.nsel - 1)) t = 0)
  else ∃ X, o = some X ∧ rightIdeal (BlockLetter.diagHom X) = rightIdeal (p.rlab r)

end Pattern

open Classical in
/-- **Cluster `r` of pattern `p` with its first letter at position `i`**, the
letters read through `B`: the sum of its selected entries, or `-∞` unless the
pattern is valid and the letters just before and after the cluster pass their
requirements.  A missing letter makes its entry, and so the sum, `-∞`. -/
def clusterVal (a : cfg.Diag) (s t : Fin cfg.d) (p : Pattern cfg) (r : ℕ) (first last : cfg.Diag)
    (B : ℤ → Option (BlockLetter cfg)) (i : ℤ) : Trop :=
  if p.Valid a s t ∧ p.PredOK a s r first (B (i - 1)) ∧
      p.SuccOK a t r last (B (i + p.clen r)) then
    ∑ e ∈ range (p.clen r),
      optEntry (B (i + e)) (p.selSrc (p.cstart r + e)) (p.selDst (p.cstart r + e))
  else ⊥

/-- **The stream of cluster `r`**, a function of a single window (centred at
the stream's index `j`) and of the prepared first and last diagonal labels:
the cluster is placed at `j + σ_r` (`alg:cluster-shift`).  It reads only the
offsets `σ_r - 1, …, σ_r + ℓ_r`, all within the radius `k` for a valid
pattern. -/
def stream (a : cfg.Diag) (s t : Fin cfg.d) (p : Pattern cfg) (r : ℕ) (first last : cfg.Diag)
    (W : Fin (2 * cfg.k + 1) → Option (BlockLetter cfg)) : Trop :=
  clusterVal a s t p r first last (readWindow W) (p.cstart r)

/-- The prepared diagonal label of the first letter. -/
def firstLabel {m : ℕ} (Z : Fin m → BlockLetter cfg) : cfg.Diag :=
  BlockLetter.diagHom (padAt Z 0)

/-- The prepared diagonal label of the last letter. -/
def lastLabel {m : ℕ} (Z : Fin m → BlockLetter cfg) : cfg.Diag :=
  BlockLetter.diagHom (padAt Z (m - 1))

/-- **The objective of a pattern**: the ordered objective of its cluster
streams, each evaluated on the window around its index. -/
def patternObjective (a : cfg.Diag) (s t : Fin cfg.d) (p : Pattern cfg) {m : ℕ}
    (Z : Fin m → BlockLetter cfg) : Trop :=
  orderedObjective (t := p.nc) (m := m) fun r j =>
    stream a s t p r (firstLabel Z) (lastLabel Z) (window Z j)

open Classical in
/-- The valid patterns for the class of `a` and the entry `(s, t)`: a fixed
finite set, independent of the word. -/
def validPatterns (a : cfg.Diag) (s t : Fin cfg.d) : Finset (Pattern cfg) :=
  univ.filter fun p => p.Valid a s t

/-! ## Locality -/

/-- **A stream reads only its window**: on the window around `j`, the stream of
cluster `r` is the cluster placed at position `j + σ_r` of the word. -/
theorem stream_window (a : cfg.Diag) (s t : Fin cfg.d) (p : Pattern cfg) {r : ℕ}
    (hr : r < (p.nc : ℕ)) (first last : cfg.Diag) {m : ℕ} (Z : Fin m → BlockLetter cfg) (j : ℕ) :
    stream a s t p r first last (window Z j)
      = clusterVal a s t p r first last (letterAt Z) (j + p.cstart r) := by
  unfold stream clusterVal
  by_cases hv : p.Valid a s t
  · have hend : p.cstart r + p.clen r ≤ p.nsel := by
      rw [← p.cstart_succ]
      exact p.cstart_mono hr
    have hk := hv.nsel_lt
    have hpred : readWindow (window Z j) ((p.cstart r : ℤ) - 1)
        = letterAt Z (j + p.cstart r - 1) := by
      rw [readWindow_window Z j (by omega) (by omega)]
      congr 1
      ring
    have hsucc : readWindow (window Z j) ((p.cstart r : ℤ) + p.clen r)
        = letterAt Z (j + p.cstart r + p.clen r) := by
      rw [readWindow_window Z j (by omega) (by omega)]
      congr 1
      ring
    rw [hpred, hsucc]
    congr 1
    refine sum_congr rfl fun e he => ?_
    rw [mem_range] at he
    rw [readWindow_window Z j (by omega) (by omega)]
    congr 2
    ring
  · simp only [hv, false_and, ite_false]

/-- The objective of a pattern, with each stream read from the word. -/
theorem patternObjective_eq (a : cfg.Diag) (s t : Fin cfg.d) (p : Pattern cfg) {m : ℕ}
    (Z : Fin m → BlockLetter cfg) :
    patternObjective a s t p Z = orderedObjective (t := p.nc) (m := m) fun r j =>
      clusterVal a s t p r (firstLabel Z) (lastLabel Z) (letterAt Z) ((j : ℕ) + p.cstart r) := by
  unfold patternObjective
  congr 1
  funext r j
  exact stream_window a s t p r.2 _ _ Z j

end

end MonoidProduct.BlockTriangular
