import MonoidProduct.Tropical.Block.Defs
import MonoidProduct.Tropical.Path

set_option linter.style.header false

/-!
# Block paths

The path description of a block upper triangular product used throughout
`alg:section` (and in the proof of `alg:stream-reduction`).  Expanding the
max-plus product, the entry `(s, t)` of `Z₀ ⊗ ⋯ ⊗ Z_{n-1}` is the best weight
of a state path `s = h₀, h₁, …, hₙ = t` (`linProd_eq_sup_tpathAll`).  For
block letters:

* only paths whose **block index** is nondecreasing contribute
  (`wordMat_eq_sup_bpathMono`); the *ordinary* state index is unrestricted and
  may decrease inside a block, so the unitriangular monotone-state path formula
  is not used;
* a path changes block at most `blk t − blk s ≤ k − 1` times
  (`card_bchanges_le`, `card_bchanges_lt`);
* steps inside a block weigh `0` or `-∞` (`IsBlockLetter.eq_zero_or_bot`), so
  a path's weight is either `-∞` or the sum of the entries used at its block
  changes (`tpathWeight_eq_sum_bchanges`, `tpathWeight_eq_ite`);
* an entry is `-∞` exactly when every block path has weight `-∞`
  (`wordMat_eq_bot_iff`), and a finite entry is attained by a block path whose
  stays are all feasible (`exists_optimal_bpath`).

Paths are maps `h : Fin (n + 1) → Fin cfg.d`, as in `Tropical/Path.lean`; letter
`i` is read on the step `h i.castSucc → h i.succ`.
-/

namespace MonoidProduct.BlockTriangular

open QuantumQueryComplexity

variable {cfg : BlockConfig}

/-! ## Block paths -/

/-- The paths of length `n` from `s` to `t` whose block index never decreases. -/
def bpathMono (cfg : BlockConfig) (n : ℕ) (s t : Fin cfg.d) : Finset (Fin (n + 1) → Fin cfg.d) :=
  Finset.univ.filter fun h =>
    h 0 = s ∧ h (Fin.last n) = t ∧ ∀ i : Fin n, cfg.blk (h i.castSucc) ≤ cfg.blk (h i.succ)

/-- The positions at which a path **changes block** (necessarily upward on a
block path). -/
def bchanges (cfg : BlockConfig) {n : ℕ} (h : Fin (n + 1) → Fin cfg.d) : Finset (Fin n) :=
  Finset.univ.filter fun i => cfg.blk (h i.castSucc) < cfg.blk (h i.succ)

lemma mem_bpathMono {n : ℕ} {s t : Fin cfg.d} {h : Fin (n + 1) → Fin cfg.d} :
    h ∈ bpathMono cfg n s t ↔
      h 0 = s ∧ h (Fin.last n) = t ∧ ∀ i : Fin n, cfg.blk (h i.castSucc) ≤ cfg.blk (h i.succ) := by
  simp [bpathMono]

lemma mem_bchanges {n : ℕ} {h : Fin (n + 1) → Fin cfg.d} {i : Fin n} :
    i ∈ bchanges cfg h ↔ cfg.blk (h i.castSucc) < cfg.blk (h i.succ) := by
  simp [bchanges]

lemma bpathMono_subset_tpathAll (n : ℕ) (s t : Fin cfg.d) :
    bpathMono cfg n s t ⊆ tpathAll n s t := fun h hh => by
  obtain ⟨h0, ht, -⟩ := mem_bpathMono.1 hh
  exact mem_tpathAll.2 ⟨h0, ht⟩

/-- The block changes of a path are the strict transitions of its block
sequence. -/
lemma bchanges_eq_tpathStrict {n : ℕ} (h : Fin (n + 1) → Fin cfg.d) :
    bchanges cfg h = tpathStrict fun j => cfg.blk (h j) := rfl

/-! ## Weights -/

/-- A path with a downward block step has weight `-∞`. -/
lemma tpathWeight_eq_bot_of_blk_lt {n : ℕ} (Z : Fin n → BlockLetter cfg)
    {h : Fin (n + 1) → Fin cfg.d} {i : Fin n} (hi : cfg.blk (h i.succ) < cfg.blk (h i.castSucc)) :
    tpathWeight (fun j => (Z j).mat) id h = ⊥ := by
  rw [tpathWeight, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  change (Z i).mat (h i.castSucc) (h i.succ) + _ = ⊥
  rw [(Z i).mat_eq_bot hi, WithBot.bot_add]

/-- **The block path formula.**  The entry `(s, t)` of a product of block
letters is the best weight of a path from `s` to `t` with nondecreasing block
index.  Inside a block the ordinary state index is unrestricted. -/
theorem wordMat_eq_sup_bpathMono {n : ℕ} (Z : Fin n → BlockLetter cfg) (s t : Fin cfg.d) :
    wordMat Z s t = (bpathMono cfg n s t).sup (tpathWeight (fun j => (Z j).mat) id) := by
  rw [wordMat, linProd_eq_sup_tpathAll]
  refine le_antisymm (Finset.sup_le fun h hh => ?_)
    (Finset.sup_mono (bpathMono_subset_tpathAll n s t))
  obtain ⟨h0, ht⟩ := mem_tpathAll.1 hh
  by_cases hmono : ∀ i : Fin n, cfg.blk (h i.castSucc) ≤ cfg.blk (h i.succ)
  · exact Finset.le_sup (mem_bpathMono.2 ⟨h0, ht, hmono⟩)
  · simp only [not_forall, not_le] at hmono
    obtain ⟨i, hi⟩ := hmono
    rw [tpathWeight_eq_bot_of_blk_lt Z hi]
    exact bot_le

/-- The block changes of a block path, counted against its climb:
`#changes + blk h₀ ≤ blk hₙ`. -/
lemma card_bchanges_add_le {n : ℕ} {h : Fin (n + 1) → Fin cfg.d}
    (hmono : ∀ i : Fin n, cfg.blk (h i.castSucc) ≤ cfg.blk (h i.succ)) :
    (bchanges cfg h).card + (cfg.blk (h 0) : ℕ) ≤ cfg.blk (h (Fin.last n)) := by
  rw [bchanges_eq_tpathStrict]
  exact card_tpathStrict_add_le (fun j => cfg.blk (h j)) hmono

/-- **The block-change bound**: a block path from `s` to `t` changes block at
most `blk t − blk s` times. -/
theorem card_bchanges_le {n : ℕ} {s t : Fin cfg.d} {h : Fin (n + 1) → Fin cfg.d}
    (hh : h ∈ bpathMono cfg n s t) : (bchanges cfg h).card ≤ (cfg.blk t : ℕ) - cfg.blk s := by
  obtain ⟨h0, ht, hmono⟩ := mem_bpathMono.1 hh
  have := card_bchanges_add_le hmono
  rw [h0, ht] at this
  omega

/-- In particular a block path changes block at most `k − 1` times. -/
theorem card_bchanges_lt {n : ℕ} {s t : Fin cfg.d} {h : Fin (n + 1) → Fin cfg.d}
    (hh : h ∈ bpathMono cfg n s t) : (bchanges cfg h).card < cfg.k := by
  have := card_bchanges_le hh
  have := (cfg.blk t).isLt
  omega

/-- On a block path, the steps that are not block changes stay in one block. -/
lemma blk_eq_of_not_mem_bchanges {n : ℕ} {h : Fin (n + 1) → Fin cfg.d}
    (hmono : ∀ i : Fin n, cfg.blk (h i.castSucc) ≤ cfg.blk (h i.succ)) {i : Fin n}
    (hi : i ∉ bchanges cfg h) : cfg.blk (h i.castSucc) = cfg.blk (h i.succ) :=
  le_antisymm (hmono i) (not_lt.1 fun hlt => hi (mem_bchanges.2 hlt))

/-- **Stays weigh nothing**: on a block path whose stays inside blocks are all
allowed (entry `0`), the weight is the sum of the entries used at the block
changes. -/
theorem tpathWeight_eq_sum_bchanges {n : ℕ} (Z : Fin n → BlockLetter cfg)
    {h : Fin (n + 1) → Fin cfg.d}
    (hfeas : ∀ i ∉ bchanges cfg h, (Z i).mat (h i.castSucc) (h i.succ) = 0) :
    tpathWeight (fun j => (Z j).mat) id h
      = ∑ i ∈ bchanges cfg h, (Z i).mat (h i.castSucc) (h i.succ) := by
  rw [tpathWeight, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => i ∈ bchanges cfg h)]
  have hz : ∑ i ∈ Finset.univ.filter (fun i => i ∉ bchanges cfg h),
      (Z (id i)).mat (h i.castSucc) (h i.succ) = 0 :=
    Finset.sum_eq_zero fun i hi => hfeas i (Finset.mem_filter.1 hi).2
  rw [hz, add_zero]
  exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl

/-- A forbidden stay (a Boolean zero on the diagonal) kills the path. -/
theorem tpathWeight_eq_bot_of_stay {n : ℕ} (Z : Fin n → BlockLetter cfg)
    {h : Fin (n + 1) → Fin cfg.d} {i : Fin n}
    (hi : (Z i).mat (h i.castSucc) (h i.succ) = ⊥) :
    tpathWeight (fun j => (Z j).mat) id h = ⊥ := by
  rw [tpathWeight, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  change (Z i).mat (h i.castSucc) (h i.succ) + _ = ⊥
  rw [hi, WithBot.bot_add]

/-- **The weight of a block path**: `-∞` unless every stay is allowed, and then
the sum over the block changes.  The stays are the steps inside one block,
whose entries are Boolean (`0` or `-∞`). -/
theorem tpathWeight_eq_ite {n : ℕ} (Z : Fin n → BlockLetter cfg) {h : Fin (n + 1) → Fin cfg.d}
    (hmono : ∀ i : Fin n, cfg.blk (h i.castSucc) ≤ cfg.blk (h i.succ)) :
    tpathWeight (fun j => (Z j).mat) id h
      = if ∀ i ∉ bchanges cfg h, (Z i).mat (h i.castSucc) (h i.succ) = 0 then
          ∑ i ∈ bchanges cfg h, (Z i).mat (h i.castSucc) (h i.succ)
        else ⊥ := by
  split_ifs with hfeas
  · exact tpathWeight_eq_sum_bchanges Z hfeas
  · push Not at hfeas
    obtain ⟨i, hi, hne⟩ := hfeas
    have hstay := (Z i).isBlockLetter.eq_zero_or_bot (blk_eq_of_not_mem_bchanges hmono hi)
    exact tpathWeight_eq_bot_of_stay Z (hstay.resolve_left hne)

/-! ## Missing and optimal paths -/

/-- **Missing paths**: an entry of the product is `-∞` exactly when every block
path between its endpoints has weight `-∞`. -/
theorem wordMat_eq_bot_iff {n : ℕ} (Z : Fin n → BlockLetter cfg) (s t : Fin cfg.d) :
    wordMat Z s t = ⊥ ↔
      ∀ h ∈ bpathMono cfg n s t, tpathWeight (fun j => (Z j).mat) id h = ⊥ := by
  rw [wordMat_eq_sup_bpathMono, Finset.sup_eq_bot_iff]

/-- **An optimal block path.**  A finite entry is attained by a block path from
`s` to `t` all of whose stays are allowed; the entry is the sum of the entries
used at its block changes, of which there are at most `blk t − blk s`. -/
theorem exists_optimal_bpath {n : ℕ} (Z : Fin n → BlockLetter cfg) {s t : Fin cfg.d}
    (hne : wordMat Z s t ≠ ⊥) :
    ∃ h ∈ bpathMono cfg n s t,
      (∀ i ∉ bchanges cfg h, (Z i).mat (h i.castSucc) (h i.succ) = 0) ∧
      wordMat Z s t = ∑ i ∈ bchanges cfg h, (Z i).mat (h i.castSucc) (h i.succ) ∧
      (bchanges cfg h).card ≤ (cfg.blk t : ℕ) - cfg.blk s := by
  have hS : (bpathMono cfg n s t).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro hS
    rw [wordMat_eq_sup_bpathMono, hS, Finset.sup_empty] at hne
    exact hne rfl
  obtain ⟨h, hh, hopt⟩ := Finset.exists_mem_eq_sup _ hS (tpathWeight (fun j => (Z j).mat) id)
  rw [← wordMat_eq_sup_bpathMono] at hopt
  obtain ⟨-, -, hmono⟩ := mem_bpathMono.1 hh
  have hw := tpathWeight_eq_ite Z hmono
  split_ifs at hw with hfeas
  · exact ⟨h, hh, hfeas, hopt.trans hw, card_bchanges_le hh⟩
  · exact absurd (hopt.trans hw) hne

/-- The block path formula for a word over a record alphabet. -/
theorem fullProd_eq_sup_bpathMono {S : Type} (letter : S → BlockLetter cfg) {n : ℕ}
    (x : Fin n → S) (s t : Fin cfg.d) :
    fullProd letter x s t
      = (bpathMono cfg n s t).sup (tpathWeight (fun j => (letter (x j)).mat) id) :=
  wordMat_eq_sup_bpathMono _ s t

end MonoidProduct.BlockTriangular
