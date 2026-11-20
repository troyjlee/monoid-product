/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.FinderAssembly
import MonoidProduct.Jones.CertificateInduction

/-!
# The source sampler used by the lifting (`js:sampler`)

`square-root-products-and-optimization.tex`, Lemma `js:sampler`, as it is used in the proof of
Proposition `jl:lifting`.  The lemma is not proved here: `SourceSampler k t θ δ` states its
conclusion at source level `t` on the hosts of `NodeDuals` (the sub-hosts `[lo, hi]` of the
thinned dense hosts, at scale `B`, with every eligible subset `E` of the base), and the lifting
takes it as a hypothesis.

* `SourceLabel`: the kinds of labels: EMPTY, a consecutive pair of level-`t` events whose bridge
  is a target (a positive terminal) or is not (a continuation), END (the last level-`t` event),
  and FAIL.  `SourceLabel.Sound` is what a valid label asserts: EMPTY that there is no eligible
  source (`s = 0`); a pair that its two events are consecutive level-`t` events of the host with
  an eligible pivot start, and whether their bridge is a target; END that its event is the last
  level-`t` event of the host, with an eligible start.  FAIL is never valid.
* `SourcePrep k t N x`: the part of the sampler at one host `x` that the lifting uses: a
  retained-history preparation with an inputwise load bound, the kind of each label (its hulls
  and bridge class; the products and records the manuscript's labels also carry are not used),
  total exact validity duals (`Transfer.BoolDual`) with input loads `vload`, and soundness of valid
  labels.  The native procedure and the bound relating its queries to the load are part of the
  sampler's construction, not recorded here.
* `sourceRank`, `Central`: the rank `j` of a displayed source among the eligible sources, and
  centrality `ε s ≤ j ≤ (1 - ε) s`.  `SourcePrep.useful`: the useful labels of `js:sampler`:
  valid terminals (EMPTY, target pairs), valid sources of central rank, and every valid source
  when `s < m₁`.
* `SourceSampler k t θ δ`: a sampler at every host with positive useful mass `g` and the two
  simultaneous raw bounds of `js:sampler`, `β = 1/4 + θ/2`, `γ = min(1/4 - θ/2, δ/2)`,
  `h(s) = (1 + log(s + 2))^d / (s + 1)^γ`:
  - `D ≤ C g B^β (1 + log(B + 2))^c √(k + U_{t+1}) h(s)` on every input (`js:first-bound`; at
    `s = 0` this is `js:empty-bound`, since EMPTY is then the only useful label and `h(0) ≥ 1`);
  - `D ≤ C g (1 + log(B + 2))^c √(B k) h(s)` when `s ≥ 1` (`js:second-bound`).
  Here `D` is the raw preparation-plus-validity charge (`rawCharge`), `k` the number of base
  addresses, `s = r_t` the number of eligible level-`t` events and `U_{t+1}` the outgoing volume.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.Lifting

open Finset QuantumQueryComplexity MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector SamplerBudget DenseHost EligibleFinding SamplerPurification
open scoped BigOperators

variable {k : ℕ}

/-- The kinds of labels of the source sampler. -/
inductive SourceLabel
  /-- EMPTY: there is no eligible source. -/
  | empty
  /-- A consecutive pair of level-`t` events whose bridge is a target (a positive terminal). -/
  | target (e f : Hull)
  /-- A consecutive pair of level-`t` events whose bridge is not a target. -/
  | split (e f : Hull)
  /-- END: the last level-`t` event. -/
  | last (e : Hull)
  /-- FAIL. -/
  | fail
  deriving DecidableEq

/-- What a valid label asserts at source level `t` on the host `x`. -/
def SourceLabel.Sound {N : ℕ} (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node) :
    SourceLabel → Prop
  | .empty => x.sources w t = ∅
  | .target e f => Consecutive (intervalEvents w t x.lo x.hi) e f ∧ e.start ∈ x.eligible ∧
      rankBridge w t e f
  | .split e f => IsPairSplit w t x e f
  | .last e => IsEnd w t x e
  | .fail => False

/-- The part of the source sampler at one host `x` of a word of `N` letters that the lifting
uses: a retained-history preparation (finite history states, physical query factors and an
inputwise load bound), the kind of each label (its hulls and bridge class, not the products and
records the manuscript's labels also carry), total exact validity duals with input loads `vload`,
and soundness of the valid labels. -/
structure SourcePrep (k t N : ℕ) (x : Node) where
  /-- The labels. -/
  O : Type
  /-- There are finitely many labels. -/
  [fintypeO : Fintype O]
  /-- Labels have decidable equality. -/
  [decEqO : DecidableEq O]
  /-- The retained-history preparation. -/
  P : Preparation (Fin N) (Option (Fin (k + 1))) O
  /-- The total validity predicate of each label. -/
  valid : O → (Fin N → Option (Fin (k + 1))) → Bool
  /-- The kind of each label. -/
  kind : O → SourceLabel
  /-- The validity load of each label on each input. -/
  vload : O → (Fin N → Option (Fin (k + 1))) → ℝ
  /-- Total exact validity duals, one per label. -/
  validDual : ∀ o, Transfer.BoolDual (valid o)
  /-- The validity duals have the validity loads. -/
  validDual_load : ∀ o w, (validDual o).load w ≤ vload o w
  /-- Valid labels are sound. -/
  sound : ∀ o w, valid o w = true → (kind o).Sound w t x

attribute [instance] SourcePrep.fintypeO SourcePrep.decEqO

/-- The rank of a displayed source `e` among the eligible level-`t` sources of `x`: the number of
eligible sources starting at or before it. -/
def sourceRank {N : ℕ} (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node) (e : Hull) : ℕ :=
  ((x.sources w t).filter fun g => g.start ≤ e.start).card

/-- A source of central rank: `ε s ≤ j ≤ (1 - ε) s`, `j` its rank and `s` the number of eligible
sources. -/
def Central {N : ℕ} (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node) (ε : ℝ) (e : Hull) :
    Prop :=
  ε * (x.sources w t).card ≤ sourceRank w t x e ∧
    (sourceRank w t x e : ℝ) ≤ (1 - ε) * (x.sources w t).card

open Classical in
/-- The useful labels of `js:sampler`: valid terminals (EMPTY and target pairs); valid sources
(nontarget pairs and END) of central rank, or of any rank when there are fewer than `m₁`
eligible sources. -/
noncomputable def SourcePrep.useful {t N : ℕ} {x : Node} (T : SourcePrep k t N x) (ε : ℝ)
    (m₁ : ℕ) (o : T.O) (w : Fin N → Option (Fin (k + 1))) : Bool :=
  T.valid o w && match T.kind o with
    | .empty => true
    | .target _ _ => true
    | .split e _ => decide ((x.sources w t).card < m₁ ∨ Central w t x ε e)
    | .last e => decide ((x.sources w t).card < m₁ ∨ Central w t x ε e)
    | .fail => false

/-- Useful labels are valid. -/
theorem SourcePrep.useful_valid {t N : ℕ} {x : Node} (T : SourcePrep k t N x) (ε : ℝ) (m₁ : ℕ)
    (o : T.O) (w : Fin N → Option (Fin (k + 1))) (h : T.useful ε m₁ o w = true) :
    T.valid o w = true :=
  ((Bool.and_eq_true _ _).mp h).1

/-- **The conclusion of `js:sampler`** at source level `t ≥ 1` on the hosts of `NodeDuals`: for
every sub-host `[lo, hi]` (`hi ≤ N - 1`) of a word of `N` letters whose base is the dense base
thinned at block size `B` restricted to `[lo, hi)`, when that base is nonempty (empty bases are
discarded, `jg:weighted-promise-use`), and every eligible subset `E` of that base,
a source sampler with positive useful mass `g` whose raw charge `D` satisfies
`D ≤ C g B^β (1 + log(B + 2))^c √(k + U_{t+1}) h(s)` on every input and
`D ≤ C g (1 + log(B + 2))^c √(B k) h(s)` when `s ≥ 1`, where `β = 1/4 + θ/2`,
`h(s) = (1 + log(s + 2))^d / (s + 1)^γ` and `γ = min(1/4 - θ/2, δ/2)`. -/
structure SourceSampler (k t : ℕ) (θ δ : ℝ) where
  /-- The constant. -/
  C : ℝ
  /-- The power of `1 + log(B + 2)`. -/
  c : ℕ
  /-- The power of `1 + log(s + 2)` in `h`. -/
  d : ℕ
  /-- The centrality fraction. -/
  ε : ℝ
  /-- The bounded-count cutoff. -/
  m₁ : ℕ
  C_nonneg : 0 ≤ C
  ε_pos : 0 < ε
  /-- The sampler at each host with a nonempty base. -/
  prep : ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ),
    lo ≤ hi → hi ≤ N - 1 → E ⊆ pieceBase hB σ lo hi → (pieceBase hB σ lo hi).Nonempty →
      SourcePrep k t N (subHost hB σ lo hi E)
  /-- The useful mass is positive. -/
  useful_pos : ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ)
    (hlh : lo ≤ hi) (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi)
    (hne : (pieceBase hB σ lo hi).Nonempty) (w : Fin N → Option (Fin (k + 1))),
    0 < eventMass (prep N B hB σ lo hi E hlh hhi hE hne).P
      ((prep N B hB σ lo hi E hlh hhi hE hne).useful ε m₁) w
  /-- `js:first-bound` (and `js:empty-bound` at `s = 0`), on every input. -/
  first : ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ)
    (hlh : lo ≤ hi) (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi)
    (hne : (pieceBase hB σ lo hi).Nonempty) (w : Fin N → Option (Fin (k + 1))),
    rawCharge (prep N B hB σ lo hi E hlh hhi hE hne).P
        (prep N B hB σ lo hi E hlh hhi hE hne).vload w ≤
      C * eventMass (prep N B hB σ lo hi E hlh hhi hE hne).P
          ((prep N B hB σ lo hi E hlh hhi hE hne).useful ε m₁) w *
        ((B : ℝ) ^ beta θ * ellog B ^ c *
          Real.sqrt ((pieceBase hB σ lo hi).card + sourceVolume (t + 1) (subHost hB σ lo hi E) w)) *
        decay d (gamma θ δ) (sourceCount t (subHost hB σ lo hi E) w)
  /-- `js:second-bound`, when there is an eligible source. -/
  second : ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ)
    (hlh : lo ≤ hi) (hhi : hi ≤ N - 1) (hE : E ⊆ pieceBase hB σ lo hi)
    (hne : (pieceBase hB σ lo hi).Nonempty) (w : Fin N → Option (Fin (k + 1))),
    1 ≤ sourceCount t (subHost hB σ lo hi E) w →
    rawCharge (prep N B hB σ lo hi E hlh hhi hE hne).P
        (prep N B hB σ lo hi E hlh hhi hE hne).vload w ≤
      C * eventMass (prep N B hB σ lo hi E hlh hhi hE hne).P
          ((prep N B hB σ lo hi E hlh hhi hE hne).useful ε m₁) w *
        (ellog B ^ c * Real.sqrt (B * (pieceBase hB σ lo hi).card)) *
        decay d (gamma θ δ) (sourceCount t (subHost hB σ lo hi E) w)

end MonoidProduct.Jones.Lifting
