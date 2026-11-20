/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.TransferStep
import MonoidProduct.Jones.TransferEvents
import MonoidProduct.Jones.TransferPotential
import MonoidProduct.Jones.SamplerPurification
import MonoidProduct.Jones.DualFamilies

/-!
# Transfer through a rank-one ideal action (`jt:transfer`)

`square-root-products-and-optimization.tex`, Proposition `jt:transfer`.  Let `I` be an ideal of a
finite monoid `M` and `φ : M → PT(Q)` an action on a finite state set, chronological
(`φ(xy)` first applies `φ(x)`), such that every member of `I` acts with image size at most one.
Given a sampler of minimal `I` intervals with the four properties of the proposition, every
predicate `F_{s,T}(x) = [φ(x₁ ⋯ x_N)(s) is defined and lies in T]` has exact duals of load
`O(√N)`, uniformly in `s ∈ Q` and `T ⊆ Q`, and so does the complete partial transformation.

Setting.  The ideal is the zero set of `ψ : M →* Z`, `Z` a finite nontrivial monoid with zero
(the Rees quotient `M/I`); the events of a word are its minimal `I` intervals,
`QuotientSearch.Minimal (ψ ∘ letter)`, and `eventCount` counts them.

* `TransferLabel M N`: a pivot `[a, b)` with a claimed product `p`, or a full-product terminal.
  `TransferLabel.Sound`: a pivot is valid when `[a, b)` is a minimal `I` interval whose actual
  complete product is `p`, a terminal when `g` is the actual complete product (property 1).
* `TransferPrep letter ψ N`: the preparation of host length `N`: a retained-history
  `Preparation (Fin N) S O`, the labels' meaning, and for every label a total exact validity dual
  (`BoolDual (valid o)`) with input loads at most `vload o x`, every valid label being sound.
* `TransferSampler letter ψ`: a preparation for every host length `N ≥ 1` with the constants of
  the proposition: raw preparation-plus-validity load `≤ C √N h(m)` and valid mass `≥ p₀`
  (property 2); raw mass `≥ g₀` of central pivots (event rank in `[ε m, (1 - ε) m]`) for
  `m ≥ m₁`, and of pivots for `0 < m < m₁` (property 3); `h ≤ H` with `H` nonincreasing and
  `∑ H(j)/(j+1)` summable (`jt:summability`).  Of property 4 only what the valid-mass bound
  gives is used: at `m = 0` no pivot is valid, so soundness and valid mass `≥ p₀` give correct
  full-product terminals with mass at least `p₀`.  That these terminals are obtained from the
  nonzero quotient value needs more, a lift of nonzero quotient values (`NonzeroLift ψ`, as for
  a Rees quotient); it is not assumed.
* **`transfer_hasDual`**: exact duals of load `A √N` for every `F_{s,T}`, one `A` for all `s`, `T`
  and `N`.  **`transfer_action_hasDual`**: the complete partial transformation `φ(x₁ ⋯ x_N)`,
  from the predicates `F_{s,{q}}`, at cost `2 |Q|² A √N`.  `nonempty_transfer_predFamily`: the
  bounded-error algorithms, as a verified predicate family.

Proof (as in the manuscript).  Purify each preparation on its valid labels
(`SamplerPurification.exists_purified_vectors`).  A valid pivot with product `p` splits the host
into the prefix `[0, a)` and the suffix `[b, N)`; if `φ(p)` is the empty map the label is a false
terminal, and otherwise `φ(p) : D → q` and `jt:contextual-and` gives
`F_{s,T}(x) = F_{s,D}(prefix) ∧ F_{q,T}(suffix)` (`inCtx_mul_mul`).  `AndStep.assemble` builds the
continuation with the scales `c_j = (N_j/N)^{1/4}`; empty children are length-zero hosts with the
zero dual.  Strong induction on the host length gives loads at most `√N K(m)`, `K` the potential
`A + B ∑_{j ≤ m} H(j)/(j+1)`: a child of a pivot of rank `j` has at most `max(j - 1, m - j)`
events (`eventCount_left_le`, `eventCount_right_le`), and the useful labels pay the raw load
through `potential_saving`; at `m = 0`, `A` pays it through the valid mass.  Finally
`K(m) ≤ A + B ∑' H(j+1)/(j+2)`.

The quotient algorithm of the proposition's hypothesis is not used here: it enters only through
the supplied preparations and their validity duals.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.Transfer

open QuantumQueryComplexity MonoidProduct.Infix.QueryGram MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Jones.SamplerPurification QuotientSearch
open scoped BigOperators

variable {S M Z Q : Type} [Fintype S] [DecidableEq S] [Monoid M] [Fintype M] [DecidableEq M]
  [MonoidWithZero Z] [Fintype Z] [DecidableEq Z] [Nontrivial Z] [Fintype Q] [DecidableEq Q]

/-- The meaning of a transfer label: a pivot `[a, b)` with a claimed complete product `p`, or a
claimed complete product `g` of the host. -/
inductive TransferLabel (M : Type) (N : ℕ) where
  /-- A pivot event `[e.1, e.2)` with claimed product `p`. -/
  | pivot (e : BoundaryPair N) (p : M)
  /-- A full-product terminal with claimed product `g`. -/
  | terminal (g : M)

/-- What a valid label asserts: a minimal `I` interval with its actual complete product, or the
actual complete product of the host. -/
def TransferLabel.Sound (letter : S → M) (ψ : M →* Z) {N : ℕ} (x : Fin N → S) :
    TransferLabel M N → Prop
  | .pivot e p => Minimal (ψ ∘ letter) x e.1 e.2 ∧ winProd letter x e.1 e.2 = p
  | .terminal g => wordProd letter x = g

/-- The preparation of one host length: the retained-history Gram data of a finitely capped
physical preparation (the stopping schedule and query cap themselves are not recorded), the
meaning of its labels, and total exact validity duals; every valid label is sound. -/
structure TransferPrep (letter : S → M) (ψ : M →* Z) (N : ℕ) where
  /-- The labels. -/
  O : Type
  /-- There are finitely many labels. -/
  [fintypeO : Fintype O]
  /-- Labels have decidable equality. -/
  [decEqO : DecidableEq O]
  /-- The retained-history preparation: states, query factors and inputwise load bounds. -/
  P : Preparation (Fin N) S O
  /-- The total validity predicate of each label. -/
  valid : O → (Fin N → S) → Bool
  /-- The meaning of each label. -/
  kind : O → TransferLabel M N
  /-- The validity load `S_ℓ(x)` of each label on each input. -/
  vload : O → (Fin N → S) → ℝ
  /-- Total exact validity duals, one per label, on both sides of the validity predicate. -/
  validDual : ∀ o, BoolDual (valid o)
  /-- The validity duals have the validity loads. -/
  validDual_load : ∀ o x, (validDual o).load x ≤ vload o x
  /-- Valid labels are sound (property 1). -/
  sound : ∀ o x, valid o x = true → (kind o).Sound letter ψ x

attribute [instance] TransferPrep.fintypeO TransferPrep.decEqO

variable {letter : S → M} {ψ : M →* Z}

/-- A valid pivot. -/
def TransferPrep.pivotValid {N : ℕ} (T : TransferPrep letter ψ N) (o : T.O)
    (x : Fin N → S) : Bool :=
  T.valid o x && match T.kind o with
    | .pivot _ _ => true
    | .terminal _ => false

open Classical in
/-- A valid central pivot: its event rank `j` satisfies `ε m ≤ j ≤ (1 - ε) m`. -/
noncomputable def TransferPrep.central {N : ℕ} (T : TransferPrep letter ψ N) (ε : ℝ) (o : T.O)
    (x : Fin N → S) : Bool :=
  T.valid o x && match T.kind o with
    | .pivot e _ => decide (ε * eventCount (ψ ∘ letter) x ≤ eventRank (ψ ∘ letter) x e.1 ∧
        (eventRank (ψ ∘ letter) x e.1 : ℝ) ≤ (1 - ε) * eventCount (ψ ∘ letter) x)
    | .terminal _ => false

/-- **The hypotheses of `jt:transfer`**: a preparation for every host length `N ≥ 1` with the
load, valid-mass and centrality properties, and a summable nonincreasing majorant of the load
profile. -/
structure TransferSampler (letter : S → M) (ψ : M →* Z) where
  /-- The load constant. -/
  C : ℝ
  /-- The valid-mass constant. -/
  p₀ : ℝ
  /-- The useful-mass constant. -/
  g₀ : ℝ
  /-- The centrality constant. -/
  ε : ℝ
  /-- The counts from which central pivots are required. -/
  m₁ : ℕ
  /-- The load profile. -/
  h : ℕ → ℝ
  /-- Its majorant. -/
  H : ℕ → ℝ
  /-- The preparation of each host length `N ≥ 1`. -/
  prep : (N : ℕ) → 0 < N → TransferPrep letter ψ N
  C_nonneg : 0 ≤ C
  p₀_pos : 0 < p₀
  g₀_pos : 0 < g₀
  ε_pos : 0 < ε
  h_le : ∀ m, h m ≤ H m
  H_antitone : Antitone H
  /-- `jt:summability`. -/
  H_summable : Summable fun j : ℕ => H j / ((j : ℝ) + 1)
  /-- Raw preparation-plus-validity load (property 2). -/
  load : ∀ N (hN : 0 < N) (x : Fin N → S),
    rawCharge (prep N hN).P (prep N hN).vload x ≤
      C * Real.sqrt N * h (eventCount (ψ ∘ letter) x)
  /-- Valid mass (property 2). -/
  valid_mass : ∀ N (hN : 0 < N) (x : Fin N → S), p₀ ≤ eventMass (prep N hN).P (prep N hN).valid x
  /-- Central pivots at large counts (property 3). -/
  central_mass : ∀ N (hN : 0 < N) (x : Fin N → S), m₁ ≤ eventCount (ψ ∘ letter) x →
    g₀ ≤ eventMass (prep N hN).P ((prep N hN).central ε) x
  /-- Some pivot at bounded positive counts (property 3). -/
  pivot_mass : ∀ N (hN : 0 < N) (x : Fin N → S), 0 < eventCount (ψ ∘ letter) x →
    eventCount (ψ ∘ letter) x < m₁ → g₀ ≤ eventMass (prep N hN).P (prep N hN).pivotValid x

/-- `F_{s,T}(x) = [φ(x₁ ⋯ x_N)(s) is defined and lies in T]`. -/
def ctxPred (letter : S → M) (φ : M →* PT Q) (s : Q) (T : Finset Q) {n : ℕ} (x : Fin n → S) :
    Bool :=
  inCtx (φ (wordProd letter x)) s T

/-! ### The children of a label -/

section Children

variable (letter) (φ : M →* PT Q) {N : ℕ}

/-- The state carried to the suffix: the value of `φ(p)` (any state for the empty map). -/
noncomputable def rightState (s : Q) (p : M) : Q := (ctxVal (φ p)).getD s

/-- The prefix child `[0, a)` of a pivot, in the context `(s, dom φ(p))`, with its dual pulled back
from the shorter host. -/
noncomputable def leftData (Dch : ∀ m, m < N → ∀ (s : Q) (T : Finset Q),
      BoolDual (ctxPred letter φ s T (n := m)))
    (s : Q) (e : BoundaryPair N) (p : M) : Σ g : (Fin N → S) → Bool, BoolDual g :=
  if h : e.1.val < N then
    have hle : 0 + e.1.val ≤ N := by omega
    ⟨fun x => ctxPred letter φ s (ctxDom (φ p)) (x ∘ winEmb 0 e.1 hle),
      (Dch e.1 h s (ctxDom (φ p))).pullback (winEmb_injective hle)⟩
  else ⟨fun _ => true, BoolDual.const fun _ _ => rfl⟩

/-- The suffix child `[b, N)` of a pivot, in the context `(q, T)`. -/
noncomputable def rightData (Dch : ∀ m, m < N → ∀ (s : Q) (T : Finset Q),
      BoolDual (ctxPred letter φ s T (n := m)))
    (s : Q) (T : Finset Q) (e : BoundaryPair N) (p : M) : Σ g : (Fin N → S) → Bool, BoolDual g :=
  if h : 0 < e.2.val then
    have hle : e.2.val + (N - e.2.val) ≤ N := by have := e.2.isLt; omega
    ⟨fun x => ctxPred letter φ (rightState φ s p) T (x ∘ winEmb e.2 (N - e.2) hle),
      (Dch (N - e.2) (by have := e.2.isLt; omega) (rightState φ s p) T).pullback
        (winEmb_injective hle)⟩
  else ⟨fun _ => true, BoolDual.const fun _ _ => rfl⟩

/-- The public flag of a label: a pivot whose product acts as a nonempty map, or the answer of a
terminal. -/
noncomputable def labelOk (s : Q) (T : Finset Q) : TransferLabel M N → Bool
  | .pivot _ p => (ctxVal (φ p)).isSome
  | .terminal g => inCtx (φ g) s T

/-- The children of a label: both sides of a pivot, none for a terminal. -/
def labelKids : TransferLabel M N → Finset Bool
  | .pivot _ _ => Finset.univ
  | .terminal _ => ∅

/-- The child predicates and duals of a label (`false`: prefix, `true`: suffix). -/
noncomputable def labelChild (Dch : ∀ m, m < N → ∀ (s : Q) (T : Finset Q),
      BoolDual (ctxPred letter φ s T (n := m)))
    (s : Q) (T : Finset Q) : TransferLabel M N → Bool → Σ g : (Fin N → S) → Bool, BoolDual g
  | .pivot e p, false => leftData letter φ Dch s e p
  | .pivot e p, true => rightData letter φ Dch s T e p
  | .terminal _, _ => ⟨fun _ => true, BoolDual.const fun _ _ => rfl⟩

end Children

/-- The child lengths of a pivot: `a` for the prefix and `N - b` for the suffix. -/
def childLen {N : ℕ} (e : BoundaryPair N) : Bool → ℝ
  | false => (e.1.val : ℝ)
  | true => ((N - e.2.val : ℕ) : ℝ)

/-- The public scale `c_j = (N_j/N)^{1/4}` of a nonempty child; `1` for an empty child. -/
noncomputable def childScale (N : ℕ) (ℓ : ℝ) : ℝ :=
  if 0 < ℓ then Real.sqrt (Real.sqrt (ℓ / N)) else 1

/-- The scales of a label. -/
noncomputable def labelScale {N : ℕ} : TransferLabel M N → Bool → ℝ
  | .pivot e _, j => childScale N (childLen e j)
  | .terminal _, _ => 1

theorem childScale_ne_zero {N : ℕ} (hN : 0 < N) (ℓ : ℝ) : childScale N ℓ ≠ 0 := by
  unfold childScale
  split_ifs with h
  · exact (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos h (by exact_mod_cast hN)))).ne'
  · exact one_ne_zero

theorem childScale_sq {N : ℕ} {ℓ : ℝ} (h : 0 < ℓ) :
    childScale N ℓ ^ 2 = Real.sqrt (ℓ / N) := by
  unfold childScale
  rw [ite_eq_left h, Real.sq_sqrt (Real.sqrt_nonneg _)]

/-! ### The contextual identity on a valid label -/

/-- **`jt:contextual-and` on a valid label**: the answer is the flag of the label and its
children.  A terminal carries the answer; a pivot whose product acts as the empty map answers
false; otherwise the prefix must bring `s` into `dom φ(p)` and the suffix the value `q` of `φ(p)`
into `T`. -/
theorem hand_label (φ : M →* PT Q)
    (hrank : ∀ g, ψ g = 0 → ∀ t t' v v', φ g t = some v → φ g t' = some v' → v = v')
    {N : ℕ} (Dch : ∀ m, m < N → ∀ (s : Q) (T : Finset Q),
      BoolDual (ctxPred letter φ s T (n := m)))
    (s : Q) (T : Finset Q) (ℓ : TransferLabel M N) (x : Fin N → S)
    (hsound : ℓ.Sound letter ψ x) :
    ctxPred letter φ s T x = true ↔ (labelOk φ s T ℓ = true ∧
      ∀ j ∈ labelKids ℓ, (labelChild letter φ Dch s T ℓ j).1 x = true) := by
  cases ℓ with
  | terminal g =>
    simp only [TransferLabel.Sound] at hsound
    simp [labelOk, labelKids, ctxPred, hsound]
  | pivot e p =>
    obtain ⟨hm, hprod⟩ := hsound
    have hab : e.1.val < e.2.val := hm.lt
    have hb := e.2.isLt
    have hlt : e.1.val < N := by omega
    have hpos : 0 < e.2.val := by omega
    have h₁ : 0 + e.1.val ≤ N := by omega
    have h₂ : e.2.val + (N - e.2.val) ≤ N := by omega
    have hz : ψ p = 0 := by
      rw [← hprod, map_winProd]
      exact hm.zero
    rw [ctxPred, wordProd_split letter hab.le (by omega) x h₁ h₂, hprod, map_mul, map_mul]
    cases hv : ctxVal (φ p) with
    | none =>
      rw [inCtx_mul_mul_none (ctxVal_eq_none.mp hv)]
      simp [labelOk, hv]
    | some q =>
      rw [inCtx_mul_mul (eq_of_ctxVal (hrank p hz) hv)]
      have hq : rightState φ s p = q := by simp [rightState, hv]
      have hl : (labelChild letter φ Dch s T (.pivot e p) false).1 x =
          inCtx (φ (wordProd letter fun t => x (winEmb 0 e.1 h₁ t))) s (ctxDom (φ p)) := by
        simp only [labelChild, leftData, dite_eq_left hlt]
        rfl
      have hr : (labelChild letter φ Dch s T (.pivot e p) true).1 x =
          inCtx (φ (wordProd letter fun t => x (winEmb e.2 (N - e.2) h₂ t))) q T := by
        simp only [labelChild, rightData, dite_eq_left hpos, hq]
        rfl
      simp only [labelOk, labelKids, hv, Option.isSome_some, Finset.mem_univ, forall_const,
        Bool.forall_bool, hl, hr, Bool.and_eq_true, true_and]

/-! ### One step of the induction -/

/-- The saving constant `min (ε/2) (1/(m₁+1))`. -/
noncomputable def TransferSampler.saving (Sm : TransferSampler letter ψ) : ℝ :=
  min (Sm.ε / 2) (1 / ((Sm.m₁ : ℝ) + 1))

theorem TransferSampler.saving_pos (Sm : TransferSampler letter ψ) : 0 < Sm.saving :=
  lt_min (by linarith [Sm.ε_pos]) (by positivity)

/-- The useful labels: central pivots from `m₁` on, and pivots below. -/
noncomputable def TransferSampler.useful (Sm : TransferSampler letter ψ) {N : ℕ} (hN : 0 < N)
    (o : (Sm.prep N hN).O) (x : Fin N → S) : Bool :=
  if Sm.m₁ ≤ eventCount (ψ ∘ letter) x then (Sm.prep N hN).central Sm.ε o x
  else (Sm.prep N hN).pivotValid o x

/-- Useful labels are valid. -/
theorem TransferSampler.useful_valid (Sm : TransferSampler letter ψ) {N : ℕ} (hN : 0 < N)
    (o : (Sm.prep N hN).O) (x : Fin N → S) (h : Sm.useful hN o x = true) :
    (Sm.prep N hN).valid o x = true := by
  unfold TransferSampler.useful TransferPrep.central TransferPrep.pivotValid at h
  split_ifs at h <;> exact ((Bool.and_eq_true _ _).mp h).1

/-- At a positive count the useful labels have raw mass at least `g₀`. -/
theorem TransferSampler.useful_mass (Sm : TransferSampler letter ψ) {N : ℕ} (hN : 0 < N)
    (x : Fin N → S) (hm : 0 < eventCount (ψ ∘ letter) x) :
    Sm.g₀ ≤ eventMass (Sm.prep N hN).P (Sm.useful hN) x := by
  by_cases h : Sm.m₁ ≤ eventCount (ψ ∘ letter) x
  · simpa [TransferSampler.useful, eventMass, h] using Sm.central_mass N hN x h
  · simpa [TransferSampler.useful, eventMass, h] using
      Sm.pivot_mass N hN x hm (lt_of_not_ge h)

/-- The raw charge is nonnegative. -/
theorem rawCharge_nonneg' {N : ℕ} (T : TransferPrep letter ψ N) (x : Fin N → S) :
    0 ≤ rawCharge T.P T.vload x := by
  have hc : 0 ≤ T.P.cost x := by
    have h1 := T.P.load_u x
    have h2 : 0 ≤ ∑ i, dot (T.P.u x i) (T.P.u x i) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_self_nonneg _
    linarith
  unfold rawCharge
  have := Finset.sum_nonneg fun o (_ : o ∈ Finset.univ) =>
    mul_nonneg (T.P.prob_nonneg x o) ((T.validDual o).load_nonneg x |>.trans (T.validDual_load o x))
  linarith

/-- The cost of a valid pivot's continuation: at most `√N K(max(j - 1, m - j))`, `j` its event
rank. -/
private theorem cont_pivot (Sm : TransferSampler letter ψ) (φ : M →* PT Q) {N : ℕ} (hN : 0 < N)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hH0 : ∀ j, 0 ≤ Sm.H j)
    (Dch : ∀ m, m < N → ∀ (s : Q) (T : Finset Q), BoolDual (ctxPred letter φ s T (n := m)))
    (hDch : ∀ m (hm : m < N) s T (x : Fin m → S),
      (Dch m hm s T).load x ≤ Real.sqrt m * potential A B Sm.H (eventCount (ψ ∘ letter) x))
    (s : Q) (T : Finset Q) (St : AndStep (ctxPred letter φ s T (n := N)) Bool)
    (o : St.O) (ℓ : TransferLabel M N)
    (hkids : St.kids o = labelKids ℓ) (hg : ∀ j, St.g o j = (labelChild letter φ Dch s T ℓ j).1)
    (Dfam : ∀ o j, BoolDual (St.g o j))
    (hD : ∀ j, (Dfam o j).load = (labelChild letter φ Dch s T ℓ j).2.load)
    (c : St.O → Bool → ℝ) (hc : ∀ j, c o j = labelScale ℓ j)
    {e : BoundaryPair N} {p : M} (hℓ : ℓ = .pivot e p) (x : Fin N → S)
    (hm : Minimal (ψ ∘ letter) x e.1 e.2) :
    ∑ j, St.weight c o j x ^ 2 * (Dfam o j).load x ≤ Real.sqrt N * potential A B Sm.H
      (max (eventRank (ψ ∘ letter) x e.1 - 1)
        (eventCount (ψ ∘ letter) x - eventRank (ψ ∘ letter) x e.1)) := by
  subst hℓ
  have hab : e.1.val < e.2.val := hm.lt
  have hb := e.2.isLt
  have hlt : e.1.val < N := by omega
  have hpos : 0 < e.2.val := by omega
  have hmono := potential_mono (A := A) hB hH0
  refine St.cont_le Dfam c o x (len := childLen e) (by exact_mod_cast hN)
    (potential_nonneg hA hB hH0 _) (fun j _ => ?_) ?_ (fun j _ hj => ?_) (fun j _ => ?_)
  · cases j <;> simp [childLen]
  · rw [hkids]
    simp only [labelKids, Fintype.sum_bool, childLen]
    have : ((N - e.2.val : ℕ) : ℝ) = (N : ℝ) - e.2.val := by
      rw [Nat.cast_sub (by omega)]
    rw [this]
    have : (e.1.val : ℝ) ≤ e.2.val := by exact_mod_cast hab.le
    linarith
  · rw [hc]
    exact childScale_sq hj
  · rw [hD]
    cases j with
    | false =>
      have hle : 0 + e.1.val ≤ N := by omega
      have hcount := eventCount_left_le hm (by omega) hle
      simp only [labelChild, leftData, childLen]
      rw [dite_eq_left hlt, BoolDual.pullback_load]
      refine (hDch _ hlt _ _ _).trans (mul_le_mul_of_nonneg_left (hmono ?_) (Real.sqrt_nonneg _))
      change eventCount (ψ ∘ letter) (fun t => x (winEmb 0 e.1 hle t)) ≤ _
      omega
    | true =>
      have hle : e.2.val + (N - e.2.val) ≤ N := by omega
      have hcount := eventCount_right_le hm hle
      simp only [labelChild, rightData, childLen]
      rw [dite_eq_left hpos, BoolDual.pullback_load]
      refine (hDch _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (hmono ?_) (Real.sqrt_nonneg _))
      change eventCount (ψ ∘ letter) (fun t => x (winEmb e.2 (N - e.2) hle t)) ≤ _
      omega

/-- A valid pivot with useful mass saves `B · saving · H(m)` against `K(m)`. -/
private theorem saving_le (Sm : TransferSampler letter ψ) {N : ℕ} (hN : 0 < N) {A B : ℝ}
    (hB : 0 ≤ B) (hH0 : ∀ j, 0 ≤ Sm.H j) (o : (Sm.prep N hN).O) (x : Fin N → S)
    {e : BoundaryPair N} {p : M} (hk : (Sm.prep N hN).kind o = .pivot e p)
    (hm : Minimal (ψ ∘ letter) x e.1 e.2) (hu : Sm.useful hN o x = true) :
    potential A B Sm.H (max (eventRank (ψ ∘ letter) x e.1 - 1)
        (eventCount (ψ ∘ letter) x - eventRank (ψ ∘ letter) x e.1)) ≤
      potential A B Sm.H (eventCount (ψ ∘ letter) x) - B * Sm.saving * Sm.H
        (eventCount (ψ ∘ letter) x) := by
  set m := eventCount (ψ ∘ letter) x with hmdef
  set j := eventRank (ψ ∘ letter) x e.1 with hjdef
  have hj1 : 1 ≤ j := by
    have := eventCount_left_le hm (by have := e.2.isLt; omega)
      (by have := hm.lt; have := e.2.isLt; omega : 0 + e.1.val ≤ N)
    omega
  have hjm : j ≤ m := eventRank_le x e.1
  set Mo := max (j - 1) (m - j) with hMo
  have hMm : Mo ≤ m := by omega
  have hsave := potential_saving (A := A) hB Sm.H_antitone hH0 hMm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hj1.trans hjm
  have hfrac : Sm.saving ≤ ((m : ℝ) - Mo) / ((m : ℝ) + 1) := by
    unfold TransferSampler.useful at hu
    by_cases hlarge : Sm.m₁ ≤ m
    · rw [ite_eq_left hlarge] at hu
      unfold TransferPrep.central at hu
      rw [hk] at hu
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
      obtain ⟨-, hlo, hhi⟩ := hu
      have hgap : Sm.ε * m ≤ (m : ℝ) - Mo := by
        rcases le_total (j - 1) (m - j) with h | h
        · rw [hMo, max_eq_right h, Nat.cast_sub hjm]
          linarith
        · rw [hMo, max_eq_left h, Nat.cast_sub hj1]
          push_cast
          linarith
      calc Sm.saving ≤ Sm.ε / 2 := min_le_left _ _
        _ ≤ Sm.ε * m / ((m : ℝ) + 1) := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith [Sm.ε_pos]
        _ ≤ _ := div_le_div_of_nonneg_right hgap (by positivity)
    · have hgap : (1 : ℝ) ≤ (m : ℝ) - Mo := by
        have : Mo + 1 ≤ m := by omega
        have : ((Mo + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
        push_cast at this
        linarith
      have hm₁ : (m : ℝ) + 1 ≤ (Sm.m₁ : ℝ) + 1 := by
        have : m ≤ Sm.m₁ := by omega
        exact_mod_cast Nat.add_le_add_right this 1
      calc Sm.saving ≤ 1 / ((Sm.m₁ : ℝ) + 1) := min_le_right _ _
        _ ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hm₁
        _ ≤ _ := div_le_div_of_nonneg_right hgap (by positivity)
  have := mul_le_mul_of_nonneg_left hfrac (mul_nonneg hB (hH0 m))
  nlinarith

/-- **One step of the induction**: exact duals of the children of length below `N` with loads
`√N' K(m')` give an exact dual of the host of length `N` with load `√N K(m)`. -/
private theorem step (Sm : TransferSampler letter ψ) (φ : M →* PT Q)
    (hrank : ∀ g, ψ g = 0 → ∀ t t' v v', φ g t = some v → φ g t' = some v' → v = v')
    {N : ℕ} (hN : 0 < N) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hH0 : ∀ j, 0 ≤ Sm.H j)
    (hApay : Sm.C * Sm.H 0 ≤ A * Sm.p₀) (hBpay : Sm.C ≤ B * Sm.saving * Sm.g₀)
    (Dch : ∀ m, m < N → ∀ (s : Q) (T : Finset Q), BoolDual (ctxPred letter φ s T (n := m)))
    (hDch : ∀ m (hm : m < N) s T (x : Fin m → S),
      (Dch m hm s T).load x ≤ Real.sqrt m * potential A B Sm.H (eventCount (ψ ∘ letter) x))
    (s : Q) (T : Finset Q) :
    ∃ D : BoolDual (ctxPred letter φ s T (n := N)),
      ∀ x, D.load x ≤ Real.sqrt N * potential A B Sm.H (eventCount (ψ ∘ letter) x) := by
  classical
  set Tp := Sm.prep N hN with hTp
  choose V hV hVR hVC using fun o => (Tp.validDual o).exists_gram
  have hvalid : ∀ x, 0 < eventMass Tp.P Tp.valid x :=
    fun x => Sm.p₀_pos.trans_le (Sm.valid_mass N hN x)
  obtain ⟨d, r, k, u, w, hnorm, hdiag, hzero, hgram, hu, hw⟩ :=
    exists_purified_vectors Tp.P Tp.valid (cost := Tp.vload) hV hVR
      (fun o side x => (hVC o side x).le.trans (Tp.validDual_load o x)) hvalid
  let St : AndStep (ctxPred letter φ s T (n := N)) Bool :=
    { H := Fin k
      pvec := fun x => if ctxPred letter φ s T x = true then u x else w x
      O := Tp.O
      W := fun o => Fin (d o)
      σ := fun x o => r o x
      prep := by
        intro x y hx hy
        unfold filteredSum
        simp only [hx, hy, ↓reduceIte, Bool.false_eq_true]
        exact hgram x y
      ok := fun o => labelOk φ s T (Tp.kind o)
      kids := fun o => labelKids (Tp.kind o)
      g := fun o j => (labelChild letter φ Dch s T (Tp.kind o) j).1
      hand := by
        intro o x hσ
        have hv : Tp.valid o x = true := by
          by_contra hne
          exact hσ (funext (hzero o x (by simpa using hne)))
        exact hand_label φ hrank Dch s T (Tp.kind o) x (Tp.sound o x hv) }
  let Dfam : ∀ o j, BoolDual (St.g o j) := fun o j => (labelChild letter φ Dch s T (Tp.kind o) j).2
  let c : St.O → Bool → ℝ := fun o j => labelScale (Tp.kind o) j
  have hc : ∀ o, ∀ j ∈ St.kids o, c o j ≠ 0 := by
    intro o j _
    change labelScale (Tp.kind o) j ≠ 0
    cases Tp.kind o with
    | pivot e p => exact childScale_ne_zero hN _
    | terminal g => exact one_ne_zero
  refine ⟨St.assemble Dfam c hc, fun x => ?_⟩
  rw [AndStep.assemble_load]
  set m := eventCount (ψ ∘ letter) x with hmdef
  set p := eventMass Tp.P Tp.valid x with hpdef
  set raw := rawCharge Tp.P Tp.vload x with hrawdef
  set K := potential A B Sm.H with hKdef
  have hp0 : Sm.p₀ ≤ p := Sm.valid_mass N hN x
  have hppos : 0 < p := hvalid x
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hraw0 : 0 ≤ raw := rawCharge_nonneg' Tp x
  have hrawle : raw ≤ Sm.C * Real.sqrt N * Sm.H m :=
    (Sm.load N hN x).trans (mul_le_mul_of_nonneg_left (Sm.h_le m)
      (mul_nonneg Sm.C_nonneg hsN))
  -- the preparation load
  have hpl : St.pload x ≤ raw / p := by
    unfold AndStep.pload
    change ∑ i, ∑ h, (if ctxPred letter φ s T x = true then u x else w x) i h *
      (if ctxPred letter φ s T x = true then u x else w x) i h ≤ raw / p
    split_ifs
    · exact hu x
    · exact hw x
  -- the label weights
  have hdot : ∀ o, dot (St.σ x o) (St.σ x o) =
      if Tp.valid o x = true then Tp.P.prob x o / p else 0 := fun o => hdiag o x
  have hdot0 : ∀ o, 0 ≤ dot (St.σ x o) (St.σ x o) := fun o =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hsum1 : ∑ o, dot (St.σ x o) (St.σ x o) = 1 := hnorm x
  -- a terminal label has no continuation
  have hterm : ∀ o g, Tp.kind o = .terminal g →
      ∑ j, St.weight c o j x ^ 2 * (Dfam o j).load x = 0 := by
    intro o g hk
    refine Finset.sum_eq_zero fun j _ => ?_
    have : St.weight c o j x = 0 := by
      unfold AndStep.weight
      have hj : j ∉ St.kids o := by
        change j ∉ labelKids (Tp.kind o)
        rw [hk]
        simp [labelKids]
      simp [hj]
    simp [this]
  -- a valid pivot continues at most at its child counts
  have hpiv : ∀ o e q, Tp.kind o = .pivot e q → Tp.valid o x = true →
      Minimal (ψ ∘ letter) x e.1 e.2 ∧
      ∑ j, St.weight c o j x ^ 2 * (Dfam o j).load x ≤ Real.sqrt N * K
        (max (eventRank (ψ ∘ letter) x e.1 - 1) (m - eventRank (ψ ∘ letter) x e.1)) := by
    intro o e q hk hv
    have hs := Tp.sound o x hv
    rw [hk] at hs
    refine ⟨hs.1, ?_⟩
    exact cont_pivot Sm φ hN hA hB hH0 Dch hDch s T St o (Tp.kind o) rfl (fun j => rfl) Dfam
      (fun j => rfl) c (fun j => rfl) hk x hs.1
  have hKnn : ∀ n, 0 ≤ K n := potential_nonneg hA hB hH0
  have hmono : Monotone K := potential_mono hB hH0
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · -- no event: every valid label is a terminal, paid by `A` through the valid mass
    have hzsum : ∑ o, dot (St.σ x o) (St.σ x o) *
        ∑ j, St.weight c o j x ^ 2 * (Dfam o j).load x = 0 := by
      refine Finset.sum_eq_zero fun o _ => ?_
      by_cases hv : Tp.valid o x = true
      · cases hk : Tp.kind o with
        | terminal g => rw [hterm o g hk, mul_zero]
        | pivot e q =>
          have hs := Tp.sound o x hv
          rw [hk] at hs
          have := eventCount_pos hs.1 (by have := e.2.isLt; omega)
          omega
      · rw [hdot o, ite_eq_right hv, zero_mul]
    rw [hzsum, add_zero, hm0, hKdef, potential_zero]
    calc St.pload x ≤ raw / p := hpl
      _ ≤ raw / Sm.p₀ := div_le_div_of_nonneg_left hraw0 Sm.p₀_pos hp0
      _ ≤ Sm.C * Real.sqrt N * Sm.H 0 / Sm.p₀ := by
          rw [hm0] at hrawle
          exact div_le_div_of_nonneg_right hrawle Sm.p₀_pos.le
      _ ≤ Real.sqrt N * A := by
          rw [div_le_iff₀ Sm.p₀_pos]
          have := mul_le_mul_of_nonneg_left hApay hsN
          nlinarith
  · -- at least one event: the useful labels pay the raw load
    set X := Real.sqrt N * B * Sm.saving * Sm.H m with hX
    have hlab : ∀ o, dot (St.σ x o) (St.σ x o) *
        ∑ j, St.weight c o j x ^ 2 * (Dfam o j).load x ≤
        dot (St.σ x o) (St.σ x o) * (Real.sqrt N * K m) -
          (if Sm.useful hN o x = true then dot (St.σ x o) (St.σ x o) * X else 0) := by
      intro o
      by_cases hv : Tp.valid o x = true
      · cases hk : Tp.kind o with
        | terminal g =>
          have hnu : Sm.useful hN o x = false := by
            unfold TransferSampler.useful TransferPrep.central TransferPrep.pivotValid
            rw [hk]
            simp
          rw [hterm o g hk, hnu]
          simp only [mul_zero, Bool.false_eq_true, ↓reduceIte, sub_zero]
          exact mul_nonneg (hdot0 o) (mul_nonneg hsN (hKnn m))
        | pivot e q =>
          obtain ⟨hmin, hcont⟩ := hpiv o e q hk hv
          by_cases hu : Sm.useful hN o x = true
          · rw [ite_eq_left hu, ← mul_sub]
            refine mul_le_mul_of_nonneg_left (hcont.trans ?_) (hdot0 o)
            have := saving_le Sm hN (A := A) hB hH0 o x hk hmin hu
            have := mul_le_mul_of_nonneg_left this hsN
            rw [hX]
            nlinarith
          · rw [ite_eq_right hu, sub_zero]
            refine mul_le_mul_of_nonneg_left (hcont.trans ?_) (hdot0 o)
            refine mul_le_mul_of_nonneg_left (hmono ?_) hsN
            have := eventRank_le (zl := ψ ∘ letter) x e.1
            omega
      · rw [hdot o, ite_eq_right hv]
        simp
    have huseful : ∑ o, (if Sm.useful hN o x = true then dot (St.σ x o) (St.σ x o) * X else 0)
        = X * (eventMass Tp.P (Sm.useful hN) x / p) := by
      rw [eventMass, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      by_cases hu : Sm.useful hN o x = true
      · have hv : Tp.valid o x = true := Sm.useful_valid hN o x hu
        rw [ite_eq_left hu, ite_eq_left hu, hdot o, ite_eq_left hv]
        ring
      · rw [ite_eq_right hu, ite_eq_right hu]
        simp
    have hg := Sm.useful_mass hN x hmpos
    have hsumle := Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) => hlab o
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul, huseful] at hsumle
    have hpay : raw ≤ X * eventMass Tp.P (Sm.useful hN) x := by
      have h1 : Sm.C * Real.sqrt N * Sm.H m ≤ B * Sm.saving * Sm.g₀ * Real.sqrt N * Sm.H m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBpay hsN) (hH0 m)
      have h2 : B * Sm.saving * Sm.g₀ * Real.sqrt N * Sm.H m ≤
          X * eventMass Tp.P (Sm.useful hN) x := by
        rw [hX]
        have hBs : 0 ≤ B * Sm.saving * Real.sqrt N * Sm.H m :=
          mul_nonneg (mul_nonneg (mul_nonneg hB Sm.saving_pos.le) hsN) (hH0 m)
        nlinarith
      linarith
    have hdiv : raw / p ≤ X * (eventMass Tp.P (Sm.useful hN) x / p) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hpay hppos.le
    linarith

/-! ### The proposition -/

/-- **Transfer through a rank-one ideal action** (`jt:transfer`): every `F_{s,T}` has exact duals
of load `A √N`, with one constant `A` for all states `s`, target sets `T` and host lengths `N`. -/
theorem transfer_hasDual (Sm : TransferSampler letter ψ) (φ : M →* PT Q)
    (hrank : ∀ g, ψ g = 0 → ∀ t t' v v', φ g t = some v → φ g t' = some v' → v = v') :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N : ℕ) (s : Q) (T : Finset Q),
      HasDual (ctxPred letter φ s T (n := N)) (A * Real.sqrt N) := by
  have hH0 : ∀ j, 0 ≤ Sm.H j := nonneg_of_antitone_summable Sm.H_antitone Sm.H_summable
  set A := Sm.C * Sm.H 0 / Sm.p₀ with hAdef
  set B := Sm.C / (Sm.saving * Sm.g₀) with hBdef
  have hsg : 0 < Sm.saving * Sm.g₀ := mul_pos Sm.saving_pos Sm.g₀_pos
  have hA : 0 ≤ A := div_nonneg (mul_nonneg Sm.C_nonneg (hH0 0)) Sm.p₀_pos.le
  have hB : 0 ≤ B := div_nonneg Sm.C_nonneg hsg.le
  have hApay : Sm.C * Sm.H 0 ≤ A * Sm.p₀ := by
    rw [hAdef, div_mul_cancel₀ _ Sm.p₀_pos.ne']
  have hBpay : Sm.C ≤ B * Sm.saving * Sm.g₀ := by
    rw [hBdef, mul_assoc, div_mul_cancel₀ _ hsg.ne']
  have key : ∀ N (s : Q) (T : Finset Q), ∃ D : BoolDual (ctxPred letter φ s T (n := N)),
      ∀ x, D.load x ≤ Real.sqrt N * potential A B Sm.H (eventCount (ψ ∘ letter) x) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · intro s T
        exact ⟨BoolDual.const fun x y => by rw [Subsingleton.elim x y], fun x => by simp⟩
      · choose Dch hDch using ih
        exact step Sm φ hrank hN hA hB hH0 hApay hBpay Dch hDch
  refine ⟨A + B * ∑' j : ℕ, Sm.H (j + 1) / ((j : ℝ) + 2), ?_, fun N s T => ?_⟩
  · have := potential_le_top (A := A) hB hH0 Sm.H_summable 0
    have h0 := potential_nonneg hA hB hH0 0
    linarith
  · obtain ⟨D, hD⟩ := key N s T
    refine D.hasDual (mul_nonneg (by
      have := potential_le_top (A := A) hB hH0 Sm.H_summable 0
      have h0 := potential_nonneg hA hB hH0 0
      linarith) (Real.sqrt_nonneg _)) fun x => (hD x).trans ?_
    exact (mul_le_mul_of_nonneg_left (potential_le_top hB hH0 Sm.H_summable _)
      (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)

open Classical in
/-- Reading the partial transformation off the predicates `F_{s,{q}}`. -/
noncomputable def readAction (r : Q × Q → Bool) : PT Q :=
  fun s => if h : ∃ q, r (s, q) = true then some h.choose else none

theorem inCtx_singleton (f : PT Q) (s q : Q) : inCtx f s {q} = true ↔ f s = some q := by
  unfold inCtx
  cases f s <;> simp

/-- The predicates `F_{s,{q}}` determine the partial transformation. -/
theorem readAction_ctxPred (φ : M →* PT Q) {N : ℕ} (x : Fin N → S) :
    readAction (fun sq => ctxPred letter φ sq.1 {sq.2} x) = φ (wordProd letter x) := by
  funext t
  unfold readAction
  split_ifs with h
  · exact ((inCtx_singleton _ _ _).mp h.choose_spec).symm
  · cases hφ : φ (wordProd letter x) t with
    | none => rfl
    | some v => exact absurd ⟨v, (inCtx_singleton _ _ _).mpr hφ⟩ h

/-- **The complete partial transformation** (`jt:transfer`): `φ(x₁ ⋯ x_N)` has exact duals of load
`A √N`. -/
theorem transfer_action_hasDual (Sm : TransferSampler letter ψ) (φ : M →* PT Q)
    (hrank : ∀ g, ψ g = 0 → ∀ t t' v v', φ g t = some v → φ g t' = some v' → v = v') :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ,
      HasDual (fun x : Fin N → S => φ (wordProd letter x)) (A * Real.sqrt N) := by
  obtain ⟨A, hA, h⟩ := transfer_hasDual Sm φ hrank
  refine ⟨2 * (Fintype.card (Q × Q) * A), by positivity, fun N => ?_⟩
  have hc := HasDual.combine' (fun r : Q × Q → Bool => readAction r)
    (g := fun sq x => ctxPred letter φ sq.1 {sq.2} (n := N) x)
    (c := fun _ => A * Real.sqrt N) (fun _ => mul_nonneg hA (Real.sqrt_nonneg _))
    (fun sq => h N sq.1 {sq.2})
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hc
  refine (hc.ofEq fun x => readAction_ctxPred φ x).mono (le_of_eq ?_)
  ring

/-- The bounded-error algorithms of `jt:transfer`, as a verified predicate family. -/
theorem nonempty_transfer_predFamily (Sm : TransferSampler letter ψ) (φ : M →* PT Q)
    (hrank : ∀ g, ψ g = 0 → ∀ t t' v v', φ g t = some v → φ g t' = some v' → v = v')
    (s : Q) (T : Finset Q) :
    Nonempty (PredFamily fun n (x : Fin n → S) => ctxPred letter φ s T x) := by
  obtain ⟨A, hA, h⟩ := transfer_hasDual Sm φ hrank
  exact ⟨PredFamily.ofHasDual hA fun n => h n s T⟩

end MonoidProduct.Jones.Transfer
