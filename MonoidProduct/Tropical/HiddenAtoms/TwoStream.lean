import MonoidProduct.Tropical.HiddenAtoms.Stretch
import MonoidProduct.Tropical.HiddenAtoms.Cip.Unit

set_option linter.style.header false

/-!
# Two ordered streams on hidden atoms

`hid:twostream` of `square-root-products-and-optimization.tex`: for two fields
`u, v : ℕ × ℕ × P → Trop` of the located atoms (a missing field is `⊥ = -∞`) and a
threshold `τ : Trop`, the predicate `max_{s < s'} (u(s) + v(s')) > τ` over ordered
pairs of distinct atoms has clean cost `O(c √L)` with only the containing-atom
locator of coefficient `c`.

## Route (the manuscript's)

Every atom `[s, t)` is stretched to mass `2 (t - s)` and split into two atoms of the
original mass, in the order `B(v), R(τ - u)` (`Partition.stretch`: the left half is
blue, the right half is red).  A missing field gives the idle record.  A colored
inversion of the stretched records, a red half strictly before a blue half of larger
value, is exactly a pair of atoms `s < s'` with `τ - u(s) < v(s')`; the blue-before-red
order inside an atom rules out using both fields of one atom (`pred_iff_inv`).  For
`τ = -∞` the records are `B(1)` for a finite `v` and `R(0)` for a finite `u`, so a
colored inversion is a finite ordered pair (`pred_bot_iff`).  Finite thresholds may be
negative (`pred_coe_iff`).

The stretched locator is the original locator at `p / 2` (`HasLocator.stretch`), with
the same coefficient: each half is charged the original mass.  Hidden colored inversion
(`Cip.hasProfile_cip`) on the stretched partition, of host mass `2L`, gives
`hasProfile_twoStream` (cost `cipConst c √(2L)`) and the native cap
`qQueryOn_twoStream_le`.  Inside that recursion the whole-atom subhosts of the stretched
partition keep the stretched locator and the original source map
(`HasLocator.restrict`), also when a child endpoint separates the two halves of one
original atom; the query support of such a call may then lie outside the child, and it is
still charged the mass of the half.

On ordinary arrays (unit atoms, `unitPartition`), `unit_twoStream_qQuery_le` decides
`∃ i < j, τ < fu (x i) + fv (x j)` for fields of a finite alphabet, for every
`τ : Trop`, with `O(√n)` queries (`unit_pred_iff`).
-/

namespace MonoidProduct.HiddenAtoms.TwoStream

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.Tropical.ExactHistory
open MonoidProduct.ColoredInversion (CRecord)
open MonoidProduct.HiddenAtoms.NeighborOr (subStarts)

/-! ## The records -/

/-- The red record of a left field `a` for the threshold `τ`: `R(τ - a)` for finite `τ`
and `a`, `R(0)` for `τ = -∞` and finite `a`, idle for a missing field. -/
def redRec : Trop → Trop → CRecord ℝ
  | _, none => .idle
  | none, some _ => .red 0
  | some t, some a => .red (t - a)

/-- The blue record of a right field `b` for the threshold `τ`: `B(b)` for finite `τ`
and `b`, `B(1)` for `τ = -∞` and finite `b`, idle for a missing field. -/
def blueRec : Trop → Trop → CRecord ℝ
  | _, none => .idle
  | none, some _ => .blue 1
  | some _, some b => .blue b

theorem redRec_ne_blue (τ a : Trop) (β : ℝ) : redRec τ a ≠ .blue β := by
  cases τ <;> cases a <;> simp [redRec]

theorem blueRec_ne_red (τ b : Trop) (α : ℝ) : blueRec τ b ≠ .red α := by
  cases τ <;> cases b <;> simp [blueRec]

/-- **The threshold encoding**: a red record of `a` below a blue record of `b` is
exactly `τ < a + b` in `Trop`. -/
theorem red_lt_blue_iff (τ a b : Trop) :
    (∃ α β : ℝ, redRec τ a = .red α ∧ blueRec τ b = .blue β ∧ α < β) ↔ τ < a + b := by
  cases a using WithBot.recBotCoe with
  | bot => cases τ using WithBot.recBotCoe <;> simp [redRec]
  | coe a =>
    cases b using WithBot.recBotCoe with
    | bot => cases τ using WithBot.recBotCoe <;> simp [blueRec]
    | coe b =>
      cases τ using WithBot.recBotCoe with
      | bot =>
        simp only [← WithBot.coe_add, WithBot.bot_lt_coe, iff_true]
        exact ⟨0, 1, rfl, rfl, one_pos⟩
      | coe t =>
        rw [← WithBot.coe_add, WithBot.coe_lt_coe]
        constructor
        · rintro ⟨α, β, hα, hβ, h⟩
          change CRecord.red (t - a) = _ at hα
          change CRecord.blue b = _ at hβ
          cases hα
          cases hβ
          linarith
        · intro h
          exact ⟨t - a, b, rfl, rfl, by linarith⟩

/-! ## The target -/

variable {X P : Type} (A : Partition X P) (u v : ℕ × ℕ × P → Trop) (τ : Trop)

/-- **Two ordered streams**: an atom `s` strictly before an atom `s'` with
`τ < u(s) + v(s')` in `Trop`. -/
def Pred (x : X) : Prop :=
  ∃ s ∈ A.starts x, ∃ s' ∈ A.starts x, s < s' ∧ τ < u (A.locate x s) + v (A.locate x s')

open Classical in
/-- **The two-stream target** on the whole host. -/
noncomputable def twoStream (x : X) : Bool := decide (Pred A u v τ x)

/-- The record of a stretched atom: the blue record of the right field on a left half,
the red record of the left field on a right half. -/
def trec (w : ℕ × ℕ × ((ℕ × ℕ × P) × Bool)) : CRecord ℝ :=
  bif w.2.2.2 then redRec τ (u w.2.2.1) else blueRec τ (v w.2.2.1)

variable {A u v τ} {x : X}

/-- Finite thresholds, negative ones included. -/
theorem pred_coe_iff (t : ℝ) :
    Pred A u v (t : Trop) x ↔ ∃ s ∈ A.starts x, ∃ s' ∈ A.starts x, s < s' ∧
      ∃ a b : ℝ, u (A.locate x s) = a ∧ v (A.locate x s') = b ∧ t < a + b := by
  unfold Pred
  refine exists_congr fun s => and_congr_right fun _ => exists_congr fun s' =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  cases u (A.locate x s) using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    cases v (A.locate x s') using WithBot.recBotCoe with
    | bot => simp
    | coe b => simp [← WithBot.coe_add]

/-- **Finite-path existence**: for `τ = -∞` the target asks for an ordered pair with
both fields finite. -/
theorem pred_bot_iff :
    Pred A u v ⊥ x ↔ ∃ s ∈ A.starts x, ∃ s' ∈ A.starts x, s < s' ∧
      u (A.locate x s) ≠ ⊥ ∧ v (A.locate x s') ≠ ⊥ := by
  unfold Pred
  refine exists_congr fun s => and_congr_right fun _ => exists_congr fun s' =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  cases u (A.locate x s) using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    cases v (A.locate x s') using WithBot.recBotCoe with
    | bot => simp
    | coe b => simp [← WithBot.coe_add]

/-- The atoms of a whole host. -/
theorem mem_subStarts_host {Q : Type} {B : Partition X Q} {s : ℕ} :
    s ∈ subStarts B x (B.lo, B.hi) ↔ s ∈ B.starts x := by
  simp only [subStarts, mem_filter, and_iff_left_iff_imp]
  intro hs
  exact ⟨lo_le_of_mem (mem_starts.1 hs).1, (mem_starts.1 hs).2⟩

/-- **Two streams are a colored inversion of the stretched records.** -/
theorem pred_iff_inv :
    Pred A u v τ x ↔ Cip.Inv A.stretch (trec u v τ) x A.stretch.lo A.stretch.hi := by
  unfold Pred Cip.Inv
  constructor
  · rintro ⟨s, hs, s', hs', hss', hlt⟩
    obtain ⟨α, β, hα, hβ, hαβ⟩ := (red_lt_blue_iff τ _ _).2 hlt
    refine ⟨s + A.stop x s, mem_subStarts_host.2 (mem_stretch_starts.2 ⟨s, hs, Or.inr rfl⟩),
      2 * s', mem_subStarts_host.2 (mem_stretch_starts.2 ⟨s', hs', Or.inl rfl⟩),
      (stretch_right_lt_left hs hs').2 hss', α, β, ?_, ?_, hαβ⟩
    · rw [stretch_locate_right hs]
      exact hα
    · rw [stretch_locate_left hs']
      exact hβ
  · rintro ⟨q, hq, q', hq', hqq', α, β, hα, hβ, hαβ⟩
    obtain ⟨s, hs, rfl | rfl⟩ := mem_stretch_starts.1 (mem_subStarts_host.1 hq)
    · rw [stretch_locate_left hs] at hα
      exact absurd hα (blueRec_ne_red _ _ _)
    obtain ⟨s', hs', rfl | rfl⟩ := mem_stretch_starts.1 (mem_subStarts_host.1 hq')
    · rw [stretch_locate_right hs] at hα
      rw [stretch_locate_left hs'] at hβ
      exact ⟨s, hs, s', hs', (stretch_right_lt_left hs hs').1 hqq',
        (red_lt_blue_iff τ _ _).1 ⟨α, β, hα, hβ, hαβ⟩⟩
    · rw [stretch_locate_right hs'] at hβ
      exact absurd hβ (redRec_ne_blue _ _ _)

variable (A u v τ) in
/-- **The two-stream target is hidden colored inversion on the stretched partition.** -/
theorem twoStream_eq_cip (x : X) :
    twoStream A u v τ x = Cip.cip A.stretch (trec u v τ) (A.stretch.lo, A.stretch.hi) x := by
  refine Bool.eq_iff_iff.2 ?_
  simp only [twoStream, Cip.cip, decide_eq_true_eq]
  exact pred_iff_inv

/-! ## The bounds -/

/-- **Two ordered streams** (`hid:twostream`): with a locator of coefficient `c`, the
two-stream target has clean cost `cipConst c √(2L)` at every input, `L = hi - lo`, for
all fields and every threshold `τ : Trop`. -/
theorem hasProfile_twoStream {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I]
    [DecidableEq S] {A : Partition X P} {read : X → I → S} {c : ℝ}
    (hloc : A.HasLocator read c) (hc : 0 ≤ c) (u v : ℕ × ℕ × P → Trop) (τ : Trop) :
    HasProfile read (twoStream A u v τ)
      (fun _ => Cip.cipConst * c * Real.sqrt (2 * ((A.hi - A.lo : ℕ) : ℝ))) := by
  have h := Cip.hasProfile_cip hloc.stretch hc (trec u v τ)
  have hf : (fun x => Cip.cip A.stretch (trec u v τ) (A.stretch.lo, A.stretch.hi) x) =
      twoStream A u v τ := funext fun x => (twoStream_eq_cip A u v τ x).symm
  rw [hf, stretch_hi_sub_lo, Nat.cast_mul, Nat.cast_two] at h
  exact h

/-- **A bounded-error algorithm with a literal query cap** for two ordered streams. -/
theorem qQueryOn_twoStream_le {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I]
    [DecidableEq I] [Fintype S] [DecidableEq S] {A : Partition X P} {read : X → I → S} {c : ℝ}
    (hloc : A.HasLocator read c) (hc : 0 ≤ c) (u v : ℕ × ℕ × P → Trop) (τ : Trop) :
    (QuantumQueryComplexity.qQueryOn read (twoStream A u v τ) (1 / 3) : ℝ) ≤
      8192 * (1 + Cip.cipConst * c * Real.sqrt (2 * ((A.hi - A.lo : ℕ) : ℝ))) := by
  have h := Cip.qQueryOn_cip_le hloc.stretch hc (trec u v τ)
  have hf : (fun x => Cip.cip A.stretch (trec u v τ) (A.stretch.lo, A.stretch.hi) x) =
      twoStream A u v τ := funext fun x => (twoStream_eq_cip A u v τ x).symm
  rw [hf, stretch_hi_sub_lo, Nat.cast_mul, Nat.cast_two] at h
  exact h

/-! ## Unit atoms -/

section Unit

variable {V : Type} {n : ℕ}

/-- **Two ordered streams on an ordinary array** of records of the alphabet `V`, with
fields `fu, fv : V → Trop`. -/
def UnitPred (fu fv : V → Trop) (τ : Trop) (x : Fin n → V) : Prop :=
  ∃ i j : Fin n, i < j ∧ τ < fu (x i) + fv (x j)

open Classical in
/-- The two-stream target of an ordinary array. -/
noncomputable def unitTwoStream (fu fv : V → Trop) (τ : Trop) (x : Fin n → V) : Bool :=
  decide (UnitPred fu fv τ x)

/-- The unit partition of an ordinary array (every position an atom of mass one, payload
`some` of its record). -/
abbrev unitArr (V : Type) (n : ℕ) : Partition (Fin n → V) (Option V) :=
  unitPartition (id : (Fin n → V) → Fin n → V) some

/-- **Unit atoms**: two streams over the unit partition are two streams of the array. -/
theorem unit_pred_iff (fu fv : V → Trop) (τ : Trop) (x : Fin n → V) :
    Pred (unitArr V n) (fun w => w.2.2.elim ⊥ fu) (fun w => w.2.2.elim ⊥ fv) τ x ↔
      UnitPred fu fv τ x := by
  have hst {s : ℕ} : s ∈ (unitArr V n).starts x ↔ s < n := by
    rw [mem_starts, unit_mem_bd]
    change s ≤ n ∧ s < n ↔ s < n
    omega
  unfold Pred UnitPred
  constructor
  · rintro ⟨s, hs, s', hs', hss', h⟩
    rw [unit_locate (hst.1 hs), unit_locate (hst.1 hs')] at h
    exact ⟨⟨s, hst.1 hs⟩, ⟨s', hst.1 hs'⟩, hss', h⟩
  · rintro ⟨i, j, hij, h⟩
    refine ⟨i, hst.2 i.isLt, j, hst.2 j.isLt, hij, ?_⟩
    rw [unit_locate i.isLt, unit_locate j.isLt]
    exact h

/-- **Two ordered streams on an ordinary array** with `O(√n)` queries, for a finite
alphabet, any fields and every threshold `τ : Trop`; the constant does not depend on the
alphabet. -/
theorem unit_twoStream_qQuery_le [Fintype V] [DecidableEq V] (fu fv : V → Trop) (τ : Trop)
    (n : ℕ) :
    (QuantumQueryComplexity.qQuery (unitTwoStream (n := n) fu fv τ) (1 / 3) : ℝ) ≤
      8192 * (1 + Cip.cipConst * 2 * Real.sqrt (2 * n)) := by
  have h := qQueryOn_twoStream_le (unit_hasLocator (read := (id : (Fin n → V) → Fin n → V))
    (φ := some)) (by norm_num) (fun w => w.2.2.elim ⊥ fu) (fun w => w.2.2.elim ⊥ fv) τ
  have hf : twoStream (unitArr V n) (fun w => w.2.2.elim ⊥ fu) (fun w => w.2.2.elim ⊥ fv) τ =
      unitTwoStream fu fv τ := by
    funext x
    refine Bool.eq_iff_iff.2 ?_
    simp only [twoStream, unitTwoStream, decide_eq_true_eq]
    exact unit_pred_iff fu fv τ x
  rw [hf] at h
  change _ ≤ 8192 * (1 + Cip.cipConst * 2 * Real.sqrt (2 * ((n - 0 : ℕ) : ℝ))) at h
  rwa [Nat.sub_zero] at h

end Unit

end MonoidProduct.HiddenAtoms.TwoStream
