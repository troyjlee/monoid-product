import MonoidProduct.Dyck.M2.PreparationAlphabet
import MonoidProduct.Dyck.M2.Algebra
import MonoidProduct.Infix.MarkedEnumeration

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Physical search and enumeration on public eligible coordinates

The public coordinate list, not the whole host length, pays for eligible
search. All returned coordinates are authenticated on every branch. Failure
is retained explicitly and is never interpreted as proof of emptiness.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

/-- Turn exactly the active source letters into search marks. -/
def activeCode (a : LazyLetter) : Fin 3 := if a = none then 0 else 2

/-- The marked word on a public list of eligible physical coordinates. -/
def activeWord {n k : ℕ} (e : Fin k → Fin n) (x : Fin n → LazyLetter) : Fin k → Fin 3 :=
  fun i => activeCode (x (e i))

/-- Number of active entries in the public eligible list. -/
def activeListCount {n k : ℕ} (e : Fin k → Fin n) (x : Fin n → LazyLetter) : ℕ :=
  twoCount (activeWord e x)

@[simp] theorem activeCode_mark (a : LazyLetter) : activeCode a = 2 ↔ a ≠ none := by
  simp only [activeCode]
  split_ifs <;> simp_all

/-- One verified marked search over the public eligible list, physically
simulated with constant overhead. Exclusions are local list coordinates. -/
noncomputable def eligibleStep {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (E : Finset (Fin k)) : Preparation (Fin n) LazyLetter (Option (Fin k)) :=
  (mapPreparationAlphabet (MarkedEnumeration.step hk E) (fun _ => activeCode)).pullback e

/-- Exact law of the physically simulated eligible search. -/
theorem eligibleStep_prob {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (E : Finset (Fin k)) (x : Fin n → LazyLetter) (o : Option (Fin k)) :
    (eligibleStep hk e E).prob x o = (MarkedEnumeration.step hk E).prob (activeWord e x) o := rfl

/-- All returned entries really are active and not previously excluded, even
on runs where subsequent quantum routines err. -/
theorem eligibleStep_verified {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (E : Finset (Fin k)) (x : Fin n → LazyLetter) (i : Fin k)
    (hp : (eligibleStep hk e E).prob x (some i) ≠ 0) : x (e i) ≠ none ∧ i ∉ E := by
  obtain ⟨hi, hE⟩ := MarkedEnumeration.step_verified hk E (activeWord e x) i hp
  exact ⟨(activeCode_mark _).mp hi, hE⟩

/-- Conditional successful output is exactly uniform among remaining active
eligible positions; this is an identity, not an approximate sampling claim. -/
theorem eligibleStep_uniform {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (E : Finset (Fin k)) (x : Fin n → LazyLetter) (i : Fin k)
    (hi : x (e i) ≠ none) (hnew : i ∉ E) :
    (MarkedEnumeration.remaining (activeWord e x) E : ℝ) *
      (eligibleStep hk e E).prob x (some i) = 1 - (eligibleStep hk e E).prob x none :=
  MarkedEnumeration.step_uniform hk E _ i ((activeCode_mark _).mpr hi) hnew

/-- Search pays the eligible-list length and remaining active count, rather
than the physical span of the host. -/
theorem eligibleStep_cost {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (E : Finset (Fin k)) (x : Fin n → LazyLetter) (r : ℕ)
    (hr : r ≤ MarkedEnumeration.remaining (activeWord e x) E) :
    (eligibleStep hk e E).cost x ≤ 8192 * Real.sqrt ((k : ℝ) / ((r : ℝ) + 1)) := by
  change 2 * (MarkedEnumeration.step hk E).cost (activeWord e x) ≤ _
  have h := MarkedEnumeration.step_cost_le hk E (activeWord e x) r hr
  linarith

/-- At most `M` searches, with early stopping on a no-return outcome. The
Boolean flag records an actual failed search, not a certificate of completion. -/
noncomputable def eligibleCollect {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (M : ℕ) : Preparation (Fin n) LazyLetter (Finset (Fin k) × Bool) :=
  (mapPreparationAlphabet (MarkedEnumeration.collect hk M ∅) (fun _ => activeCode)).pullback e

/-- The complete enumeration law is exactly inherited from marked search. -/
theorem eligibleCollect_prob {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (M : ℕ) (x : Fin n → LazyLetter) (o : Finset (Fin k) × Bool) :
    (eligibleCollect hk e M).prob x o =
      (MarkedEnumeration.collect hk M ∅).prob (activeWord e x) o := rfl

/-- Every accumulated entry is genuine, and a nonfailed full run has collected
exactly the public round cap in distinct eligible-list coordinates. -/
theorem eligibleCollect_support {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (M : ℕ) (x : Fin n → LazyLetter) (F : Finset (Fin k)) (b : Bool)
    (hp : (eligibleCollect hk e M).prob x (F, b) ≠ 0) :
    (∀ i ∈ F, x (e i) ≠ none) ∧ F.card ≤ M ∧ (b = false → F.card = M) := by
  obtain ⟨hv, hc, hf⟩ := MarkedEnumeration.collect_empty_support hk M (activeWord e x) F b hp
  exact ⟨fun i hi => (activeCode_mark _).mp (hv i hi), hc, hf⟩

/-- Uniform expected-cost cap, including low-count and mistaken early exits. -/
theorem eligibleCollect_cost_coarse {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (M : ℕ) (x : Fin n → LazyLetter) :
    (eligibleCollect hk e M).cost x ≤ 8192 * M * Real.sqrt k := by
  change 2 * (MarkedEnumeration.collect hk M ∅).cost (activeWord e x) ≤ _
  have h := MarkedEnumeration.collect_cost_le_coarse hk M ∅ (activeWord e x)
  linarith

/-- High-count expected work benefits from the still-unseen eligible marks. -/
theorem eligibleCollect_cost_high {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (M : ℕ) (x : Fin n → LazyLetter) (hM : M ≤ activeListCount e x) :
    (eligibleCollect hk e M).cost x ≤
      8192 * M * Real.sqrt ((k : ℝ) / ((activeListCount e x - M : ℕ) + 1 : ℝ)) := by
  change 2 * (MarkedEnumeration.collect hk M ∅).cost (activeWord e x) ≤ _
  have h := MarkedEnumeration.collect_empty_cost_le hk M (activeWord e x) hM
  dsimp [activeListCount]
  linarith

/-- The expensive low branch has an explicit inverse-quadratic probability
on high-count inputs; no false emptiness assertion is made. -/
theorem eligibleCollect_low_probability {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (M : ℕ) (x : Fin n → LazyLetter) (hpos : 0 < M) (hM : 2 * M ≤ activeListCount e x) :
    (∑ F, (eligibleCollect hk e M).prob x (F, true)) ≤
      (M : ℝ) / (6561 * ((activeListCount e x : ℝ) / 2 + 1) ^ 2) :=
  MarkedEnumeration.collect_high_failure_le hk M (activeWord e x) hpos hM

/-- Fewer than `M` actual eligible-active coordinates prohibit the high branch,
even when individual searches have errored. -/
theorem eligibleCollect_no_full {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (M : ℕ) (x : Fin n → LazyLetter) (hM : activeListCount e x < M) (F : Finset (Fin k)) :
    (eligibleCollect hk e M).prob x (F, false) = 0 :=
  MarkedEnumeration.collect_empty_no_full_of_few hk M (activeWord e x) hM F

end MonoidProduct.M2
