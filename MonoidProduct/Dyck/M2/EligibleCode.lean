import MonoidProduct.Dyck.M2.EligibleGeometry
import MonoidProduct.Infix.Defs

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# A blocker-preserving code for eligible equal-sign resets

Each active physical letter contributes `[left, 1, right]`. The left label is
`2` exactly for the requested sign; the right label is `2` exactly when the
sign agrees and this physical position is eligible. Idle letters contribute
`[0,0,0]`. A clean witness therefore joins the right label of an eligible
letter to the left label of its physical active successor. The central `1`
prevents a letter from witnessing against itself and retains every blocker.
-/

namespace MonoidProduct.M2

/-- The three-slot code at one physical letter. -/
def eligibleBlock (e : Bool) (b : Bool) (a : LazyLetter) (slot : Fin 3) : Fin 3 :=
  match a with
  | none => 0
  | some c =>
    if slot = 0 then (if c = b then 2 else 1)
    else if slot = 1 then 1
    else if e = true ∧ c = b then 2 else 1

/-- The code at a natural virtual coordinate. -/
def eligibleCodeAt (S : Finset ℕ) (b : Bool) (x : ℕ → LazyLetter) (q : ℕ) : Fin 3 :=
  eligibleBlock (decide (q / 3 ∈ S)) b (x (q / 3))
    ⟨q % 3, Nat.mod_lt _ (by omega)⟩

/-- The finite virtual oracle, with three queries slots per physical coordinate. -/
def eligibleWord (n : ℕ) (S : Finset ℕ) (b : Bool) (x : ℕ → LazyLetter) : Infix.Word (3 * n) :=
  fun q => eligibleCodeAt S b x q.val

/-- Natural-coordinate version of a clean witness. -/
def NatClean (z : ℕ → Fin 3) (l r : ℕ) : Prop :=
  l < r ∧ z l = 2 ∧ z r = 2 ∧ ∀ q, l < q → q < r → z q = 0

@[simp] theorem eligibleCodeAt_slot (S : Finset ℕ) (b : Bool) (x : ℕ → LazyLetter)
    (i : ℕ) (s : Fin 3) :
    eligibleCodeAt S b x (3 * i + s.val) = eligibleBlock (decide (i ∈ S)) b (x i) s := by
  simp only [eligibleCodeAt]
  have hi : (3 * i + s.val) / 3 = i := by have := s.isLt; omega
  have hs : (⟨(3 * i + s.val) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = s := by
    apply Fin.ext
    change (3 * i + s.val) % 3 = s.val
    have := s.isLt
    omega
  rw [hi, hs]

/-- All three virtual slots vanish precisely for an idle physical letter. -/
theorem eligibleBlock_middle (e b : Bool) (a : LazyLetter) :
    eligibleBlock e b a 1 = if a = none then 0 else 1 := by
  cases a <;> simp [eligibleBlock]

/-- A `2` has the desired sign and lies at a boundary slot. -/
theorem eligibleCodeAt_two {S : Finset ℕ} {b : Bool} {x : ℕ → LazyLetter} {q : ℕ}
    (hq : eligibleCodeAt S b x q = 2) :
    x (q / 3) = some b ∧ (q % 3 = 0 ∨ q % 3 = 2 ∧ q / 3 ∈ S) := by
  have hm : q % 3 < 3 := Nat.mod_lt _ (by omega)
  unfold eligibleCodeAt eligibleBlock at hq
  split at hq
  · contradiction
  · rename_i c hc
    split_ifs at hq with h0 hsign h1 he
    · exact ⟨by simpa [hsign] using hc, Or.inl (Fin.mk.inj h0)⟩
    · contradiction
    · contradiction
    · exact ⟨by simpa [he.2] using hc,
        Or.inr ⟨by simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one] at h0 h1; omega,
          of_decide_eq_true he.1⟩⟩
    · contradiction

/-- A clean encoded witness has unique physical endpoints and retains the gap. -/
theorem eligibleCode_clean_iff (S : Finset ℕ) (b : Bool) (x : ℕ → LazyLetter) (l r : ℕ) :
    NatClean (eligibleCodeAt S b x) l r ↔
      ∃ i j : ℕ, l = 3 * i + 2 ∧ r = 3 * j ∧ i ∈ S ∧
        ConsecutiveActive x i j ∧ x i = some b ∧ x j = some b := by
  constructor
  · rintro ⟨hlr, hl, hr, hgap⟩
    obtain ⟨hxl, hml⟩ := eligibleCodeAt_two hl
    obtain ⟨hxr, hmr⟩ := eligibleCodeAt_two hr
    have hlmod : l % 3 = 2 := by
      rcases hml with h0 | h2
      · have hmid := hgap (3 * (l / 3) + 1) (by omega) (by omega)
        have hm := eligibleCodeAt_slot S b x (l / 3) 1
        simp only [Fin.val_one] at hm
        rw [hm, hxl] at hmid
        simp [eligibleBlock] at hmid
      · exact h2.1
    have hij : l / 3 < r / 3 := by omega
    have hrmod : r % 3 = 0 := by
      rcases hmr with h0 | h2
      · exact h0
      · have hmid := hgap (3 * (r / 3) + 1) (by omega) (by omega)
        have hm := eligibleCodeAt_slot S b x (r / 3) 1
        simp only [Fin.val_one] at hm
        rw [hm, hxr] at hmid
        simp [eligibleBlock] at hmid
    refine ⟨l / 3, r / 3, by omega, by omega, (hml.resolve_left (by omega)).2,
      ⟨hij, by simp [hxl], by simp [hxr], ?_⟩, hxl, hxr⟩
    intro t hit htj
    have hm := hgap (3 * t + 1) (by omega) (by omega)
    have he := eligibleCodeAt_slot S b x t 1
    simp only [Fin.val_one] at he
    rw [he, eligibleBlock_middle] at hm
    split_ifs at hm with ht
    · exact ht
    · contradiction
  · rintro ⟨i, j, rfl, rfl, hi, hij, hxi, hxj⟩
    refine ⟨by have := hij.1; omega, ?_, ?_, ?_⟩
    · have := eligibleCodeAt_slot S b x i 2
      simp only [Fin.val_two] at this
      rw [this, hxi]
      simp [eligibleBlock, hi]
    · have := eligibleCodeAt_slot S b x j 0
      simp only [Fin.val_zero, add_zero] at this
      rw [this, hxj]
      simp [eligibleBlock]
    · intro q hq1 hq2
      have hq : i < q / 3 ∧ q / 3 < j := by omega
      unfold eligibleCodeAt
      rw [hij.2.2.2 (q / 3) hq.1 hq.2]
      rfl

/-- Finite and natural clean witnesses agree on the virtual word. -/
theorem eligibleWord_witness_iff (n : ℕ) (S : Finset ℕ) (b : Bool) (x : ℕ → LazyLetter)
    (l r : Fin (3 * n)) :
    Infix.IsWitness (eligibleWord n S b x) l r ↔
      NatClean (eligibleCodeAt S b x) l.val r.val := by
  constructor
  · rintro ⟨hlr, hl, hr, hgap⟩
    refine ⟨hlr, hl, hr, fun q hq1 hq2 => ?_⟩
    exact hgap ⟨q, by have := r.isLt; omega⟩ hq1 hq2
  · rintro ⟨hlr, hl, hr, hgap⟩
    exact ⟨hlr, hl, hr, fun q hq1 hq2 => hgap q.val hq1 hq2⟩

/-- Exact signed-reset detection on the original physical prefix. -/
theorem eligibleWord_inf_iff (n : ℕ) (S : Finset ℕ) (b : Bool) (x : ℕ → LazyLetter) :
    Infix.inf (3 * n) (eligibleWord n S b x) = true ↔
      ∃ i j : ℕ, i ∈ S ∧ j < n ∧ ConsecutiveActive x i j ∧
        x i = some b ∧ x j = some b := by
  rw [Infix.inf_eq_true_iff]
  constructor
  · rintro ⟨l, r, hw⟩
    obtain ⟨i, j, hl, hr, hi, hij, hxi, hxj⟩ :=
      (eligibleCode_clean_iff S b x _ _).1 ((eligibleWord_witness_iff n S b x l r).1 hw)
    exact ⟨i, j, hi, by have := r.isLt; omega, hij, hxi, hxj⟩
  · rintro ⟨i, j, hi, hj, hij, hxi, hxj⟩
    refine ⟨⟨3 * i + 2, by have := hij.1; omega⟩, ⟨3 * j, by omega⟩, ?_⟩
    rw [eligibleWord_witness_iff]
    exact (eligibleCode_clean_iff S b x _ _).2 ⟨i, j, rfl, rfl, hi, hij, hxi, hxj⟩

end MonoidProduct.M2
