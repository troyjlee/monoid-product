import MonoidProduct.Dyck.Sharp.Tensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Substitution of weighted sign blocks

Replacing each sign by an independent block preserves overlaps and
multiplies one-sign energy by the energy of the two block families.
The extra deviation of a prefix is bounded by the deviation of the
single block containing its endpoint.
-/

namespace MonoidProduct.DyckSharp

noncomputable section

variable {m n p q r d : ℕ}

/-! ## Single signs and disjoint supports -/

private def sign (s : Bool) : Word 1 := fun _ => s

private def basis (s : Bool) : Vec 1 := fun x => if x = sign s then 1 else 0

private theorem total_sign (s : Bool) : totalBalance (sign s) = parenStep s := by
  simp [totalBalance, prefixBalance, stepAt, sign]

private theorem sign_good (s : Bool) : Good 0 s (sign s) := by
  refine ⟨total_sign s, fun t => ?_⟩
  rcases t with _ | t
  · rw [prefixBalance_zero]
    omega
  rw [prefixBalance_of_ge _ (by omega), total_sign]
  omega

private theorem basis_nonneg (s : Bool) : 0 ≤ basis s := by
  intro x
  change 0 ≤ if x = sign s then (1 : ℝ) else 0
  split <;> norm_num

private theorem basis_good (s : Bool) (x : Word 1) (hx : basis s x ≠ 0) : Good 0 s x := by
  by_cases he : x = sign s
  · exact he.symm ▸ sign_good s
  exact (hx (ite_eq_right he)).elim

private theorem basis_norm (s : Bool) : normSq (basis s) = 1 := by
  simp [normSq, basis, ite_pow]

private theorem basis_energy : energy (basis false) (basis true) = 1 := by
  have he : flip 0 (sign false) = sign true := by
    funext i
    rw [Subsingleton.elim i 0, flip_same]
    rfl
  simp only [energy, basis, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [Fin.sum_univ_one, he]
  simp

/-- A single unencoded sign gives the initial unit-energy block. -/
theorem branch_one : Branch 1 0 1 :=
  ⟨basis, basis_nonneg, basis_norm, basis_good, basis_energy.ge⟩

private theorem total_flip_ne (x : Word n) (i : Fin n) :
    totalBalance x ≠ totalBalance (flip i x) := by
  intro he
  have hz : ∑ j ∈ Finset.range n, (stepAt x j - stepAt (flip i x) j) = 0 := by
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he
  rw [Finset.sum_eq_single_of_mem i.val (Finset.mem_range.mpr i.isLt)] at hz
  · rw [stepAt_of_lt _ i.isLt, stepAt_of_lt _ i.isLt] at hz
    change parenStep (x i) - parenStep (flip i x i) = 0 at hz
    rw [flip_same] at hz
    cases hi : x i <;> simp [hi] at hz
  · intro j hj hj'
    have hjn := Finset.mem_range.mp hj
    rw [stepAt_of_lt _ hjn, stepAt_of_lt _ hjn, flip_ne (by
      intro h
      exact hj' (congrArg Fin.val h)), sub_self]

private theorem energy_within {a : Vec p} {s : Bool}
    (h : ∀ x, a x ≠ 0 → Good r s x) : energy a a = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : a x = 0
  · rw [hx, zero_mul]
  have hy : a (flip i x) = 0 := by
    by_contra hy
    exact total_flip_ne x i ((h x hx).1.trans (h _ hy).1.symm)
  rw [hy, mul_zero]

private theorem dot_across {a : Bool → Vec p} (h : ∀ s x, a s x ≠ 0 → Good r s x) :
    dot (a false) (a true) = 0 := by
  refine dot_zero fun x hx => ?_
  by_contra hy
  have ht := (h false x hx).1.symm.trans (h true x hy).1
  norm_num at ht

/-! ## Expansion at the last sign -/

private def attach (u : Bool → Vec n) (a : Bool → Vec p) : Vec (n + p) :=
  tensor (u false) (a false) + tensor (u true) (a true)

private theorem dot_attach {a : Bool → Vec p} (hn : ∀ s, normSq (a s) = 1)
    (hg : ∀ s x, a s x ≠ 0 → Good r s x) (u v : Bool → Vec n) :
    dot (attach u a) (attach v a) = dot (u false) (v false) + dot (u true) (v true) := by
  have hf := dot_across hg
  have ht := (dot_comm (a true) (a false)).trans hf
  simp only [attach, dot_add_left, dot_add_right, dot_tensor, dot_self, hf, ht,
    hn, mul_zero, mul_one, zero_add, add_zero]

private theorem energy_attach {a : Bool → Vec p} (hn : ∀ s, normSq (a s) = 1)
    (hg : ∀ s x, a s x ≠ 0 → Good r s x) (u v : Bool → Vec n) :
    energy (attach u a) (attach v a) =
      energy (u false) (v false) + energy (u true) (v true) +
        (dot (u false) (v true) + dot (u true) (v false)) * energy (a false) (a true) := by
  have hf := dot_across hg
  have ht := (dot_comm (a true) (a false)).trans hf
  have htf := energy_comm (a true) (a false)
  simp only [attach, energy_add_left, energy_add_right, energy_tensor, dot_self, hf, ht, hn,
    energy_within (hg false), energy_within (hg true), htf]
  ring

private def part (f : Vec (q + 1)) (s : Bool) : Vec q :=
  fun x => f (wordAppend x (sign s))

private theorem recover (f : Vec (q + 1)) : attach (part f) basis = f := by
  funext z
  obtain ⟨x, y, rfl⟩ := split_word z
  have h : y = sign (y 0) := funext fun i => congrArg y (Subsingleton.elim i 0)
  have hn : sign false ≠ sign true := fun e => Bool.noConfusion (congrFun e 0)
  rw [h]
  cases y 0 <;> simp [attach, part, basis, hn, Ne.symm hn]

private theorem dot_part (f g : Vec (q + 1)) : dot f g =
    dot (part f false) (part g false) + dot (part f true) (part g true) := by
  simpa only [recover] using dot_attach basis_norm basis_good (part f) (part g)

private theorem energy_part (f g : Vec (q + 1)) : energy f g =
    energy (part f false) (part g false) + energy (part f true) (part g true) +
      (dot (part f false) (part g true) + dot (part f true) (part g false)) := by
  simpa only [recover, basis_energy, mul_one] using
    energy_attach basis_norm basis_good (part f) (part g)

/-! ## Prefix heights after substitution -/

private def Fits (r : ℕ) (x : Word q) (z : Word n) : Prop :=
  totalBalance z = totalBalance x ∧ ∀ L U : ℤ, (∀ t, L ≤ prefixBalance x t ∧
    prefixBalance x t ≤ U) → ∀ t, L - r ≤ prefixBalance z t ∧ prefixBalance z t ≤ U + r

private theorem fits_step {x : Word q} {z : Word n} {s : Bool} {w : Word p}
    (hz : Fits r x z) (hw : Good r s w) :
    Fits r (wordAppend x (sign s)) (wordAppend z w) := by
  refine ⟨by rw [totalBalance_wordAppend, totalBalance_wordAppend, hz.1, hw.1, total_sign],
    fun L U h t => ?_⟩
  have hx : L ≤ totalBalance x ∧ totalBalance x ≤ U := by
    simpa only [totalBalance, prefixBalance_wordAppend_left x (sign s) le_rfl] using h q
  rcases le_or_gt t n with ht | ht
  · rw [prefixBalance_wordAppend_left _ _ ht]
    refine hz.2 L U (fun v => ?_) t
    rcases le_or_gt v q with hv | hv
    · rw [← prefixBalance_wordAppend_left x (sign s) hv]
      exact h v
    rw [prefixBalance_of_ge _ hv.le]
    exact hx
  · have hy : L ≤ totalBalance x + parenStep s ∧ totalBalance x + parenStep s ≤ U := by
      have e : L ≤ totalBalance (wordAppend x (sign s)) ∧
          totalBalance (wordAppend x (sign s)) ≤ U := h (q + 1)
      rwa [totalBalance_wordAppend, total_sign] at e
    rw [show t = n + (t - n) by omega, prefixBalance_wordAppend_right, hz.1]
    have := hw.2 (t - n)
    omega

private theorem good_of_fits {x : Word q} {z : Word n} {s : Bool}
    (hx : Good d s x) (hz : Fits r x z) : Good (r + d) s z := by
  refine ⟨hz.1.trans hx.1, fun t => ?_⟩
  have := hz.2 _ _ hx.2 t
  omega

/-! ## Substitution -/

private theorem expand {a : Bool → Vec p}
    (ha : ∀ s, 0 ≤ a s) (hn : ∀ s, normSq (a s) = 1)
    (hg : ∀ s x, a s x ≠ 0 → Good r s x) (q : ℕ) :
    ∃ L : Vec q → Vec (q * p),
      (∀ f, 0 ≤ f → 0 ≤ L f) ∧
      (∀ f g, dot (L f) (L g) = dot f g) ∧
      (∀ f g, energy (L f) (L g) = energy f g * energy (a false) (a true)) ∧
      ∀ f z, L f z ≠ 0 → ∃ x, f x ≠ 0 ∧ Fits r x z := by
  induction q with
  | zero =>
    rw [Nat.zero_mul]
    refine ⟨id, fun _ h => h, fun _ _ => rfl, ?_, ?_⟩
    · intro f g
      simp [energy]
    · intro f z hz
      refine ⟨z, hz, rfl, fun l u h t => ?_⟩
      have := h t
      omega
  | succ q ih =>
    obtain ⟨L, hL, hd, he, hs⟩ := ih
    rw [Nat.succ_mul]
    let u (f : Vec (q + 1)) (s : Bool) := L (part f s)
    refine ⟨fun f => attach (u f) a, ?_, ?_, ?_, ?_⟩
    · intro f hf
      have hu (s : Bool) : 0 ≤ u f s := hL _ (fun x => hf _)
      intro y
      exact add_nonneg (tensor_nonneg (hu false) (ha false) y)
        (tensor_nonneg (hu true) (ha true) y)
    · intro f g
      rw [dot_attach hn hg, dot_part f g]
      simp only [u, hd]
    · intro f g
      rw [energy_attach hn hg, energy_part f g]
      simp only [u, he, hd]
      ring
    · intro f y hy
      obtain ⟨z, w, rfl⟩ := split_word y
      simp only [attach, Pi.add_apply, tensor_apply] at hy
      have hm : ∃ s, u f s z ≠ 0 ∧ a s w ≠ 0 := by
        by_cases h : u f false z * a false w = 0
        · rw [h, zero_add] at hy
          exact ⟨true, mul_ne_zero_iff.mp hy⟩
        exact ⟨false, mul_ne_zero_iff.mp h⟩
      obtain ⟨s, huz, haw⟩ := hm
      obtain ⟨x, hx, hfit⟩ := hs (part f s) z huz
      exact ⟨wordAppend x (sign s), hx, fits_step hfit (hg s w haw)⟩

/-- Substitute a length-`p` sign family into every coordinate of a
length-`q` family. The prefix margins add and the energies multiply. -/
theorem compose {p q r d : ℕ} {A B : ℝ} (h : Branch p r A) (g : Branch q d B)
    (ha : 0 ≤ A) (hb : 0 ≤ B) : Branch (q * p) (r + d) (B * A) := by
  obtain ⟨a, hna, hua, hga, hea⟩ := h
  obtain ⟨b, hnb, hub, hgb, heb⟩ := g
  obtain ⟨L, hL, hd, he, hs⟩ := expand hna hua hga q
  refine ⟨fun s => L (b s), fun s => hL _ (hnb s), ?_, ?_, ?_⟩
  · intro s
    rw [← dot_self, hd, dot_self, hub]
  · intro s z hz
    obtain ⟨x, hx, hfit⟩ := hs (b s) z hz
    exact good_of_fits (hgb s x hx) hfit
  · rw [he]
    exact mul_le_mul heb hea ha (hb.trans heb)

/-- Iterating a 187-sign family gives the exponential-height witnesses. -/
theorem iterate_branch (base : Branch 187 4 (4 * Real.sqrt 187)) (l : ℕ) :
    Branch (187 ^ l) (4 * l) ((4 * Real.sqrt 187) ^ l) := by
  induction l with
  | zero => simpa using branch_one
  | succ l ih =>
    rw [pow_succ, Nat.mul_succ 4 l, add_comm (4 * l), pow_succ]
    exact compose base ih (by positivity) (by positivity)

end
end MonoidProduct.DyckSharp
