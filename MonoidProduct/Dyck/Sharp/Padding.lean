import MonoidProduct.Dyck.Sharp.Tensor
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# Padding and amplifying Dyck witnesses

After adding the fixed opening and closing runs, all negative words have
total balance `-2`. In a concatenation, put the negative block in exactly
one position. Its position is determined by the word, so the squared norms
of the negative summands add. Normalizing once at the end gives a
square-root gain in the number of blocks.
-/

namespace MonoidProduct.DyckSharp

noncomputable section

variable {m n h r s k W l : ℕ} {p q E F : ℝ}

private def point (x : Word n) : Vec n := fun y => if y = x then 1 else 0

private theorem point_nonneg (x : Word n) : 0 ≤ point x := by
  intro y
  by_cases h : y = x <;> simp [point, h]

private theorem point_norm (x : Word n) : normSq (point x) = 1 := by
  simp [normSq, point]

private theorem point_support {x y : Word n} (h : point x y ≠ 0) : y = x := by
  by_contra h'
  simp [point, h'] at h

/-- The negative squared norm `p` need not equal one until the last step. -/
private def Pair (h n : ℕ) (p E : ℝ) : Prop :=
  ∃ a b : Vec n, 0 ≤ a ∧ 0 ≤ b ∧ normSq a = 1 ∧ normSq b = p ∧
    (∀ x, a x ≠ 0 → IsDyck h x) ∧ (∀ x, b x ≠ 0 → totalBalance x = -2) ∧
    E ≤ energy a b

private theorem Pair.join (h₁ : Pair h m p E) (h₂ : Pair h n q F) :
    Pair h (m + n) (p + q) (E + F) := by
  obtain ⟨a, b, ha, hb, na, nb, sa, sb, e₁⟩ := h₁
  obtain ⟨c, d, hc, hd, nc, nd, sc, sd, e₂⟩ := h₂
  have hdis : ∀ z, tensor b c z ≠ 0 → tensor a d z = 0 := by
    intro z
    obtain ⟨x, y, rfl⟩ := split_word z
    rw [tensor_apply, tensor_apply]
    intro hxy
    have hneg := sb x (left_ne_zero_of_mul hxy)
    have hz : a x = 0 := by
      by_contra hn
      have := (sa x hn).1
      omega
    rw [hz, zero_mul]
  refine ⟨tensor a c, tensor b c + tensor a d, tensor_nonneg ha hc,
    fun z => add_nonneg (tensor_nonneg hb hc z) (tensor_nonneg ha hd z), ?_, ?_, ?_, ?_, ?_⟩
  · rw [normSq_tensor, na, nc, one_mul]
  · rw [normSq_add hdis, normSq_tensor, normSq_tensor, na, nb, nc, nd, mul_one, one_mul]
  · intro z
    obtain ⟨x, y, rfl⟩ := split_word z
    rw [tensor_apply]
    intro hxy
    exact (sa x (left_ne_zero_of_mul hxy)).append (sc y (right_ne_zero_of_mul hxy))
  · intro z
    obtain ⟨x, y, rfl⟩ := split_word z
    rw [Pi.add_apply, tensor_apply, tensor_apply, totalBalance_wordAppend]
    intro hxy
    by_cases hbc : b x * c y = 0
    · rw [hbc, zero_add] at hxy
      rw [(sa x (left_ne_zero_of_mul hxy)).1, sd y (right_ne_zero_of_mul hxy), zero_add]
    · rw [sb x (left_ne_zero_of_mul hbc), (sc y (right_ne_zero_of_mul hbc)).1, add_zero]
  · rw [energy_add_right, energy_tensor, energy_tensor, dot_self, dot_self, na, nc,
      mul_one, one_mul]
    exact add_le_add (le_add_of_le_of_nonneg e₁
      (mul_nonneg (dot_nonneg ha hb) (energy_nonneg hc hc)))
      (le_add_of_nonneg_of_le (mul_nonneg (energy_nonneg ha ha) (dot_nonneg hc hd)) e₂)

private theorem Pair.copies (hs : Pair h m 1 E) (hk : 1 ≤ k) :
    Pair h (k * m) k (k * E) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using hs
  | succ k _ ih =>
    rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    exact ih.join hs

private theorem Pair.finish (hs : Pair h n p (p * E)) (hp : 0 < p)
    (he : F ≤ Real.sqrt p * E) : Witness h n F := by
  obtain ⟨a, b, ha, hb, na, nb, sa, sb, hen⟩ := hs
  have hsqrt : 0 < Real.sqrt p := by positivity
  refine ⟨a, (Real.sqrt p)⁻¹ • b, ha, smul_nonneg (by positivity) hb, na, ?_, sa, ?_, ?_⟩
  · rw [normSq_smul, inv_pow, Real.sq_sqrt hp.le, nb, inv_mul_cancel₀ hp.ne']
  · intro x hx hdyck
    rw [Pi.smul_apply, smul_eq_mul] at hx
    have := sb x (right_ne_zero_of_mul hx)
    have := hdyck.1
    omega
  · rw [energy_smul_right, ← div_eq_inv_mul]
    refine he.trans ((le_div_iff₀ hsqrt).mpr ?_)
    exact (show Real.sqrt p * E * Real.sqrt p = p * E by
      rw [mul_right_comm, Real.mul_self_sqrt hp.le]).le.trans hen

/-! ## Balanced suffix and fixed runs -/

private theorem even_word (hh : 1 ≤ h) (hn : Even n) : ∃ x : Word n, IsDyck h x := by
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero =>
    refine ⟨fun _ => false, ?_⟩
    simp [IsDyck, totalBalance]
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih
    rw [show k + 1 + (k + 1) = k + k + 2 by omega]
    exact ⟨_, hx.appendUd hh⟩

private theorem Pair.extend (hs : Pair h m p E) (hh : 1 ≤ h)
    (hm : Even m) (hn : Even n) (hmn : m ≤ n) : Pair h n p E := by
  obtain ⟨x, hx⟩ := even_word hh ((Nat.even_sub hmn).mpr (by simp [hm, hn]))
  have hpad : Pair h (n - m) 0 0 :=
    ⟨point x, 0, point_nonneg x, le_rfl, point_norm x, by simp [normSq],
      fun y hy => (point_support hy).symm ▸ hx, fun _ h => (h rfl).elim,
      energy_nonneg (point_nonneg x) le_rfl⟩
  have h' := hs.join hpad
  rwa [Nat.add_sub_of_le hmn, add_zero, add_zero] at h'

private def opens (r : ℕ) : Word r := fun _ => false

private theorem opens_prefix (r t : ℕ) (ht : t ≤ r) :
    prefixBalance (opens r) t = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prefixBalance_succ, ih (by omega), stepAt_of_lt _ ht]
    simp [opens]

private theorem opens_total (r : ℕ) : totalBalance (opens r) = r :=
  opens_prefix r r le_rfl

private theorem pad_accepts (x : Word n) (hr : r ≤ h) (hs : s ≤ h)
    (ht : (r : ℤ) + totalBalance x = s)
    (hb : ∀ t, 0 ≤ (r : ℤ) + prefixBalance x t ∧ (r : ℤ) + prefixBalance x t ≤ h) :
    IsDyck h (wordAppend (wordAppend (opens r) x) (dRun s)) := by
  rw [isDyck_iff]
  refine ⟨by rw [totalBalance_wordAppend, totalBalance_wordAppend, opens_total,
    ht, totalBalance_dRun, add_neg_cancel], fun t => ?_⟩
  rcases le_total t (r + n) with hleft | hright
  · rw [prefixBalance_wordAppend_left _ _ hleft]
    rcases le_total t r with hl | hr
    · rw [prefixBalance_wordAppend_left _ _ hl, opens_prefix r t hl]
      omega
    · obtain ⟨u, rfl⟩ : ∃ u, t = r + u := ⟨t - r, by omega⟩
      rw [prefixBalance_wordAppend_right, opens_total]
      exact hb u
  · obtain ⟨u, rfl⟩ : ∃ u, t = r + n + u := ⟨t - (r + n), by omega⟩
    rw [prefixBalance_wordAppend_right, totalBalance_wordAppend, opens_total, ht,
      prefixBalance_dRun]
    omega

private def padded (r s : ℕ) (a : Vec n) : Vec (r + n + s) :=
  tensor (tensor (point (opens r)) a) (point (dRun s))

private theorem padded_support {a : Vec n} {z : Word (r + n + s)}
    (hz : padded r s a z ≠ 0) :
    ∃ x, a x ≠ 0 ∧ z = wordAppend (wordAppend (opens r) x) (dRun s) := by
  obtain ⟨u, v, rfl⟩ := split_word z
  obtain ⟨w, x, rfl⟩ := split_word u
  rw [padded, tensor_apply, tensor_apply] at hz
  obtain rfl := point_support (right_ne_zero_of_mul hz)
  obtain rfl := point_support (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
  exact ⟨x, right_ne_zero_of_mul (left_ne_zero_of_mul hz), rfl⟩

private theorem pad_pair (a b : Vec n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (na : normSq a = 1) (nb : normSq b = 1) (hr : r ≤ h) (hs : s ≤ h)
    (sa : ∀ x, a x ≠ 0 → (r : ℤ) + totalBalance x = s ∧
      ∀ t, 0 ≤ (r : ℤ) + prefixBalance x t ∧ (r : ℤ) + prefixBalance x t ≤ h)
    (sb : ∀ x, b x ≠ 0 → (r : ℤ) + totalBalance x = (s : ℤ) - 2)
    (he : E ≤ energy a b) : Pair h (r + n + s) 1 E := by
  have hu := point_nonneg (opens r)
  have hv := point_nonneg (dRun s)
  refine ⟨padded r s a, padded r s b, tensor_nonneg (tensor_nonneg hu ha) hv,
    tensor_nonneg (tensor_nonneg hu hb) hv, ?_, ?_, ?_, ?_, ?_⟩
  · simp [padded, normSq_tensor, point_norm, na]
  · simp [padded, normSq_tensor, point_norm, nb]
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := padded_support hz
    exact pad_accepts x hr hs (sa x hx).1 (sa x hx).2
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := padded_support hz
    rw [totalBalance_wordAppend, totalBalance_wordAppend, opens_total, sb x hx, totalBalance_dRun]
    omega
  · rw [padded, padded, energy_tensor, dot_self, point_norm, mul_one]
    apply le_add_of_le_of_nonneg _
      (mul_nonneg (dot_nonneg (tensor_nonneg hu ha) (tensor_nonneg hu hb)) (energy_nonneg hv hv))
    rw [energy_tensor, dot_self, point_norm, one_mul]
    exact le_add_of_nonneg_of_le (mul_nonneg (energy_nonneg hu hu) (dot_nonneg ha hb)) he

/-! ## The two padded constructions -/

private theorem pad_branch (hh : 8 * l + 1 ≤ h)
    (hs : Branch (187 ^ l) (4 * l) E) :
    Pair h (4 * l + 187 ^ l + (4 * l + 1)) 1 E := by
  obtain ⟨a, ha, na, sa, he⟩ := hs
  refine pad_pair (a false) (a true) (ha _) (ha _) (na _) (na _) (by omega) (by omega)
    ?_ ?_ he
  · intro x hx
    obtain ⟨ht, hp⟩ := sa false x hx
    rw [parenStep_false] at ht hp
    refine ⟨by omega, fun t => ?_⟩
    have := hp t
    omega
  · intro x hx
    have ht := (sa true x hx).1
    rw [parenStep_true] at ht
    omega

private theorem branch_length (l : ℕ) : 8 * l + 1 ≤ 187 ^ l := by
  induction l with
  | zero => simp
  | succ l ih => rw [pow_succ]; omega

private theorem branch_gain (hn : n ≤ 4 * k * 187 ^ l) :
    1 / 4 * 4 ^ l * Real.sqrt n ≤ Real.sqrt k * (4 * Real.sqrt 187) ^ l := by
  have hs : Real.sqrt n ≤ 4 * Real.sqrt k * Real.sqrt 187 ^ l := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, mul_pow, pow_right_comm (Real.sqrt 187), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    have h' : (n : ℝ) ≤ 4 * k * 187 ^ l := by exact_mod_cast hn
    exact h'.trans (by gcongr; norm_num)
  calc
    _ ≤ 1 / 4 * 4 ^ l * (4 * Real.sqrt k * Real.sqrt 187 ^ l) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- Repeat the padded arity-187 block as many times as fit and use a
balanced suffix for the remaining even number of signs. -/
theorem sharp_witness (he : Even n) (hn : 2 * 187 ^ l ≤ n) (hh : 8 * l + 1 ≤ h)
    (Hs : Branch (187 ^ l) (4 * l) ((4 * Real.sqrt 187) ^ l)) :
    Witness h n ((1 / 4) * 4 ^ l * Real.sqrt n) := by
  let m := 4 * l + 187 ^ l + (4 * l + 1)
  have hm : 0 < m := by unfold m; positivity
  have hme : Even m := by
    have ho : Odd (187 ^ l) := Odd.pow (Nat.odd_iff.mpr (by decide))
    rw [Nat.odd_iff] at ho
    rw [Nat.even_iff]
    unfold m
    omega
  have hsize : m ≤ 2 * 187 ^ l := by unfold m; have := branch_length l; omega
  let k := n / m
  have hk : 1 ≤ k := Nat.div_pos (hsize.trans hn) hm
  have hfit : n ≤ 4 * k * 187 ^ l := by
    calc
      n ≤ (k + 1) * m := ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self k)).le
      _ ≤ (2 * k) * (2 * 187 ^ l) := Nat.mul_le_mul (by omega) hsize
      _ = _ := by ring
  have hs := (pad_branch hh Hs).copies hk
  have ha := hs.extend (by omega) (hme.mul_left k) he (Nat.div_mul_le_self n m)
  exact ha.finish (by positivity) (branch_gain hfit)

private theorem pad_smooth (hh : 16 * W * (l + 2) ≤ h) (hs : Smooth n (4 * W * (l + 2)) E) :
    Pair h (4 * W * (l + 2) + n + 4 * W * (l + 2)) 1 E := by
  obtain ⟨a, b, ha, hb, na, nb, sa, sb, he⟩ := hs
  have hr : 2 * (4 * W * (l + 2)) ≤ h := by nlinarith
  refine pad_pair a b ha hb na nb (by omega) (by omega) ?_ ?_ he
  · intro x hx
    obtain ⟨ht, hp⟩ := sa x hx
    refine ⟨by omega, fun t => ?_⟩
    have := hp t
    omega
  · intro x hx
    rw [sb x hx]
    omega

private theorem smooth_length (W l : ℕ) :
    4 * W * (l + 2) + 8 * W * 2 ^ l + 4 * W * (l + 2) ≤ 32 * W * 2 ^ l := by
  have hl : l + 2 ≤ 2 * 2 ^ l := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ]; omega
  nlinarith [Nat.mul_le_mul_left W hl]

/-- The smooth witness needs only fixed runs and a balanced suffix.
The word of total zero stays in the strip and the other has total `-2`. -/
theorem smooth_witness (he : Even n) (hw : 2 ≤ W) (hn : 32 * W * 2 ^ l ≤ n)
    (hh : 16 * W * (l + 2) ≤ h)
    (Hs : Smooth (8 * W * 2 ^ l) (4 * W * (l + 2))
      (2 * (W : ℝ) * 2 ^ l * Real.exp (-2 * (l : ℝ) / (W : ℝ) ^ 2))) :
    Witness h n ((1 / 4) * (W : ℝ) * 2 ^ l * Real.exp (-2 * (l : ℝ) / (W : ℝ) ^ 2)) := by
  have hh' : 1 ≤ h := lt_of_lt_of_le (by positivity : 0 < 16 * W * (l + 2)) hh
  have he' : Even (4 * W * (l + 2) + 8 * W * 2 ^ l + 4 * W * (l + 2)) :=
    ⟨4 * W * (l + 2) + 4 * W * 2 ^ l, by ring⟩
  have ha := (pad_smooth hh Hs).extend hh' he' he ((smooth_length W l).trans hn)
  rw [← one_mul (2 * (W : ℝ) * 2 ^ l * Real.exp (-2 * (l : ℝ) / (W : ℝ) ^ 2))] at ha
  refine ha.finish (by norm_num) ?_
  rw [Real.sqrt_one, one_mul]
  gcongr
  norm_num

end
end MonoidProduct.DyckSharp
