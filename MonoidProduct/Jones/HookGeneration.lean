/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.InflationProduct
import MonoidProduct.Jones.Flip

/-!
# Hooks generate every Jones diagram

Source: `square-root-products-and-optimization.tex`, `jg:one-cup-hooks` and
`jt:jones-generators`.

* `oneCup_eq_prod_up`, `oneCup_eq_prod_down`: the one-cup diagram `D_{a,b}` is the hook word
  `h_a h_{a+1} ⋯ h_b` for `a ≤ b` and `h_a h_{a-1} ⋯ h_b` for `b ≤ a` (every bridge between
  successive hooks has adjacent indices).
* `exists_eq_inflateCups_of_ne_one`: a nonidentity diagram has an adjacent upper cup and an
  adjacent lower cup, so it is `A_a y B_b` for a diagram `y` on two fewer strands.
* `closure_hooks`: **the hooks generate `J_n` as a monoid** (`jt:jones-generators`).  By
  induction on `n`: `A_a y B_b = (A_a y B_a) D_{a,b}`, inflation at coincident positions is
  multiplicative, the identity inflates to the hook `h_a`, and a hook of the smaller strip
  inflates to a product of two one-cup diagrams by the separated bridge formula.
* `hookLetter n`: the hook–identity alphabet `Option (Fin (n - 1))` (`none` is the identity,
  `some i` the hook at `i, i+1`); `exists_hookWord`: one common length `c` such that every
  diagram is the product of a word of length exactly `c` over this alphabet (padding by
  identities).
-/

namespace MonoidProduct.Jones.Diagram

variable {n : ℕ}

/-- A nonidentity diagram is an inflation of a diagram on two fewer strands. -/
theorem exists_eq_inflateCups_of_ne_one (d : Diagram (n + 2)) (hd : d ≠ 1) :
    ∃ (y : Diagram n) (a b : Fin (n + 1)), d = y.inflateCups a b := by
  obtain ⟨i, j, hij, hu⟩ := d.exists_adjacent_upper_cup_of_ne_one hd
  obtain ⟨k, l, hkl, hl⟩ := d.exists_adjacent_lower_cup_of_ne_one hd
  let a : Fin (n + 1) := ⟨i.val, by have := j.isLt; omega⟩
  let b : Fin (n + 1) := ⟨k.val, by have := l.isLt; omega⟩
  have ha : d.Paired (.inl (columnLeft a)) (.inl (columnRight a)) := by
    have e₁ : columnLeft a = i := Fin.ext rfl
    have e₂ : columnRight a = j := Fin.ext (by simp only [columnRight, a]; omega)
    rwa [e₁, e₂]
  have hb : d.Paired (.inr (columnLeft b)) (.inr (columnRight b)) := by
    have e₁ : columnLeft b = k := Fin.ext rfl
    have e₂ : columnRight b = l := Fin.ext (by simp only [columnRight, b]; omega)
    rwa [e₁, e₂]
  exact ⟨d.deflateCups a b ha hb, a, b, (inflateCups_deflateCups d a b ha hb).symm⟩

/-- The hooks `h_a` (`0 ≤ a`, `a + 2 ≤ n`) of `J_n`. -/
def hooks (n : ℕ) : Set (Diagram n) := {d | ∃ (a : ℕ) (h : a + 2 ≤ n), d = hook n a h}

theorem hook_mem_hooks {a : ℕ} (h : a + 2 ≤ n) : hook n a h ∈ hooks n := ⟨a, h, rfl⟩

/-- The increasing one-cup formula with the distance `m = b - a` as a free parameter. -/
private theorem oneCup_eq_prod_up_aux (a : Fin (n + 1)) (m : ℕ) :
    ∀ (b : Fin (n + 1)) (hb : b.val = a.val + m),
      oneCup a b = (List.ofFn fun k : Fin (m + 1) =>
        hook (n + 2) (a.val + k.val) (by have := b.isLt; have := k.isLt; omega)).prod := by
  induction m with
  | zero =>
    intro b hb
    obtain rfl : b = a := Fin.ext hb
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    exact oneCup_self_eq_hook b
  | succ m ih =>
    intro b hb
    let b' : Fin (n + 1) := ⟨a.val + m, by omega⟩
    rw [List.ofFn_succ', List.prod_concat, ← oneCup_mul_adjacent a b' b b (Or.inl (by
      simp only [b']; omega))]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih b' rfl]
    congr 1
    rw [oneCup_self_eq_hook b]
    congr 1

/-- **`jg:one-cup-hooks`, increasing case**: `D_{a,b} = h_a h_{a+1} ⋯ h_b`. -/
theorem oneCup_eq_prod_up (a b : Fin (n + 1)) (hab : a ≤ b) :
    oneCup a b = (List.ofFn fun k : Fin (b.val - a.val + 1) =>
      hook (n + 2) (a.val + k.val)
        (by have := a.isLt; have := b.isLt; have := k.isLt; omega)).prod :=
  oneCup_eq_prod_up_aux a (b.val - a.val) b (by have : a.val ≤ b.val := hab; omega)

/-- The decreasing one-cup formula with the distance `m = a - b` as a free parameter. -/
private theorem oneCup_eq_prod_down_aux (a : Fin (n + 1)) (m : ℕ) :
    ∀ b : Fin (n + 1), b.val + m = a.val →
      oneCup a b = (List.ofFn fun k : Fin (m + 1) =>
        hook (n + 2) (a.val - k.val) (by have := a.isLt; omega)).prod := by
  induction m with
  | zero =>
    intro b hb
    obtain rfl : b = a := Fin.ext hb
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    exact oneCup_self_eq_hook b
  | succ m ih =>
    intro b hb
    let b' : Fin (n + 1) := ⟨b.val + 1, by omega⟩
    rw [List.ofFn_succ', List.prod_concat, ← oneCup_mul_adjacent a b' b b (Or.inr rfl)]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih b' (by simp only [b']; omega)]
    congr 1
    rw [oneCup_self_eq_hook b]
    congr 1
    omega

/-- **`jg:one-cup-hooks`, decreasing case**: `D_{a,b} = h_a h_{a-1} ⋯ h_b`. -/
theorem oneCup_eq_prod_down (a b : Fin (n + 1)) (hba : b ≤ a) :
    oneCup a b = (List.ofFn fun k : Fin (a.val - b.val + 1) =>
      hook (n + 2) (a.val - k.val) (by have := a.isLt; omega)).prod :=
  oneCup_eq_prod_down_aux a (a.val - b.val) b (by have : b.val ≤ a.val := hba; omega)

theorem oneCup_mem_closure_hooks (a b : Fin (n + 1)) :
    oneCup a b ∈ Submonoid.closure (hooks (n + 2)) := by
  rcases le_total a b with hab | hba
  · rw [oneCup_eq_prod_up a b hab]
    refine Submonoid.list_prod_mem _ fun x hx => ?_
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    exact Submonoid.subset_closure (hook_mem_hooks _)
  · rw [oneCup_eq_prod_down a b hba]
    refine Submonoid.list_prod_mem _ fun x hx => ?_
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    exact Submonoid.subset_closure (hook_mem_hooks _)

/-- A hook of the smaller strip, inflated at coincident positions, is a product of two
one-cup diagrams (separated bridge formula with middle cups at `i` and `i + 2`). -/
private theorem hook_inflateCups_mem_closure {i : ℕ} (hi : i + 2 ≤ n) (a : Fin (n + 1)) :
    (hook n i hi).inflateCups a a ∈ Submonoid.closure (hooks (n + 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let i' : Fin (m + 1) := ⟨i, by omega⟩
  let b : Fin (m + 3) := ⟨i, by omega⟩
  let c : Fin (m + 3) := ⟨i + 2, by omega⟩
  have hsep : b.val + 2 ≤ c.val ∨ c.val + 2 ≤ b.val := Or.inl le_rfl
  have hU : separatedUpper b c hsep = i' := Fin.ext (by simp [separatedUpper, b, c, i'])
  have hL : separatedLower b c hsep = i' := Fin.ext (by simp [separatedLower, b, c, i'])
  have h := oneCup_mul_of_separated a b c a hsep
  rw [hU, hL, oneCup_self_eq_hook i'] at h
  rw [← h]
  exact Submonoid.mul_mem _ (oneCup_mem_closure_hooks a b) (oneCup_mem_closure_hooks c a)

/-- Inflation at coincident positions carries the closure of the hooks into the closure of
the hooks. -/
private theorem inflateCups_mem_closure (y : Diagram n) (hy : y ∈ Submonoid.closure (hooks n))
    (a : Fin (n + 1)) : y.inflateCups a a ∈ Submonoid.closure (hooks (n + 2)) := by
  induction hy using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hook_inflateCups_mem_closure hi a
  | one => exact oneCup_mem_closure_hooks a a
  | mul x z _ _ hx hz =>
    rw [← inflateCups_mul_inflateCups x z a a a]
    exact Submonoid.mul_mem _ hx hz

/-- **`jt:jones-generators`**: the hooks generate `J_n` as a monoid. -/
theorem closure_hooks (n : ℕ) : Submonoid.closure (hooks n) = ⊤ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine eq_top_iff.2 fun d _ => ?_
    by_cases hd : d = 1
    · rw [hd]
      exact Submonoid.one_mem _
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
      have := d.rank_add_two_le_of_ne_one hd
      exact ⟨n - 2, by omega⟩
    obtain ⟨y, a, b, rfl⟩ := exists_eq_inflateCups_of_ne_one d hd
    rw [← inflateCups_mul_oneCup y a a b]
    have hy : y ∈ Submonoid.closure (hooks m) := by
      rw [ih m (by omega)]
      exact Submonoid.mem_top y
    exact Submonoid.mul_mem _ (inflateCups_mem_closure y hy a) (oneCup_mem_closure_hooks a b)

theorem mem_closure_hooks (d : Diagram n) : d ∈ Submonoid.closure (hooks n) := by
  rw [closure_hooks]
  exact Submonoid.mem_top d

/-- The hook–identity alphabet of `J_n`: `none` is the identity, `some i` the hook at
`i, i+1`. -/
noncomputable def hookLetter (n : ℕ) : Option (Fin (n - 1)) → Diagram n
  | none => 1
  | some i => hook n i.val (by have := i.isLt; omega)

/-- Every diagram is the product of a list over the hook–identity alphabet. -/
theorem exists_hookList (d : Diagram n) :
    ∃ l : List (Option (Fin (n - 1))), (l.map (hookLetter n)).prod = d := by
  induction mem_closure_hooks d using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨[some ⟨a, by omega⟩], by simp [hookLetter]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l₁, rfl⟩ := hx
    obtain ⟨l₂, rfl⟩ := hy
    exact ⟨l₁ ++ l₂, by rw [List.map_append, List.prod_append]⟩

/-- Padding a hook list by identity letters does not change its product. -/
private theorem prod_ofFn_getD_hookLetter (l : List (Option (Fin (n - 1)))) (c : ℕ)
    (hc : l.length ≤ c) :
    (List.ofFn fun j : Fin c => hookLetter n (l.getD j.val none)).prod =
      (l.map (hookLetter n)).prod := by
  have h : (List.ofFn fun j : Fin c => hookLetter n (l.getD j.val none)) =
      (l ++ List.replicate (c - l.length) none).map (hookLetter n) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_map, List.length_append, List.length_replicate]
      omega
    · intro j h₁ h₂
      simp only [List.getElem_ofFn, List.getElem_map]
      congr 1
      rw [List.getElem_append]
      split_ifs with hj
      · simp [hj]
      · simp only [List.getElem_replicate]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
  rw [h, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
  simp [hookLetter]

/-- **Fixed-length hook words** (`jt:jones-generators`): one length `c` serves every diagram
of `J_n`. -/
theorem exists_hookWord (n : ℕ) : ∃ c : ℕ, ∀ d : Diagram n,
    ∃ w : Fin c → Option (Fin (n - 1)), (List.ofFn fun j => hookLetter n (w j)).prod = d := by
  choose L hL using fun d : Diagram n => exists_hookList d
  obtain ⟨c, hc⟩ := (Set.finite_range fun d => (L d).length).bddAbove
  refine ⟨c, fun d => ⟨fun j => (L d).getD j.val none, ?_⟩⟩
  rw [prod_ofFn_getD_hookLetter (L d) c (hc ⟨d, rfl⟩), hL d]

end MonoidProduct.Jones.Diagram
