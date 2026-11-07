import MonoidProduct.Dyck.M2.Algebra
import Mathlib.Data.Finset.Max

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact lazy-walk semantics

Identity letters have increment zero. The finite set `prefixHeights` contains
all prefix balances, including the empty prefix. The action survives precisely
when translating all these heights by the initial state stays in `[0,2]`.
In particular the lazy zero predicate is exactly the span-three predicate.
-/

namespace MonoidProduct.M2

/-- The numerical increment of a lazy letter. -/
def lazyStep : LazyLetter → ℤ
  | none => 0
  | some false => 1
  | some true => -1

/-- The total balance of a lazy list. -/
def balance (xs : List LazyLetter) : ℤ := (xs.map lazyStep).sum

/-- All prefix balances, with the empty prefix included. -/
def prefixHeights : List LazyLetter → Finset ℤ
  | [] => {0}
  | a :: xs => insert 0 ((prefixHeights xs).image (fun h => lazyStep a + h))

@[simp] theorem zero_mem_prefixHeights (xs : List LazyLetter) : 0 ∈ prefixHeights xs := by
  cases xs <;> simp [prefixHeights]

/-- Staying inside the counter interval from a numerical initial height. -/
def Safe (h : ℤ) (xs : List LazyLetter) : Prop :=
  ∀ z ∈ prefixHeights xs, 0 ≤ h + z ∧ h + z ≤ 2

@[simp] theorem safe_nil (h : ℤ) : Safe h [] ↔ 0 ≤ h ∧ h ≤ 2 := by
  simp [Safe, prefixHeights]

@[simp] theorem safe_cons (h : ℤ) (a : LazyLetter) (xs : List LazyLetter) :
    Safe h (a :: xs) ↔ (0 ≤ h ∧ h ≤ 2) ∧ Safe (h + lazyStep a) xs := by
  simp only [Safe, prefixHeights, Finset.forall_mem_insert, Finset.forall_mem_image,
    add_zero, add_assoc]

/-- Every one-letter partial translation has exactly its advertised increment. -/
theorem lazyLetter_run_some_iff : ∀ (a : LazyLetter) (h j : Fin 3),
    (lazyLetter a).toEnd.run (some h) = some j ↔
      (j.val : ℤ) = h.val + lazyStep a := by decide

/-- Exact live action: all prefix heights fit, and the final height is the total shift. -/
theorem list_run_some_iff (xs : List LazyLetter) (h j : Fin 3) :
    ((xs.map lazyLetter).prod).toEnd.run (some h) = some j ↔
      Safe (h.val : ℤ) xs ∧ (j.val : ℤ) = h.val + balance xs := by
  induction xs generalizing h with
  | nil =>
    simp only [List.map_nil, List.prod_nil, DyckNF.toEnd_one, ThenEnd.one_run,
      Option.some.injEq, safe_nil, balance, List.sum_nil, Int.add_zero]
    have hh := h.isLt
    constructor
    · rintro rfl
      exact ⟨⟨by positivity, by omega⟩, rfl⟩
    · rintro ⟨_, he⟩
      apply Fin.ext
      omega
  | cons a xs ih =>
    rw [List.map_cons, List.prod_cons, DyckNF.toEnd_mul, ThenEnd.mul_run]
    simp only [balance, List.map_cons, List.sum_cons, safe_cons] at *
    have hh : 0 ≤ (h.val : ℤ) ∧ (h.val : ℤ) ≤ 2 := by have := h.isLt; omega
    constructor
    · intro he
      cases hk : (lazyLetter a).toEnd.run (some h) with
      | none => rw [hk, DyckNF.toEnd_run_none] at he; contradiction
      | some k =>
        rw [hk, ih] at he
        have hv := (lazyLetter_run_some_iff a h k).1 hk
        exact ⟨⟨hh, by simpa [hv] using he.1⟩, by omega⟩
    · rintro ⟨⟨_, hs⟩, hj⟩
      have hb := hs 0 (zero_mem_prefixHeights xs)
      let k : Fin 3 := ⟨((h.val : ℤ) + lazyStep a).toNat, by omega⟩
      have hkval : (k.val : ℤ) = h.val + lazyStep a := by dsimp [k]; omega
      rw [(lazyLetter_run_some_iff a h k).2 hkval, ih]
      exact ⟨by simpa [hkval] using hs, by omega⟩

/-- The smallest prefix balance. -/
def minHeight (xs : List LazyLetter) : ℤ :=
  (prefixHeights xs).min' ⟨0, zero_mem_prefixHeights xs⟩

/-- The largest prefix balance. -/
def maxHeight (xs : List LazyLetter) : ℤ :=
  (prefixHeights xs).max' ⟨0, zero_mem_prefixHeights xs⟩

/-- The span includes the empty prefix and is zero on the empty word. -/
def span (xs : List LazyLetter) : ℤ := maxHeight xs - minHeight xs

theorem minHeight_mem (xs : List LazyLetter) : minHeight xs ∈ prefixHeights xs :=
  Finset.min'_mem _ _

theorem maxHeight_mem (xs : List LazyLetter) : maxHeight xs ∈ prefixHeights xs :=
  Finset.max'_mem _ _

theorem minHeight_le {xs : List LazyLetter} {z : ℤ} (hz : z ∈ prefixHeights xs) :
    minHeight xs ≤ z := Finset.min'_le _ _ hz

theorem le_maxHeight {xs : List LazyLetter} {z : ℤ} (hz : z ∈ prefixHeights xs) :
    z ≤ maxHeight xs := Finset.le_max' _ _ hz

/-- The numerical live domain is exactly `[-minHeight, 2-maxHeight]`. -/
theorem safe_iff_bounds (h : ℤ) (xs : List LazyLetter) :
    Safe h xs ↔ 0 ≤ h + minHeight xs ∧ h + maxHeight xs ≤ 2 := by
  constructor
  · intro hs
    exact ⟨(hs _ (minHeight_mem xs)).1, (hs _ (maxHeight_mem xs)).2⟩
  · rintro ⟨hlo, hhi⟩ z hz
    have := minHeight_le hz
    have := le_maxHeight hz
    omega

theorem balance_mem_prefixHeights (xs : List LazyLetter) : balance xs ∈ prefixHeights xs := by
  induction xs with
  | nil => simp [balance, prefixHeights]
  | cons a xs ih =>
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨balance xs, ih, by simp [balance]⟩

/-- The partial action is nonzero precisely when some starting height survives. -/
theorem list_ne_zero_iff_safe (xs : List LazyLetter) :
    (xs.map lazyLetter).prod ≠ DyckNF.zero ↔ ∃ h : Fin 3, Safe (h.val : ℤ) xs := by
  constructor
  · intro hn
    cases he : (xs.map lazyLetter).prod with
    | zero => contradiction
    | live t =>
      obtain ⟨j, hj, _⟩ := DyckTriple.apply_of_lives t.lives_bot
      refine ⟨t.bot, ((list_run_some_iff xs t.bot j).1 ?_).1⟩
      simpa [he] using hj
  · rintro ⟨h, hs⟩ he
    have hb := hs _ (balance_mem_prefixHeights xs)
    let j : Fin 3 := ⟨((h.val : ℤ) + balance xs).toNat, by omega⟩
    have hj : (j.val : ℤ) = h.val + balance xs := by dsimp [j]; omega
    have := (list_run_some_iff xs h j).2 ⟨hs, hj⟩
    simp [he] at this

/-- A translate into `[0,2]` exists exactly when the prefix span is at most two. -/
theorem exists_safe_iff_span_le (xs : List LazyLetter) :
    (∃ h : Fin 3, Safe (h.val : ℤ) xs) ↔ span xs ≤ 2 := by
  have hlo : minHeight xs ≤ 0 := minHeight_le (zero_mem_prefixHeights xs)
  have hhi : 0 ≤ maxHeight xs := le_maxHeight (zero_mem_prefixHeights xs)
  constructor
  · rintro ⟨h, hh⟩
    have hb := (safe_iff_bounds _ _).1 hh
    dsimp [span]
    omega
  · intro hs
    dsimp [span] at hs
    let h : Fin 3 := ⟨(-minHeight xs).toNat, by omega⟩
    have hv : (h.val : ℤ) = -minHeight xs := by dsimp [h]; omega
    refine ⟨h, (safe_iff_bounds _ _).2 ?_⟩
    rw [hv]
    constructor <;> omega

/-- Exact zero semantics for lazy lists. -/
theorem list_zero_iff_span_three (xs : List LazyLetter) :
    (xs.map lazyLetter).prod = DyckNF.zero ↔ 3 ≤ span xs := by
  have h := (list_ne_zero_iff_safe xs).trans (exists_safe_iff_span_le xs)
  constructor
  · intro hz
    by_contra ht
    exact (h.mpr (by omega)) hz
  · intro hs
    by_contra hn
    have := h.mp hn
    omega

/-- Exact zero semantics for the finite-word interface used by the query theorem. -/
theorem lazyZero_eq_span_three (n : ℕ) (x : Fin n → LazyLetter) :
    lazyZero n x = decide (3 ≤ span (List.ofFn x)) := by
  simp only [lazyZero, lazyProduct, orderedProd_eq_prod_ofFn]
  have he : (List.ofFn fun i => lazyLetter (x i)) = (List.ofFn x).map lazyLetter := by
    simp only [List.map_ofFn, Function.comp_def]
  rw [he]
  simp only [list_zero_iff_span_three]

/-- Erasing identities leaves the set of prefix heights unchanged. -/
theorem prefixHeights_erase (xs : List LazyLetter) :
    prefixHeights xs = prefixHeights ((xs.filterMap id).map some) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | none => simpa [prefixHeights, lazyStep, zero_mem_prefixHeights] using ih
    | some b =>
      simp only [List.filterMap_cons, id_eq, List.map_cons, prefixHeights]
      rw [ih]
      rfl

/-- The span of a lazy word equals the span after identity erasure. -/
theorem span_erase (xs : List LazyLetter) :
    span xs = span ((xs.filterMap id).map some) := by
  have he : (⟨prefixHeights xs, ⟨0, zero_mem_prefixHeights xs⟩⟩ :
      {s : Finset ℤ // s.Nonempty}) =
      ⟨prefixHeights ((xs.filterMap id).map some),
        ⟨0, zero_mem_prefixHeights _⟩⟩ := Subtype.ext (prefixHeights_erase xs)
  exact congrArg (fun s : {s : Finset ℤ // s.Nonempty} =>
    s.val.max' s.property - s.val.min' s.property) he

/-- The lazy predicate is the paper's span-three test after identity erasure. -/
theorem lazyZero_eq_erased_span_three (n : ℕ) (x : Fin n → LazyLetter) :
    lazyZero n x = decide (3 ≤ span (((List.ofFn x).filterMap id).map some)) := by
  rw [lazyZero_eq_span_three, span_erase]

/-- The valid normal-form triple read directly from the lazy walk. -/
def walkTriple (xs : List LazyLetter) (hs : span xs ≤ 2) : DyckTriple 2 :=
  ⟨(-minHeight xs).toNat, (maxHeight xs).toNat, balance xs, by
    have := minHeight_le (zero_mem_prefixHeights xs)
    have := le_maxHeight (zero_mem_prefixHeights xs)
    dsimp [span] at hs
    omega,
    by have := minHeight_le (balance_mem_prefixHeights xs); omega,
    by have := le_maxHeight (balance_mem_prefixHeights xs); omega⟩

/-- The triple's live domain is the exact prefix-bounded domain. -/
theorem walkTriple_lives_iff (xs : List LazyLetter) (hs : span xs ≤ 2) (h : Fin 3) :
    (walkTriple xs hs).Lives h ↔ Safe (h.val : ℤ) xs := by
  rw [safe_iff_bounds]
  have := minHeight_le (zero_mem_prefixHeights xs)
  have := le_maxHeight (zero_mem_prefixHeights xs)
  simp only [DyckTriple.Lives, walkTriple]
  omega

/-- The exact nonzero normal form: deficit, excess, and total displacement. -/
theorem list_eq_live_walkTriple (xs : List LazyLetter) (hs : span xs ≤ 2) :
    (xs.map lazyLetter).prod = DyckNF.live (walkTriple xs hs) := by
  apply DyckNF.toEnd_injective
  apply ThenEnd.ext
  intro s
  cases s with
  | none => simp
  | some h =>
    rw [DyckNF.toEnd_live_run_some]
    by_cases hl : (walkTriple xs hs).Lives h
    · obtain ⟨j, hj, hv⟩ := DyckTriple.apply_of_lives hl
      rw [hj]
      exact (list_run_some_iff xs h j).2 ⟨(walkTriple_lives_iff xs hs h).1 hl, hv⟩
    · rw [DyckTriple.apply_of_not_lives hl]
      cases he : ((xs.map lazyLetter).prod).toEnd.run (some h) with
      | none => rfl
      | some j =>
        exact False.elim (hl ((walkTriple_lives_iff xs hs h).2
          ((list_run_some_iff xs h j).1 he).1))

/-- Complete lazy normal form, including the zero branch. -/
theorem list_normal_form (xs : List LazyLetter) :
    (xs.map lazyLetter).prod =
      if hs : span xs ≤ 2 then DyckNF.live (walkTriple xs hs) else DyckNF.zero := by
  split_ifs with hs
  · exact list_eq_live_walkTriple xs hs
  · exact (list_zero_iff_span_three xs).2 (by omega)

end MonoidProduct.M2
