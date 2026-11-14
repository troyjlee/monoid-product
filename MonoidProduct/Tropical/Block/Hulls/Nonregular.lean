import MonoidProduct.Tropical.Block.Hulls.Scan
import MonoidProduct.Tropical.Block.Hulls.Pieces

set_option linter.style.header false

/-!
# Nonregular classes terminate

`alg:nonregular` of `square-root-products-and-optimization.tex`.

* `hull_unique`: on the promise `InClass`, a nonregular class has at most one intrinsic hull.
  Two disjoint hulls with diagonal tuples `p, q` and intervening tuple `z` give `pz, q, (pz)q`
  in the class, which is then regular (`isRegularClass_iff_exists_mul`).  With `exists_hull`
  there is exactly one.
* `classFamily_of_nonregular`: the weighted products of a nonregular class, from diagonal
  products and the weighted products of the strictly higher classes, with coefficient
  `nonregConst A C = 1000 (1 + A + C)`.  For a word of length `n ≥ 1` the tree has depth
  `D = ⌈log₂ n⌉`; the paid `firstHull` of the root window finds the hull `q`, and on its fiber
  the product is the hull-free product before `q`, the hull product of `q`, and the hull-free
  product after `q` (padding included).  The empty word costs nothing.
-/

namespace MonoidProduct.BlockTriangular.Hulls

open Finset MonoidProduct.Tropical.ExactHistory

private theorem nr_sqrt_le {m k : ℕ} (h : m ≤ k) : Real.sqrt (m : ℝ) ≤ Real.sqrt (k : ℝ) :=
  Real.sqrt_le_sqrt (by exact_mod_cast h)

/-- Depth of the dyadic tree. -/
private theorem nr_clog {n : ℕ} (hn : 1 ≤ n) :
    n ≤ 2 ^ Nat.clog 2 n ∧ 2 ^ Nat.clog 2 n ≤ 2 * n := by
  refine ⟨Nat.le_pow_clog (by norm_num) n, ?_⟩
  rcases Nat.lt_or_ge 1 n with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have h2 := Nat.clog_pos (b := 2) (by norm_num) h
    have h3 : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
      rw [← pow_succ']
      congr 1
      rw [Nat.pred_eq_sub_one]
      omega
    omega
  · have : n = 1 := by omega
    subst this
    simp [Nat.clog_one_right]

variable {cfg : BlockConfig} {S X : Type} {n D : ℕ} {a : cfg.Diag}
  {letter : S → BlockLetter cfg} {read : X → Fin n → S} {x : X}

/-- Two hulls in order make the class regular. -/
private theorem nr_regular (hx : InClass a letter read x) {u v : DyadicNode D}
    (hu : IsHull a letter read x u) (hv : IsHull a letter read x v) (huv : u.hi ≤ v.lo) :
    IsRegularClass a := by
  have hu1 := u.lo_lt_hi
  have hv1 := v.lo_lt_hi
  refine isRegularClass_iff_exists_mul.2 ⟨dprod letter read x u.lo v.lo,
    dprod letter read x v.lo v.hi, class_of_contains_hull hx hu le_rfl huv,
    class_of_contains_hull hx hv le_rfl le_rfl, ?_⟩
  rw [dprod_split (by omega) (by omega)]
  exact class_of_contains_hull hx hu le_rfl (by omega)

/-- **A nonregular class has at most one hull** (`alg:nonregular`), on the promise. -/
theorem hull_unique (hreg : ¬ IsRegularClass a) (hx : InClass a letter read x)
    {u v : DyadicNode D} (hu : IsHull a letter read x u) (hv : IsHull a letter read x v) :
    u = v := by
  by_contra hne
  rcases hull_separated hu hv hne with h | h
  · exact hreg (nr_regular hx hu hv h)
  · exact hreg (nr_regular hx hv hu h)

/-- The coefficient of `alg:nonregular`. -/
def nonregConst (A C : ℝ) : ℝ := 1000 * (1 + A + C)

theorem nonregConst_nonneg {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) : 0 ≤ nonregConst A C := by
  unfold nonregConst
  positivity

/-- The three paid pieces around a hull `q` of the root window (the identity without one). -/
private noncomputable def nr_pieces (a : cfg.Diag) (letter : S → BlockLetter cfg)
    (read : X → Fin n → S) (D : ℕ) (x : X) :
    Option (DyadicNode D) → BlockLetter cfg × BlockLetter cfg × BlockLetter cfg
  | some q => (freeProd a letter read D x 0 q.lo, hullProd a letter read x q,
      freeProd a letter read D x q.hi (2 ^ D))
  | none => (1, 1, 1)

/-- On the promise, the root window of a tree covering the word has a first hull. -/
private theorem nr_firstHull_ne_none (hx : InClass a letter read x) (hD : n ≤ 2 ^ D) :
    firstHull (D := D) a letter read x 0 (2 ^ D) ≠ none := by
  intro h
  obtain ⟨u, hu⟩ := exists_hull (D := D) hx hD
  have hmem : u ∈ hullsIn (D := D) a letter read x 0 (2 ^ D) :=
    mem_hullsIn.2 ⟨hu, Nat.zero_le _, u.hi_le_length⟩
  rw [firstHull_eq_none_iff.1 h] at hmem
  simp at hmem

/-- On the fiber of the first hull `q`, the word is the product of the three pieces. -/
private theorem nr_wprod_eq (hreg : ¬ IsRegularClass a) (hx : InClass a letter read x)
    (hD : n ≤ 2 ^ D) {q : DyadicNode D}
    (hq : firstHull (D := D) a letter read x 0 (2 ^ D) = some q) :
    wprod letter read x 0 n = freeProd a letter read D x 0 q.lo * hullProd a letter read x q *
      freeProd a letter read D x q.hi (2 ^ D) := by
  obtain ⟨hqh, -, -⟩ := mem_hullsIn.1 (firstHull_eq_some_iff.1 hq).1
  have huniq : ∀ v, IsHull a letter read x v → v = q := fun v hv => hull_unique hreg hx hv hqh
  have hlh := q.lo_lt_hi
  have hhi := q.hi_le_length
  rw [freeProd_eq hx (lo := 0) (hi := q.lo) (Nat.zero_le _) (by omega) ?_, hullProd_eq hx hqh,
    freeProd_eq hx (lo := q.hi) (hi := 2 ^ D) hhi le_rfl ?_,
    wprod_split (Nat.zero_le _) hlh.le, wprod_split (Nat.zero_le _) hhi, wprod_clip 0 (2 ^ D),
    Nat.zero_min, min_eq_right hD]
  · intro v hv h
    rw [huniq v hv] at h
    omega
  · intro v hv h
    rw [huniq v hv] at h
    omega

/-- **Nonregular classes terminate** (`alg:nonregular`): the weighted products of a nonregular
class, from diagonal products and the weighted products of the strictly higher classes. -/
theorem classFamily_of_nonregular {A C : ℝ} (hA : DiagonalRootFamily cfg.Diag A) (hC : 0 ≤ C)
    (hF : AboveFamily cfg a C) (hreg : ¬ IsRegularClass a) :
    ClassFamily cfg a (nonregConst A C) := by
  intro S _ _ letter X _ n read hx
  classical
  have hA0 := hA.nonneg
  have hK : 0 ≤ 1 + A + C := by linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine (HasProfile.const read _ fun x y => by
      rw [wprod_of_le hn.le, wprod_of_le hn.le]).mono fun _ => ?_
    exact mul_nonneg (nonregConst_nonneg hA0 hC) (Real.sqrt_nonneg _)
  obtain ⟨hD1, hD2⟩ := nr_clog hn
  set D := Nat.clog 2 n
  have hs : Real.sqrt ((2 ^ D : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast (by omega : 2 ^ D ≤ 4 * n)
  have hd0 : 0 ≤ 72 * (1 + A + C) * Real.sqrt ((2 ^ D : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hK) (Real.sqrt_nonneg _)
  have hf := hasProfile_firstHull (D := D) (a := a) (letter := letter) (read := read) (lo := 0) hA
    le_rfl
  have hseq := hf.seq
    (g := fun x => nr_pieces a letter read D x (firstHull (D := D) a letter read x 0 (2 ^ D)))
    (d := fun _ => 72 * (1 + A + C) * Real.sqrt ((2 ^ D : ℕ) : ℝ)) fun o => ?_
  · refine (hseq.output (fun x => wprod letter read x 0 n) fun x y hxy => ?_).mono fun _ => ?_
    · simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      rcases ho : firstHull (D := D) a letter read x 0 (2 ^ D) with _ | q
      · exact absurd ho (nr_firstHull_ne_none (hx x) hD1)
      · have hy := h1.symm.trans ho
        rw [ho, hy] at h2
        simp only [nr_pieces, Prod.mk.injEq] at h2
        obtain ⟨e1, e2, e3⟩ := h2
        rw [nr_wprod_eq hreg (hx x) hD1 ho, nr_wprod_eq hreg (hx y) hD1 hy, e1, e2, e3]
    · rw [Nat.sub_zero]
      unfold nonregConst
      have hAs := mul_le_mul_of_nonneg_right (show A ≤ 1 + A + C by linarith)
        (Real.sqrt_nonneg ((2 ^ D : ℕ) : ℝ))
      linarith [mul_le_mul_of_nonneg_left hs hK, mul_nonneg hK (Real.sqrt_nonneg (n : ℝ))]
  · rcases o with _ | q
    · refine (HasProfile.const _ _ fun z w => ?_).mono fun _ => hd0
      have hz : firstHull (D := D) a letter read z.1 0 (2 ^ D) = none := z.2
      have hw : firstHull (D := D) a letter read w.1 0 (2 ^ D) = none := w.2
      simp only [hz, hw, nr_pieces]
    · have hqhi := q.hi_le_length
      have hqlo := q.lo_lt_hi
      have h1 := hasProfile_freeProd (D := D) (a := a) (letter := letter) (read := read) hA hC hF
        (lo := 0) (hi := q.lo) (by omega)
      have h2 := hasProfile_hullProd (a := a) (letter := letter) (read := read) hA hC hF q
      have h3 := hasProfile_freeProd (D := D) (a := a) (letter := letter) (read := read) hA hC hF
        (lo := q.hi) (hi := 2 ^ D) le_rfl
      have h := (h1.pair (h2.pair h3)).comap
        (fun z : {x // firstHull (D := D) a letter read x 0 (2 ^ D) = some q} => z.1)
      refine (h.ofKer fun z w => ?_).mono fun _ => ?_
      · have e : ∀ z : {x // firstHull (D := D) a letter read x 0 (2 ^ D) = some q},
            nr_pieces a letter read D z.1 (firstHull (D := D) a letter read z.1 0 (2 ^ D)) =
              (freeProd a letter read D z.1 0 q.lo, hullProd a letter read z.1 q,
                freeProd a letter read D z.1 q.hi (2 ^ D)) := fun z => by
          have hz : firstHull (D := D) a letter read z.1 0 (2 ^ D) = some q := z.2
          simp only [hz, nr_pieces]
        simp only [e]
      · have b1 := nr_sqrt_le (show q.lo - 0 ≤ 2 ^ D by omega)
        have b2 := nr_sqrt_le (show len q ≤ 2 ^ D by have := hi_eq q; omega)
        have b3 := nr_sqrt_le (show 2 ^ D - q.hi ≤ 2 ^ D by omega)
        linarith [mul_le_mul_of_nonneg_left b1 hK, mul_le_mul_of_nonneg_left b2 hK,
          mul_le_mul_of_nonneg_left b3 hK]

end MonoidProduct.BlockTriangular.Hulls
