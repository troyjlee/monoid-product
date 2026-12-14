import MonoidProduct.Tropical.Block.Hulls.Access
import MonoidProduct.Tropical.HiddenAtoms.AtomIndex
import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Recursion
import MonoidProduct.Tropical.HiddenAtoms.RootPrep
import MonoidProduct.Aperiodic.CubeRoot.Rees

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Recovering products in a minimal layer

The predicate `Sink` avoids assuming the monoid has a zero. For an ideal whose
nonabsorbing elements are minimal above zero, a product of elements of the
ideal is absorbing exactly when a vertex or adjacent pair is absorbing.
-/

namespace MonoidProduct.Sharp

open BlockTriangular BlockTriangular.Hulls QuantumQueryComplexity
open Tropical.ExactHistory HiddenAtoms HiddenAtoms.Partition HiddenAtoms.Unitriangular

variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M]

/-- The element absorbs multiplication on both sides. -/
def Sink (x : M) : Prop := ∀ y : M, x * y = x ∧ y * x = x

/-- A two-sided absorbing element is unique. -/
theorem Sink.unique {a b : M} (ha : Sink a) (hb : Sink b) : a = b :=
  (ha b).1.symm.trans (hb a).2

/-- Membership in the principal ideal of a sink forces equality. -/
theorem Sink.eq_of_le {a b : M} (hb : Sink b) (h : twoIdeal a ⊆ twoIdeal b) : a = b := by
  obtain ⟨l, r, e⟩ := mem_twoIdeal.mp (h (self_mem_twoIdeal a))
  rw [← e, (hb l).2, (hb r).1]

/-- Every nonabsorbing factor in the layer generates a minimal nonsink ideal. -/
def MinimalLayer (P : M → Prop) : Prop :=
  ∀ b, P b → ∀ a, twoIdeal a ⊆ twoIdeal b → ¬Sink a → twoIdeal a = twoIdeal b

variable {P : M → Prop}

private theorem triple (h : MinimalLayer P) {a b c : M} (hb : P b) :
    Sink (a * (b * c)) ↔ Sink (a * b) ∨ Sink (b * c) := by
  constructor
  · intro hs
    by_cases hz : Sink (a * b)
    · exact .inl hz
    have he := h b hb (a * b) (twoIdeal_mul_subset_right _ _) hz
    obtain ⟨l, hl⟩ := lLe_iff_exists.1 (lEq_iff.1 (lEq_mul_of_twoIdeal_eq he)).1
    have h' : b * c = a * (b * c) := by
      conv_lhs => rw [← hl, mul_assoc, mul_assoc]
      exact (hs l).2
    exact .inr (h'.symm ▸ hs : Sink (b * c))
  · rintro (hs | hs)
    · rw [← mul_assoc, (hs c).1]
      exact hs
    · rw [(hs a).2]
      exact hs

private theorem list_test (h : MinimalLayer P) (l : List M) (hp : ∀ b ∈ l, P b) (hl : l ≠ []) :
    ¬Sink l.prod ↔
    (∀ i (hi : i < l.length), ¬Sink l[i]) ∧
    (∀ i (hi : i + 1 < l.length), ¬Sink (l[i] * l[i+1])) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      have hab := hp b (by simp)
      have hi := ih (fun z hz => hp z (List.mem_cons_of_mem _ hz)) (by simp)
      rw [List.prod_cons, List.prod_cons, triple h hab, not_or,
        ← List.prod_cons, hi]
      constructor
      · rintro ⟨hn, hv, he⟩
        constructor
        · rintro (_ | i) hi'
          · change ¬Sink a
            exact fun ha => hn (by rw [(ha b).1]; exact ha)
          · exact hv i (Nat.lt_of_succ_lt_succ hi')
        · rintro (_ | i) hi'
          · exact hn
          · exact he i (Nat.lt_of_succ_lt_succ hi')
      · rintro ⟨hv, he⟩
        exact ⟨he 0 (by simp), fun i hi' => hv (i+1) (Nat.succ_lt_succ hi'),
          fun i hi' => he (i+1) (Nat.succ_lt_succ hi')⟩

open Classical in
private noncomputable def vertex (p : ℕ × ℕ × M) : Bool := decide (Sink p.2.2)

open Classical in
private noncomputable def edge (p q : ℕ × ℕ × M) : Bool := decide (Sink (p.2.2 * q.2.2))

variable {X S : Type} {A : Partition X M} {x : X}

private theorem at_start {s : ℕ} (hs : s ∈ A.starts x) :
    (A.locate x s).2.2 = A.pay x s := by
  rw [locate, start_of_mem (mem_starts.1 hs).1]

private theorem check_atom (h : MinimalLayer P) (hn : A.lo < A.hi)
    (hp : ∀ s ∈ A.starts x, P (A.pay x s)) :
    NeighborOr.target A vertex edge (A.lo, A.hi) x ≠ true ↔
      ¬Sink ((hostList A x).map (A.pay x)).prod := by
  classical
  have hl := hostList_length_pos (x := x) hn
  have hm : ∀ b ∈ (hostList A x).map (A.pay x), P b := by
    simp only [List.forall_mem_map]
    exact fun s hs => hp s (mem_hostList.1 hs)
  rw [list_test h _ hm (by simp [List.ne_nil_of_length_pos hl])]
  simp only [List.length_map, List.getElem_map, NeighborOr.target, ne_eq,
    decide_eq_true_eq, not_exists, not_and]
  have hs (i : ℕ) (hi : i < (hostList A x).length) :
      (hostList A x)[i] ∈ A.starts x := mem_hostList.1 (List.getElem_mem hi)
  have hsub (i : ℕ) (hi : i < (hostList A x).length) :
      (hostList A x)[i] ∈ NeighborOr.subStarts A x (A.lo, A.hi) :=
    Finset.mem_filter.2 ⟨hs i hi, lo_le_of_mem (mem_starts.1 (hs i hi)).1,
      (mem_starts.1 (hs i hi)).2⟩
  constructor
  · intro hh
    constructor
    · intro i hi hz
      apply hh _ (hsub i hi)
      left
      simpa [vertex, at_start (hs i hi)]
    · intro i hi hz
      apply hh _ (hsub i (by omega))
      right
      rw [nextB, ← hostList_succ hi]
      refine ⟨(mem_starts.1 (hs _ hi)).2, ?_⟩
      simpa [edge, at_start (hs i (by omega)), at_start (hs _ hi)]
  · rintro ⟨hv, he⟩ s hsub' hh
    have hs' := (Finset.mem_filter.1 hsub').1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_hostList.2 hs')
    rcases hh with hh | ⟨hlt, hh⟩
    · apply hv i hi
      simpa [vertex, at_start (hs i hi)] using hh
    · change A.stop x (hostList A x)[i] < A.hi at hlt
      have hi' : i + 1 < (hostList A x).length := by
        by_contra hn'
        have idx : i = (hostList A x).length - 1 := by omega
        subst i
        rw [stop_hostList_last hl] at hlt
        exact (lt_irrefl _) hlt
      apply he i hi'
      rw [nextB, ← hostList_succ hi'] at hh
      simpa [edge, at_start (hs i hi), at_start (hs _ hi')] using hh

private def payloads (A : Partition X M) (x : X) := (hostList A x).map (A.pay x)

private theorem endpoints (h : MinimalLayer P) (hn : A.lo < A.hi)
    (hp : ∀ s ∈ A.starts x, P (A.pay x s))
    (hs : ¬Sink (payloads A x).prod) :
    REq (A.locate x A.lo).2.2 (payloads A x).prod ∧
    LEq (A.locate x (A.hi-1)).2.2 (payloads A x).prod := by
  have hl := hostList_length_pos (x := x) hn
  have hne : payloads A x ≠ [] := by simp [payloads, List.ne_nil_of_length_pos hl]
  have hmem (b) (hb : b ∈ payloads A x) : P b := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    exact hp _ (mem_hostList.mp hs)
  have h1 : (A.locate x A.lo).2.2 = (payloads A x).head hne := by
    rw [locate_lo_payload hl, List.head_eq_getElem]
    simp [payWord, payloads]
  have h2 : (A.locate x (A.hi-1)).2.2 = (payloads A x).getLast hne := by
    rw [locate_last_payload hl, List.getLast_eq_getElem]
    simp [payWord, payloads]
  rw [h1, h2]
  constructor
  · refine rEq_list_prod hne (h _ (hmem _ (List.head_mem hne)) _ ?_ hs)
    exact mem_twoIdeal_iff_subset.mp (mem_twoIdeal.mpr ⟨1, (payloads A x).tail.prod, by
      rw [one_mul, ← List.prod_cons, List.cons_head_tail]⟩)
  · refine lEq_list_prod hne (h _ (hmem _ (List.getLast_mem hne)) _ ?_ hs)
    exact mem_twoIdeal_iff_subset.mp (mem_twoIdeal.mpr ⟨(payloads A x).dropLast.prod, 1, by
      rw [mul_one, ← List.prod_concat, List.concat_eq_append, List.dropLast_append_getLast]⟩)

private theorem profile_product [Fintype X] [DecidableEq S] {n : ℕ} {read : X → Fin n → S}
    (h : MinimalLayer P) (hn : A.lo < A.hi)
    (hp : ∀ x s, s ∈ A.starts x → P (A.pay x s))
    {c : ℝ} (hc : 0 ≤ c) (hloc : A.HasLocator read c) :
    HasProfile read (fun x => (payloads A x).prod)
      (fun _ => 10^8 * c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ)) := by
  classical
  have hf := hloc A.lo le_rfl hn
  have hl := hloc (A.hi - 1) (by omega) (by omega)
  have hb := NeighborOr.hasProfile_neighborOr hloc hc vertex edge
  refine ((hb.pair (hf.pair hl)).output _ ?_).mono ?_
  · intro x y hxy
    obtain ⟨ht, hfirst, hlast⟩ := (show _ ∧ _ ∧ _ from by
      simpa only [Prod.mk.injEq] using hxy)
    have he : ¬Sink (payloads A x).prod ↔ ¬Sink (payloads A y).prod := by
      unfold payloads
      rw [← check_atom h hn (hp x), ← check_atom h hn (hp y), ht]
    by_cases hx : Sink (payloads A x).prod
    · exact hx.unique (not_not.mp fun hy => he.mpr hy hx)
    obtain ⟨h1,h2⟩ := endpoints h hn (hp x) hx
    obtain ⟨h3,h4⟩ := endpoints h hn (hp y) (he.mp hx)
    rw [hfirst] at h1
    rw [hlast] at h2
    exact eq_of_rEq_of_lEq (rEq_trans (rEq_symm h1) h3) (lEq_trans (lEq_symm h2) h4)
  · intro x
    have hb' (p : ℕ) (hp' : A.lo ≤ p) :
        c * Real.sqrt (A.mass x p : ℝ) ≤ c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (mass_le_host hp'))) hc
    linarith [hb' A.lo le_rfl, hb' (A.hi-1) (by omega),
      mul_nonneg hc (Real.sqrt_nonneg ((A.hi - A.lo : ℕ) : ℝ))]

section Hull
variable {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection M W]
  {a : W} {B : ℝ}

/-- A layer is specified by the class of a projected product. -/
private theorem projectedLayer (hB : DiagonalRootFamily W B) (hb : 1 ≤ B)
    (hF : ProjectedAbove M a B)
    (h : MinimalLayer (fun b : M => twoIdeal (HullProjection.project b) = twoIdeal a)) :
    ProjectedFamily M a (10^15 * B) := by
  intro S _ _ letter X _ n read hx
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (HasProfile.const read (fun x => wprod letter read x 0 0) fun x y => ?_).mono
      fun _ => ?_
    · simp [wprod, rangeProd]
    · simp
  obtain ⟨D, hD, hD2⟩ : ∃ D : ℕ, n ≤ 2 ^ D ∧ 2 ^ D < 2 * n := by
    refine ⟨Nat.clog 2 n, Nat.le_pow_clog one_lt_two n, ?_⟩
    rcases Nat.lt_or_ge 1 n with h | h
    · have h1 := Nat.pow_pred_clog_lt_self one_lt_two h
      obtain ⟨m, hm⟩ : ∃ m, Nat.clog 2 n = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h)).symm⟩
      rw [hm] at h1 ⊢
      change 2 ^ m < n at h1
      rw [pow_succ]
      omega
    · obtain rfl : n = 1 := by omega
      simp [Nat.clog_one_right]
  have hlh := hasProfile_lastHull (D := D) (a := a) (letter := letter) (read := read) hB
    (lo := 0) le_rfl
  have h2 := hlh.seq (g := fun x => wprod letter read x 0 n)
    (d := fun _ => 10^8 * (16 * scanConst B B) * Real.sqrt ((2 ^ (D + 1) : ℕ) : ℝ)) fun o => by
      rcases o with _ | q
      · have hemp : ∀ z : {x // lastHull (D := D) a letter read x 0 (2 ^ D) = none}, False :=
          fun z => by
            obtain ⟨q, hq⟩ := exists_lastHull (hx z.1 : InClass a letter read z.1) hD
            exact Option.some_ne_none q ((z.2.symm.trans (lastHull_root_eq_some_iff.2 hq)).symm)
        exact (HasProfile.const
          (fun z : {x // lastHull (D := D) a letter read x 0 (2 ^ D) = none} => read z.1)
          (fun z => wprod letter read z.1 0 n) fun z w => (hemp z).elim).mono
            fun z => (hemp z).elim
      · have hl := (hasStrongInterface_lastHull hB hB.nonneg hF
          (fun x => (hx x : InClass a letter read x)) q).1
        have hh := profile_product (A := macroPart a letter
            (fun z : {x // lastHull a letter read x 0 (2 ^ D) = some q} => read z.1) q) h
          (by change 0 < 2 ^ (D+1); positivity)
          (fun z s hs => class_source (letter := letter) (read := read) (x := z.1)
            (a := a) (q := q) (hx z.1) (lastHull_root_eq_some_iff.1 z.2) hs)
          (mul_nonneg (by norm_num) (scanConst_nonneg hB.nonneg hB.nonneg)) hl
        have hp (z : {x // lastHull a letter read x 0 (2 ^ D) = some q}) :
            (payloads (macroPart a letter (fun z : {x // lastHull a letter read x 0 (2 ^ D) =
              some q} => read z.1) q) z).prod = wprod letter read z.1 0 n := by
          change (macroWord a letter read q z.1).prod = _
          rw [macroWord_prod, wprod_clip 0 (2 ^ D), Nat.zero_min, min_eq_right hD]
        exact hh.ofKer (fun z w => by rw [hp, hp])
  refine (h2.output (fun x => wprod letter read x 0 n) fun x y hxy =>
    congrArg Prod.snd hxy).mono fun _ => ?_
  rw [Nat.sub_zero]
  have hDL : Real.sqrt ((2 ^ D : ℕ) : ℝ) ≤ Real.sqrt ((2 ^ (D + 1) : ℕ) : ℝ) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : D ≤ D+1))
  have hLn : Real.sqrt ((2 ^ (D + 1) : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : 2 ^ (D + 1) ≤ 4 * n := by rw [pow_succ]; omega
    have h' : ((2 ^ (D + 1) : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast this
    linarith
  unfold scanConst
  linarith [mul_le_mul_of_nonneg_left hDL hB.nonneg,
    mul_le_mul_of_nonneg_left hLn hB.nonneg,
    mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg ((2 ^ (D + 1) : ℕ) : ℝ)),
    mul_nonneg hB.nonneg (Real.sqrt_nonneg n)]
end Hull

/-- Removing all minimal nonzero classes at once costs a universal constant. -/
theorem layer {I : ReesIdeal M} (h : MinimalLayer (· ∈ I.carrier))
    {B : ℝ} (hB : DiagonalRootFamily (ReesQuot I) B) (hb : 1 ≤ B) :
    DiagonalRootFamily M (10^16 * B) := by
  classical
  let cfg : HullProjection M (ReesQuot I) := ⟨ReesQuot.projHom I⟩
  let z : ReesQuot I := ReesQuot.zero
  have hz : Sink z := fun y => ⟨ReesQuot.zero_mul y, ReesQuot.mul_zero y⟩
  have ha : ProjectedAbove M z B := by
    intro b hlt S _ _ letter X _ n read hx
    have hd := hB.promise (fun s => ReesQuot.proj I (letter s)) read
    refine hd.ofKer fun x y => ?_
    change dprod letter read x 0 n = dprod letter read y 0 n ↔ _
    have hn : ReesQuot.proj I (wprod letter read x 0 n) ≠ z := by
      intro he
      have hx' := hx x
      rw [← project_wprod, show HullProjection.project (wprod letter read x 0 n) = z from he] at hx'
      exact hlt.2 hx'.symm.subset
    rw [← project_wprod, ← project_wprod]
    exact ReesQuot.proj_eq_iff_of_ne_zero hn
  have hmin : MinimalLayer (fun b : M => twoIdeal (HullProjection.project b) = twoIdeal z) := by
    intro b he
    exact h b (ReesQuot.proj_eq_zero_iff.mp (hz.eq_of_le he.subset))
  have hL := projectedLayer hB hb ha hmin
  intro S _ _ letter n
  let read := id (α := Fin n → S)
  have hq := hB.promise (fun s => ReesQuot.proj I (letter s)) read
  have hp := hq.seq (g := fun x => wprod letter read x 0 n)
    (d := fun _ => 10^15 * B * Real.sqrt n) fun b => by
      by_cases hh : b = z
      · subst b
        exact hL S letter _ n _ fun y => congrArg twoIdeal y.2
      · refine (HasProfile.const _ _ fun x y => ?_).mono fun _ =>
          mul_nonneg (mul_nonneg (by norm_num) hB.nonneg) (Real.sqrt_nonneg _)
        have hx : HullProjection.project (wprod letter read x.1 0 n) = b :=
          (project_wprod _ _).trans x.2
        have hy : HullProjection.project (wprod letter read y.1 0 n) = b :=
          (project_wprod _ _).trans y.2
        exact (ReesQuot.proj_eq_iff_of_ne_zero (I := I)
          (a := wprod letter read x.1 0 n) (fun e => hh (hx.symm.trans e))).mp (hx.trans hy.symm)
  refine HasDual.of_hasDualOn_id ((hp.output (fun x => wprod letter read x 0 n)
    fun x y he => congrArg Prod.snd he).hasDualOn fun x => ?_)
  linarith [mul_nonneg hB.nonneg (Real.sqrt_nonneg n)]

/-- Base case in which every class is minimal above the possible sink. -/
theorem layer_all (h : MinimalLayer (M := M) (fun _ => True)) :
    DiagonalRootFamily M (10^15) := by
  classical
  let cfg : HullProjection M Unit := ⟨1⟩
  have hU : DiagonalRootFamily Unit 1 := by
    intro S _ _ l n
    exact (hasDual_const fun _ _ => Subsingleton.elim _ _).mono (by positivity)
  have ha : ProjectedAbove M () 1 := by
    intro b hb
    cases b
    exact False.elim (hb.2 (Finset.Subset.refl _))
  have hp := projectedLayer hU le_rfl ha (fun b _ => h b trivial)
  rw [mul_one] at hp
  intro S _ _ l n
  exact HasDual.of_hasDualOn_id
    ((hp S l (Fin n → S) n id fun _ => congrArg twoIdeal (Subsingleton.elim _ _)).hasDualOn
      fun _ => le_rfl)

end MonoidProduct.Sharp
