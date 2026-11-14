import MonoidProduct.Tropical.Block.RootFiber

set_option linter.style.header false

/-!
# One class step of the block theorem

The class step of `main:block-product` of `square-root-products-and-optimization.tex`: from the
diagonal square-root family `A` and the weighted products of the strictly higher `J`-classes
`C`, the weighted products of a class, with coefficient `stepConst cfg A C`, of the form
`K_cfg (1 + P_cfg T_k) (1 + A + C)` of `alg:finite-recurrence`.  The layers are composed on
their exact shared histories, each followed by one output mask:

* `hasProfile_labelFiber`: on a promise with last hull `q` and fixed prepared labels, the
  inflated root context (`mass:inflation`, cost `4 k c √L`), then the root fibers
  (`hasProfile_rootFiber`);
* `hasProfile_lastFiber`: on a promise with last hull `q`, the first and last macroletters by the
  containing locator, then the label fibers;
* `classFamily_step`: the paid last-hull search of the root window (`80 A √(2^D)`), then the
  fibers of each last hull.  The host is the window `[0, 2^D)` with `D = ⌈log₂ n⌉`, so the tick
  mass `2^(D+1)` is less than `4n`; the empty word is a constant.

No regularity of the class is used: the stream reduction holds for every class once the
macroletters and their product lie in it, so the nonregular classes need no separate case
(`classFamily_of_nonregular` gives them a smaller coefficient, which is not needed here).
-/

namespace MonoidProduct.BlockTriangular.Hulls

open Finset MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.HiddenAtoms.Unitriangular MonoidProduct.Tropical.ExactHistory

variable {cfg : BlockConfig} {S X : Type} {n D : ℕ} {a : cfg.Diag}
  {letter : S → BlockLetter cfg} {read : X → Fin n → S} {q : DyadicNode D}

/-- The configuration-free part of the layer coefficient. -/
private theorem cs_base_le {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    10 ^ 8 * ((cfg.k : ℝ) + 1) ^ 2 * (1 + A + C) ≤ blockCoef cfg A C := by
  have hu : 1 ≤ 1 + (Fintype.card (ObjIdx cfg) : ℝ) * utriConst cfg.k := by
    have h1 := utriConst_nonneg cfg.k
    have h2 : (0 : ℝ) ≤ Fintype.card (ObjIdx cfg) := Nat.cast_nonneg _
    nlinarith
  have hp : 0 ≤ 10 ^ 8 * ((cfg.k : ℝ) + 1) ^ 2 * (1 + A + C) :=
    mul_nonneg (by positivity) (by linarith)
  calc 10 ^ 8 * ((cfg.k : ℝ) + 1) ^ 2 * (1 + A + C)
      = (10 ^ 8 * ((cfg.k : ℝ) + 1) ^ 2 * (1 + A + C)) * 1 := by ring
    _ ≤ (10 ^ 8 * ((cfg.k : ℝ) + 1) ^ 2 * (1 + A + C)) *
        (1 + (Fintype.card (ObjIdx cfg) : ℝ) * utriConst cfg.k) :=
      mul_le_mul_of_nonneg_left hu hp
    _ = blockCoef cfg A C := by unfold blockCoef; ring

/-- **The label fibers**: on a promise in the class with last hull `q` and fixed prepared labels,
the inflated root context and then its fibers. -/
theorem hasProfile_labelFiber [Finite S] [DecidableEq S] [Fintype X] {A C : ℝ}
    (hA : DiagonalRootFamily cfg.Diag A) (hC : 0 ≤ C) (hF : AboveFamily cfg a C)
    (hD : n ≤ 2 ^ D) (hx : ∀ x, InClass a letter read x) (hq : ∀ x, IsLastHull a letter read x q)
    {first last : cfg.Diag}
    (hf : ∀ x, BlockLetter.diagHom ((macroPart a letter read q).locate x 0).2.2 = first)
    (hl : ∀ x, BlockLetter.diagHom
      ((macroPart a letter read q).locate x (2 ^ (D + 1) - 1)).2.2 = last) :
    HasProfile read (fun x => wprod letter read x 0 n)
      (fun _ => 3 * blockCoef cfg A C * Real.sqrt ((2 ^ (D + 1) : ℕ) : ℝ)) := by
  classical
  have hsc := scanConst_nonneg hA.nonneg hC
  have hS := hasStrongInterface_macroPart hA hC hF hx hq
  have h1 := hS.1.hasProfile_rootCtx (mul_nonneg (by norm_num) hsc) cfg.k
  have h2 := h1.seq (g := fun x => wprod letter read x 0 n)
    (d := fun _ => blockCoef cfg A C * Real.sqrt ((2 ^ (D + 1) : ℕ) : ℝ)) fun uv => by
      obtain ⟨u, v⟩ := uv
      exact hasProfile_rootFiber hA hC hF hD hx hq hf hl u v
  refine (h2.output (fun x => wprod letter read x 0 n) fun x y hxy =>
    congrArg Prod.snd hxy).mono fun _ => ?_
  have hL : (macroPart a letter read q).hi - (macroPart a letter read q).lo = 2 ^ (D + 1) :=
    Nat.sub_zero _
  rw [hL]
  have hb := cs_base_le (cfg := cfg) hA.nonneg hC
  have hs := Real.sqrt_nonneg ((2 ^ (D + 1) : ℕ) : ℝ)
  have hk : 128 * (cfg.k : ℝ) * scanConst A C ≤ blockCoef cfg A C := by
    unfold scanConst
    have hk0 : (0 : ℝ) ≤ cfg.k := Nat.cast_nonneg _
    have h1AC : 0 ≤ 1 + A + C := by linarith [hA.nonneg]
    nlinarith [mul_nonneg hk0 h1AC, mul_nonneg (mul_nonneg hk0 hk0) h1AC]
  nlinarith [mul_le_mul_of_nonneg_right hk hs]

/-- **The last-hull fibers**: on a promise in the class with last hull `q`, the first and last
macroletters by the containing locator, and then the label fibers. -/
theorem hasProfile_lastFiber [Finite S] [DecidableEq S] [Fintype X] {A C : ℝ}
    (hA : DiagonalRootFamily cfg.Diag A) (hC : 0 ≤ C) (hF : AboveFamily cfg a C)
    (hD : n ≤ 2 ^ D) (hx : ∀ x, InClass a letter read x)
    (hq : ∀ x, IsLastHull a letter read x q) :
    HasProfile read (fun x => wprod letter read x 0 n)
      (fun _ => 7 * blockCoef cfg A C * Real.sqrt ((2 ^ (D + 1) : ℕ) : ℝ)) := by
  classical
  have hsc := scanConst_nonneg hA.nonneg hC
  have hS := hasStrongInterface_macroPart hA hC hF hx hq
  have hpos : 0 < 2 ^ (D + 1) := Nat.two_pow_pos _
  have h0 := hS.1 0 le_rfl hpos
  have h1 := hS.1 (2 ^ (D + 1) - 1) (Nat.zero_le _) (by
    change 2 ^ (D + 1) - 1 < 2 ^ (D + 1)
    omega)
  have hp := (h0.pair h1).seq (g := fun x => wprod letter read x 0 n)
    (d := fun _ => 3 * blockCoef cfg A C * Real.sqrt ((2 ^ (D + 1) : ℕ) : ℝ)) fun o =>
      hasProfile_labelFiber (q := q) hA hC hF hD (fun z => hx z.1) (fun z => hq z.1)
        (first := BlockLetter.diagHom o.1.2.2) (last := BlockLetter.diagHom o.2.2.2)
        (fun z => congrArg (fun p => BlockLetter.diagHom p.1.2.2) z.2)
        (fun z => congrArg (fun p => BlockLetter.diagHom p.2.2.2) z.2)
  refine (hp.output (fun x => wprod letter read x 0 n) fun x y hxy =>
    congrArg Prod.snd hxy).mono fun x => ?_
  have hs : ∀ p, Real.sqrt ((macroPart a letter read q).mass x p : ℝ) ≤
      Real.sqrt ((2 ^ (D + 1) : ℕ) : ℝ) := fun p => by
    apply Real.sqrt_le_sqrt
    have h := mass_le_host (A := macroPart a letter read q) (x := x) (Nat.zero_le p)
    exact_mod_cast h
  have hb := cs_base_le (cfg := cfg) hA.nonneg hC
  have hc : 64 * scanConst A C ≤ blockCoef cfg A C := by
    unfold scanConst
    have hk : (0 : ℝ) ≤ ((cfg.k : ℝ) + 1) ^ 2 - 1 := by
      have : (0 : ℝ) ≤ cfg.k := Nat.cast_nonneg _
      nlinarith
    have h1AC : 0 ≤ 1 + A + C := by linarith [hA.nonneg]
    nlinarith [mul_nonneg hk h1AC]
  have h16 : 0 ≤ 16 * scanConst A C := mul_nonneg (by norm_num) hsc
  nlinarith [mul_le_mul_of_nonneg_left (hs 0) h16,
    mul_le_mul_of_nonneg_left (hs (2 ^ (D + 1) - 1)) h16,
    mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg ((2 ^ (D + 1) : ℕ) : ℝ))]

/-- **The coefficient of one class step** (`alg:finite-recurrence`). -/
noncomputable def stepConst (cfg : BlockConfig) (A C : ℝ) : ℝ := 30 * blockCoef cfg A C

/-- **One class step** (`main:block-product`): from the diagonal square-root family and the
weighted products of the strictly higher classes, the weighted products of the class of `a`,
with coefficient `stepConst cfg A C`, fixed before the alphabet and the length. -/
theorem classFamily_step {A C : ℝ} (hA : DiagonalRootFamily cfg.Diag A) (hC : 0 ≤ C)
    (hF : AboveFamily cfg a C) : ClassFamily cfg a (stepConst cfg A C) := by
  intro S _ _ letter X _ n read hx
  classical
  have hβ := cs_base_le (cfg := cfg) hA.nonneg hC
  have hβ0 : 0 ≤ blockCoef cfg A C := blockCoef_nonneg cfg hA.nonneg hC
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
  have hlh := hasProfile_lastHull (D := D) (a := a) (letter := letter) (read := read) hA
    (lo := 0) le_rfl
  have h2 := hlh.seq (g := fun x => wprod letter read x 0 n)
    (d := fun _ => 7 * blockCoef cfg A C * Real.sqrt ((2 ^ (D + 1) : ℕ) : ℝ)) fun o => by
      rcases o with _ | q
      · have hemp : ∀ z : {x // lastHull (D := D) a letter read x 0 (2 ^ D) = none}, False :=
          fun z => by
            obtain ⟨q, hq⟩ := exists_lastHull (hx z.1 : InClass a letter read z.1) hD
            exact Option.some_ne_none q ((z.2.symm.trans (lastHull_root_eq_some_iff.2 hq)).symm)
        exact (HasProfile.const
          (fun z : {x // lastHull (D := D) a letter read x 0 (2 ^ D) = none} => read z.1)
          (fun z => wprod letter read z.1 0 n) fun z => (hemp z).elim).mono
            fun z => (hemp z).elim
      · exact hasProfile_lastFiber hA hC hF hD (fun z => hx z.1)
          fun z => lastHull_root_eq_some_iff.1 z.2
  refine (h2.output (fun x => wprod letter read x 0 n) fun x y hxy =>
    congrArg Prod.snd hxy).mono fun _ => ?_
  rw [Nat.sub_zero]
  have hDL : Real.sqrt ((2 ^ D : ℕ) : ℝ) ≤ Real.sqrt ((2 ^ (D + 1) : ℕ) : ℝ) := by
    apply Real.sqrt_le_sqrt
    have : 2 ^ D ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hLn : Real.sqrt ((2 ^ (D + 1) : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : 2 ^ (D + 1) ≤ 4 * n := by rw [pow_succ]; omega
    have h' : ((2 ^ (D + 1) : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast this
    linarith
  have hA160 : 160 * A ≤ blockCoef cfg A C := by
    have : (0 : ℝ) ≤ cfg.k := Nat.cast_nonneg _
    have h1AC : 0 ≤ 1 + A + C := by linarith [hA.nonneg]
    nlinarith [mul_nonneg (mul_nonneg this this) h1AC, mul_nonneg this h1AC, hA.nonneg]
  unfold stepConst
  nlinarith [mul_le_mul_of_nonneg_left hDL (mul_nonneg (by norm_num : (0 : ℝ) ≤ 160) hA.nonneg),
    mul_le_mul_of_nonneg_right hA160 (Real.sqrt_nonneg ((2 ^ (D + 1) : ℕ) : ℝ)),
    mul_le_mul_of_nonneg_left hLn hβ0]

end MonoidProduct.BlockTriangular.Hulls
