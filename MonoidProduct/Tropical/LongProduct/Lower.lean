import MonoidProduct.Tropical.LongProduct.Packing
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# The operational lower bound from a single-entry adversary

Theorems below concern total products on a finite matrix alphabet.
The input to the reduction may have an arbitrary finite promise.
The small alphabet and the full physical query model survive the reduction.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset
open scoped Classical

variable {X C I S O V J : Type} {m n k s t r : ℕ}

private theorem transfer [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I] [DecidableEq S]
    [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] [Nonempty O] [DecidableEq O]
    (read : X → I → S) (f : X → Trop) (R : (C → X) → J → V) (P : (J → V) → O)
    (hR : LocalReads read R)
    (hd : ∀ x y, P (R x) = P (R y) → ∀ c, f (x c) = f (y c)) :
    7 / 1376 * ((Fintype.card C : ℝ) * advPMOn read f) ≤ (qQuery P (1/3) : ℝ) := by
  let g := P ∘ R
  let T := Set.range g
  let : Fintype T := Fintype.ofFinite _
  have : Nonempty T := ⟨Set.rangeFactorization g (Classical.arbitrary _)⟩
  let clip : O → T := fun y => if h : y ∈ T then ⟨y,h⟩ else Classical.arbitrary T
  have hc (x : C → X) : (clip (g x)).val = g x := by
    have h : g x ∈ T := ⟨x,rfl⟩
    simp [clip, h]
  have hdet : ∀ x y, R x = R y → g x = g y := fun x y h => congrArg P h
  have hb := directSum_qQueryOn read f R (fun x => clip (g x)) hR
    (fun x y h => congrArg clip (hdet x y h)) (by
      intro x y h
      exact hd x y ((hc x).symm.trans ((congrArg Subtype.val h).trans (hc y))))
  refine hb.trans (Nat.cast_le.mpr ?_)
  refine (qQueryOn_postcomp_le clip (queryCounts_nonempty hdet (by norm_num))).trans ?_
  exact qQueryOn_comp_read_le_qQuery R P
    (queryCounts_nonempty (fun _ _ h => congrArg P h) (by norm_num))

/-- Padding with unused trailing states preserves every original entry. -/
def widen (d : ℕ) : UTrop k →* UTrop (k + d) where
  toFun A := join A 1 (fun _ _ => ⊥)
  map_one' := join_one k d
  map_mul' A B := by rw [join_diag_mul, one_mul]

lemma integral_widen (d : ℕ) {A : UTrop k} (hA : Integral A) : Integral (widen d A) :=
  integral_join hA integral_one fun _ _ => IsInt.bot

private lemma extend_valid (d : ℕ) {read : X → I → S} {A : Finset (UTrop k)}
    {v : Program X k} (h : Valid read A v) :
    Valid read (A.image (widen d)) (v.map fun l x => widen d (l x)) := by
  have hinj : Function.Injective (widen (k := k) d) := by
    intro M N he
    ext i j
    have e := congrArg (fun L : UTrop (k+d) => L.val (i.castAdd d) (j.castAdd d)) he
    simpa [widen] using e
  constructor
  · intro l hl x
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
    exact mem_image_of_mem _ (h.mem _ hg _)
  · intro l hl
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
    rcases h.slot g hg with H | ⟨i, hi⟩
    · exact Or.inl fun x y => congrArg (widen d) (H x y)
    · exact Or.inr ⟨i, fun x y => hinj.eq_iff.trans (hi x y)⟩
  · intro M hM
    obtain ⟨N, hN, rfl⟩ := mem_image.mp hM
    exact integral_widen d (h.int N hN)

/-- Lower bound for any output determining the first s rows, in terms of
the adversary bound of a single entry on a finite input promise. -/
theorem packed_projection [Nonempty O] [DecidableEq O] [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype I] [DecidableEq I] [DecidableEq S]
    (read : X → I → S) (A : Finset (UTrop r)) (w : Program X r) (hw : Valid read A w)
    (a z : Fin r) (s t : ℕ) (hk : width s t r ≤ k) (hn : slots s t w.length ≤ n)
    (proj : UTrop k → O) (hproj : ∀ M N, proj M = proj N →
      ∀ i j : Fin k, i.val < s → M.val i j = N.val i j) :
    ∃ F : Finset (UTrop k), F.card ≤ A.card + 2*t + 2*s + 1 ∧ (∀ M ∈ F, Integral M) ∧
      7 / 1376 * ((s : ℝ) * t * advPMOn read (fun x => (run w x).val a z)) ≤
        (qQuery (proj ∘ product F n) (1/3) : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨b,hb⟩ := decoding_floor fun x => (run w x).val a z
  obtain ⟨G,v,hv,hc,hl,he⟩ := rectangle read A w hw a z b s t
  obtain ⟨R,hR,hout⟩ := pad_oracle read (Fin s × Fin t) (extend_valid d hv)
    (n := n) (by simpa [hl] using hn)
  let F := insert (1 : UTrop (width s t r + d)) (G.image (widen d))
  refine ⟨F, (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans hc) 1), ?_, ?_⟩
  · intro M hM
    rcases mem_insert.mp hM with rfl | hM
    · exact integral_one
    · obtain ⟨N, hN, rfl⟩ := mem_image.mp hM
      exact integral_widen d (hv.int N hN)
  have hd : ∀ x y, proj (product F n (R x)) = proj (product F n (R y)) →
      ∀ c : Fin s × Fin t, (run w (x c)).val a z = (run w (y c)).val a z := by
    intro x y H
    unfold F at H
    rw [hout, hout] at H
    have HH : proj (widen d (run v x)) = proj (widen d (run v y)) := by
      simpa [run, map_list_prod, Function.comp_def] using H
    rintro ⟨i,j⟩
    apply hb
    rw [← he, ← he]
    have eh := hproj _ _ HH ((src (1 + (r + t)) t i).castAdd d)
      ((dst s (1 + (r + t)) j).castAdd d) i.isLt
    simpa [widen] using congrArg (fun v : Trop => (↑b : Trop) ⊔ v) eh
  simpa [Fintype.card_prod] using transfer read (fun x => (run w x).val a z)
    R (proj ∘ product F n) hR hd

variable [Fintype X] [DecidableEq X] [Nonempty X] [Fintype I] [DecidableEq I] [DecidableEq S]

/-- Full product on a linear-size enlargement of the original alphabet.
The number of queries gains the direct-sum factor s times t. -/
theorem packed_qQuery
    (read : X → I → S) (A : Finset (UTrop r)) (w : Program X r) (hw : Valid read A w)
    (a z : Fin r) (s t : ℕ) (hk : width s t r ≤ k) (hn : slots s t w.length ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ A.card + 2*t + 2*s + 1 ∧ (∀ M ∈ F, Integral M) ∧
      7 / 1376 * ((s : ℝ) * t * advPMOn read (fun x => (run w x).val a z)) ≤
        (qQuery (product F n) (1/3) : ℝ) :=
  packed_projection read A w hw a z s t hk hn id fun _ _ h i j _ =>
    congrArg (fun R : UTrop k => R.val i j) h

/-- First-row form, with t independent instances. -/
theorem packed_row_qQuery [NeZero k]
    (read : X → I → S) (A : Finset (UTrop r)) (w : Program X r) (hw : Valid read A w)
    (a z : Fin r) (t : ℕ) (hk : width 1 t r ≤ k) (hn : slots 1 t w.length ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ A.card + 2*t + 2 + 1 ∧ (∀ M ∈ F, Integral M) ∧
      7 / 1376 * ((t : ℝ) * advPMOn read (fun x => (run w x).val a z)) ≤
        (qQuery (fun x => (product F n x).val 0) (1/3) : ℝ) := by
  have hp : ∀ M N : UTrop k, M.val 0 = N.val 0 →
      ∀ i j : Fin k, i.val < 1 → M.val i j = N.val i j := by
    intro M N h i j hi
    have hi0 : i = 0 := Fin.ext (show i.val = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi))
    rw [hi0,h]
  simpa [Function.comp_def] using packed_projection read A w hw a z 1 t hk hn
    (fun M => M.val 0) hp

/-- Place a promised entry at the first and last states of a larger
matrix product. Two public letters open and close the selected paths.
Unused states go inside the packet so both endpoints remain fixed. -/
theorem corner_qQuery [NeZero k] (read : X → I → S) (A : Finset (UTrop r))
    (w : Program X r) (hw : Valid read A w) (a z : Fin r)
    (hk : r + 2 ≤ k) (hn : w.length + 2 ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ A.card + 3 ∧ (∀ M ∈ F, Integral M) ∧
      7 / 1376 * advPMOn read (fun x => (run w x).val a z) ≤
        (qQuery (fun x => (product F n x).val 0 ⊤) (1 / 3) : ℝ) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have hk' : k = 1 + (r + d + 1) := by omega
  clear hd
  subst k
  obtain ⟨b,hb⟩ := decoding_floor fun x => (run w x).val a z
  obtain ⟨G,v,hv,hc,hl,he⟩ := batch (m := w.length) (copies Unit read)
    (A.image (widen d)) (extend_valid d hw).int _ (fun i => pull_valid (extend_valid d hw) i)
    (by simp) (fun _ (_ : Fin 1) => True) (fun _ (_ : Fin 1) => True)
    (fun _ _ => ()) (by simp) (a.castAdd d) (fun _ => z.castAdd d) b
  obtain ⟨R,hR,hout⟩ := pad_oracle read Unit hv (n := n)
    (by simpa [hl] using hn)
  let F := insert (1 : UTrop (1 + (r + d + 1))) G
  refine ⟨F,?_,?_,?_⟩
  · have hg : (A.image (widen d)).card ≤ A.card := card_image_le
    simp only [Fintype.card_unit] at hc
    exact (card_insert_le _ _).trans (by omega)
  · intro M hM
    rcases mem_insert.mp hM with rfl | hM
    · exact integral_one
    · exact hv.int M hM
  let P := fun x => (product F n x).val 0 ⊤
  have hs : src (r + d) 1 (0 : Fin 1) = 0 := by apply Fin.ext; simp [src]
  have ht : dst 1 (r + d) (0 : Fin 1) = ⊤ := by
    apply Fin.ext
    simp only [dst, Fin.val_natAdd, Fin.val_zero, Fin.val_top]
    omega
  have hdec (x : Unit → X) :
      (↑b : Trop) ⊔ P (R x) = (↑b : Trop) ⊔ (run w (x ())).val a z := by
    unfold P F
    rw [hout, ← hs, ← ht, he]
    have eh : (widen d (run w (x ()))).val (a.castAdd d) (z.castAdd d) =
        (run w (x ())).val a z := by simp [widen]
    simpa only [run, List.map_map, map_list_prod, Function.comp_def] using
      congrArg (fun t : Trop => (↑b : Trop) ⊔ t) eh
  have H := transfer read (fun x => (run w x).val a z) R P hR (by
    rintro x y h ⟨⟩
    apply hb
    rw [← hdec, ← hdec, h])
  simpa [P] using H

end MonoidProduct.Tropical.LongProduct
