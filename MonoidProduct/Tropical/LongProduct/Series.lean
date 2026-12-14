import MonoidProduct.Tropical.LongProduct.Iteration
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.openClassical false

/-!
# Adding independent numerical answers in one entry

Insert a finite fallback for each copy before linking the copies in
series. Equality of the sum detects any one changed score when the other
inputs agree. This allows the use of the local direct-sum bound.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {m n r : ℕ} {X D I S : Type}

private lemma max_shift (u v z : Trop) : u ⊔ v + z = (u + z) ⊔ (v + z) := by
  rcases le_total u v with h | h
  · rw [sup_eq_right.mpr h, sup_eq_right.mpr (add_le_add_left h _)]
  · rw [sup_eq_left.mpr h, sup_eq_left.mpr (add_le_add_left h _)]

private def fallback (a b : Fin r) (z : ℝ) : UTrop (1 + r) :=
  join 1 1 fun _ j => (if j = a then 0 else ⊥) ⊔ (if j = b then ↑z else ⊥)

private lemma fallback_val (A : UTrop r) (a b : Fin r) (z : ℝ) :
    (fallback a b z * prependStates 1 A).val ((0 : Fin 1).castAdd r) (b.natAdd 1) =
      (↑z : Trop) ⊔ A.val a b := by
  rw [UTrop.val_mul, tmul, split_sup]
  simp only [prependStates, fallback, MonoidHom.coe_mk, OneHom.coe_mk, join_lr, join_rr,
    WithBot.add_bot, Finset.sup_bot, bot_sup_eq]
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    rw [max_shift]
    apply sup_le
    · split
      · next h => simp [h]
      · simp
    · split
      · next h => simp [h, A.isUtri.diag b]
      · simp
  · apply sup_le
    · refine le_trans ?_ (Finset.le_sup (mem_univ b))
      simp [A.isUtri.diag b]
    · refine le_trans ?_ (Finset.le_sup (mem_univ a))
      rw [max_shift]
      exact le_sup_of_le_left (by simp)

private lemma fallback_int (a b : Fin r) {z : ℝ} (hz : ∃ c : ℤ, z = c) :
    Integral (fallback a b z) := by
  obtain ⟨c, rfl⟩ := hz
  refine integral_join integral_one integral_one fun _ j => IsInt.sup ?_ ?_
  · split_ifs
    exacts [IsInt.zero, IsInt.bot]
  · split_ifs
    exacts [IsInt.int c, IsInt.bot]

private lemma on_link (A : UTrop m) (B : UTrop n) (a b : Fin m) (u v : Fin n) :
    (widen n A * bridge (fun i j => i = b ∧ j = u) * prependStates m B).val
      (a.castAdd n) (v.natAdd m) = A.val a b + B.val u v := by
  rw [bridge_score, singleton_sup u _ (by
    intro j h
    simp [h]), singleton_sup b _ (by intro i h; simp [h])]
  simp

private lemma finite_score [Finite X] (read : X → I → S)
    {G : Finset (UTrop r)} {w : Program X r} (h : Valid read G w) (a b : Fin r) :
    ∃ (F : Finset (UTrop (1 + r))) (v : Program X (1 + r)) (u z : Fin (1 + r)) (g : X → ℝ),
      Valid read F v ∧ F.card ≤ G.card + 1 ∧ v.length = w.length + 1 ∧
      (∀ x, (run v x).val u z = ↑(g x)) ∧
      ∀ x y, g x = g y → (run w x).val a b = (run w y).val a b := by
  obtain ⟨B,hBz,hB⟩ := decoding_floor_int (fun x => (run w x).val a b)
  have hg (x : X) : ∃ z : ℝ, (↑B : Trop) ⊔ (run w x).val a b = ↑z :=
    by
      have ht : (⊥ : Trop) < (↑B : Trop) ⊔ (run w x).val a b :=
        (WithBot.bot_lt_coe _).trans_le le_sup_left
      obtain ⟨z,hz⟩ := WithBot.ne_bot_iff_exists.mp ht.ne'
      exact ⟨z, hz.symm⟩
  choose g hg using hg
  have hv := map_valid h (prependStates 1) (by
    intro M N he
    ext i j
    simpa [prependStates] using congrArg
      (fun L : UTrop (1 + r) => L.val (i.natAdd 1) (j.natAdd 1)) he)
    (fun _ hM => integral_prepend 1 hM)
  refine ⟨insert (fallback a b B) (G.image (prependStates 1)),
    (fun _ => fallback a b B) :: w.map (fun l x => prependStates 1 (l x)),
    (0 : Fin 1).castAdd r, b.natAdd 1, g, ⟨?_,?_,?_⟩,
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1), by simp, ?_, ?_⟩
  · intro l hl x
    rcases List.mem_cons.mp hl with rfl | hl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hv.mem _ hl _)
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact Or.inl fun _ _ => rfl
    · exact hv.slot _ hl
  · intro M hM
    rcases mem_insert.mp hM with rfl | hM
    · exact fallback_int a b hBz
    · exact hv.int M hM
  · intro x
    simpa only [run, List.map_cons, List.prod_cons, List.map_map, Function.comp_def,
      map_list_prod] using (fallback_val (run w x) a b B).trans (hg x)
  · intro x y he
    apply hB
    rw [hg, hg, he]

private lemma series_list {G : Finset (UTrop r)} {w : Program X r}
    {read : X → I → S} (hw : Valid read G w) (a b : Fin r)
    {f : X → ℝ} (he : ∀ x, (run w x).val a b = ↑(f x)) (L : List D) :
    ∃ (k : ℕ) (F : Finset (UTrop k)) (v : Program (D → X) k) (i j : Fin k),
      Valid (copies D read) F v ∧ k = L.length * r + 1 ∧
      F.card ≤ L.length * (G.card + 1) ∧ v.length = L.length * (w.length + 1) ∧
      ∀ x, (run v x).val i j = ↑((L.map fun d => f (x d)).sum) := by
  induction L with
  | nil =>
    refine ⟨1, ∅, [], 0, 0, ⟨by simp, by simp, by simp⟩, ?_⟩
    simp [run, tone]
  | cons d L ih =>
    obtain ⟨k,F,v,i,j,hv,hk,hc,hl,hout⟩ := ih
    obtain ⟨P,u,hu,hp,hl',hx⟩ :=
      connect (pull_valid hw d) hv (fun p q => p = b ∧ q = i)
    refine ⟨r + k, P, u, a.castAdd k, j.natAdd r, hu, ?_, ?_, ?_, ?_⟩
    · rw [hk, List.length_cons, add_mul, one_mul]
      omega
    · rw [List.length_cons, add_mul, one_mul]
      omega
    · rw [hl', hl, List.length_map, List.length_cons, add_mul, one_mul]
      omega
    · intro x
      rw [hx, on_link, hout, List.map_cons, List.sum_cons, WithBot.coe_add, ← he]
      simp only [run, List.map_map, Function.comp_def]

/-- Numerical direct sum in a single entry. The cost of each copy is one
extra state and two extra time slots. No state or weight depends on the
input bits outside its own copy. -/
theorem series [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype I] [DecidableEq I] [DecidableEq S]
    {G : Finset (UTrop r)} {w : Program X r} {read : X → I → S}
    (hinj : Function.Injective read) (hw : Valid read G w) (a b : Fin r) (s : ℕ) :
    ∃ (F : Finset (UTrop (s * (1 + r) + 1)))
      (v : Program (Fin s → X) (s * (1 + r) + 1)) (i j : Fin (s * (1 + r) + 1)),
      Valid (copies (Fin s) read) F v ∧
      F.card ≤ s * (G.card + 2) ∧ v.length = s * (w.length + 2) ∧
      (s : ℝ) * advPMOn read (fun x => (run w x).val a b) ≤
        advPMOn (copies (Fin s) read) (fun x => (run v x).val i j) := by
  obtain ⟨A,u,p,q,f,hu,ha,hl,he,hf⟩ := finite_score read hw a b
  obtain ⟨k,F,v,i,j,hv,hk,hc,hl',ho⟩ := series_list hu p q he (univ : Finset (Fin s)).toList
  simp only [length_toList, card_univ, Fintype.card_fin] at hk hc hl'
  subst k
  refine ⟨F,v,i,j,hv,hc.trans (Nat.mul_le_mul_left _ (by omega)),by rw [hl',hl],?_⟩
  have hr : Function.Injective (copies (Fin s) read) := by
    intro x y h
    funext c
    exact hinj (funext fun t => congrFun h (c,t))
  conv_lhs => lhs; rw [← Fintype.card_fin s]
  refine directSum_local read _ _ _ (fun q => Or.inr ⟨q.1, q.2, fun _ _ => Iff.rfl⟩)
    (fun x y h => by rw [hr h]) ?_
  intro x y h c ht
  apply hf
  rw [ho, ho, WithBot.coe_eq_coe,
    ← List.sum_toFinset _ (nodup_toList _), ← List.sum_toFinset _ (nodup_toList _),
    toList_toFinset, ← add_sum_erase _ _ (mem_univ c), ← add_sum_erase _ (fun d => f (y d))
      (mem_univ c)] at h
  have hrest : ∑ d ∈ univ.erase c, f (x d) = ∑ d ∈ univ.erase c, f (y d) :=
    sum_congr rfl fun d hd => congrArg f (ht d (ne_of_mem_erase hd))
  rw [hrest] at h
  exact add_right_cancel h

end MonoidProduct.Tropical.LongProduct
