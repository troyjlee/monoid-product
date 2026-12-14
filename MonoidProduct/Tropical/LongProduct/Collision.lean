import MonoidProduct.Tropical.LongProduct.Lower
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# A tropical gate for bipartite graph collision

A point table, a public incidence matrix and a line table compose to
a single scalar. The two tables need only distinguish zero from strictly
negative values. In particular, clipping the table entries at -1 is safe.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Finset
open scoped Classical

variable {m n d r s : ℕ} {X I S : Type}

/-- Reserve m unused states before a word. -/
def prependStates (m : ℕ) : UTrop n →* UTrop (m + n) where
  toFun B := join 1 B (fun _ _ => ⊥)
  map_one' := join_one m n
  map_mul' A B := by rw [join_diag_mul, one_mul]

/-- A single public letter encodes an arbitrary bipartite relation. -/
def bridge (R : Fin m → Fin n → Prop) : UTrop (m + n) :=
  join 1 1 (fun i j => if R i j then 0 else ⊥)

lemma integral_prepend (m : ℕ) {B : UTrop n} (hB : Integral B) :
    Integral (prependStates m B) :=
  integral_join integral_one hB fun _ _ => IsInt.bot

lemma integral_bridge (R : Fin m → Fin n → Prop) : Integral (bridge R) := by
  refine integral_join integral_one integral_one fun i j => ?_
  split_ifs
  exacts [IsInt.zero, IsInt.bot]

private lemma distribute (f : Fin m → Trop) (a : Trop) :
    univ.sup f + a = univ.sup (fun i => f i + a) := by
  by_cases h : (univ : Finset (Fin m)).Nonempty
  · obtain ⟨i, hi, he⟩ := exists_mem_eq_sup _ h f
    refine le_antisymm ?_ (Finset.sup_le fun j hj =>
      add_le_add_left (Finset.le_sup (f := f) hj) _)
    rw [he]
    exact Finset.le_sup (f := fun j => f j + a) hi
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- All useful paths take the unique public bridge between the tables. -/
lemma bridge_score (A : UTrop m) (B : UTrop n) (R : Fin m → Fin n → Prop)
    (a : Fin m) (b : Fin n) :
    (widen n A * bridge R * prependStates m B).val (a.castAdd n) (b.natAdd m) =
      univ.sup fun j => univ.sup fun i =>
        if R i j then A.val a i + B.val j b else ⊥ := by
  rw [UTrop.val_mul, tmul, split_sup]
  simp only [prependStates, MonoidHom.coe_mk, OneHom.coe_mk, join_lr, join_rr,
    WithBot.add_bot, Finset.sup_bot, bot_sup_eq]
  apply congrArg (Finset.sup univ)
  funext j
  rw [UTrop.val_mul, tmul, split_sup]
  simp only [widen, bridge, MonoidHom.coe_mk, OneHom.coe_mk, join_ll, join_lr,
    WithBot.bot_add, Finset.sup_bot, sup_bot_eq, distribute]
  apply congrArg (Finset.sup univ)
  funext i
  split <;> simp

/-- Semantics of a gate answer. A rejected word may have value bottom. -/
def Accepts (a : Trop) (P : Prop) : Prop := a ≤ 0 ∧ (a = 0 ↔ P)

private lemma zero_gt_bot : (⊥ : Trop) < 0 := WithBot.bot_lt_coe _

/-- Clipping at minus one preserves a zero versus negative answer. -/
lemma Accepts.clip {a b : Trop} {P : Prop} (ha : Accepts a P)
    (he : (↑(-1 : ℝ) : Trop) ⊔ b = (↑(-1 : ℝ) : Trop) ⊔ a) : Accepts b P := by
  have hm : (↑(-1 : ℝ) : Trop) < 0 := WithBot.coe_lt_coe.mpr (by norm_num)
  have hb : b ≤ 0 := le_sup_right.trans (he.le.trans (sup_le hm.le ha.1))
  refine ⟨hb, ?_⟩
  have e : b < 0 ↔ a < 0 := by
    have ht := congrArg (fun z : Trop => z < 0) he
    simpa [sup_lt_iff, hm] using ht
  exact (show b = 0 ↔ a = 0 from by
    rw [le_antisymm_iff, le_antisymm_iff, and_iff_right hb, and_iff_right ha.1,
      ← not_lt, ← not_lt, e]).trans ha.2

private lemma accepts_sum {a b : Trop} {P Q : Prop} (ha : Accepts a P) (hb : Accepts b Q) :
    Accepts (a + b) (P ∧ Q) := by
  have h₁ : a + b ≤ a := by simpa using add_le_add_right hb.1 a
  have h₂ : a + b ≤ b := by simpa using add_le_add_left ha.1 b
  refine ⟨h₁.trans ha.1, ?_⟩
  rw [← ha.2, ← hb.2]
  exact ⟨fun h => ⟨le_antisymm ha.1 (h.ge.trans h₁), le_antisymm hb.1 (h.ge.trans h₂)⟩,
    fun h => by rw [h.1, h.2, add_zero]⟩

private lemma accepts_sup {J : Type} [Fintype J] (f : J → Trop) (p : J → Prop)
    (h : ∀ i, Accepts (f i) (p i)) : Accepts (univ.sup f) (∃ i, p i) := by
  have he : univ.sup f ≤ 0 := Finset.sup_le fun i _ => (h i).1
  refine ⟨he, ?_⟩
  rw [le_antisymm_iff, and_iff_right he, Finset.le_sup_iff zero_gt_bot]
  exact exists_congr fun i => by
    rw [and_iff_right (mem_univ _), ← (h i).2, le_antisymm_iff, and_iff_right (h i).1]

/-- The collision gate needs only one marked endpoint from each side. -/
theorem bridge_accepts (A : UTrop m) (B : UTrop n) (a : Fin m) (b : Fin n)
    (u : Fin d → Fin m) (v : Fin d → Fin n)
    (P Q : Fin d → Prop) (E : Fin d → Fin d → Prop)
    (hA : ∀ i, Accepts (A.val a (u i)) (P i)) (hB : ∀ j, Accepts (B.val (v j) b) (Q j)) :
    let R := fun i j => ∃ x y, u x = i ∧ v y = j ∧ E x y
    Accepts ((widen n A * bridge R * prependStates m B).val (a.castAdd n) (b.natAdd m))
      (∃ x y, E x y ∧ P x ∧ Q y) := by
  let R := fun i j => ∃ x y, u x = i ∧ v y = j ∧ E x y
  let p := fun i j => ∃ x y, u x = i ∧ v y = j ∧ E x y ∧ P x ∧ Q y
  have h (i : Fin m) (j : Fin n) :
      Accepts (@ite Trop (R i j) (Classical.propDecidable _)
        (A.val a i + B.val j b) ⊥) (p i j) := by
    split_ifs with he
    · obtain ⟨x, y, rfl, rfl, hxy⟩ := he
      have hs := accepts_sum (hA x) (hB y)
      refine ⟨hs.1, ?_⟩
      constructor
      · intro hh
        exact ⟨x, y, rfl, rfl, hxy, hs.2.mp hh⟩
      · rintro ⟨x', y', hx, hy, _, hx', hy'⟩
        rw [← hx, ← hy]
        exact (accepts_sum (hA x') (hB y')).2.mpr ⟨hx', hy'⟩
    · have hno : ¬ p i j := by
        rintro ⟨x, y, hx, hy, he', _⟩
        exact he ⟨x, y, hx, hy, he'⟩
      exact ⟨bot_le, iff_of_false zero_gt_bot.ne hno⟩
  have hs := accepts_sup _ (fun j => ∃ i, p i j)
    (fun j => accepts_sup _ (fun i => p i j) (fun i => h i j))
  dsimp only
  rw [bridge_score]
  refine ⟨hs.1, hs.2.trans ?_⟩
  constructor
  · rintro ⟨_, _, x, y, _, _, hxy⟩
    exact ⟨x, y, hxy⟩
  · rintro ⟨x, y, hxy⟩
    exact ⟨v y, u x, x, y, rfl, rfl, hxy⟩

/-- An injective monoid embedding preserves the read relation of every slot. -/
lemma map_valid {read : X → I → S} {A : Finset (UTrop m)} {w : Program X m}
    (h : Valid read A w) (f : UTrop m →* UTrop n) (hf : Function.Injective f)
    (hint : ∀ M, Integral M → Integral (f M)) :
    Valid read (A.image f) (w.map fun l x => f (l x)) := by
  constructor
  · intro l hl x
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
    exact mem_image_of_mem _ (h.mem g hg x)
  · intro l hl
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
    rcases h.slot g hg with hp | ⟨i, hi⟩
    · exact Or.inl fun x y => congrArg f (hp x y)
    · exact Or.inr ⟨i, fun x y => hf.eq_iff.trans (hi x y)⟩
  · intro M hM
    obtain ⟨N, hN, rfl⟩ := mem_image.mp hM
    exact hint N (h.int N hN)

/-- Concatenate two programs using a single public relation between their states. -/
lemma connect {read : X → I → S} {A : Finset (UTrop m)} {B : Finset (UTrop n)}
    {w : Program X m} {v : Program X n} (h : Valid read A w) (g : Valid read B v)
    (R : Fin m → Fin n → Prop) :
    ∃ (F : Finset (UTrop (m + n))) (u : Program X (m + n)),
      Valid read F u ∧ F.card ≤ A.card + B.card + 1 ∧ u.length = w.length + v.length + 1 ∧
      ∀ x, run u x = widen n (run w x) * bridge R * prependStates m (run v x) := by
  have hw := map_valid h (widen n) (by
    intro M N he
    ext i j
    simpa [widen] using congrArg
      (fun L : UTrop (m + n) => L.val (i.castAdd n) (j.castAdd n)) he)
    (fun _ hM => integral_widen n hM)
  have hv := map_valid g (prependStates m) (by
    intro M N he
    ext i j
    simpa [prependStates] using congrArg
      (fun L : UTrop (m + n) => L.val (i.natAdd m) (j.natAdd m)) he)
    (fun _ hM => integral_prepend m hM)
  let F := insert (bridge R) (A.image (widen n) ∪ B.image (prependStates m))
  refine ⟨F, (w.map fun l x => widen n (l x)) ++
    ((fun _ => bridge R) :: v.map fun l x => prependStates m (l x)), ?_, ?_, ?_, ?_⟩
  · constructor
    · intro l hl x
      rcases List.mem_append.mp hl with hl | hl
      · exact mem_insert_of_mem (mem_union_left _ (hw.mem _ hl x))
      rcases List.mem_cons.mp hl with rfl | hl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_right _ (hv.mem _ hl x))
    · intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact hw.slot _ hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Or.inl fun _ _ => rfl
      · exact hv.slot _ hl
    · intro M hM
      rcases mem_insert.mp hM with rfl | hM
      · exact integral_bridge R
      rcases mem_union.mp hM with hM | hM
      · exact hw.int M hM
      · exact hv.int M hM
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) 1)
  · simp [add_assoc]
  · intro x
    simp [run, Function.comp_def, map_list_prod, mul_assoc]

/-- Width of a gate with d vertices on each side. Each side shares
one internal block among all d children. -/
abbrev gateWidth (d r s : ℕ) := (1 + (r + d)) + (d + (s + 1))

/-- An entire collision gate over any bipartite graph. The two sides
can have different widths and lengths. The alphabet overhead is additive
in the number of vertices and independent of the gains on the entry. -/
theorem collision_gate [Finite X] (read : X → I → S) (E : Fin d → Fin d → Prop)
    (A : Finset (UTrop r)) (B : Finset (UTrop s))
    (hA : ∀ M ∈ A, Integral M) (hB : ∀ M ∈ B, Integral M)
    (U : Fin d → Program X r) (V : Fin d → Program X s)
    (hu : ∀ i, Valid read A (U i)) (hv : ∀ j, Valid read B (V j))
    (lu : ∀ i, (U i).length = m) (lv : ∀ j, (V j).length = n)
    (a b : Fin r) (c e : Fin s) (P Q : X → Fin d → Prop)
    (hp : ∀ x i, Accepts ((run (U i) x).val a b) (P x i))
    (hq : ∀ x j, Accepts ((run (V j) x).val c e) (Q x j)) :
    ∃ (F : Finset (UTrop (gateWidth d r s))) (w : Program X (gateWidth d r s))
      (start finish : Fin (gateWidth d r s)),
      Valid read F w ∧ F.card ≤ A.card + B.card + 4 * d + 1 ∧
      w.length = d * (m + 2) + d * (n + 2) + 1 ∧
      ∀ x, Accepts ((run w x).val start finish) (∃ i j, E i j ∧ P x i ∧ Q x j) := by
  obtain ⟨G, u, gu, hG, hlu, hU⟩ := batch read A hA U hu lu
    (fun _ (_ : Fin 1) => True) (fun i j => i = j) (fun _ j => j)
    (by simp) a (fun _ => b) (-1)
  obtain ⟨H, v, hv', hH, hlv, hV⟩ := batch read B hB V hv lv
    (fun i j => i = j) (fun _ (_ : Fin 1) => True) (fun i _ => i)
    (by simp) c (fun _ => e) (-1)
  let R := fun i j => ∃ x y : Fin d, dst 1 r x = i ∧ src s 1 y = j ∧ E x y
  obtain ⟨F, w, hw, hF, hl, he⟩ := connect gu hv' R
  refine ⟨F, w, (src r d (0 : Fin 1)).castAdd (d + (s + 1)),
    (dst d s (0 : Fin 1)).natAdd (1 + (r + d)), hw, ?_, ?_, ?_⟩
  · simp only [Fintype.card_fin] at hG hH
    omega
  · simpa [hlu, hlv] using hl
  · intro x
    rw [he]
    exact bridge_accepts _ _ _ _ (dst 1 r) (src s 1) (P x) (Q x) E
      (fun i => (hp x i).clip (hU x 0 i)) (fun j => (hq x j).clip (hV x j 0))

end MonoidProduct.Tropical.LongProduct
