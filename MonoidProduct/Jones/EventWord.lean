/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.InflationProduct
import MonoidProduct.Jones.EventHierarchy

/-!
# Placed one-cup words and their cup derivative

An `Item k` is a letter of `J_{k+2}` placed on a closed physical hull: the identity (`none`) or
the one-cup diagram `D_{a,b}` (`some (a, b)`).  A list of items is `ItemsOrdered` when hull
starts and hull ends both increase strictly along the list (hulls may overlap).  For a closed
interval `J`, `wordProd L J` is the ordered product of the letters whose hulls lie in `J`.

`deriv L` is the cup derivative of `lem:derivative` (`jones.tex`): for each pair of consecutive
non-identity items `e, f` it places, on the pair hull from the start of `e` to the end of `f`,
the bridge `B_b A_c` of the lower cup `b` of `e` and the upper cup `c` of `f`, as a letter of
`J_k` (the identity when `|b - c| ≤ 1`, the one-cup diagram with the shifted indices otherwise).

* `ItemsOrdered.deriv`: the derivative is again ordered.
* `wordProd_eq_one_iff`: the product over `J` is the identity exactly when no non-identity item
  lies in `J`.
* `rank_wordProd_deriv`: **if `J` contains a non-identity item, the derivative product over `J`
  has the same rank as the product over `J`** (`eq:diagramfactor`: the non-identity items in
  `J` are consecutive in the list, and their product is the outer inflation of the product of
  their consecutive bridges).
* `exists_consecutive_of_mem_deriv`: every derivative item sits on the pair hull of two
  consecutive non-identity hulls.
-/

namespace MonoidProduct.Jones

open EventHierarchy

/-- A letter of `J_{k+2}` (identity or a one-cup diagram) on a closed physical hull. -/
structure Item (k : ℕ) where
  hull : Hull
  letter : Option (Fin (k + 1) × Fin (k + 1))
  deriving DecidableEq

namespace Item

variable {k : ℕ}

/-- The diagram of an item's letter. -/
noncomputable def diagram (e : Item k) : Diagram (k + 2) :=
  match e.letter with
  | none => 1
  | some p => Diagram.oneCup p.1 p.2

end Item

/-- The hull `h` lies in the closed interval `J`. -/
def Inside (h J : Hull) : Prop := J.start ≤ h.start ∧ h.finish ≤ J.finish

instance (h J : Hull) : Decidable (Inside h J) := inferInstanceAs (Decidable (_ ∧ _))

/-- Hull starts and hull ends increase strictly along the list, and every hull is valid. -/
def ItemsOrdered {k : ℕ} (L : List (Item k)) : Prop :=
  L.Pairwise (fun e f => e.hull.start < f.hull.start ∧ e.hull.finish < f.hull.finish) ∧
    ∀ e ∈ L, e.hull.start ≤ e.hull.finish

/-- The ordered product of the letters whose hulls lie in `J`. -/
noncomputable def wordProd {k : ℕ} (L : List (Item k)) (J : Hull) : Diagram (k + 2) :=
  ((L.filter fun e => decide (Inside e.hull J)).map Item.diagram).prod

/-- The non-identity items. -/
def actives {k : ℕ} (L : List (Item k)) : List (Item k) :=
  L.filter fun e => e.letter.isSome

/-- The bridge `B_b A_c` of the lower cup of `e` and the upper cup of `f`, as a letter of
`J_k`. -/
def bridgeLetter {k : ℕ} (e f : Item (k + 2)) : Option (Fin (k + 1) × Fin (k + 1)) :=
  match e.letter, f.letter with
  | some p, some q =>
      if h : p.2.val + 2 ≤ q.1.val ∨ q.1.val + 2 ≤ p.2.val then
        some (Diagram.separatedUpper p.2 q.1 h, Diagram.separatedLower p.2 q.1 h)
      else none
  | _, _ => none

/-- **The cup derivative**: bridges of consecutive non-identity items, on their pair hulls. -/
def deriv {k : ℕ} (L : List (Item (k + 2))) : List (Item k) :=
  ((actives L).zip (actives L).tail).map fun p =>
    ⟨pairHull p.1.hull p.2.hull, bridgeLetter p.1 p.2⟩

/-- The hulls of the non-identity items, as a finite family. -/
def activeHulls {k : ℕ} (L : List (Item k)) : Finset Hull :=
  ((actives L).map Item.hull).toFinset

/-! ### Consecutive pairs of a list -/

section Adjacent

variable {α : Type*}

/-- The consecutive pairs of `a :: b :: l` begin with `(a, b)`. -/
private theorem zip_tail_cons_cons (a b : α) (l : List α) :
    (a :: b :: l).zip (a :: b :: l).tail = (a, b) :: (b :: l).zip (b :: l).tail := rfl

/-- Both members of a consecutive pair belong to the list. -/
private theorem mem_of_mem_zip_tail {l : List α} {p : α × α} (hp : p ∈ l.zip l.tail) :
    p.1 ∈ l ∧ p.2 ∈ l := by
  obtain ⟨h₁, h₂⟩ := List.of_mem_zip hp
  exact ⟨h₁, List.mem_of_mem_tail h₂⟩

/-- In a pairwise related list, the members of a consecutive pair are related. -/
private theorem rel_of_mem_zip_tail {R : α → α → Prop} {l : List α} (hl : l.Pairwise R)
    {p : α × α} (hp : p ∈ l.zip l.tail) : R p.1 p.2 := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    cases l with
    | nil => simp at hp
    | cons b l =>
      rw [zip_tail_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact List.rel_of_pairwise_cons hl List.mem_cons_self
      · exact ih hl.of_cons hp

/-- Consecutive pairs of a pairwise related list are related memberwise. -/
private theorem pairwise_zip_tail {R : α → α → Prop} {l : List α} (hl : l.Pairwise R) :
    (l.zip l.tail).Pairwise fun p q => R p.1 q.1 ∧ R p.2 q.2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [zip_tail_cons_cons, List.pairwise_cons]
      refine ⟨fun q hq => ?_, ih hl.of_cons⟩
      obtain ⟨hq₁, hq₂⟩ := List.of_mem_zip hq
      exact ⟨List.rel_of_pairwise_cons hl hq₁, List.rel_of_pairwise_cons hl.of_cons hq₂⟩

/-- In a list with strictly increasing keys, the second member of a consecutive pair carries
the least key above that of the first member. -/
private theorem le_of_mem_zip_tail (s : α → ℕ) {l : List α}
    (hl : l.Pairwise fun a b => s a < s b) {p : α × α} (hp : p ∈ l.zip l.tail) {x : α}
    (hx : x ∈ l) (hlt : s p.1 < s x) : s p.2 ≤ s x := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    cases l with
    | nil => simp at hp
    | cons b l =>
      rw [zip_tail_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hlt (lt_irrefl _)
        rcases List.mem_cons.1 hx with rfl | hx
        · exact le_rfl
        · exact (List.rel_of_pairwise_cons hl.of_cons hx).le
      · rcases List.mem_cons.1 hx with rfl | hx
        · have := List.rel_of_pairwise_cons hl (mem_of_mem_zip_tail hp).1
          omega
        · exact ih hl.of_cons hp hx

/-- For a predicate that is convex along the list, the consecutive pairs whose members both
satisfy it are exactly the consecutive pairs of the filtered list. -/
private theorem filter_zip_tail (P : α → Prop) [DecidablePred P] {l : List α}
    (hconv : ∀ x y z, List.Sublist [x, y, z] l → P x → P z → P y) :
    (l.zip l.tail).filter (fun p => decide (P p.1 ∧ P p.2)) =
      (l.filter fun x => decide (P x)).zip (l.filter fun x => decide (P x)).tail := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => by_cases ha : P a <;> simp [ha]
    | cons b l =>
      have ih' := ih fun x y z h => hconv x y z (h.cons a)
      rw [zip_tail_cons_cons, List.filter_cons, ih']
      by_cases ha : P a
      · by_cases hb : P b
        · simp [ha, hb]
        · have hl : l.filter (fun x => decide (P x)) = [] :=
            List.filter_eq_nil_iff.2 fun z hz hPz => hb (hconv a b z
              (((List.singleton_sublist.2 hz).cons_cons b).cons_cons a) ha (of_decide_eq_true hPz))
          simp [ha, hb, hl]
      · simp [ha, List.filter_cons]

end Adjacent

/-! ### Letters -/

namespace Item

variable {k : ℕ}

/-- The cup indices of a non-identity letter (an arbitrary default for the identity). -/
private def cups (e : Item k) : Fin (k + 1) × Fin (k + 1) := e.letter.getD (0, 0)

/-- A non-identity letter is the one-cup diagram on its cup indices. -/
private theorem diagram_of_isSome {e : Item k} (h : e.letter.isSome) :
    e.diagram = Diagram.oneCup e.cups.1 e.cups.2 := by
  obtain ⟨hull, _ | p⟩ := e
  · simp at h
  · rfl

/-- A letter is the identity diagram exactly when it is the identity letter. -/
private theorem diagram_eq_one_iff (e : Item k) : e.diagram = 1 ↔ e.letter = none := by
  obtain ⟨hull, _ | p⟩ := e
  · simp [diagram]
  · simp only [diagram, reduceCtorEq, iff_false]
    intro h
    have := congrArg Diagram.rank h
    simp at this

end Item

/-- A product of letters is the identity exactly when every letter is. -/
private theorem prod_map_diagram_eq_one_iff {k : ℕ} (l : List (Item k)) :
    (l.map Item.diagram).prod = 1 ↔ ∀ e ∈ l, e.letter = none := by
  induction l with
  | nil => simp
  | cons e l ih => simp [Diagram.mul_eq_one_iff, ih, Item.diagram_eq_one_iff]

/-- Identity letters do not change a product. -/
private theorem prod_map_diagram_filter_isSome {k : ℕ} (l : List (Item k)) :
    ((l.filter fun e => e.letter.isSome).map Item.diagram).prod = (l.map Item.diagram).prod := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨hull, _ | p⟩ := e
    · simp [Item.diagram, ih]
    · simp [ih]

/-- The letter of a derivative item is the concrete bridge of the two middle cups. -/
private theorem diagram_bridgeLetter {k : ℕ} (h : Hull) {x y : Item (k + 2)}
    (hx : x.letter.isSome) (hy : y.letter.isSome) :
    (⟨h, bridgeLetter x y⟩ : Item k).diagram =
      Diagram.cupDerivativeBridge x.cups.2 y.cups.1 := by
  obtain ⟨hx', _ | p⟩ := x
  · simp at hx
  obtain ⟨hy', _ | q⟩ := y
  · simp at hy
  simp only [bridgeLetter, Item.cups, Option.getD_some]
  split_ifs with hs
  · exact (Diagram.cupDerivativeBridge_of_separated p.2 q.1 hs).symm
  · exact (Diagram.cupDerivativeBridge_of_close p.2 q.1 (by omega) (by omega)).symm

/-- The derivative letters of a list of non-identity items multiply to the bridge word of
their cups. -/
private theorem prod_bridgeLetter {k : ℕ} (C : List (Item (k + 2)))
    (hC : ∀ e ∈ C, e.letter.isSome) :
    ((C.zip C.tail).map fun p =>
        (⟨pairHull p.1.hull p.2.hull, bridgeLetter p.1 p.2⟩ : Item k).diagram).prod =
      Diagram.bridgeWord (C.map Item.cups) := by
  induction C with
  | nil => simp [Diagram.bridgeWord]
  | cons x C ih =>
    cases C with
    | nil => simp [Diagram.bridgeWord]
    | cons y C =>
      rw [zip_tail_cons_cons, List.map_cons, List.prod_cons,
        ih fun e he => hC e (List.mem_cons_of_mem x he),
        diagram_bridgeLetter _ (hC x List.mem_cons_self)
          (hC y (List.mem_cons_of_mem x List.mem_cons_self))]
      simp only [List.map_cons, Diagram.bridgeWord]

/-- The non-identity items of an ordered list are ordered. -/
private theorem ItemsOrdered.pairwise_actives {k : ℕ} {L : List (Item k)} (hL : ItemsOrdered L) :
    (actives L).Pairwise fun e f => e.hull.start < f.hull.start ∧ e.hull.finish < f.hull.finish :=
  hL.1.sublist List.filter_sublist

/-- Membership in the non-identity items. -/
private theorem mem_actives {k : ℕ} {L : List (Item k)} {e : Item k} :
    e ∈ actives L ↔ e ∈ L ∧ e.letter.isSome := by
  simp [actives]

theorem ItemsOrdered.deriv {k : ℕ} {L : List (Item (k + 2))} (hL : ItemsOrdered L) :
    ItemsOrdered (deriv L) := by
  have hA := hL.pairwise_actives
  refine ⟨?_, fun g hg => ?_⟩
  · rw [Jones.deriv, List.pairwise_map]
    exact (pairwise_zip_tail hA).imp fun h => ⟨h.1.1, h.2.2⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
    have h₁ := rel_of_mem_zip_tail hA hp
    have h₂ := hL.2 p.2 (mem_actives.1 (mem_of_mem_zip_tail hp).2).1
    change p.1.hull.start ≤ p.2.hull.finish
    omega

theorem wordProd_eq_one_iff {k : ℕ} (L : List (Item k)) (J : Hull) :
    wordProd L J = 1 ↔ ∀ e ∈ L, Inside e.hull J → e.letter = none := by
  rw [wordProd, prod_map_diagram_eq_one_iff]
  simp only [List.mem_filter, decide_eq_true_eq, and_imp]

/-- **The derivative preserves the rank of every interval containing a non-identity item.** -/
theorem rank_wordProd_deriv {k : ℕ} {L : List (Item (k + 2))} (hL : ItemsOrdered L) (J : Hull)
    (hJ : ∃ e ∈ L, e.letter.isSome ∧ Inside e.hull J) :
    (wordProd (deriv L) J).rank = (wordProd L J).rank := by
  have hA := hL.pairwise_actives
  -- `Inside J` is convex along the ordered non-identity items
  have hconv : ∀ x y z, List.Sublist [x, y, z] (actives L) →
      Inside x.hull J → Inside z.hull J → Inside y.hull J := by
    intro x y z hs hx hz
    have h := hA.sublist hs
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, forall_eq_or_imp,
      List.Pairwise.nil] at h
    unfold Inside at *
    omega
  set B := (actives L).filter fun e => decide (Inside e.hull J) with hB
  have hBact : ∀ e ∈ B, e.letter.isSome := fun e he =>
    (mem_actives.1 (List.mem_filter.1 he).1).2
  -- the product over `J` only sees the non-identity items inside `J`
  have h₁ : wordProd L J = (B.map Item.diagram).prod := by
    rw [wordProd, ← prod_map_diagram_filter_isSome, List.filter_filter, hB, actives,
      List.filter_filter]
    congr 2
    exact List.filter_congr fun e _ => Bool.and_comm _ _
  -- the derivative items inside `J` are the consecutive pairs of `B`
  have h₂ : wordProd (Jones.deriv L) J = ((B.zip B.tail).map fun p =>
      (⟨pairHull p.1.hull p.2.hull, bridgeLetter p.1 p.2⟩ : Item k).diagram).prod := by
    rw [wordProd, Jones.deriv, List.filter_map, List.map_map, hB,
      ← filter_zip_tail (fun e : Item (k + 2) => Inside e.hull J) hconv]
    refine congrArg (fun l => (List.map _ l).prod) (List.filter_congr fun p hp => ?_)
    have h := rel_of_mem_zip_tail hA hp
    simp only [Function.comp_apply, Inside, pairHull]
    exact decide_eq_decide.2 ⟨fun _ => by omega, fun _ => by omega⟩
  obtain ⟨e, he, hea, heJ⟩ := hJ
  obtain ⟨x, B', hxB⟩ : ∃ x B', B = x :: B' := List.exists_cons_of_ne_nil (List.ne_nil_of_mem
    (List.mem_filter.2 ⟨mem_actives.2 ⟨he, hea⟩, decide_eq_true heJ⟩ : e ∈ B))
  have hmap : B.map Item.diagram = (B.map Item.cups).map fun q => Diagram.oneCup q.1 q.2 := by
    rw [List.map_map]
    exact List.map_congr_left fun e he => Item.diagram_of_isSome (hBact e he)
  rw [h₁, h₂, prod_bridgeLetter B hBact, hmap, hxB, List.map_cons,
    Diagram.prod_oneCup_eq_inflateCups, Diagram.rank_inflateCups]

/-- Every derivative item sits on the pair hull of two consecutive non-identity hulls. -/
theorem exists_consecutive_of_mem_deriv {k : ℕ} {L : List (Item (k + 2))} (hL : ItemsOrdered L)
    {g : Item k} (hg : g ∈ deriv L) :
    ∃ e f, Consecutive (activeHulls L) e f ∧ g.hull = pairHull e f := by
  have hA := hL.pairwise_actives
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
  have hmem : ∀ x ∈ actives L, x.hull ∈ activeHulls L := fun x hx =>
    List.mem_toFinset.2 (List.mem_map_of_mem hx)
  refine ⟨p.1.hull, p.2.hull, ⟨hmem _ (mem_of_mem_zip_tail hp).1,
    hmem _ (mem_of_mem_zip_tail hp).2, (rel_of_mem_zip_tail hA hp).1, fun h hh hlt => ?_⟩, rfl⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hh)
  exact le_of_mem_zip_tail (fun e : Item (k + 2) => e.hull.start) (hA.imp And.left) hp hx hlt

end MonoidProduct.Jones
