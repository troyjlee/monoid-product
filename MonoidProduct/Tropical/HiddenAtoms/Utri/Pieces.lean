import MonoidProduct.Tropical.HiddenAtoms.Utri.Defs
import MonoidProduct.Tropical.PureOptimizationSplit

set_option linter.style.header false

/-!
# The cut decomposition of a hidden product

The crossing step of the numerical completion in `hid:completion` of
`square-root-products-and-optimization.tex`, for the public cuts of `opt:chan`
(`Chan.cutAtoms`, `Chan.cutChildren`, arity `256`).

* `pieces b f l`: walking a list `l` of atoms from the frontier `f`, the ordered
  pieces of `[f, b)`: each atom not yet covered, preceded by the gap from the
  frontier to it when nonempty, and finally the gap to `b` when nonempty.  A cut
  tick may hit an atom already met (several cut ticks in one atom); such an atom
  lies below the frontier and is skipped.  `gaps ps` lists the gaps of `ps`.
* `hprod_eq_pieces`: the hidden product over `[f, b)` is the ordered product of the
  pieces, an atom contributing its letter and a gap its own hidden product.
* `topEntry_lprod_pieces`: erasing the top entries of the gap factors only loses
  the top entries of those gaps (`linProd_top_eq`).
* `gaps_pieces_subset`: on a whole-atom subhost the gaps of the cut walk are
  children (`Chan.cutChildren`).
* `crossVal A L u x`: **the crossing value**, the top entry of the ordered product
  of the cut letters and of the children's products with their top entries
  erased: the best path whose strict transitions are not all confined to one
  child.  `topEntry_hprod_eq_foldr` is the decomposition `opt:decomposition`
  `M_{1k}(I) = max {V_cross, M_{1k}(I_1), …, M_{1k}(I_m)}` in the form required by
  `Chan.hasProfile_hiddenOpt`, and `crossVal_congr` says that the crossing value is
  a function of the cut atoms and of the children's two principal restrictions.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.HiddenAtoms.Chan MonoidProduct.Tropical.PureOptimizationSplit

variable {k : ℕ} {X P : Type}

/-- A piece of a subhost: an atom (`inl`, endpoints and payload) or a gap (`inr`). -/
abbrev Piece (P : Type) := (ℕ × ℕ × P) ⊕ State

/-- **The pieces** of `[f, b)` cut by a list of atoms, walking from the frontier `f`. -/
def pieces (b : ℕ) : ℕ → List (ℕ × ℕ × P) → List (Piece P)
  | f, [] => if f < b then [Sum.inr (f, b)] else []
  | f, a :: l =>
    if a.1 < f then pieces b f l
    else (if f < a.1 then [Sum.inr (f, a.1)] else []) ++ Sum.inl a :: pieces b a.2.1 l

/-- The gaps among a list of pieces. -/
def gaps (ps : List (Piece P)) : List State := ps.filterMap Sum.getRight?

/-- The matrix of a piece: the letter of an atom, the given matrix of a gap. -/
def evalPiece (L : ℕ × ℕ × P → TMat k) (g : State → TMat k) : Piece P → TMat k :=
  Sum.elim L g

variable {A : Partition X P} {x : X}

/-- **The product is the ordered product of the pieces**, for every list of atoms of the
input lying below `b`. -/
theorem hprod_eq_pieces (L : ℕ × ℕ × P → TMat k) (b : ℕ) :
    ∀ (f : ℕ) (l : List (ℕ × ℕ × P)),
      (∀ a ∈ l, a.1 ∈ A.starts x ∧ A.locate x a.1 = a ∧ a.2.1 ≤ b) →
      hprod A L (f, b) x = lprod ((pieces b f l).map (evalPiece L fun w => hprod A L w x)) := by
  intro f l
  induction l generalizing f with
  | nil =>
    intro _
    by_cases h : f < b
    · simp [pieces, h, evalPiece]
    · simp only [pieces, h, ↓reduceIte, List.map_nil, lprod_nil]
      exact hprod_of_le L (not_lt.1 h)
  | cons a l ih =>
    intro hl
    have hl' : ∀ a' ∈ l, a'.1 ∈ A.starts x ∧ A.locate x a'.1 = a' ∧ a'.2.1 ≤ b :=
      fun a' ha' => hl a' (List.mem_cons_of_mem a ha')
    by_cases h1 : a.1 < f
    · simp only [pieces, h1, ↓reduceIte]
      exact ih f hl'
    obtain ⟨hs, hloc, htb⟩ := hl a List.mem_cons_self
    have hsh : a.1 < A.hi := (mem_starts.1 hs).2
    have ht : A.stop x a.1 = a.2.1 := congrArg (fun y => y.2.1) hloc
    have hst : a.1 < a.2.1 := ht ▸ lt_stop hsh
    have hfs : f ≤ a.1 := not_lt.1 h1
    have hatom : hprod A L (a.1, a.2.1) x = L a := by
      have h := hprod_atom L hs
      rw [ht, hloc] at h
      exact h
    simp only [pieces, h1, ↓reduceIte]
    rw [hprod_split L (u := (f, b)) (t := a.1) hfs (hst.le.trans htb) x]
    dsimp only
    rw [hprod_split L (u := (a.1, b)) (t := a.2.1) hst.le htb x]
    dsimp only
    rw [hatom, ih a.2.1 hl', List.map_append, lprod_append, List.map_cons, lprod_cons]
    congr 1
    by_cases h2 : f < a.1
    · simp [h2, evalPiece]
    · simp only [h2, ↓reduceIte, List.map_nil, lprod_nil]
      exact hprod_of_le L (by dsimp only; omega)

/-- A right fold of `max` is bounded iff its initial value and all its terms are. -/
private theorem pieces_foldr_le_iff {α : Type} (l : List α) (f : α → Trop) (t z : Trop) :
    l.foldr (fun w m => max (f w) m) t ≤ z ↔ t ≤ z ∧ ∀ w ∈ l, f w ≤ z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, max_le_iff, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- The ordered product of a mapped list as a `linProd` over the indices. -/
private theorem pieces_lprod_eq_linProd {α : Type} (F : α → TMat k) (l : List α) :
    lprod (l.map F) = linProd (fun i : Fin l.length => F (l.get i)) l.length id := by
  rw [← lprod_ofFn, ← List.ofFn_getElem_eq_map]
  rfl

private theorem pieces_eraseTop_eraseTop (M : TMat (k + 2)) :
    eraseTop (eraseTop M) = eraseTop M := by
  funext i j
  unfold eraseTop
  split_ifs <;> rfl

/-- `linProd_top_eq` for lists, in the form of upper bounds. -/
private theorem pieces_top_lprod_le_iff (l : List (TMat (k + 2))) (hl : ∀ M ∈ l, IsUtri M)
    (z : Trop) :
    topEntry (lprod l) ≤ z ↔ topEntry (lprod (l.map eraseTop)) ≤ z ∧ ∀ M ∈ l, topEntry M ≤ z := by
  have h1 : lprod l = linProd (fun i : Fin l.length => l.get i) l.length id := by
    rw [← lprod_ofFn]
    exact congrArg lprod (List.ofFn_get l).symm
  rw [h1, pieces_lprod_eq_linProd, topEntry_succ, topEntry_succ,
    linProd_top_eq _ (fun i => hl _ (List.get_mem l i)), sup_le_iff, Finset.sup_le_iff]
  simp only [topEntry_succ, id, Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨hX, hS⟩
    refine ⟨hX, fun M hM => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hM
    exact hS i
  · rintro ⟨hX, hS⟩
    exact ⟨hX, fun i => hS _ (List.get_mem l i)⟩

private theorem pieces_mem_gaps {ps : List (Piece P)} {w : State} :
    w ∈ gaps ps ↔ Sum.inr w ∈ ps := by
  unfold gaps
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, h⟩
    cases p with
    | inl a => simp at h
    | inr w' =>
      rw [Sum.getRight?_inr, Option.some_inj] at h
      exact h ▸ hp
  · intro h
    exact ⟨_, h, rfl⟩

/-- **Erasing the top entries of the gap factors** loses exactly their top entries. -/
theorem topEntry_lprod_pieces {L : ℕ × ℕ × P → TMat (k + 2)} (hL : ∀ w, IsUtri (L w))
    {g : State → TMat (k + 2)} (hg : ∀ w, IsUtri (g w)) (ps : List (Piece P)) :
    topEntry (lprod (ps.map (evalPiece L g))) =
      max (topEntry (lprod (ps.map (evalPiece L fun w => eraseTop (g w)))))
        (((gaps ps).map fun w => topEntry (g w)).foldr max ⊥) := by
  have hM : ∀ p, IsUtri (evalPiece L g p) := fun p => by
    cases p
    · exact hL _
    · exact hg _
  have hE : ∀ p, IsUtri (evalPiece L (fun w => eraseTop (g w)) p) := fun p => by
    cases p
    · exact hL _
    · exact isUtri_eraseTop (hg _)
  have hmap : (ps.map (evalPiece L fun w => eraseTop (g w))).map eraseTop =
      (ps.map (evalPiece L g)).map eraseTop := by
    simp only [List.map_map]
    refine List.map_congr_left fun p _ => ?_
    cases p
    · rfl
    · exact pieces_eraseTop_eraseTop _
  apply eq_of_forall_ge_iff
  intro z
  rw [max_le_iff, pieces_top_lprod_le_iff (ps.map (evalPiece L g))
      (List.forall_mem_map.2 fun p _ => hM p) z,
    pieces_top_lprod_le_iff (ps.map (evalPiece L fun w => eraseTop (g w)))
      (List.forall_mem_map.2 fun p _ => hE p) z, hmap, List.foldr_map, pieces_foldr_le_iff]
  simp only [List.forall_mem_map]
  constructor
  · rintro ⟨hX, hS⟩
    refine ⟨⟨hX, fun p hp => ?_⟩, bot_le, fun w hw => hS _ (pieces_mem_gaps.1 hw)⟩
    cases p with
    | inl a => exact hS _ hp
    | inr w => simp [evalPiece]
  · rintro ⟨⟨hX, hS⟩, -, hG⟩
    refine ⟨hX, fun p hp => ?_⟩
    cases p with
    | inl a => exact hS _ hp
    | inr w => exact hG w (pieces_mem_gaps.2 hp)

/-- The cut atoms of a whole-atom subhost are atoms of the input inside the subhost. -/
theorem cutAtoms_spec {u : State} (hu : valid A u x) :
    ∀ a ∈ cutAtoms A u x, a.1 ∈ A.starts x ∧ A.locate x a.1 = a ∧ a.2.1 ≤ u.2 := by
  intro a ha
  obtain ⟨p, hp, rfl⟩ := mem_cutAtoms.1 ha
  obtain ⟨hp1, hp2⟩ := cutTicks_mem hp
  have hlo := lo_le_of_valid hu hp1
  have hhi := lt_hi_of_valid hu hp2
  exact ⟨mem_starts.2 ⟨start_mem hlo, start_le_self.trans_lt hhi⟩, locate_start' hlo hhi,
    stop_le' hu hp2⟩

/-- The gaps of the walk after an atom `prev`, over a list of atoms of the input with
monotone left ends, are gaps of `prev` followed by the list. -/
private theorem pieces_gaps_sub (b : ℕ) : ∀ (prev : ℕ × ℕ × P) (l : List (ℕ × ℕ × P)),
    (∀ a ∈ prev :: l, a.1 ∈ A.starts x ∧ A.locate x a.1 = a) →
    (prev :: l).Pairwise (fun a a' => a.1 ≤ a'.1) →
    ∀ w ∈ gaps (pieces b prev.2.1 l), w ∈ gapsOf b (prev :: l) := by
  intro prev l
  induction l generalizing prev with
  | nil =>
    intro _ _ w hw
    by_cases h : prev.2.1 < b
    · simp only [pieces, h, ↓reduceIte, gaps, List.filterMap_cons, Sum.getRight?_inr,
        List.filterMap_nil, List.mem_singleton] at hw
      simp [gapsOf, nextStart, h, hw]
    · simp [pieces, h, gaps] at hw
  | cons a l ih =>
    intro hat hpw w hw
    have hpa : prev.1 ≤ a.1 := List.rel_of_pairwise_cons hpw List.mem_cons_self
    have hpw' : (a :: l).Pairwise (fun a a' => a.1 ≤ a'.1) := hpw.of_cons
    have hat' : ∀ a' ∈ a :: l, a'.1 ∈ A.starts x ∧ A.locate x a'.1 = a' :=
      fun a' ha' => hat a' (List.mem_cons_of_mem _ ha')
    rw [gapsOf]
    simp only [nextStart]
    by_cases h1 : a.1 < prev.2.1
    · have hp := hat prev List.mem_cons_self
      have ha := hat' a List.mem_cons_self
      have hpb := (mem_starts.1 hp.1).1
      have hab := (mem_starts.1 ha.1).1
      have hstop : A.stop x prev.1 = prev.2.1 := congrArg (fun y => y.2.1) hp.2
      have heq : a.1 = prev.1 := by
        by_contra hne
        exact not_mem_of_lt_of_lt (p := prev.1) hab (by rw [start_of_mem hpb]; omega)
          (by rw [hstop]; exact h1)
      have hap : a = prev := by
        calc a = A.locate x a.1 := ha.2.symm
          _ = A.locate x prev.1 := by rw [heq]
          _ = prev := hp.2
      simp only [pieces, h1, ↓reduceIte] at hw
      subst hap
      exact List.mem_append_right _ (ih a hat' hpw' w hw)
    · simp only [pieces, h1, ↓reduceIte, gaps, List.filterMap_append, List.filterMap_cons,
        Sum.getRight?_inl, List.mem_append] at hw
      rcases hw with hw | hw
      · refine List.mem_append_left _ ?_
        by_cases h2 : prev.2.1 < a.1
        · simpa [h2] using hw
        · simp [h2] at hw
      · exact List.mem_append_right _ (ih a hat' hpw' w hw)

/-- **The gaps of the cut walk are children.** -/
theorem gaps_pieces_subset {u : State} (hu : valid A u x) :
    ∀ w ∈ gaps (pieces u.2 u.1 (cutAtoms A u x)), w ∈ cutChildren A u x := by
  intro w hw
  by_cases h : rank u = 0
  · have h' : ¬ u.1 < u.2 := by unfold rank at h; omega
    simp [cutAtoms, cutTicks, h, pieces, h', gaps] at hw
  have hpw : (cutAtoms A u x).Pairwise (fun a a' => a.1 ≤ a'.1) := by
    simp only [cutAtoms, cutTicks, h, ↓reduceIte, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun hij => cutStart_mono hu hij.le
  have hat : ∀ a ∈ cutAtoms A u x, a.1 ∈ A.starts x ∧ A.locate x a.1 = a :=
    fun a ha => ⟨(cutAtoms_spec hu a ha).1, (cutAtoms_spec hu a ha).2.1⟩
  obtain ⟨l, hl⟩ : ∃ l, cutAtoms A u x = A.locate x u.1 :: l := by
    refine ⟨(List.range 255).map fun i => A.locate x (cutTick u (i + 1)), ?_⟩
    simp only [cutAtoms, cutTicks, h, ↓reduceIte]
    rw [show (256 : ℕ) = 255 + 1 from rfl, List.range_succ_eq_map]
    simp [cutTick_zero]
  have h0 : (A.locate x u.1).1 = u.1 := start_of_mem hu.2.1
  rw [cutChildren, hl]
  rw [hl] at hpw hat hw
  simp only [pieces, h0, lt_irrefl, ↓reduceIte, List.nil_append, gaps, List.filterMap_cons,
    Sum.getRight?_inl] at hw
  exact pieces_gaps_sub u.2 _ l hat hpw w hw

variable (A) in
/-- **The crossing value** of a subhost: the top entry of the ordered product of the cut
letters and of the gap products with their top entries erased. -/
noncomputable def crossVal (L : ℕ × ℕ × P → TMat (k + 2)) (u : State) (x : X) : Trop :=
  topEntry (lprod ((pieces u.2 u.1 (cutAtoms A u x)).map
    (evalPiece L fun w => eraseTop (hprod A L w x))))

/-- **The cut decomposition** (`opt:decomposition`): the top entry of a whole-atom subhost
is the maximum of the crossing value and of the top entries of the children. -/
theorem topEntry_hprod_eq_foldr {L : ℕ × ℕ × P → TMat (k + 2)} (hL : ∀ w, IsUtri (L w))
    {u : State} (hu : valid A u x) :
    topEntry (hprod A L u x) =
      (cutChildren A u x).foldr (fun w m => max (topEntry (hprod A L w x)) m)
        (crossVal A L u x) := by
  have hT : topEntry (hprod A L u x) = max (crossVal A L u x)
      (((gaps (pieces u.2 u.1 (cutAtoms A u x))).map fun w => topEntry (hprod A L w x)).foldr
        max ⊥) := by
    rw [show hprod A L u x = hprod A L (u.1, u.2) x from rfl,
      hprod_eq_pieces L u.2 u.1 (cutAtoms A u x) (cutAtoms_spec hu)]
    exact topEntry_lprod_pieces hL (fun w => isUtri_hprod hL w x) _
  apply eq_of_forall_ge_iff
  intro z
  rw [pieces_foldr_le_iff]
  constructor
  · intro hz
    have hz' := hz
    rw [hT, max_le_iff] at hz'
    refine ⟨hz'.1, fun w hw => ?_⟩
    obtain ⟨h1, h2⟩ := cutChildren_bounds hu hw
    exact (topEntry_hprod_le hL h1 (cutChildren_valid hu w hw).1 h2).trans hz
  · rintro ⟨hc, hch⟩
    rw [hT, max_le_iff, List.foldr_map, pieces_foldr_le_iff]
    exact ⟨hc, bot_le, fun w hw => hch w (gaps_pieces_subset hu w hw)⟩

/-- **The crossing value is a function of the cut atoms and of the children's principal
restrictions.** -/
theorem crossVal_congr {L : ℕ × ℕ × P → TMat (k + 2)} (hL : ∀ w, IsUtri (L w)) {u : State}
    {y : X} (hu : valid A u x) (hcut : cutAtoms A u x = cutAtoms A u y)
    (hch : ∀ w ∈ cutChildren A u x,
      leadingPrincipal (hprod A L w x) = leadingPrincipal (hprod A L w y) ∧
        trailingPrincipal (hprod A L w x) = trailingPrincipal (hprod A L w y)) :
    crossVal A L u x = crossVal A L u y := by
  unfold crossVal
  rw [← hcut]
  refine congrArg (fun l => topEntry (lprod l)) (List.map_congr_left fun p hp => ?_)
  cases p with
  | inl a => rfl
  | inr w =>
    have hw : w ∈ cutChildren A u x := gaps_pieces_subset hu w (pieces_mem_gaps.2 hp)
    exact eraseTop_eq_of_principals (isUtri_hprod hL w x) (isUtri_hprod hL w y) (hch w hw).1
      (hch w hw).2

end MonoidProduct.HiddenAtoms.Unitriangular
