import MonoidProduct.Tropical.HiddenAtoms.Chan.Hidden
import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Subhost
import MonoidProduct.Tropical.RestrictProduct

set_option linter.style.header false

/-!
# Hidden unitriangular products: semantics and the bound statements

The setting of `hid:unitriangular` of `square-root-products-and-optimization.tex`:
the payloads of a hidden partition (`Partition`) are read as `k × k` max-plus
matrices through a letter map `L : ℕ × ℕ × P → TMat k` of the located atoms
`(start, stop, payload)`, and the target is the exact ordered product of the
letters of all atoms.

## Semantics

* `lprod l`: the ordered product of a list of matrices (`tone k` for the empty
  list), with `lprod_append` and the bridge `lprod_ofFn` to the existing ordered
  product `linProd`.
* `hprod A L u x`: the product, in physical order, of the letters of the atoms of
  the input `x` whose left end lies in `u = [a, b)`; `product A L x` is the product
  over the whole host.  `hprod_eq_linProd` writes it as `linProd` of the sorted
  atoms, so the whole max-plus path algebra of the project applies.
* `hprod_split`: the product over `[a, b)` is the product over `[a, t)` times the
  product over `[t, b)`, for every `a ≤ t ≤ b` (left ends are split, so `t` need not
  be a boundary); `hprod_atom`: an atom alone gives its letter; `hprod_of_le`: an
  empty subhost gives the identity.
* `product_restrict`: the product of a whole-atom subhost (`Partition.restrict`,
  after restricting the promise) is the product of the parent over that subhost.
* `leadingPrincipal_hprod`, `trailingPrincipal_hprod`: deleting the last or the
  first state commutes with the hidden product of unitriangular letters.
* `topEntry M = M_{0, k-1}`, and `topEntry_hprod_le`: the top entry of the product
  of a sub-subhost is at most the top entry of the product of the subhost.
* `hasProfile_mapList`: a public list of calls; the loads add at every input.

## The bound statements

All three quantify over every promise `X`, payload type `P` and physical source
`read : X → I → S` with the strong hidden-atom interface of coefficients `c` and
`K · c` (`HasStrongInterface`), and give profiles `C (1 + K) c √L`, `L` the host
mass.  The constant `C` is fixed before the partition, the source, the letters and
the threshold, so it is uniform over all finite numerical alphabets.

* `PureBound k C`: the full product of pure letters (`IsPure`) of width `k`.
* `ThresholdBound k T`: the test `τ < topEntry (product)` for pure letters of
  width `k`, for every real threshold `τ`.
* `UtriBound k C`: the full product of arbitrary unitriangular letters (`IsUtri`)
  of width `k`, the statement of `hid:unitriangular`.

These are statements, not hypotheses with built-in inhabitants: each of them is
established by a proof.  The types `X P I S` are explicit binders, so a bound is used
by application, `h X P I S A read c K hc hK hS L hL` (or `h _ _ _ _ A read …`).
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.ExactHistory

variable {k : ℕ}

/-! ## Ordered products of lists -/

/-- The ordered product `M₁ ⊗ ⋯ ⊗ M_r` of a list, the identity for the empty list. -/
noncomputable def lprod (l : List (TMat k)) : TMat k := l.foldr tmul (tone k)

@[simp] theorem lprod_nil : lprod ([] : List (TMat k)) = tone k := rfl

@[simp] theorem lprod_cons (M : TMat k) (l : List (TMat k)) :
    lprod (M :: l) = tmul M (lprod l) := rfl

theorem lprod_singleton (M : TMat k) : lprod [M] = M := by simp

theorem lprod_append (l₁ l₂ : List (TMat k)) :
    lprod (l₁ ++ l₂) = tmul (lprod l₁) (lprod l₂) := by
  induction l₁ with
  | nil => simp
  | cons M l ih => simp [ih, tmul_assoc]

theorem isUtri_lprod {l : List (TMat k)} (h : ∀ M ∈ l, IsUtri M) : IsUtri (lprod l) := by
  induction l with
  | nil => exact isUtri_tone
  | cons M l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    exact h.1.tmul (ih h.2)

/-- **The bridge to `linProd`**: the list of the letters of a word is multiplied as the
word. -/
theorem lprod_ofFn {σ : Type} (letter : σ → TMat k) (n : ℕ)
    (w : Fin n → σ) : lprod (List.ofFn fun i => letter (w i)) = linProd letter n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, lprod_append, ih, lprod_singleton]
    rfl

/-! ## The hidden product -/

section Hidden

variable {X P : Type} (A : Partition X P)

/-- The left ends of the atoms of a subhost, in increasing order. -/
def atomList (x : X) (u : State) : List ℕ := (subStarts A x u).sort (· ≤ ·)

/-- **The hidden product over a subhost** `u = [a, b)`: the ordered product of the
letters of the atoms of `x` whose left end lies in `[a, b)`. -/
noncomputable def hprod (L : ℕ × ℕ × P → TMat k) (u : State) (x : X) : TMat k :=
  lprod ((atomList A x u).map fun s => L (A.locate x s))

/-- **The hidden product** of the letters of all atoms of the host, in order. -/
noncomputable def product (L : ℕ × ℕ × P → TMat k) (x : X) : TMat k :=
  hprod A L (A.lo, A.hi) x

variable {A} {x : X}

theorem mem_subStarts {u : State} {s : ℕ} :
    s ∈ subStarts A x u ↔ s ∈ A.starts x ∧ u.1 ≤ s ∧ s < u.2 := mem_filter

/-- Sorting a union whose first part lies below its second part. -/
theorem sort_union_of_lt {s t : Finset ℕ} (h : ∀ a ∈ s, ∀ b ∈ t, a < b) :
    (s ∪ t).sort (· ≤ ·) = s.sort (· ≤ ·) ++ t.sort (· ≤ ·) := by
  have hdisj : ∀ a ∈ s.sort (· ≤ ·), ∀ b ∈ t.sort (· ≤ ·), a < b := fun a ha b hb =>
    h a ((mem_sort _).1 ha) b ((mem_sort _).1 hb)
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (pairwise_sort _ _)
  · exact List.pairwise_append.2 ⟨pairwise_sort _ _, pairwise_sort _ _,
      fun a ha b hb => (hdisj a ha b hb).le⟩
  · apply List.perm_of_nodup_nodup_toFinset_eq (sort_nodup _ _)
    · exact List.nodup_append.2 ⟨sort_nodup _ _, sort_nodup _ _,
        fun a ha b hb => (hdisj a ha b hb).ne⟩
    · ext a
      simp

theorem subStarts_split {u : State} {t : ℕ} (h1 : u.1 ≤ t) (h2 : t ≤ u.2) :
    subStarts A x u = subStarts A x (u.1, t) ∪ subStarts A x (t, u.2) := by
  ext s
  simp only [mem_union, mem_subStarts]
  by_cases hs : s ∈ A.starts x
  · simp only [hs, true_and]
    omega
  · simp only [hs, false_and, or_self]

/-- **Splitting the product** at any tick `t` of the subhost. -/
theorem hprod_split (L : ℕ × ℕ × P → TMat k) {u : State} {t : ℕ} (h1 : u.1 ≤ t)
    (h2 : t ≤ u.2) (x : X) :
    hprod A L u x = tmul (hprod A L (u.1, t) x) (hprod A L (t, u.2) x) := by
  unfold hprod atomList
  rw [subStarts_split h1 h2, sort_union_of_lt, List.map_append, lprod_append]
  intro a ha b hb
  rw [mem_subStarts] at ha hb
  exact ha.2.2.trans_le hb.2.1

theorem hprod_eq_tone (L : ℕ × ℕ × P → TMat k) {u : State}
    (h : ∀ s ∈ A.starts x, ¬ (u.1 ≤ s ∧ s < u.2)) : hprod A L u x = tone k := by
  have he : subStarts A x u = ∅ := by
    ext s
    simp only [mem_subStarts, Finset.notMem_empty, iff_false, not_and]
    exact fun hs h1 h2 => h s hs ⟨h1, h2⟩
  simp [hprod, atomList, he]

/-- An empty subhost gives the identity. -/
theorem hprod_of_le (L : ℕ × ℕ × P → TMat k) {u : State} (h : u.2 ≤ u.1) :
    hprod A L u x = tone k :=
  hprod_eq_tone L fun _ _ hs => by omega

theorem subStarts_atom {s : ℕ} (hs : s ∈ A.starts x) :
    subStarts A x (s, A.stop x s) = {s} := by
  have hsb := (mem_starts.1 hs).1
  ext s'
  simp only [mem_subStarts, mem_singleton]
  constructor
  · rintro ⟨hs', h1, h2⟩
    by_contra hne
    refine not_mem_of_lt_of_lt (p := s) (mem_starts.1 hs').1 ?_ h2
    rw [start_of_mem hsb]
    exact lt_of_le_of_ne h1 (Ne.symm hne)
  · rintro rfl
    exact ⟨hs, le_rfl, lt_stop (mem_starts.1 hs).2⟩

/-- **An atom alone** gives its letter. -/
theorem hprod_atom (L : ℕ × ℕ × P → TMat k) {s : ℕ} (hs : s ∈ A.starts x) :
    hprod A L (s, A.stop x s) x = L (A.locate x s) := by
  simp [hprod, atomList, subStarts_atom hs]

/-- **The hidden product is an ordered product `linProd`** of the sorted atoms, over the
alphabet `Fin m` of atom indices. -/
theorem hprod_eq_linProd (L : ℕ × ℕ × P → TMat k) (u : State) (x : X) :
    hprod A L u x = linProd (fun i : Fin (subStarts A x u).card =>
      L (A.locate x ((subStarts A x u).orderEmbOfFin rfl i))) _ id := by
  rw [← lprod_ofFn]
  unfold hprod atomList
  congr 1
  apply List.ext_get (by simp [length_sort])
  intro i h₁ h₂
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn, id_eq,
    orderEmbOfFin_apply, Fin.getElem_fin]

theorem isUtri_hprod {L : ℕ × ℕ × P → TMat k} (hL : ∀ w, IsUtri (L w)) (u : State) (x : X) :
    IsUtri (hprod A L u x) :=
  isUtri_lprod fun M hM => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hM
    exact hL _

/-- Deleting the last state commutes with the hidden product. -/
theorem leadingPrincipal_hprod {L : ℕ × ℕ × P → TMat (k + 1)} (hL : ∀ w, IsUtri (L w))
    (u : State) (x : X) :
    leadingPrincipal (hprod A L u x) = hprod A (fun w => leadingPrincipal (L w)) u x := by
  rw [hprod_eq_linProd, hprod_eq_linProd, leadingPrincipal_linProd fun _ => hL _]

/-- Deleting the first state commutes with the hidden product. -/
theorem trailingPrincipal_hprod {L : ℕ × ℕ × P → TMat (k + 1)} (hL : ∀ w, IsUtri (L w))
    (u : State) (x : X) :
    trailingPrincipal (hprod A L u x) = hprod A (fun w => trailingPrincipal (L w)) u x := by
  rw [hprod_eq_linProd, hprod_eq_linProd, trailingPrincipal_linProd fun _ => hL _]

end Hidden

/-! ## The top entry -/

/-- The top entry `M_{0, k-1}` of a `k × k` matrix, `⊥` when `k = 0`. -/
def topEntry : {k : ℕ} → TMat k → Trop
  | 0, _ => ⊥
  | _ + 1, M => M 0 (Fin.last _)

@[simp] theorem topEntry_succ (M : TMat (k + 1)) : topEntry M = M 0 (Fin.last k) := rfl

theorem le_tmul_apply (M N : TMat k) (i v j : Fin k) : M i v + N v j ≤ tmul M N i j :=
  Finset.le_sup (f := fun v => M i v + N v j) (Finset.mem_univ v)

/-- The top entry of a middle factor is at most the top entry of the product. -/
theorem topEntry_le_mul3 {M N Q : TMat k} (hM : IsUtri M) (hQ : IsUtri Q) :
    topEntry N ≤ topEntry (tmul (tmul M N) Q) := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    simp only [topEntry_succ]
    calc N 0 (Fin.last k) = M 0 0 + N 0 (Fin.last k) + Q (Fin.last k) (Fin.last k) := by
          rw [hM.diag, hQ.diag, zero_add, add_zero]
      _ ≤ tmul M N 0 (Fin.last k) + Q (Fin.last k) (Fin.last k) :=
          add_le_add (le_tmul_apply M N 0 0 _) le_rfl
      _ ≤ _ := le_tmul_apply _ _ _ _ _

section Hidden

variable {X P : Type} {A : Partition X P} {x : X}

/-- **Monotonicity of the top entry**: a sub-subhost has a smaller top entry. -/
theorem topEntry_hprod_le {L : ℕ × ℕ × P → TMat k} (hL : ∀ w, IsUtri (L w)) {u w : State}
    (h1 : u.1 ≤ w.1) (h2 : w.1 ≤ w.2) (h3 : w.2 ≤ u.2) :
    topEntry (hprod A L w x) ≤ topEntry (hprod A L u x) := by
  rw [hprod_split L h1 (h2.trans h3) x, hprod_split L (u := (w.1, u.2)) h2 h3 x,
    ← tmul_assoc]
  exact topEntry_le_mul3 (isUtri_hprod hL _ _) (isUtri_hprod hL _ _)

/-! ## Whole-atom subhosts -/

variable {Y : Type} (e : Y → X) {a b : ℕ} (hab : a ≤ b) (ha : ∀ y, a ∈ A.bd (e y))
  (hb : ∀ y, b ∈ A.bd (e y))

/-- **The product of a whole-atom subhost** is the product of the parent over it. -/
theorem product_restrict (L : ℕ × ℕ × P → TMat k) (y : Y) :
    product ((A.comap e).restrict a b hab ha hb) L y = hprod A L (a, b) (e y) := by
  unfold product hprod atomList
  change lprod (((subStarts ((A.comap e).restrict a b hab ha hb) y (a, b)).sort (· ≤ ·)).map
    _) = _
  rw [NeighborOr.subStarts_restrict e hab ha hb y]
  congr 1
  apply List.map_congr_left
  intro s hs
  rw [mem_sort, mem_subStarts] at hs
  have h1 : a ≤ s := hs.2.1
  have h2 : s < b := hs.2.2
  rw [restrict_locate (A := A.comap e) (hab := hab) (ha := ha) (hb := hb) h1 h2]
  rfl

end Hidden

/-! ## Lists of calls -/

/-- **A public list of calls**: their joint output has the sum of the profiles, at every
input. -/
theorem hasProfile_mapList {X I S ι O : Type} [Fintype X] [Fintype I] [DecidableEq S]
    [DecidableEq O] {read : X → I → S} (l : List ι) (G : ι → X → O) (d : ι → X → ℝ)
    (h : ∀ i ∈ l, HasProfile read (G i) (d i)) :
    HasProfile read (fun x => l.map fun i => G i x) (fun x => (l.map fun i => d i x).sum) := by
  classical
  induction l with
  | nil =>
    simpa using HasProfile.const read (fun _ => ([] : List O)) fun _ _ => rfl
  | cons i l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    refine ((h.1.pair (ih h.2)).ofKer fun x y => ?_).mono fun x => by simp
    simp only [List.map_cons, Prod.mk.injEq, List.cons.injEq]

/-! ## The bound statements -/

/-- **Pure hidden products of width `k` with coefficient `C`**: on every strong hidden-atom
interface with coefficients `c` and `K · c`, the full product of every family of pure
letters of width `k` has a clean factorization of profile `C (1 + K) c √L`. -/
def PureBound (k : ℕ) (C : ℝ) : Prop :=
  ∀ (X P I S : Type) [Fintype X] [DecidableEq P] [Fintype I] [DecidableEq S]
    (A : Partition X P) (read : X → I → S) (c K : ℝ), 0 ≤ c → 0 ≤ K →
    A.HasStrongInterface read c K → ∀ L : ℕ × ℕ × P → TMat k, (∀ w, IsPure (L w)) →
    HasProfile read (product A L) (fun _ => C * (1 + K) * c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ))

/-- **Top thresholds of pure hidden products of width `k` with coefficient `T`**: on every
strong hidden-atom interface, for pure letters of width `k` and every real threshold `τ`,
the test `τ < topEntry (product)` has profile `T (1 + K) c √L`. -/
def ThresholdBound (k : ℕ) (T : ℝ) : Prop :=
  ∀ (X P I S : Type) [Fintype X] [DecidableEq P] [Fintype I] [DecidableEq S]
    (A : Partition X P) (read : X → I → S) (c K : ℝ), 0 ≤ c → 0 ≤ K →
    A.HasStrongInterface read c K → ∀ L : ℕ × ℕ × P → TMat k, (∀ w, IsPure (L w)) →
    ∀ τ : ℝ, HasProfile read (fun x => decide ((τ : Trop) < topEntry (product A L x)))
      (fun _ => T * (1 + K) * c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ))

/-- **Hidden unitriangular products of width `k` with coefficient `C`**
(`hid:unitriangular`): on every strong hidden-atom interface, the full product of every
family of unitriangular letters of width `k` has profile `C (1 + K) c √L`. -/
def UtriBound (k : ℕ) (C : ℝ) : Prop :=
  ∀ (X P I S : Type) [Fintype X] [DecidableEq P] [Fintype I] [DecidableEq S]
    (A : Partition X P) (read : X → I → S) (c K : ℝ), 0 ≤ c → 0 ≤ K →
    A.HasStrongInterface read c K → ∀ L : ℕ × ℕ × P → TMat k, (∀ w, IsUtri (L w)) →
    HasProfile read (product A L) (fun _ => C * (1 + K) * c * Real.sqrt ((A.hi - A.lo : ℕ) : ℝ))

theorem scale_mono {C C' K c L : ℝ} (h : C ≤ C') (hK : 0 ≤ K) (hc : 0 ≤ c) :
    C * (1 + K) * c * Real.sqrt L ≤ C' * (1 + K) * c * Real.sqrt L := by
  have : 0 ≤ (1 + K) * c * Real.sqrt L := by positivity
  nlinarith

theorem PureBound.mono {C C' : ℝ} (h : PureBound k C) (hC : C ≤ C') : PureBound k C' :=
  fun X P I S _ _ _ _ A read c K hc hK hS L hL => by
    classical
    exact (h X P I S A read c K hc hK hS L hL).mono fun _ => scale_mono hC hK hc

theorem ThresholdBound.mono {T T' : ℝ} (h : ThresholdBound k T) (hT : T ≤ T') :
    ThresholdBound k T' :=
  fun X P I S _ _ _ _ A read c K hc hK hS L hL τ => by
    classical
    exact (h X P I S A read c K hc hK hS L hL τ).mono fun _ => scale_mono hT hK hc

theorem UtriBound.mono {C C' : ℝ} (h : UtriBound k C) (hC : C ≤ C') : UtriBound k C' :=
  fun X P I S _ _ _ _ A read c K hc hK hS L hL => by
    classical
    exact (h X P I S A read c K hc hK hS L hL).mono fun _ => scale_mono hC hK hc

/-- Pure letters are unitriangular. -/
theorem UtriBound.pureBound {C : ℝ} (h : UtriBound k C) : PureBound k C :=
  fun X P I S _ _ _ _ A read c K hc hK hS L hL =>
    h X P I S A read c K hc hK hS L fun w => (hL w).toIsUtri

end MonoidProduct.HiddenAtoms.Unitriangular
