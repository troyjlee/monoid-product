import MonoidProduct.Tropical.PureSwitching
set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Minimal saturated hulls in the original dyadic tree

The nodes below are bounded nodes of the fixed tree on the original `2 ^ L`
positions. Their position sets and products are exactly `nodeSet` and
`nodeProd`. We first prove the intrinsic tree geometry, then specialize it
to strict saturation of the widest switching bound of actual pure products.
These are structural and matrix theorems, not query-cost claims.
-/

namespace MonoidProduct

/-- A nonempty node of the fixed complete binary tree on `2 ^ L` original
positions. Height zero denotes a singleton. -/
@[ext] structure DyadicNode (L : ℕ) where
  height : ℕ
  «prefix» : ℕ
  height_le : height ≤ L
  prefix_lt : «prefix» < 2 ^ (L - height)
  deriving DecidableEq

namespace DyadicNode

variable {L : ℕ}

/-- Original positions under a bounded node. -/
def positions (u : DyadicNode L) : Finset (Fin (2 ^ L)) :=
  nodeSet L u.height u.prefix

/-- The ordered product at an original tree node. -/
noncomputable def product {σ : Type} [Fintype σ] [DecidableEq σ] {k : ℕ}
    (letter : σ → TMat k) (x : Fin (2 ^ L) → σ) (u : DyadicNode L) : TMat k :=
  nodeProd letter L u.height u.prefix x

/-- Descendancy in the fixed original tree, including equality. -/
def Below (u v : DyadicNode L) : Prop :=
  u.height ≤ v.height ∧ u.positions ⊆ v.positions

@[refl] theorem Below.refl (u : DyadicNode L) : u.Below u := ⟨le_rfl, subset_rfl⟩

@[trans] theorem Below.trans {u v w : DyadicNode L}
    (huv : u.Below v) (hvw : v.Below w) : u.Below w :=
  ⟨huv.1.trans hvw.1, huv.2.trans hvw.2⟩

/-- Every bounded node contains its original leftmost position. -/
theorem positions_nonempty (u : DyadicNode L) : u.positions.Nonempty := by
  have hpow : 2 ^ (L - u.height) * 2 ^ u.height = 2 ^ L := by
    rw [← pow_add, Nat.sub_add_cancel u.height_le]
  have hbound : u.prefix * 2 ^ u.height < 2 ^ L := by
    rw [← hpow]
    exact Nat.mul_lt_mul_of_pos_right u.prefix_lt (Nat.two_pow_pos _)
  refine ⟨⟨u.prefix * 2 ^ u.height, hbound⟩, ?_⟩
  change (⟨u.prefix * 2 ^ u.height, hbound⟩ : Fin (2 ^ L)) ∈
    nodeSet L u.height u.prefix
  rw [mem_nodeSet]
  exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)

/-- At a fixed height, intersecting nodes are the same node. -/
theorem eq_of_height_eq_of_common {u v : DyadicNode L}
    (hh : u.height = v.height) {i : Fin (2 ^ L)}
    (hiu : i ∈ u.positions) (hiv : i ∈ v.positions) : u = v := by
  apply DyadicNode.ext hh
  change i ∈ nodeSet L u.height u.prefix at hiu
  change i ∈ nodeSet L v.height v.prefix at hiv
  rw [mem_nodeSet] at hiu hiv
  rw [hh] at hiu
  exact hiu.symm.trans hiv

/-- Equal-height descendants coincide. -/
theorem eq_of_below_of_height_eq {u v : DyadicNode L}
    (huv : u.Below v) (hh : u.height = v.height) : u = v := by
  obtain ⟨i, hi⟩ := u.positions_nonempty
  exact eq_of_height_eq_of_common hh hi (huv.2 hi)

theorem Below.antisymm {u v : DyadicNode L}
    (huv : u.Below v) (hvu : v.Below u) : u = v :=
  eq_of_below_of_height_eq huv (Nat.le_antisymm huv.1 hvu.1)

/-- Division by a larger dyadic scale factors through a smaller scale. -/
theorem div_pow_of_le (i : ℕ) {a b : ℕ} (hab : a ≤ b) :
    i / 2 ^ b = (i / 2 ^ a) / 2 ^ (b - a) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hab]

/-- Overlapping dyadic nodes are nested, with the shorter node below the
longer one. This is about the original positions, not a reconstructed tree. -/
theorem below_of_common {u v : DyadicNode L} (hh : u.height ≤ v.height)
    {i : Fin (2 ^ L)} (hiu : i ∈ u.positions) (hiv : i ∈ v.positions) :
    u.Below v := by
  refine ⟨hh, ?_⟩
  intro j hj
  change i ∈ nodeSet L u.height u.prefix at hiu
  change i ∈ nodeSet L v.height v.prefix at hiv
  change j ∈ nodeSet L u.height u.prefix at hj
  change j ∈ nodeSet L v.height v.prefix
  rw [mem_nodeSet] at hiu hiv hj ⊢
  rw [div_pow_of_le _ hh, hiu] at hiv
  rw [div_pow_of_le _ hh, hj, hiv]

/-- Laminarity of all bounded nodes in the fixed tree. -/
theorem disjoint_or_below (u v : DyadicNode L) :
    Disjoint u.positions v.positions ∨ u.Below v ∨ v.Below u := by
  classical
  by_cases hd : Disjoint u.positions v.positions
  · exact Or.inl hd
  right
  obtain ⟨i, hiu, hiv⟩ := Finset.not_disjoint_iff.mp hd
  rcases le_total u.height v.height with hh | hh
  · exact Or.inl (below_of_common hh hiu hiv)
  · exact Or.inr (below_of_common hh hiv hiu)

/-- The full original tree root. -/
def root (L : ℕ) : DyadicNode L := ⟨L, 0, le_rfl, by simp⟩

@[simp] theorem positions_root : (root L).positions = Finset.univ := by
  ext i
  simp only [positions, root, mem_nodeSet, Finset.mem_univ, iff_true]
  exact Nat.div_eq_of_lt i.isLt

/-- Every original node lies under the original root. -/
theorem below_root (u : DyadicNode L) : u.Below (root L) :=
  ⟨u.height_le, by rw [positions_root]; exact Finset.subset_univ _⟩

private theorem child_prefix_lt (u : DyadicNode L) (h : 0 < u.height) :
    2 * u.prefix + 1 < 2 ^ (L - (u.height - 1)) := by
  have hu := u.height_le
  have hp := u.prefix_lt
  have he : L - (u.height - 1) = (L - u.height) + 1 := by omega
  rw [he, pow_succ]
  omega

/-- Left child, with the same absolute original-position addresses. -/
def left (u : DyadicNode L) (h : 0 < u.height) : DyadicNode L :=
  ⟨u.height - 1, 2 * u.prefix, by have := u.height_le; omega, by have := child_prefix_lt u h; omega⟩

/-- Right child, with the same absolute original-position addresses. -/
def right (u : DyadicNode L) (h : 0 < u.height) : DyadicNode L :=
  ⟨u.height - 1, 2 * u.prefix + 1, by have := u.height_le; omega, child_prefix_lt u h⟩

/-- The two bounded children partition the original positions of their parent. -/
theorem positions_split (u : DyadicNode L) (h : 0 < u.height) :
    u.positions = (u.left h).positions ∪ (u.right h).positions := by
  change nodeSet L u.height u.prefix =
    nodeSet L (u.height - 1) (2 * u.prefix) ∪
      nodeSet L (u.height - 1) (2 * u.prefix + 1)
  conv_lhs => rw [show u.height = (u.height - 1) + 1 by omega]
  exact nodeSet_succ _ _

theorem left_below (u : DyadicNode L) (h : 0 < u.height) :
    (u.left h).Below u := by
  refine ⟨Nat.sub_le _ _, ?_⟩
  rw [u.positions_split h]
  exact Finset.subset_union_left

theorem right_below (u : DyadicNode L) (h : 0 < u.height) :
    (u.right h).Below u := by
  refine ⟨Nat.sub_le _ _, ?_⟩
  rw [u.positions_split h]
  exact Finset.subset_union_right

/-- A proper descendant belongs to one of the two original children. -/
theorem below_child {u v : DyadicNode L} (huv : u.Below v)
    (hh : u.height < v.height) :
    u.Below (v.left (by omega)) ∨ u.Below (v.right (by omega)) := by
  obtain ⟨i, hi⟩ := u.positions_nonempty
  have hiv := huv.2 hi
  rw [v.positions_split (by omega), Finset.mem_union] at hiv
  rcases hiv with hl | hr
  · exact Or.inl (below_of_common (by change u.height ≤ v.height - 1; omega) hi hl)
  · exact Or.inr (below_of_common (by change u.height ≤ v.height - 1; omega) hi hr)

/-- An intrinsic minimal node of a property on the fixed original tree. -/
def Minimal (S : DyadicNode L → Prop) (u : DyadicNode L) : Prop :=
  S u ∧ ∀ v, v.Below u → S v → v = u

/-- Any marked node contains an intrinsic minimal marked node. This geometry
needs no monotonicity assumption on the marking. -/
theorem exists_minimal_below (S : DyadicNode L → Prop) (u : DyadicNode L)
    (hu : S u) : ∃ v, v.Below u ∧ Minimal S v := by
  classical
  generalize he : u.height = j
  induction j using Nat.strong_induction_on generalizing u with
  | h j ih =>
    by_cases hm : ∀ v, v.Below u → S v → v = u
    · exact ⟨u, Below.refl u, hu, hm⟩
    push Not at hm
    obtain ⟨v, hvu, hv, hne⟩ := hm
    have hlt : v.height < j := by
      have hle := hvu.1
      have hneq : v.height ≠ u.height := fun hh => hne (eq_of_below_of_height_eq hvu hh)
      omega
    obtain ⟨w, hwv, hwm⟩ := ih v.height hlt v hv rfl
    exact ⟨w, hwv.trans hvu, hwm⟩

/-- Distinct intrinsic minimal nodes cannot be comparable. -/
theorem Minimal.antichain {S : DyadicNode L → Prop} {u v : DyadicNode L}
    (hu : Minimal S u) (hv : Minimal S v) (huv : u.Below v) : u = v :=
  hv.2 u huv hu.1

/-- Intrinsic minimal nodes have disjoint original supports. -/
theorem Minimal.disjoint {S : DyadicNode L → Prop} {u v : DyadicNode L}
    (hu : Minimal S u) (hv : Minimal S v) (hne : u ≠ v) :
    Disjoint u.positions v.positions := by
  rcases disjoint_or_below u v with hd | huv | hvu
  · exact hd
  · exact (hne (hu.antichain hv huv)).elim
  · exact (hne (hv.antichain hu hvu).symm).elim

/-- Heredity here means that the property persists on original ancestors. -/
def Hereditary (S : DyadicNode L → Prop) : Prop :=
  ∀ ⦃u v⦄, u.Below v → S u → S v

/-- For an ancestor-hereditary property with unmarked leaves, intrinsic
minimality is exactly the paper's two-unsaturated-children test. -/
theorem minimal_iff_children {S : DyadicNode L → Prop}
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (u : DyadicNode L) :
    Minimal S u ↔ S u ∧ ∃ h : 0 < u.height,
      ¬ S (u.left h) ∧ ¬ S (u.right h) := by
  constructor
  · intro hm
    have hp : 0 < u.height := by
      by_contra hn
      exact hleaf u (by omega) hm.1
    refine ⟨hm.1, hp, ?_, ?_⟩
    · intro hl
      have he := hm.2 (u.left hp) (u.left_below hp) hl
      have hh := congrArg DyadicNode.height he
      change u.height - 1 = u.height at hh
      omega
    · intro hr
      have he := hm.2 (u.right hp) (u.right_below hp) hr
      have hh := congrArg DyadicNode.height he
      change u.height - 1 = u.height at hh
      omega
  · rintro ⟨hs, hp, hl, hr⟩
    refine ⟨hs, ?_⟩
    intro v hvu hv
    by_cases hh : v.height = u.height
    · exact eq_of_below_of_height_eq hvu hh
    have hlt : v.height < u.height := lt_of_le_of_ne hvu.1 hh
    rcases below_child hvu hlt with hvl | hvr
    · exact (hl (hmono hvl hv)).elim
    · exact (hr (hmono hvr hv)).elim

/-- Child-to-parent persistence suffices for full ancestor heredity. -/
theorem hereditary_of_children {S : DyadicNode L → Prop}
    (hleft : ∀ u h, S (u.left h) → S u)
    (hright : ∀ u h, S (u.right h) → S u) : Hereditary S := by
  intro u v huv hu
  generalize he : v.height = j
  induction j using Nat.strong_induction_on generalizing u v with
  | h j ih =>
    by_cases hh : u.height = v.height
    · exact eq_of_below_of_height_eq huv hh ▸ hu
    have hlt : u.height < v.height := lt_of_le_of_ne huv.1 hh
    have hv : 0 < v.height := by omega
    rcases below_child huv hlt with hl | hr
    · exact hleft v hv (ih (v.height - 1) (by omega) (u := u) (v := v.left hv) hl hu rfl)
    · exact hright v hv (ih (v.height - 1) (by omega) (u := u) (v := v.right hv) hr hu rfl)

/-- For an ancestor-hereditary property, a node is marked precisely when
it contains an intrinsic minimal marked node. -/
theorem marked_iff_contains_minimal {S : DyadicNode L → Prop}
    (hmono : Hereditary S) (u : DyadicNode L) :
    S u ↔ ∃ v, v.Below u ∧ Minimal S v := by
  constructor
  · exact exists_minimal_below S u
  · rintro ⟨v, hvu, hv⟩
    exact hmono hvu hv.1

end DyadicNode

variable {σ : Type} [Fintype σ] [DecidableEq σ] {k L : ℕ}

omit [DecidableEq σ] in
/-- Each original dyadic product is an ordered product of actual letters.
The proof follows the original recursive tree and uses an empty word only
for an out-of-range leaf. No matrix satisfying only abstract inequalities
is substituted for the original product. -/
theorem nodeProd_eq_linProd (letter : σ → TMat k) (x : Fin (2 ^ L) → σ)
    (j p : ℕ) : ∃ n, ∃ y : Fin n → σ, nodeProd letter L j p x = linProd letter n y := by
  classical
  induction j generalizing p with
  | zero =>
    by_cases hp : p < 2 ^ L
    · refine ⟨1, fun _ => x ⟨p, hp⟩, ?_⟩
      simp [nodeProd_zero_of_lt letter hp, linProd_succ, linProd_zero]
    · exact ⟨0, Fin.elim0, nodeProd_zero_of_le letter hp x⟩
  | succ j ih =>
    obtain ⟨n, y, hy⟩ := ih (2 * p)
    obtain ⟨m, z, hz⟩ := ih (2 * p + 1)
    refine ⟨n + m, Fin.append y z, ?_⟩
    rw [nodeProd_succ, hy, hz, pureSwitching_linProd_append]

namespace DyadicNode

/-- The bounded node product splits at its two original children. -/
theorem product_split (letter : σ → TMat k) (x : Fin (2 ^ L) → σ)
    (u : DyadicNode L) (h : 0 < u.height) :
    product letter x u = tmul (product letter x (u.left h)) (product letter x (u.right h)) := by
  unfold product
  change nodeProd letter L u.height u.prefix x =
    tmul (nodeProd letter L (u.height - 1) (2 * u.prefix) x)
      (nodeProd letter L (u.height - 1) (2 * u.prefix + 1) x)
  conv_lhs => rw [show u.height = (u.height - 1) + 1 by omega]
  exact nodeProd_succ _ _ _ _

/-- Actual strict saturation of the widest switching bound. The dimension
`k + 4` is the nontrivial range in which pure singletons are unsaturated. -/
def Saturated (letter : σ → TMat (k + 4)) (x : Fin (2 ^ L) → σ)
    (τ : ℝ) (u : DyadicNode L) : Prop :=
  (τ : Trop) < switchingBound (product letter x u)
    0 (Fin.last (k + 3)) 1 ⟨k + 2, by omega⟩

/-- Minimal saturated hulls are defined intrinsically in the original tree,
without a recursive host or any locally rebuilt delimiter family. -/
def MinimalSaturated (letter : σ → TMat (k + 4)) (x : Fin (2 ^ L) → σ)
    (τ : ℝ) (u : DyadicNode L) : Prop := Minimal (Saturated letter x τ) u

/-- A pure singleton has a missing widest switch, so cannot be saturated at
any finite real threshold. -/
theorem not_saturated_leaf {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ L) → σ) (τ : ℝ)
    (u : DyadicNode L) (hu : u.height = 0) : ¬ Saturated letter x τ u := by
  have hp : u.prefix < 2 ^ L := by simpa [hu] using u.prefix_lt
  unfold Saturated product
  rw [hu, nodeProd_zero_of_lt letter hp]
  rw [(hL _).switchingBound_eq_bot 0 (Fin.last (k + 3)) 1
    ⟨k + 2, by omega⟩ (by change 0 + 1 < k + 2; omega)]
  exact not_lt_bot

/-- Extending an actual pure left-child product by its actual right sibling
preserves strict saturation. -/
theorem saturated_of_left {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ L) → σ) (τ : ℝ)
    (u : DyadicNode L) (h : 0 < u.height) :
    Saturated letter x τ (u.left h) → Saturated letter x τ u := by
  intro hs
  unfold Saturated at hs ⊢
  rw [product_split letter x u h]
  obtain ⟨n, y, hy⟩ := nodeProd_eq_linProd letter x (u.left h).height (u.left h).prefix
  change product letter x (u.left h) = linProd letter n y at hy
  rw [hy] at hs ⊢
  exact hs.trans_le (pure_linProd_switchingBound_tmul_right hL y
    (isUtri_nodeProd (fun a => (hL a).toIsUtri) _ _ x) (Fin.zero_le _))

/-- Extending an actual pure right-child product by its actual left sibling
preserves strict saturation. -/
theorem saturated_of_right {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ L) → σ) (τ : ℝ)
    (u : DyadicNode L) (h : 0 < u.height) :
    Saturated letter x τ (u.right h) → Saturated letter x τ u := by
  intro hs
  unfold Saturated at hs ⊢
  rw [product_split letter x u h]
  obtain ⟨n, y, hy⟩ := nodeProd_eq_linProd letter x (u.right h).height (u.right h).prefix
  change product letter x (u.right h) = linProd letter n y at hy
  rw [hy] at hs ⊢
  exact hs.trans_le (pure_linProd_switchingBound_tmul_left hL y
    (isUtri_nodeProd (fun a => (hL a).toIsUtri) _ _ x) (Fin.le_last _))

/-- Saturation heredity is proved for actual pure products on original
positions, rather than assumed as an abstract predicate hypothesis. -/
theorem saturated_hereditary {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ L) → σ) (τ : ℝ) :
    Hereditary (Saturated letter x τ) :=
  hereditary_of_children (saturated_of_left hL x τ) (saturated_of_right hL x τ)

/-- The two-child test is exactly intrinsic minimal saturated-hull membership
for the fixed original word. -/
theorem minimalSaturated_iff_children {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ L) → σ) (τ : ℝ)
    (u : DyadicNode L) :
    MinimalSaturated letter x τ u ↔ Saturated letter x τ u ∧
      ∃ h : 0 < u.height, ¬ Saturated letter x τ (u.left h) ∧
        ¬ Saturated letter x τ (u.right h) :=
  minimal_iff_children (saturated_hereditary hL x τ) (not_saturated_leaf hL x τ) u

/-- Every saturated original node contains a minimal saturated hull. -/
theorem exists_minimalSaturated_below {letter : σ → TMat (k + 4)}
    {x : Fin (2 ^ L) → σ} {τ : ℝ} {u : DyadicNode L}
    (hu : Saturated letter x τ u) :
    ∃ v, v.Below u ∧ MinimalSaturated letter x τ v :=
  exists_minimal_below (Saturated letter x τ) u hu

/-- A dyadic node contains a full original minimal saturated hull exactly
when it is saturated. In particular a hull-free dyadic tile is unsaturated. -/
theorem saturated_iff_contains_minimalSaturated {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ L) → σ) (τ : ℝ)
    (u : DyadicNode L) :
    Saturated letter x τ u ↔ ∃ v, v.Below u ∧ MinimalSaturated letter x τ v :=
  marked_iff_contains_minimal (saturated_hereditary hL x τ) u

/-- Distinct actual minimal saturated hulls form an intrinsic antichain. -/
theorem minimalSaturated_antichain {letter : σ → TMat (k + 4)}
    {x : Fin (2 ^ L) → σ} {τ : ℝ} {u v : DyadicNode L}
    (hu : MinimalSaturated letter x τ u) (hv : MinimalSaturated letter x τ v)
    (huv : u.Below v) : u = v := Minimal.antichain hu hv huv

/-- Distinct actual minimal saturated hulls have disjoint original positions. -/
theorem minimalSaturated_disjoint {letter : σ → TMat (k + 4)}
    {x : Fin (2 ^ L) → σ} {τ : ℝ} {u v : DyadicNode L}
    (hu : MinimalSaturated letter x τ u) (hv : MinimalSaturated letter x τ v)
    (hne : u ≠ v) : Disjoint u.positions v.positions := Minimal.disjoint hu hv hne

/-- The top entry of an actual pure node product is bounded by its widest
switch, including all missing-entry cases. -/
theorem product_top_le_switchingBound {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ L) → σ) (u : DyadicNode L) :
    product letter x u 0 (Fin.last (k + 3)) ≤
      switchingBound (product letter x u) 0 (Fin.last (k + 3)) 1 ⟨k + 2, by omega⟩ := by
  obtain ⟨n, y, hy⟩ := nodeProd_eq_linProd letter x u.height u.prefix
  change product letter x u = linProd letter n y at hy
  rw [hy]
  exact pure_linProd_le_switchingBound hL y (Fin.zero_le _)
    (by change 1 ≤ k + 2; omega) (Fin.le_last _)

/-- Unsaturated original nodes have top entry at most the threshold. This
justifies the child-top hypotheses in the minimal-hull payload formula. -/
theorem unsaturated_top_le {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ L) → σ) (τ : ℝ)
    (u : DyadicNode L) (hu : ¬ Saturated letter x τ u) :
    product letter x u 0 (Fin.last (k + 3)) ≤ (τ : Trop) :=
  (product_top_le_switchingBound hL x u).trans (le_of_not_gt hu)

/-- A minimal hull is positive exactly when an interior-state cross of its
two original children is positive. Both child top entries are discarded by
the threshold test, so only proper entries of the children are needed. This
is the minimal-hull payload identity, not an access-cost construction. -/
theorem minimalSaturated_top_gt_iff_cross {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ L) → σ) (τ : ℝ)
    (u : DyadicNode L) (hu : MinimalSaturated letter x τ u) (h : 0 < u.height) :
    (τ : Trop) < product letter x u 0 (Fin.last (k + 3)) ↔
      (τ : Trop) < (Finset.Ioo 0 (Fin.last (k + 3))).sup fun t =>
        product letter x (u.left h) 0 t +
          product letter x (u.right h) t (Fin.last (k + 3)) := by
  obtain ⟨_, _, hleft, hright⟩ := (minimalSaturated_iff_children hL x τ u).mp hu
  have hltop := unsaturated_top_le hL x τ (u.left h) hleft
  have hrtop := unsaturated_top_le hL x τ (u.right h) hright
  have hLU := isUtri_nodeProd (fun a => (hL a).toIsUtri)
    (u.left h).height (u.left h).prefix x
  have hRU := isUtri_nodeProd (fun a => (hL a).toIsUtri)
    (u.right h).height (u.right h).prefix x
  change IsUtri (product letter x (u.left h)) at hLU
  change IsUtri (product letter x (u.right h)) at hRU
  rw [product_split letter x u h]
  change (τ : Trop) < Finset.univ.sup (fun t =>
      product letter x (u.left h) 0 t +
        product letter x (u.right h) t (Fin.last (k + 3))) ↔ _
  rw [Finset.lt_sup_iff, Finset.lt_sup_iff]
  constructor
  · rintro ⟨t, _, ht⟩
    have hzero : t ≠ 0 := by
      intro he
      subst t
      rw [hLU.diag, zero_add] at ht
      exact not_lt_of_ge hrtop ht
    have hlast : t ≠ Fin.last (k + 3) := by
      intro he
      subst t
      rw [hRU.diag, add_zero] at ht
      exact not_lt_of_ge hltop ht
    exact ⟨t, Finset.mem_Ioo.mpr
      ⟨lt_of_le_of_ne (Fin.zero_le _) hzero.symm,
        lt_of_le_of_ne (Fin.le_last _) hlast⟩, ht⟩
  · rintro ⟨t, _, ht⟩
    exact ⟨t, Finset.mem_univ _, ht⟩

end DyadicNode
end MonoidProduct
