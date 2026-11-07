import MonoidProduct.Dyck.M2.EligibleWindowGeometry
import Mathlib.Data.Finset.Sort

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Public query and label embeddings for physical eligible windows -/
namespace MonoidProduct.M2

/-- Embed every local physical coordinate into its original query position. -/
def windowEmb {n : ℕ} (J : Window) (hhi : J.hi ≤ n) : Fin J.length ↪ Fin n where
  toFun i := ⟨J.lo + i.val, by have := i.isLt; dsimp [Window.length] at this; omega⟩
  inj' := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega

/-- The embedded source coordinate is the original public offset plus the local index. -/
@[simp] theorem windowEmb_val {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (i : Fin J.length) :
    (windowEmb J hhi i).val = J.lo + i.val := rfl

/-- Reindexing a finite word queries exactly the public embedded source coordinate. -/
theorem physicalWindowWord_comp {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (x : M2Word n) :
    physicalWindowWord (extendWord x) J = x ∘ windowEmb J hhi := by
  funext i
  exact extendWord_fin x (windowEmb J hhi i)

/-- Injectively relabel a separator's physical endpoints without changing its output type. -/
def EligibleLabel.map {m n : ℕ} (e : Fin m ↪ Fin n) : EligibleLabel m → EligibleLabel n
  | .pair i j b => .pair (e i) (e j) b
  | .split i j => .split (e i) (e j)
  | .zero => .zero
  | .fail => .fail

/-- Injective physical query embeddings give injective separator-label embeddings. -/
theorem EligibleLabel.map_injective {m n : ℕ} (e : Fin m ↪ Fin n) :
    Function.Injective (EligibleLabel.map e) := by
  intro p q h
  cases p <;> cases q <;> simp_all [EligibleLabel.map, e.injective.eq_iff]

/-- Shifted host left children retain exactly the source's left endpoint. -/
theorem window_leftChild_shift (J : Window) (i : Fin J.length) :
    ((hostWindow J.length).leftChild i.val).shift J.lo = J.leftChild (J.lo + i.val) := by
  simp [Window.shift, hostWindow, Window.leftChild, Nat.add_assoc]

/-- Shifted host right children retain exactly the source's right endpoint. -/
theorem window_rightChild_shift (J : Window) (hJ : J.lo ≤ J.hi) (i : Fin J.length) :
    ((hostWindow J.length).rightChild i.val).shift J.lo = J.rightChild (J.lo + i.val) := by
  simp [Window.shift, hostWindow, Window.rightChild, Window.length, Nat.add_sub_of_le hJ]

/-- Endpoint relabeling preserves exact local validity in both directions. -/
theorem eligibleLabel_window_valid {n M : ℕ} (J : Window) (hhi : J.hi ≤ n)
    (hJ : J.lo ≤ J.hi) (S : Finset ℕ) (x : M2Word n) (p : EligibleLabel J.length) :
    (p.map (windowEmb J hhi)).LocalValid J S M x ↔
      p.LocalValid (hostWindow J.length) (windowMask J S) M
        (physicalWindowWord (extendWord x) J) := by
  have hgeom := physicalWindowWord_host_geometry (extendWord x) J S hJ
  have hm := windowMask_eligible_iff J S
    (H := hostWindow J.length) ⟨le_rfl, le_rfl⟩
  simp only [hostWindow_shift J hJ] at hm
  have hc (i j : Fin J.length) :
      ConsecutiveActive (extendWord (physicalWindowWord (extendWord x) J)) i.val j.val ↔
        ConsecutiveActive (extendWord x) (J.lo + i.val) (J.lo + j.val) :=
    consecutiveActive_translate
      (fun t ht => extend_physicalWindowWord (mem_positions.mp ht).2)
      (mem_positions.mpr ⟨Nat.zero_le _, i.isLt⟩ : i.val ∈ (hostWindow J.length).positions)
      (mem_positions.mpr ⟨Nat.zero_le _, j.isLt⟩)
  have hj (j : Fin J.length) : J.lo + j.val ∈ J.positions := by
    apply mem_positions.mpr
    have := j.isLt
    dsimp [Window.length] at this
    omega
  have hw (i : Fin J.length) :
      physicalWindowWord (extendWord x) J i = x (windowEmb J hhi i) := by
    rw [physicalWindowWord_comp]
    rfl
  cases p with
  | pair i j b =>
      change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _ ∧ _)
      simp only [windowEmb_val, ← hm, hc, hw, hj, mem_positions, hostWindow,
        Nat.zero_le, j.isLt, true_and]
  | split i j =>
      change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
      simp only [windowEmb_val, ← hm, hc, hw, hj, mem_positions, hostWindow,
        Nat.zero_le, j.isLt, true_and]
  | zero =>
      change (_ < M ∧ _ = 0) ↔ (_ < M ∧ _ = 0)
      rw [hgeom.2.1, hgeom.2.2.1]
  | fail => rfl

/-- Endpoint relabeling preserves the exact two child active counts used by progress. -/
theorem eligibleLabel_window_progress {n : ℕ} (J : Window) (hhi : J.hi ≤ n)
    (hJ : J.lo ≤ J.hi) (S : Finset ℕ) (x : M2Word n) (p : EligibleLabel J.length) :
    EligibleProgress J S x (p.map (windowEmb J hhi)) ↔
      EligibleProgress (hostWindow J.length) (windowMask J S)
        (physicalWindowWord (extendWord x) J) p := by
  have hg := physicalWindowWord_host_geometry (extendWord x) J S hJ
  cases p with
  | pair i j b => rfl
  | zero => rfl
  | fail => rfl
  | split i j =>
      have hl := physicalWindowWord_geometry (extendWord x) J S
        (H := (hostWindow J.length).leftChild i.val)
        (by exact ⟨le_rfl, by change i.val + 1 ≤ J.length; omega⟩)
      have hr := physicalWindowWord_geometry (extendWord x) J S
        (H := (hostWindow J.length).rightChild j.val) ⟨Nat.zero_le _, le_rfl⟩
      rw [window_leftChild_shift] at hl
      rw [window_rightChild_shift J hJ] at hr
      change (_ ≤ _ ∧ _ ≤ _) ↔ (_ ≤ _ ∧ _ ≤ _)
      rw [hl.2.1, hr.2.1, hg.2.1]
      rfl

/-- Canonical increasing enumeration of an arbitrary translated public eligible mask. -/
noncomputable def windowEnumeration (J : Window) (S : Finset ℕ) :
    Fin (windowMask J S).card → Fin J.length := fun i =>
  ⟨(windowMask J S).orderEmbOfFin rfl i,
    (mem_windowMask.mp ((windowMask J S).orderEmbOfFin_mem rfl i)).1⟩

/-- Every finite eligible mask has a strictly increasing enumeration. -/
theorem windowEnumeration_strictMono (J : Window) (S : Finset ℕ) :
    StrictMono (windowEnumeration J S) :=
  fun _ _ hij => (windowMask J S).orderEmbOfFin rfl |>.strictMono hij

/-- The sorted list's physical mask is exactly the translated public mask. -/
theorem windowEnumeration_listMask (J : Window) (S : Finset ℕ) :
    listMask (windowEnumeration J S) = windowMask J S := by
  change Finset.univ.image ((windowMask J S).orderEmbOfFin rfl) = _
  exact (windowMask J S).image_orderEmbOfFin_univ rfl

/-- The sorted finite mask has precisely the original window's public eligible size. -/
theorem windowMask_card (J : Window) (S : Finset ℕ) (hJ : J.lo ≤ J.hi) :
    (windowMask J S).card = eligibleSize J S := by
  have hh := (physicalWindowWord_host_geometry (fun _ => none) J S hJ).1
  have hm : eligible (hostWindow J.length) (windowMask J S) = windowMask J S := by
    apply Finset.inter_eq_left.mpr
    intro i hi
    exact mem_positions.mpr ⟨Nat.zero_le _, (mem_windowMask.mp hi).1⟩
  simpa only [eligibleSize, hm] using hh

end MonoidProduct.M2
