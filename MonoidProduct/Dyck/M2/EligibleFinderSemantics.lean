import MonoidProduct.Dyck.M2.EligibleFinderProcedure
import MonoidProduct.Dyck.M2.StratifiedCountBounds

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact semantics of the shrinking eligible witness specification -/
namespace MonoidProduct.M2

/-- Public small-window sparsity needed only to bound the constant-size base case. -/
def FinderSparsity (b : ℕ) (J : Window) (S : Finset ℕ) : Prop :=
  ∀ H, H.Within J → H.length ≤ b → eligibleSize H S ≤ 3

/-- Sparsity restricts to every physical subwindow. -/
theorem FinderSparsity.restrict {b : ℕ} {J H : Window} {S : Finset ℕ}
    (hs : FinderSparsity b J S) (hH : H.Within J) : FinderSparsity b H S := by
  intro K hK hk
  exact hs K ⟨hH.1.trans hK.1, hK.2.trans hH.2⟩ hk

/-- Sparsity is unchanged by physical reindexing of a subwindow. -/
theorem FinderSparsity.window_reindex {b : ℕ} {J : Window} {S : Finset ℕ}
    (hs : FinderSparsity b J S) (hJ : J.lo ≤ J.hi) :
    FinderSparsity b (hostWindow J.length) (windowMask J S) := by
  intro H hH hlen
  have hwithin : (H.shift J.lo).Within J := by
    have := hH.2
    dsimp [Window.Within, Window.shift, hostWindow, Window.length] at *
    omega
  have hsize := eligibleSize_translate (windowMask_eligible_iff J S hH)
  rw [hsize]
  apply hs (H.shift J.lo) hwithin
  have he : (H.shift J.lo).length = H.length := by
    dsimp [Window.shift, Window.length]
    omega
  rwa [he]

/-- Each coordinate in the base list is eligible in the physical source host. -/
theorem finderBaseList_mem {n : ℕ} {S : Finset ℕ} {i : Fin n}
    (hi : i ∈ finderBaseList n S) : i.val ∈ S := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hi
  exact (mem_eligible.mp (finderList_mem (hostWindow n) S le_rfl q)).1

/-- Every host-eligible physical coordinate occurs in the exhaustive base list. -/
theorem mem_finderBaseList {n : ℕ} {S : Finset ℕ} {i : Fin n} (hi : i.val ∈ S) :
    i ∈ finderBaseList n S := by
  have hm : i.val ∈ listMask (finderList (hostWindow n) S le_rfl) := by
    rw [finderList_mask]
    exact mem_eligible.mpr ⟨hi, Nat.zero_le _, i.isLt⟩
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hm
  apply List.mem_map.mpr
  exact ⟨q, List.mem_finRange _, Fin.ext hq⟩

/-- The base list has precisely the public eligible cardinality. -/
theorem finderBaseList_length (n : ℕ) (S : Finset ℕ) :
    (finderBaseList n S).length = eligibleSize (hostWindow n) S := by
  simp only [finderBaseList, List.length_map, List.length_finRange]
  exact windowMask_card _ _ (Nat.zero_le _)

/-- A positive eligible count forces the exhaustive canonical base scan to return a pair. -/
theorem finderBaseList_positive {n : ℕ} (x : M2Word n) (S : Finset ℕ)
    (hr : 0 < localResetCount x (hostWindow n) S) :
    (canonicalLowLabel x (finderBaseList n S)).isPair = true := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hr
  obtain ⟨hi, j, hj, hp, he⟩ := mem_eligibleResets.mp hi
  have hi' := mem_eligible.mp hi
  have hj' := mem_positions.mp hj
  let a : Fin n := ⟨i, hi'.2.2⟩
  let c : Fin n := ⟨j, hj'.2⟩
  have hc : resetAt x a = true := (resetAt_true_iff x a).mpr
    ⟨c, hp, by simpa only [← extendWord_fin x a, ← extendWord_fin x c] using he⟩
  rw [canonicalLowLabel_isPair]
  exact List.any_eq_true.mpr ⟨a, mem_finderBaseList hi'.1, hc⟩

/-- The canonical base scan returns an exact valid signed reset on every positive input. -/
theorem finderBaseList_valid {n M : ℕ} (x : M2Word n) (S : Finset ℕ)
    (hr : 0 < localResetCount x (hostWindow n) S) :
    (canonicalLowLabel x (finderBaseList n S)).isPair = true ∧
      (canonicalLowLabel x (finderBaseList n S)).LocalValid (hostWindow n) S M x := by
  have hp := finderBaseList_positive x S hr
  exact ⟨hp, (EligibleLabel.valid_iff_local_host S M x _).mp
    (canonicalLowLabel_pair_valid x S _ (fun _ hi => finderBaseList_mem hi) hp)⟩

/-- Endpoint lifting preserves whether a label is a signed pair. -/
@[simp] theorem eligibleLabel_map_isPair {m n : ℕ} (e : Fin m ↪ Fin n) (p : EligibleLabel m) :
    (p.map e).isPair = p.isPair := by cases p <;> rfl

/-- A valid pair in a physical subwindow is also a valid pair in the full source host. -/
theorem localPair_valid_host {n M : ℕ} {x : M2Word n} {J : Window} {S : Finset ℕ}
    {p : EligibleLabel n} (hhi : J.hi ≤ n) (hp : p.isPair = true)
    (hv : p.LocalValid J S M x) : p.LocalValid (hostWindow n) S M x := by
  cases p with
  | pair i j b =>
      obtain ⟨hi, hj, hrest⟩ := hv
      have hi' := mem_eligible.mp hi
      have hj' := mem_positions.mp hj
      exact ⟨mem_eligible.mpr ⟨hi'.1, Nat.zero_le _, hi'.2.2.trans_le hhi⟩,
        mem_positions.mpr ⟨Nat.zero_le _, hj'.2.trans_le hhi⟩, hrest⟩
  | split i j => simp [EligibleLabel.isPair] at hp
  | zero => simp [EligibleLabel.isPair] at hp
  | fail => simp [EligibleLabel.isPair] at hp

/-- Failure of the exact current-window pivot check excludes an eligible midpoint crossing. -/
theorem canonicalPivot_no_crossing {n : ℕ} (x : M2Word n) (S : Finset ℕ) (i : Fin n)
    (hi : (canonicalEligibleLabel x i).isPair ≠ true) :
    ∀ j, ¬EligibleCrossing (extendWord x) (hostWindow n) S i.val j := by
  intro j hj
  have hjn : j < n := (mem_positions.mp hj.2.1).2
  let a : Fin n := ⟨j, hjn⟩
  have hr : resetAt x i = true := (resetAt_true_iff x i).mpr
    ⟨a, hj.2.2.1, by simpa only [← extendWord_fin x i, ← extendWord_fin x a] using hj.2.2.2⟩
  exact hi (by rwa [canonicalEligibleLabel_isPair])

end MonoidProduct.M2
