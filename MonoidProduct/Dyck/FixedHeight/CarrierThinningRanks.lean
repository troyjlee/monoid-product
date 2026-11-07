import MonoidProduct.Dyck.FixedHeight.CarrierThinning
import MonoidProduct.Dyck.M2.StratifiedDensity

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact conversion between physical carrier windows and public rank windows -/

namespace MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.M2 CarrierBase

/-- The physical address at one public sorted-carrier rank. -/
noncomputable def address (P : Finset ℕ) (r : Fin P.card) : ℕ := P.orderEmbOfFin rfl r

/-- Every public list address lies in the original carrier. -/
theorem address_mem (P : Finset ℕ) (r : Fin P.card) : address P r ∈ P :=
  P.orderEmbOfFin_mem rfl r

/-- Public address enumeration and public rank are exact inverses. -/
@[simp] theorem rank_address (P : Finset ℕ) (r : Fin P.card) : rank P (address P r) = r.val := by
  rw [rank, dite_eq_left (address_mem P r)]
  exact congrArg Fin.val ((P.orderIsoOfFin rfl).symm_apply_apply r)

/-- Returning from an original carrier address's rank recovers that address. -/
theorem address_rank {P : Finset ℕ} {i : ℕ} (hi : i ∈ P) :
    address P ⟨rank P i, rank_lt hi⟩ = i := by
  apply rank_injective (address_mem _ _) hi
  exact rank_address _ _

/-- Public ranks strictly preserve the original physical address order. -/
theorem rank_lt_rank_iff {P : Finset ℕ} {i j : ℕ} (hi : i ∈ P) (hj : j ∈ P) :
    rank P i < rank P j ↔ i < j := by
  simp only [rank, dite_eq_left hi, dite_eq_left hj]
  exact (P.orderIsoOfFin rfl).symm.lt_iff_lt

/-- The public rank cut before a physical coordinate. -/
def cut (P : Finset ℕ) (c : ℕ) : ℕ := (P.filter fun i => i < c).card

/-- A public rank cut never exceeds the original list length. -/
theorem cut_le_card (P : Finset ℕ) (c : ℕ) : cut P c ≤ P.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-- At a carrier address, counting previous public addresses gives its exact rank. -/
theorem cut_eq_rank {P : Finset ℕ} {i : ℕ} (hi : i ∈ P) : cut P i = rank P i := by
  classical
  rw [← Finset.card_range (rank P i)]
  apply Finset.card_bij (fun j _ => rank P j)
  · intro j hj
    obtain ⟨hjP, hji⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_range.mpr ((rank_lt_rank_iff hjP hi).mpr hji)
  · intro j hj k hk heq
    exact rank_injective (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1 heq
  · intro r hr
    have hri := Finset.mem_range.mp hr
    let a : Fin P.card := ⟨r, hri.trans (rank_lt hi)⟩
    refine ⟨address P a, Finset.mem_filter.mpr ⟨address_mem P a, ?_⟩, rank_address P a⟩
    apply (rank_lt_rank_iff (address_mem P a) hi).mp
    simpa only [rank_address] using hri

/-- A physical address is before a cut exactly when its rank is before the public rank cut. -/
theorem rank_lt_cut_iff {P : Finset ℕ} {i c : ℕ} (hi : i ∈ P) :
    rank P i < cut P c ↔ i < c := by
  classical
  rw [← cut_eq_rank hi]
  constructor
  · intro h
    by_contra hn
    have hsub : (P.filter fun j => j < c) ⊆ P.filter fun j => j < i := by
      intro j hj
      obtain ⟨hjP, hjc⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjP, by omega⟩
    have := Finset.card_le_card hsub
    change cut P c ≤ cut P i at this
    omega
  · intro hic
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro j hj
      obtain ⟨hjP, hji⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjP, hji.trans hic⟩
    · intro heq
      have him : i ∈ P.filter fun j => j < c := Finset.mem_filter.mpr ⟨hi, hic⟩
      rw [← heq] at him
      exact (Nat.lt_irrefl i) (Finset.mem_filter.mp him).2

/-- The public rank window corresponding exactly to a physical window. -/
def rankWindow (P : Finset ℕ) (H : Window) : Window := ⟨cut P H.lo, cut P H.hi⟩

/-- Original carrier membership in a physical window is equivalent to public
rank membership in its corresponding rank window. -/
theorem rank_mem_window_iff {P : Finset ℕ} {H : Window} {i : ℕ} (hi : i ∈ P) :
    rank P i ∈ (rankWindow P H).positions ↔ i ∈ H.positions := by
  simp only [mem_positions, rankWindow]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, (rank_lt_cut_iff hi).mp hhi⟩
    by_contra hn
    have := (rank_lt_cut_iff hi).mpr (show i < H.lo by omega)
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, (rank_lt_cut_iff hi).mpr hhi⟩
    by_contra hn
    have := (rank_lt_cut_iff hi).mp (show rank P i < cut P H.lo by omega)
    omega

/-- Mapping all carrier addresses in a physical window to their public ranks
fills its rank window, including all gaps between consecutive carrier addresses. -/
theorem image_rank_eligible (P : Finset ℕ) (H : Window) :
    (eligible H P).image (rank P) = (rankWindow P H).positions := by
  classical
  ext r
  constructor
  · intro hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact (rank_mem_window_iff (Finset.mem_inter.mp hi).1).mpr (Finset.mem_inter.mp hi).2
  · intro hr
    have hrcard : r < P.card := (mem_positions.mp hr).2.trans_le (cut_le_card P H.hi)
    let a : Fin P.card := ⟨r, hrcard⟩
    refine Finset.mem_image.mpr ⟨address P a, Finset.mem_inter.mpr ⟨address_mem P a, ?_⟩,
      rank_address P a⟩
    apply (rank_mem_window_iff (address_mem P a)).mp
    simpa only [rank_address] using hr

/-- The physical carrier count is exactly the length of its public rank window. -/
theorem eligibleSize_eq_rankWindow_length (P : Finset ℕ) (H : Window) :
    eligibleSize H P = (rankWindow P H).length := by
  classical
  have hc : ((eligible H P).image (rank P)).card = (eligible H P).card :=
    Finset.card_image_iff.mpr (fun i hi j hj h =>
    rank_injective (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hj).1 h)
  rw [image_rank_eligible] at hc
  simpa only [Window.positions, Nat.card_Ico, Window.length, eligibleSize] using hc.symm

/-- A physical rank window is contained in the padded public list. -/
theorem rankWindow_within {P : Finset ℕ} {B : ℕ} (hB : 0 < B) (H : Window) :
    (rankWindow P H).Within (hostWindow (blockCount P B * B)) := by
  refine ⟨Nat.zero_le _, (cut_le_card P H.hi).trans ?_⟩
  have hmod := Nat.mod_lt P.card hB
  have hdiv := Nat.mod_add_div P.card B
  dsimp [hostWindow, blockCount]
  nlinarith

/-- Selection at a public carrier rank agrees with selection by the ordinary
stratified mask on the padded public rank interval. -/
theorem rank_selected_iff {P : Finset ℕ} {B : ℕ} (hB : 0 < B)
    (σ : Mask P B) {i : ℕ} (_hi : i ∈ P) :
    rank P i ∈ stratifiedPhysicalMask σ ↔ σ.Selects (site P hB i) := by
  classical
  simp only [stratifiedPhysicalMask, listMask, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha⟩
    rw [stratifiedEmb_val] at ha
    have hq : rank P i / B = a.val := by
      rw [← ha, Nat.mul_add_div hB, Nat.div_eq_of_lt (σ a).isLt, Nat.add_zero]
    have hr : rank P i % B = (σ a).val := by
      rw [← ha, Nat.mul_add_mod, Nat.mod_eq_of_lt (σ a).isLt]
    have hblock : (site P hB i).1 = a := Fin.ext hq
    change σ (site P hB i).1 = (site P hB i).2
    rw [hblock]
    exact Fin.ext hr.symm
  · intro hsel
    refine ⟨(site P hB i).1, ?_⟩
    rw [stratifiedEmb_val]
    have hoff := congrArg Fin.val hsel
    change (σ (site P hB i).1).val = rank P i % B at hoff
    rw [hoff]
    exact Nat.div_add_mod (rank P i) B

/-- Selected physical carrier counts are exactly ordinary stratified counts
in the corresponding public rank window. -/
theorem selected_eligibleSize_eq (P : Finset ℕ) {B : ℕ} (hB : 0 < B)
    (σ : Mask P B) (H : Window) :
    eligibleSize H (selectedCarrier P hB σ) =
      eligibleSize (rankWindow P H) (stratifiedPhysicalMask σ) := by
  classical
  have hset : (eligible H (selectedCarrier P hB σ)).image (rank P) =
      eligible (rankWindow P H) (stratifiedPhysicalMask σ) := by
    ext r
    constructor
    · rintro hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hiS, hiH⟩ := Finset.mem_inter.mp hi
      obtain ⟨hiP, hiσ⟩ := mem_selectedCarrier.mp hiS
      exact Finset.mem_inter.mpr ⟨(rank_selected_iff hB σ hiP).mpr hiσ,
        (rank_mem_window_iff hiP).mpr hiH⟩
    · intro hr
      obtain ⟨hrσ, hrH⟩ := Finset.mem_inter.mp hr
      have hrcard : r < P.card := (mem_positions.mp hrH).2.trans_le (cut_le_card P H.hi)
      let a : Fin P.card := ⟨r, hrcard⟩
      have haH : address P a ∈ H.positions := (rank_mem_window_iff (address_mem P a)).mp
        (by simpa only [rank_address] using hrH)
      have haσ : σ.Selects (site P hB (address P a)) :=
        (rank_selected_iff hB σ (address_mem P a)).mp
        (by simpa only [rank_address] using hrσ)
      exact Finset.mem_image.mpr ⟨address P a,
        Finset.mem_inter.mpr ⟨mem_selectedCarrier.mpr ⟨address_mem P a, haσ⟩, haH⟩,
        rank_address P a⟩
  unfold eligibleSize
  rw [← hset]
  exact (Finset.card_image_iff.mpr (fun i hi j hj heq => rank_injective
    (mem_selectedCarrier.mp (Finset.mem_inter.mp hi).1).1
    (mem_selectedCarrier.mp (Finset.mem_inter.mp hj).1).1 heq)).symm

/-- Deterministically, only the two boundary public groups may be missed. -/
theorem original_count_le_selected (P : Finset ℕ) {B : ℕ} (hB : 0 < B)
    (σ : Mask P B) (H : Window) :
    eligibleSize H P ≤ B * (eligibleSize H (selectedCarrier P hB σ) + 2) := by
  rw [eligibleSize_eq_rankWindow_length, selected_eligibleSize_eq]
  exact stratified_window_length_le hB σ (rankWindow_within hB H)

end MonoidProduct.FixedHeight.CarrierThinning
