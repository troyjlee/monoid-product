import MonoidProduct.Dyck.FixedHeight.GeneralHeightProductStep
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerAugmentedRawInputs

set_option linter.style.header false
namespace MonoidProduct.FixedHeight

/-- The simultaneous induction supplies every input of the concrete augmented
sampler from already constructed lower heights. No sampler contract is added. -/
noncomputable def HeightData.rawInputs {h t : ℕ} {H : ℝ} (P : HeightData h t H)
    (ht : 1 ≤ t) (hh : t+1 ≤ h) :
    GeneralAugmented.RawInputs t (carrierTierLower h (t+1)) (carrierTierUpper h (t+1)) H where
  height_pos := ht
  coefficient_one := P.coefficient_one
  source := P.source ht hh
  blocks := P.block
  finders := P.finders hh
  product := P.product t le_rfl
  source_negative := (P.source_parameters ht hh).1
  source_positive := (P.source_parameters ht hh).2.1
  source_exponent := (P.source_parameters ht hh).2.2
  blocks_bound := P.block_bound
  finders_negative := fun b _ r hr => (P.finders_profile ht hh r hr b).1
  finders_positive := fun b _ r hr => (P.finders_profile ht hh r hr b).2
  product_bound := P.product_bound t le_rfl

end MonoidProduct.FixedHeight
