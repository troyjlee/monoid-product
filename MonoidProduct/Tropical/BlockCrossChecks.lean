import MonoidProduct.Tropical.BlockCross
set_option linter.style.header false

/-! Focused signatures and axiom checks for the actual-product all-pairs identity. -/

open MonoidProduct MonoidProduct.Tropical.Deletion

#check block_entry_le_linProd
#check block_cross_le_linProd
#check boundaryDelete_linProd_context_le_iff
#check boundaryDelete_linProd_le_of_cross_le
#check linProd_le_iff_block_cross_le
#check linProd_gt_iff_block_cross_gt

#print axioms block_entry_le_linProd
#print axioms block_cross_le_linProd
#print axioms boundaryDelete_linProd_context_le_iff
#print axioms boundaryDelete_linProd_le_of_cross_le
#print axioms linProd_le_iff_block_cross_le
#print axioms linProd_gt_iff_block_cross_gt
