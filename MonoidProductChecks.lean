/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct
import MonoidProduct.Jones.CupDerivativeChecks
import MonoidProduct.Jones.CupStructureChecks
import MonoidProduct.Jones.LastValidityChecks
import MonoidProduct.Jones.QuotientFinderChecks
import MonoidProduct.Jones.RankChecks
import MonoidProduct.Jones.RankExactChecks
import MonoidProduct.Jones.StackingChecks
import MonoidProduct.Jones.StackMatchingChecks
import MonoidProduct.Jones.StackPlanarityChecks
import MonoidProduct.Jones.StackAssociativityChecks
import MonoidProduct.Tropical.Block.AlgebraChecks
import MonoidProduct.Tropical.Block.GreenChecks
import MonoidProduct.Tropical.Block.StreamChecks

/-!
# MonoidProduct axiom checks

Every headline theorem of the semigroup product development is asserted, via
`#guard_msgs`, to depend only on `[propext, Classical.choice, Quot.sound]`,
the axioms of ordinary classical mathematics in Lean. Each check records its
exact axiom set, which may be a proper subset. If a `sorry` (the axiom
`sorryAx`) or any new axiom enters a proof upstream, this file stops compiling,
so CI turns the axiom policy into a build invariant.

The checks are grouped by the sections of the paper; the paper correspondence
(`docs/monoid-product/PAPER_CORRESPONDENCE.md`) says which result each
declaration formalizes.
-/

-- The expected messages are single lines longer than the style limit.
set_option linter.style.longLine false

/-! ## Main results: commutative aperiodic monoids (Theorem 18, `thm:commutative-beta`) -/

/-- info: 'MonoidProduct.advPM_prodFun_le_breadth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.advPM_prodFun_le_breadth

/-- info: 'MonoidProduct.commutative_qQuery_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.commutative_qQuery_sandwich

/-- info: 'MonoidProduct.commutative_qQuery_lower_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.commutative_qQuery_lower_total

/-- info: 'MonoidProduct.qQuery_prodFun_le_min_of_breadth_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.qQuery_prodFun_le_min_of_breadth_le

/-! ## Main results: stably ordered monoids (Theorem 46, `thm:ordered-beta-log-product`) -/

/-- info: 'MonoidProduct.ordered_qQuery_third_le_quasipoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ordered_qQuery_third_le_quasipoly

/-- info: 'MonoidProduct.ordered_exists_core_alg_quasipoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ordered_exists_core_alg_quasipoly

/-- info: 'MonoidProduct.ordered_exists_verified_core_alg_quasipoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ordered_exists_verified_core_alg_quasipoly

/-- info: 'MonoidProduct.ordered_truthful_core_alg_quasipoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ordered_truthful_core_alg_quasipoly

/-! ## Main results: aperiodic monoids and semigroups (Theorem 77, `thm:ags-cuberoot-size`) -/

/-- info: 'MonoidProduct.aperiodic_qQuery_final_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.aperiodic_qQuery_final_exact

/-- info: 'MonoidProduct.aperiodic_oneHotQQuery_final_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.aperiodic_oneHotQQuery_final_exact

/-- info: 'MonoidProduct.aperiodic_qQuery_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.aperiodic_qQuery_intro

/-- info: 'MonoidProduct.aperiodic_oneHotQQuery_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.aperiodic_oneHotQQuery_intro

/-- info: 'MonoidProduct.aperiodic_qQuery_paper_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.aperiodic_qQuery_paper_real

/-- info: 'MonoidProduct.aperiodic_semigroup_oneHotQQuery_final_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.aperiodic_semigroup_oneHotQQuery_final_exact

/-- info: 'MonoidProduct.aperiodic_semigroup_oneHotQQuery_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.aperiodic_semigroup_oneHotQQuery_intro

/-! ## Preliminaries and lower bounds (Section 3, `sec:prelim`) -/

/-- info: 'MonoidProduct.qQuery_semigroupProd_le_of_division_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.qQuery_semigroupProd_le_of_division_lift

/-- info: 'MonoidProduct.qQuery_semigroupProd_lower_of_not_aperiodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.qQuery_semigroupProd_lower_of_not_aperiodic

/-- info: 'MonoidProduct.trichotomy_lower_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.trichotomy_lower_bounds

/-- info: 'MonoidProduct.index_qQuery_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.index_qQuery_lower

/-! ## General techniques (Section 4, `sec:width`) -/

/-- info: 'MonoidProduct.advPM_le_of_summary_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.advPM_le_of_summary_nonneg

/-- info: 'MonoidProduct.PromiseSummary.advPMOn_le_of_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PromiseSummary.advPMOn_le_of_width

/-- info: 'MonoidProduct.advPM_wordProd_le_of_isRTrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.advPM_wordProd_le_of_isRTrivial

/-! ## Commutative monoids (Section 5, `sec:lattice`) -/

/-- info: 'MonoidProduct.isJTrivialMonoid_of_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.isJTrivialMonoid_of_comm

/-- info: 'MonoidProduct.isWidthBound_iff_isBreadthBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.isWidthBound_iff_isBreadthBound

/-- info: 'MonoidProduct.qQuery_prodFun_le_joinClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.qQuery_prodFun_le_joinClosure

/-- info: 'MonoidProduct.qQuery_prodFun_le_indexTwo_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.qQuery_prodFun_le_indexTwo_min

/-- info: 'MonoidProduct.qQuery_prodFun_le_indexK_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.qQuery_prodFun_le_indexK_min

/-- info: 'MonoidProduct.cappedLen_qQuery_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.cappedLen_qQuery_theta

/-- info: 'MonoidProduct.capped_binary_qQuery_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.capped_binary_qQuery_lower

/-! ## Strong certificates and product breadth (Section 6, `sec:strong-certificates`) -/

/-- info: 'MonoidProduct.Certificates.strongCertificateSize_eq_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.strongCertificateSize_eq_sup

/-- info: 'MonoidProduct.Certificates.extensionLetter_breadth_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.extensionLetter_breadth_eq

/-- info: 'MonoidProduct.Certificates.extensionMonoid_breadth_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.extensionMonoid_breadth_eq

/-- info: 'MonoidProduct.Certificates.certificate_breadth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.certificate_breadth

/--
info: 'MonoidProduct.Certificates.card_extensionMonoid_le_sum_choose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.card_extensionMonoid_le_sum_choose

/--
info: 'MonoidProduct.Certificates.strongCertificate_qQuery_le_min_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.strongCertificate_qQuery_le_min_sqrt

/--
info: 'MonoidProduct.Certificates.strongCertificate_qQuery_le_min_sqrt_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.strongCertificate_qQuery_le_min_sqrt_of_bound

/-- info: 'MonoidProduct.Certificates.strongCertificate_qQuery_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.strongCertificate_qQuery_eq_zero

/--
info: 'MonoidProduct.Certificates.encodedCertificate_qQuery_le_min_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.encodedCertificate_qQuery_le_min_sqrt

/-- info: 'MonoidProduct.Certificates.eq_false_of_sparseYes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.eq_false_of_sparseYes

/--
info: 'MonoidProduct.Certificates.extensionLetter_qQuery_le_min_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.extensionLetter_qQuery_le_min_sqrt

/-- info: 'MonoidProduct.Certificates.qQuery_recordSet_le_qQuery_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.qQuery_recordSet_le_qQuery_prod

/--
info: 'MonoidProduct.Certificates.strongCertificate_qQuery_le_min_sqrt_fintype' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.strongCertificate_qQuery_le_min_sqrt_fintype

/--
info: 'MonoidProduct.Certificates.card_essentialSet_encodedSummary_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.card_essentialSet_encodedSummary_le

/--
info: 'MonoidProduct.Certificates.encodedCertificate_qQuery_le_min_sqrt_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.encodedCertificate_qQuery_le_min_sqrt_of_bound

/--
info: 'MonoidProduct.Certificates.encodedCertificate_qQuery_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.encodedCertificate_qQuery_eq_zero

/-- info: 'MonoidProduct.Certificates.ExtensionEquiv.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionEquiv.refl

/-- info: 'MonoidProduct.Certificates.ExtensionEquiv.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionEquiv.symm

/-- info: 'MonoidProduct.Certificates.ExtensionEquiv.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionEquiv.trans

/-- info: 'MonoidProduct.Certificates.ExtensionEquiv.apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionEquiv.apply_eq

/-- info: 'MonoidProduct.Certificates.ExtensionEquiv.union_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionEquiv.union_right

/-- info: 'MonoidProduct.Certificates.ExtensionEquiv.union_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionEquiv.union_left

/-- info: 'MonoidProduct.Certificates.ExtensionEquiv.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionEquiv.union

/-- info: 'MonoidProduct.Certificates.ExtensionEquiv.postcomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionEquiv.postcomp

/-- info: 'MonoidProduct.Certificates.extensionEquiv_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.extensionEquiv_equivalence

/-- info: 'MonoidProduct.Certificates.extensionEquiv_iff_of_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.extensionEquiv_iff_of_merge

/-- info: 'MonoidProduct.Certificates.isStrongCertificate_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.isStrongCertificate_self

/-- info: 'MonoidProduct.Certificates.IsStrongCertificate.of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.IsStrongCertificate.of_subset

/-- info: 'MonoidProduct.Certificates.IsStrongCertificate.postcomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.IsStrongCertificate.postcomp

/-- info: 'MonoidProduct.Certificates.HasStrongCertificateBound.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.HasStrongCertificateBound.mono

/--
info: 'MonoidProduct.Certificates.HasStrongCertificateBound.postcomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.HasStrongCertificateBound.postcomp

/-- info: 'MonoidProduct.Certificates.hasStrongCertificateBound_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.hasStrongCertificateBound_card

/-- info: 'MonoidProduct.Certificates.strongCertificateSize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.strongCertificateSize_le

/--
info: 'MonoidProduct.Certificates.hasStrongCertificateBound_strongCertificateSize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.hasStrongCertificateBound_strongCertificateSize

/--
info: 'MonoidProduct.Certificates.hasStrongCertificateBound_iff_size_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.hasStrongCertificateBound_iff_size_le

/--
info: 'MonoidProduct.Certificates.exists_isStrongCertificate_card_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.exists_isStrongCertificate_card_le

/-- info: 'MonoidProduct.Certificates.strongCertificateSize_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.strongCertificateSize_le_card

/-- info: 'MonoidProduct.Certificates.le_strongCertificateSize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.le_strongCertificateSize

/--
info: 'MonoidProduct.Certificates.strongCertificateSize_postcomp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.strongCertificateSize_postcomp_le

/--
info: 'MonoidProduct.Certificates.strongCertificateSize_of_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.strongCertificateSize_of_injective

/--
info: 'MonoidProduct.Certificates.hasStrongCertificateBound_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.hasStrongCertificateBound_zero_iff

/--
info: 'MonoidProduct.Certificates.strongCertificateSize_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.strongCertificateSize_eq_zero_iff

/--
info: 'MonoidProduct.Certificates.exists_isStrongCertificate_card_eq_min' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.exists_isStrongCertificate_card_eq_min

/-- info: 'MonoidProduct.Certificates.minStrongCertificateSize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.minStrongCertificateSize_le

/-- info: 'MonoidProduct.Certificates.minStrongCertificateSize_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.minStrongCertificateSize_le_card

/--
info: 'MonoidProduct.Certificates.hasStrongCertificateBound_iff_forall_min_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.hasStrongCertificateBound_iff_forall_min_le

/-- info: 'MonoidProduct.Certificates.mem_recordSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.mem_recordSet

/-- info: 'MonoidProduct.Certificates.card_biUnion_toFinset_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.card_biUnion_toFinset_le

/-- info: 'MonoidProduct.Certificates.extensionLetter_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.extensionLetter_none

/-- info: 'MonoidProduct.Certificates.extensionLetter_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.extensionLetter_some

/-- info: 'MonoidProduct.Certificates.prod_extensionLetter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.prod_extensionLetter

/-- info: 'MonoidProduct.Certificates.prod_univ_extensionLetter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.prod_univ_extensionLetter

/-- info: 'MonoidProduct.Certificates.readout_prod_extensionLetter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.readout_prod_extensionLetter

/--
info: 'MonoidProduct.Certificates.hasStrongCertificateBound_of_isBreadthBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.hasStrongCertificateBound_of_isBreadthBound

/--
info: 'MonoidProduct.Certificates.isBreadthBound_of_hasStrongCertificateBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.isBreadthBound_of_hasStrongCertificateBound

/--
info: 'MonoidProduct.Certificates.isBreadthBound_id_of_hasStrongCertificateBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.isBreadthBound_id_of_hasStrongCertificateBound

/--
info: 'MonoidProduct.Certificates.isBreadthBound_extensionLetter_of_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.isBreadthBound_extensionLetter_of_id

/--
info: 'MonoidProduct.Certificates.isBreadthBound_extensionLetter_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.isBreadthBound_extensionLetter_iff

/-- info: 'MonoidProduct.Certificates.isBreadthBound_id_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.isBreadthBound_id_iff

/-- info: 'MonoidProduct.Certificates.ExtensionMonoid.mk_eq_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionMonoid.mk_eq_mk

/-- info: 'MonoidProduct.Certificates.ExtensionMonoid.mk_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionMonoid.mk_surjective

/-- info: 'MonoidProduct.Certificates.ExtensionMonoid.ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionMonoid.ind

/-- info: 'MonoidProduct.Certificates.ExtensionMonoid.readout_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionMonoid.readout_mk

/-- info: 'MonoidProduct.Certificates.ExtensionMonoid.one_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionMonoid.one_def

/-- info: 'MonoidProduct.Certificates.ExtensionMonoid.mk_mul_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionMonoid.mk_mul_mk

/-- info: 'MonoidProduct.Certificates.ExtensionMonoid.mk_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionMonoid.mk_empty

/-- info: 'MonoidProduct.Certificates.ExtensionMonoid.mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionMonoid.mul_self

/-- info: 'MonoidProduct.Certificates.ExtensionMonoid.prod_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Certificates.ExtensionMonoid.prod_mk

/--
info: 'MonoidProduct.Certificates.card_extensionMonoid_le_sum_choose_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.card_extensionMonoid_le_sum_choose_of_bound

/-! ## Minimum-weight matroid bases (Section 6, `sec:matroid-bases`) -/

/-- info: 'MonoidProduct.Matroid.greedy_union_eq_greedy_union_greedy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.greedy_union_eq_greedy_union_greedy

/-- info: 'MonoidProduct.Matroid.greedyBasis_breadth_eq_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.greedyBasis_breadth_eq_rank

/-- info: 'MonoidProduct.Matroid.matroidBasis_minWeight_and_qQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.matroidBasis_minWeight_and_qQuery

/-- info: 'MonoidProduct.Matroid.matroidBasisIndices_qQuery_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.matroidBasisIndices_qQuery_eq_zero

/--
info: 'MonoidProduct.Matroid.minSpanningForest_minWeight_and_qQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Matroid.minSpanningForest_minWeight_and_qQuery

/-- info: 'MonoidProduct.Matroid.vectorBasis_minWeight_and_qQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.vectorBasis_minWeight_and_qQuery

/-- info: 'MonoidProduct.Matroid.extensionEquiv_greedy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.extensionEquiv_greedy_iff

/-- info: 'MonoidProduct.Matroid.greedy_strongCertificateSize_eq_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.greedy_strongCertificateSize_eq_rank

/-- info: 'MonoidProduct.Matroid.extensionMonoidGreedyMulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.extensionMonoidGreedyMulEquiv

/--
info: 'MonoidProduct.Matroid.matroidBasisRecords_qQuery_le_min_sqrt_of_certificates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Matroid.matroidBasisRecords_qQuery_le_min_sqrt_of_certificates

/--
info: 'MonoidProduct.Matroid.matroidBasisIndices_qQuery_le_min_sqrt_of_certificates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Matroid.matroidBasisIndices_qQuery_le_min_sqrt_of_certificates

/--
info: 'MonoidProduct.Matroid.matroidBasisRecords_qQuery_eq_zero_of_certificates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Matroid.matroidBasisRecords_qQuery_eq_zero_of_certificates

/-- info: 'MonoidProduct.Matroid.greedy_union_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.greedy_union_congr

/-- info: 'MonoidProduct.Matroid.greedy_isStrongCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.greedy_isStrongCertificate

/-- info: 'MonoidProduct.Matroid.hasStrongCertificateBound_greedy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.hasStrongCertificateBound_greedy

/-- info: 'MonoidProduct.Matroid.greedy_strongCertificateSize_le_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.greedy_strongCertificateSize_le_rank

/-- info: 'MonoidProduct.Matroid.extensionMonoidGreedyMulEquiv_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.extensionMonoidGreedyMulEquiv_mk

/-- info: 'MonoidProduct.Matroid.val_extensionMonoidGreedyMulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.val_extensionMonoidGreedyMulEquiv

/--
info: 'MonoidProduct.Matroid.extensionMonoidGreedyMulEquiv_extensionLetter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Matroid.extensionMonoidGreedyMulEquiv_extensionLetter

/-- info: 'MonoidProduct.Matroid.basisRecords_isStrongCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.basisRecords_isStrongCertificate

/--
info: 'MonoidProduct.Matroid.hasStrongCertificateBound_recordMatroid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Matroid.hasStrongCertificateBound_recordMatroid

/--
info: 'MonoidProduct.Matroid.recordMatroid_strongCertificateSize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Matroid.recordMatroid_strongCertificateSize_le

/-- info: 'MonoidProduct.Matroid.encodedSet_tagEncoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.encodedSet_tagEncoding

/-! ## Graph properties with small certificates (Section 6, `sec:graph-certificates`) -/

/--
info: 'MonoidProduct.Certificates.hasStrongCertificateBound_of_sparseYes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.hasStrongCertificateBound_of_sparseYes

/--
info: 'MonoidProduct.Certificates.sparseYes_strongCertificateSize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.sparseYes_strongCertificateSize_le

/--
info: 'MonoidProduct.Certificates.hasStrongCertificateBound_min_of_sparseYes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.hasStrongCertificateBound_min_of_sparseYes

/-- info: 'MonoidProduct.Graph.card_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_edge

/-- info: 'MonoidProduct.Graph.toGraph_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toGraph_adj

/-- info: 'MonoidProduct.Graph.mem_connectedComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_connectedComponents

/--
info: 'MonoidProduct.Graph.hasStrongCertificateBound_connectedComponents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_connectedComponents

/--
info: 'MonoidProduct.Graph.connectedComponents_strongCertificateSize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.connectedComponents_strongCertificateSize_le

/-- info: 'MonoidProduct.Graph.connectivity_strongCertificateSize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.connectivity_strongCertificateSize_le

/-- info: 'MonoidProduct.Graph.hasStrongCertificateBound_isConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_isConnected

/-- info: 'MonoidProduct.Graph.stConnectivity_strongCertificateSize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.stConnectivity_strongCertificateSize_le

/-- info: 'MonoidProduct.Graph.hasStrongCertificateBound_isSTConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_isSTConnected

/-- info: 'MonoidProduct.Graph.mem_twoColorings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_twoColorings

/-- info: 'MonoidProduct.Graph.hasStrongCertificateBound_twoColorings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_twoColorings

/-- info: 'MonoidProduct.Graph.twoColorings_strongCertificateSize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.twoColorings_strongCertificateSize_le

/-- info: 'MonoidProduct.Graph.bipartite_strongCertificateSize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bipartite_strongCertificateSize_le

/-- info: 'MonoidProduct.Graph.hasStrongCertificateBound_isBipartite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_isBipartite

/--
info: 'MonoidProduct.Graph.properTwoColoring_strongCertificateSize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.properTwoColoring_strongCertificateSize_le

/--
info: 'MonoidProduct.Graph.hasStrongCertificateBound_properTwoColoring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_properTwoColoring

/-- info: 'MonoidProduct.Graph.isAcyclic_strongCertificateSize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isAcyclic_strongCertificateSize_le

/-- info: 'MonoidProduct.Graph.hasStrongCertificateBound_isAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_isAcyclic

/-- info: 'MonoidProduct.Graph.cycle_strongCertificateSize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycle_strongCertificateSize_le

/-- info: 'MonoidProduct.Graph.hasStrongCertificateBound_hasCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_hasCycle

/-- info: 'MonoidProduct.Graph.sparseYes_strongCertificateSize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sparseYes_strongCertificateSize_le

/-- info: 'MonoidProduct.Graph.hasStrongCertificateBound_of_sparseYes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_of_sparseYes

/-- info: 'MonoidProduct.Graph.mem_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_pairs

/-- info: 'MonoidProduct.Graph.coe_mem_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.coe_mem_pairs

/-- info: 'MonoidProduct.Graph.card_pairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_pairs

/-- info: 'MonoidProduct.Graph.edgeSet_toGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeSet_toGraph

/-- info: 'MonoidProduct.Graph.coe_mem_edgeSet_toGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.coe_mem_edgeSet_toGraph

/-- info: 'MonoidProduct.Graph.ncard_edgeSet_toGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_edgeSet_toGraph

/-- info: 'MonoidProduct.Graph.toGraph_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toGraph_mono

/-- info: 'MonoidProduct.Graph.toGraph_le_toGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toGraph_le_toGraph

/-- info: 'MonoidProduct.Graph.toGraph_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toGraph_injective

/-- info: 'MonoidProduct.Graph.toGraph_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toGraph_empty

/-- info: 'MonoidProduct.Graph.toGraph_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toGraph_singleton

/-- info: 'MonoidProduct.Graph.toGraph_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toGraph_union

/-- info: 'MonoidProduct.Graph.toGraph_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toGraph_sdiff

/-- info: 'MonoidProduct.Graph.toGraph_sdiff_eq_deleteEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toGraph_sdiff_eq_deleteEdges

/-- info: 'MonoidProduct.Graph.toGraph_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toGraph_insert

/-- info: 'MonoidProduct.Graph.mem_ofGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_ofGraph

/-- info: 'MonoidProduct.Graph.toGraph_ofGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toGraph_ofGraph

/-- info: 'MonoidProduct.Graph.ofGraph_toGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ofGraph_toGraph

/-- info: 'MonoidProduct.Graph.toGraph_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toGraph_univ

/-- info: 'MonoidProduct.Graph.card_le_of_isAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_le_of_isAcyclic

/-- info: 'MonoidProduct.Graph.graphicMatroid_indep_pairs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.graphicMatroid_indep_pairs_iff

/-- info: 'MonoidProduct.Graph.exists_spanningForest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_spanningForest

/-- info: 'MonoidProduct.Graph.connectedComponents_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.connectedComponents_eq_iff

/-- info: 'MonoidProduct.Graph.reachable_union_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.reachable_union_of

/-- info: 'MonoidProduct.Graph.connectedComponents_union_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.connectedComponents_union_congr

/-- info: 'MonoidProduct.Graph.extensionEquiv_connectedComponents_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.extensionEquiv_connectedComponents_iff

/-- info: 'MonoidProduct.Graph.isStrongCertificate_connectedComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isStrongCertificate_connectedComponents

/-- info: 'MonoidProduct.Graph.isConnected_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isConnected_eq_true_iff

/-- info: 'MonoidProduct.Graph.isSTConnected_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isSTConnected_eq_true_iff

/--
info: 'MonoidProduct.Graph.isConnected_eq_true_iff_connectedComponents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.isConnected_eq_true_iff_connectedComponents

/-- info: 'MonoidProduct.Graph.eq_iff_eq_of_reachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.eq_iff_eq_of_reachable

/-- info: 'MonoidProduct.Graph.mem_twoColorings_iff_exists_coloring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_twoColorings_iff_exists_coloring

/-- info: 'MonoidProduct.Graph.twoColorings_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.twoColorings_union

/-- info: 'MonoidProduct.Graph.twoColorings_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.twoColorings_anti

/-- info: 'MonoidProduct.Graph.twoColorings_nonempty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.twoColorings_nonempty_iff

/-- info: 'MonoidProduct.Graph.extensionEquiv_twoColorings_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.extensionEquiv_twoColorings_iff

/-- info: 'MonoidProduct.Graph.twoColorings_eq_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.twoColorings_eq_of_reachable

/-- info: 'MonoidProduct.Graph.twoColorings_insert_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.twoColorings_insert_eq_empty

/-- info: 'MonoidProduct.Graph.isBipartite_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isBipartite_eq_true_iff

/-- info: 'MonoidProduct.Graph.chooseColoring_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.chooseColoring_mem

/-- info: 'MonoidProduct.Graph.chooseColoring_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.chooseColoring_eq_none_iff

/-- info: 'MonoidProduct.Graph.properTwoColoring_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.properTwoColoring_spec

/-- info: 'MonoidProduct.Graph.properTwoColoring_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.properTwoColoring_eq_none_iff

/-- info: 'MonoidProduct.Graph.isAcyclic_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isAcyclic_eq_true_iff

/-- info: 'MonoidProduct.Graph.hasCycle_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasCycle_eq_true_iff

/-- info: 'MonoidProduct.Graph.hasCycle_eq_not_isAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasCycle_eq_not_isAcyclic

/-! ## Graph query models (Section 6, `sec:graph-certificates`, `eq:graph-model-comparison`) -/

/-- info: 'MonoidProduct.qQueryOn_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.qQueryOn_reindex

/-- info: 'MonoidProduct.qQuery_comp_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.qQuery_comp_reindex

/-- info: 'MonoidProduct.qQueryOn_comp_eq_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.qQueryOn_comp_eq_of_surjective

/-- info: 'MonoidProduct.qQueryOn_positionAlphabetMap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.qQueryOn_positionAlphabetMap_le

/-- info: 'MonoidProduct.Graph.qQuery_recordSet_eq_qList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qQuery_recordSet_eq_qList

/-- info: 'MonoidProduct.Graph.qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qList_le

/-- info: 'MonoidProduct.Graph.mem_matrixGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_matrixGraph

/-- info: 'MonoidProduct.Graph.matrixGraph_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.matrixGraph_indicator

/-- info: 'MonoidProduct.Graph.matrixGraph_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.matrixGraph_injective

/-- info: 'MonoidProduct.Graph.qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qMatrix_le

/-- info: 'MonoidProduct.Graph.matrixGraph_eq_recordSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.matrixGraph_eq_recordSet

/-- info: 'MonoidProduct.Graph.adjGraph_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.adjGraph_adj

/-- info: 'MonoidProduct.Graph.degree_toGraph_adjGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.degree_toGraph_adjGraph

/-- info: 'MonoidProduct.Graph.sum_deg_eq_two_mul_card_adjGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sum_deg_eq_two_mul_card_adjGraph

/-- info: 'MonoidProduct.Graph.exists_adjArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_adjArray

/-- info: 'MonoidProduct.Graph.qAdj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qAdj_le

/-- info: 'MonoidProduct.Graph.qAdj_le_qAdjEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qAdj_le_qAdjEdges

/-- info: 'MonoidProduct.Graph.qAdjEdges_le_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qAdjEdges_le_of_forall

/-- info: 'MonoidProduct.Graph.qMatrix_le_two_mul_qList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qMatrix_le_two_mul_qList

/-- info: 'MonoidProduct.Graph.qAdj_le_two_mul_qList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qAdj_le_two_mul_qList

/-- info: 'MonoidProduct.Graph.qAdjEdges_le_two_mul_qList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qAdjEdges_le_two_mul_qList

/-- info: 'MonoidProduct.Graph.qList_le_min_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qList_le_min_sqrt

/-- info: 'MonoidProduct.Graph.qMatrix_le_min_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qMatrix_le_min_sqrt

/-- info: 'MonoidProduct.Graph.qMatrix_le_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qMatrix_le_mul_sqrt

/-- info: 'MonoidProduct.Graph.qAdj_le_min_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qAdj_le_min_sqrt

/-- info: 'MonoidProduct.Graph.qAdjEdges_le_min_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qAdjEdges_le_min_sqrt

/-- info: 'MonoidProduct.Graph.qAdjEdges_le_mul_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qAdjEdges_le_mul_min

/-- info: 'MonoidProduct.Graph.qList_le_min_sqrt_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qList_le_min_sqrt_of_le

/-- info: 'MonoidProduct.Graph.qMatrix_le_min_sqrt_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qMatrix_le_min_sqrt_of_le

/-- info: 'MonoidProduct.Graph.qMatrix_le_mul_sqrt_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qMatrix_le_mul_sqrt_of_le

/-- info: 'MonoidProduct.Graph.qAdj_le_min_sqrt_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qAdj_le_min_sqrt_of_le

/-- info: 'MonoidProduct.Graph.qAdjEdges_le_min_sqrt_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qAdjEdges_le_min_sqrt_of_le

/-- info: 'MonoidProduct.Graph.connectedComponents_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.connectedComponents_qList_le

/-- info: 'MonoidProduct.Graph.connectedComponents_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.connectedComponents_qMatrix_le

/-- info: 'MonoidProduct.Graph.connectedComponents_qMatrix_le_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.connectedComponents_qMatrix_le_mul_sqrt

/-- info: 'MonoidProduct.Graph.connectedComponents_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.connectedComponents_qAdjEdges_le

/-- info: 'MonoidProduct.Graph.connectivity_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.connectivity_qList_le

/-- info: 'MonoidProduct.Graph.connectivity_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.connectivity_qMatrix_le

/-- info: 'MonoidProduct.Graph.connectivity_qMatrix_le_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.connectivity_qMatrix_le_mul_sqrt

/-- info: 'MonoidProduct.Graph.connectivity_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.connectivity_qAdjEdges_le

/-- info: 'MonoidProduct.Graph.stConnectivity_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.stConnectivity_qList_le

/-- info: 'MonoidProduct.Graph.stConnectivity_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.stConnectivity_qMatrix_le

/-- info: 'MonoidProduct.Graph.stConnectivity_qMatrix_le_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.stConnectivity_qMatrix_le_mul_sqrt

/-- info: 'MonoidProduct.Graph.stConnectivity_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.stConnectivity_qAdjEdges_le

/-- info: 'MonoidProduct.Graph.twoColorings_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.twoColorings_qList_le

/-- info: 'MonoidProduct.Graph.twoColorings_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.twoColorings_qMatrix_le

/-- info: 'MonoidProduct.Graph.twoColorings_qMatrix_le_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.twoColorings_qMatrix_le_mul_sqrt

/-- info: 'MonoidProduct.Graph.twoColorings_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.twoColorings_qAdjEdges_le

/-- info: 'MonoidProduct.Graph.bipartite_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bipartite_qList_le

/-- info: 'MonoidProduct.Graph.bipartite_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bipartite_qMatrix_le

/-- info: 'MonoidProduct.Graph.bipartite_qMatrix_le_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bipartite_qMatrix_le_mul_sqrt

/-- info: 'MonoidProduct.Graph.bipartite_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bipartite_qAdjEdges_le

/-- info: 'MonoidProduct.Graph.properTwoColoring_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.properTwoColoring_qList_le

/-- info: 'MonoidProduct.Graph.properTwoColoring_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.properTwoColoring_qMatrix_le

/-- info: 'MonoidProduct.Graph.properTwoColoring_qMatrix_le_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.properTwoColoring_qMatrix_le_mul_sqrt

/-- info: 'MonoidProduct.Graph.properTwoColoring_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.properTwoColoring_qAdjEdges_le

/-- info: 'MonoidProduct.Graph.cycle_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycle_qList_le

/-- info: 'MonoidProduct.Graph.cycle_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycle_qMatrix_le

/-- info: 'MonoidProduct.Graph.cycle_qMatrix_le_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycle_qMatrix_le_mul_sqrt

/-- info: 'MonoidProduct.Graph.cycle_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycle_qAdjEdges_le

/-- info: 'MonoidProduct.Graph.sparseYes_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sparseYes_qList_le

/-- info: 'MonoidProduct.Graph.sparseYes_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sparseYes_qMatrix_le

/-- info: 'MonoidProduct.Graph.sparseYes_qMatrix_le_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sparseYes_qMatrix_le_mul_sqrt

/-- info: 'MonoidProduct.Graph.sparseYes_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sparseYes_qAdjEdges_le

/-- info: 'MonoidProduct.Graph.recordSet_comp_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.recordSet_comp_equiv

/-- info: 'MonoidProduct.Graph.card_adjPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_adjPos

/-- info: 'MonoidProduct.Graph.adjEdge_eq_some_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.adjEdge_eq_some_iff

/-- info: 'MonoidProduct.Graph.mem_adjGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_adjGraph

/-- info: 'MonoidProduct.indexRelabel_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.indexRelabel_apply

/-- info: 'MonoidProduct.oracleMap_indexRelabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.oracleMap_indexRelabel

/-- info: 'MonoidProduct.oracleMap_indexRelabel_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.oracleMap_indexRelabel_symm

/-- info: 'MonoidProduct.reindexAlg_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.reindexAlg_state

/-- info: 'MonoidProduct.computesWithErrorOn_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.computesWithErrorOn_reindex

/-- info: 'MonoidProduct.queryCounts_subset_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.queryCounts_subset_reindex

/-- info: 'MonoidProduct.queryCounts_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.queryCounts_reindex

/-- info: 'MonoidProduct.queryCounts_comp_eq_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.queryCounts_comp_eq_of_surjective

/-- info: 'MonoidProduct.posLiftSwap_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.posLiftSwap_self

/-- info: 'MonoidProduct.posLiftSwapMap_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.posLiftSwapMap_involutive

/-- info: 'MonoidProduct.posGadget_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.posGadget_snd

/-- info: 'MonoidProduct.posGadget_blank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.posGadget_blank

/-- info: 'MonoidProduct.posLiftSwapMat_mulVec_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.posLiftSwapMat_mulVec_apply

/-- info: 'MonoidProduct.posLiftSwapMat_mem_unitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.posLiftSwapMat_mem_unitaryGroup

/-- info: 'MonoidProduct.posGadget_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.posGadget_mulVec

/-- info: 'MonoidProduct.posMapAlphabet_step_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.posMapAlphabet_step_even

/-- info: 'MonoidProduct.posMapAlphabet_step_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.posMapAlphabet_step_odd

/-- info: 'MonoidProduct.posMapAlphabet_runUpto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.posMapAlphabet_runUpto

/-- info: 'MonoidProduct.computesWithErrorOn_posMapAlphabet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.computesWithErrorOn_posMapAlphabet

/-! ## Planarity (Section 6, `sec:graph-certificates`) -/

/-- info: 'MonoidProduct.Graph.dartReverse_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.dartReverse_apply

/-- info: 'MonoidProduct.Graph.eq_of_sameCycle_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.eq_of_sameCycle_of_forall

/-- info: 'MonoidProduct.Graph.RotationSystem.face_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.face_apply

/-- info: 'MonoidProduct.Graph.RotationSystem.fst_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.fst_face

/--
info: 'MonoidProduct.Graph.RotationSystem.connectedComponentMk_fst_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.connectedComponentMk_fst_face

/-- info: 'MonoidProduct.Graph.RotationSystem.Face.component_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.Face.component_mk

/-- info: 'MonoidProduct.Graph.ncard_dartsIn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_dartsIn_eq

/-- info: 'MonoidProduct.Graph.ncard_componentEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_componentEdges_le

/-- info: 'MonoidProduct.Graph.componentEdges_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.componentEdges_nonempty

/-- info: 'MonoidProduct.Graph.one_le_ncard_supp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.one_le_ncard_supp

/-- info: 'MonoidProduct.Graph.RotationSystem.face_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.face_ne

/-- info: 'MonoidProduct.Graph.RotationSystem.face_face_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.face_face_ne

/-- info: 'MonoidProduct.Graph.RotationSystem.three_le_ncard_sameCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.three_le_ncard_sameCycle

/-- info: 'MonoidProduct.Graph.RotationSystem.four_le_ncard_sameCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.four_le_ncard_sameCycle

/-- info: 'MonoidProduct.Graph.RotationSystem.mul_ncard_facesIn_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.mul_ncard_facesIn_le

/--
info: 'MonoidProduct.Graph.RotationSystem.IsSpherical.mul_le_of_faces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.IsSpherical.mul_le_of_faces

/-- info: 'MonoidProduct.Graph.ncard_componentEdges_lt_of_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_componentEdges_lt_of_le_two

/-- info: 'MonoidProduct.Graph.mul_ncard_edgeSet_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mul_ncard_edgeSet_add_le

/-- info: 'MonoidProduct.Graph.IsPlanar.ncard_edgeSet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsPlanar.ncard_edgeSet_le

/-- info: 'MonoidProduct.Graph.IsPlanar.ncard_edgeSet_le_of_colorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsPlanar.ncard_edgeSet_le_of_colorable

/-- info: 'MonoidProduct.Graph.isPlanar_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isPlanar_bot

/-- info: 'MonoidProduct.Graph.k4_face_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.k4_face_three

/-- info: 'MonoidProduct.Graph.k4_sameCycle_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.k4_sameCycle_iff

/-- info: 'MonoidProduct.Graph.natCard_k4Face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.natCard_k4Face

/-- info: 'MonoidProduct.Graph.isPlanar_top_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isPlanar_top_four

/-- info: 'MonoidProduct.Graph.ncard_edgeSet_top_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_edgeSet_top_four

/-- info: 'MonoidProduct.Graph.not_isPlanar_top_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.not_isPlanar_top_five

/--
info: 'MonoidProduct.Graph.ncard_edgeSet_completeBipartite_three_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_edgeSet_completeBipartite_three_three

/--
info: 'MonoidProduct.Graph.not_isPlanar_completeBipartite_three_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.not_isPlanar_completeBipartite_three_three

/-- info: 'MonoidProduct.Graph.isPlanar_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isPlanar_eq_true_iff

/-- info: 'MonoidProduct.Graph.card_le_of_isPlanar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_le_of_isPlanar

/-- info: 'MonoidProduct.Graph.planarity_strongCertificateSize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.planarity_strongCertificateSize_le

/-- info: 'MonoidProduct.Graph.hasStrongCertificateBound_isPlanar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_isPlanar

/-- info: 'MonoidProduct.Graph.planarity_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.planarity_qList_le

/-- info: 'MonoidProduct.Graph.planarity_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.planarity_qMatrix_le

/-- info: 'MonoidProduct.Graph.planarity_qMatrix_le_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.planarity_qMatrix_le_mul_sqrt

/-- info: 'MonoidProduct.Graph.planarity_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.planarity_qAdjEdges_le

/-! ## Planar subgraphs: Euler's inequality and edge deletion -/

/-- info: 'MonoidProduct.Graph.natCard_quotient_eq_add_one_of_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.natCard_quotient_eq_add_one_of_join

/-- info: 'MonoidProduct.Graph.natCard_quotient_eq_of_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.natCard_quotient_eq_of_join

/-- info: 'MonoidProduct.Graph.pow_apply_eq_of_forall_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.pow_apply_eq_of_forall_lt

/-- info: 'MonoidProduct.Graph.pow_apply_eq_pow_mod_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.pow_apply_eq_pow_mod_apply

/-- info: 'MonoidProduct.Graph.exists_first_pow_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_first_pow_mem

/-- info: 'MonoidProduct.Graph.exists_pos_pow_apply_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_pos_pow_apply_eq_self

/-- info: 'MonoidProduct.Graph.sameCycle_iff_of_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sameCycle_iff_of_agree

/-- info: 'MonoidProduct.Graph.sameCycle_or_of_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sameCycle_or_of_agree

/-- info: 'MonoidProduct.Graph.mul_swap_apply_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mul_swap_apply_of_ne

/-- info: 'MonoidProduct.Graph.pow_mul_swap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.pow_mul_swap_apply

/-- info: 'MonoidProduct.Graph.sameCycle_mul_swap_of_not_sameCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sameCycle_mul_swap_of_not_sameCycle

/-- info: 'MonoidProduct.Graph.not_sameCycle_mul_swap_of_sameCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.not_sameCycle_mul_swap_of_sameCycle

/-- info: 'MonoidProduct.Graph.sameCycle_of_mul_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sameCycle_of_mul_swap

/-- info: 'MonoidProduct.Graph.sameCycle_iff_mul_swap_of_sameCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sameCycle_iff_mul_swap_of_sameCycle

/-- info: 'MonoidProduct.Graph.sameCycle_mul_swap_iff_of_not_sameCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sameCycle_mul_swap_iff_of_not_sameCycle

/-- info: 'MonoidProduct.Graph.cycleCount_mul_swap_of_sameCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycleCount_mul_swap_of_sameCycle

/-- info: 'MonoidProduct.Graph.cycleCount_mul_swap_of_not_sameCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycleCount_mul_swap_of_not_sameCycle

/-- info: 'MonoidProduct.Graph.cycleCount_eq_add_of_sameCycle_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycleCount_eq_add_of_sameCycle_iff

/-- info: 'MonoidProduct.Graph.sameCycle_permCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sameCycle_permCongr

/-- info: 'MonoidProduct.Graph.cycleCount_permCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycleCount_permCongr

/-- info: 'MonoidProduct.Graph.bypass_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bypass_apply_self

/-- info: 'MonoidProduct.Graph.bypass_apply_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bypass_apply_of_ne

/-- info: 'MonoidProduct.Graph.bypass_of_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bypass_of_apply_eq

/-- info: 'MonoidProduct.Graph.bypass_eq_mul_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bypass_eq_mul_swap

/-- info: 'MonoidProduct.Graph.apply_bypass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.apply_bypass_eq

/-- info: 'MonoidProduct.Graph.sameCycle_bypass_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sameCycle_bypass_iff

/-- info: 'MonoidProduct.Graph.cycleCount_bypass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycleCount_bypass

/-- info: 'MonoidProduct.Graph.bypass_apply_ne_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bypass_apply_ne_iff

/-- info: 'MonoidProduct.Graph.eraseOne_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.eraseOne_apply

/-- info: 'MonoidProduct.Graph.sameCycle_eraseOne_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sameCycle_eraseOne_iff

/-- info: 'MonoidProduct.Graph.cycleCount_subtypePerm_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycleCount_subtypePerm_add

/-- info: 'MonoidProduct.Graph.cycleCount_eraseOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycleCount_eraseOne

/-- info: 'MonoidProduct.Graph.bypass_bypass_apply_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bypass_bypass_apply_left

/-- info: 'MonoidProduct.Graph.bypass_bypass_apply_ne_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bypass_bypass_apply_ne_iff

/-- info: 'MonoidProduct.Graph.eraseTwo_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.eraseTwo_apply

/-- info: 'MonoidProduct.Graph.eraseOne_eraseOne_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.eraseOne_eraseOne_apply

/-- info: 'MonoidProduct.Graph.sameCycle_eraseTwo_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sameCycle_eraseTwo_iff

/-- info: 'MonoidProduct.Graph.cycleCount_eraseTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycleCount_eraseTwo

/-- info: 'MonoidProduct.Graph.cycleCount_eraseTwo_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycleCount_eraseTwo_add

/-- info: 'MonoidProduct.Graph.bypass_permCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bypass_permCongr

/-- info: 'MonoidProduct.Graph.eraseOne_permCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.eraseOne_permCongr

/-- info: 'MonoidProduct.Graph.finite_dart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.finite_dart

/-- info: 'MonoidProduct.Graph.dart_edge_ne_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.dart_edge_ne_iff

/-- info: 'MonoidProduct.Graph.RotationSystem.rot_ne_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.rot_ne_symm

/-- info: 'MonoidProduct.Graph.RotationSystem.rot_symm_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.rot_symm_ne

/-- info: 'MonoidProduct.Graph.RotationSystem.rot_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.rot_eq_self_iff

/-- info: 'MonoidProduct.Graph.RotationSystem.fst_bypass_bypass_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.fst_bypass_bypass_rot

/-- info: 'MonoidProduct.Graph.RotationSystem.bypass_bypass_rot_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.bypass_bypass_rot_symm

/-- info: 'MonoidProduct.Graph.RotationSystem.deleteEdge_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.deleteEdge_face

/--
info: 'MonoidProduct.Graph.RotationSystem.natCard_face_deleteEdge_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.natCard_face_deleteEdge_add

/--
info: 'MonoidProduct.Graph.RotationSystem.fst_mem_isolatedVerts_deleteEdges_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.fst_mem_isolatedVerts_deleteEdges_iff

/--
info: 'MonoidProduct.Graph.RotationSystem.mem_isolatedVerts_deleteEdges_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.mem_isolatedVerts_deleteEdges_iff

/--
info: 'MonoidProduct.Graph.RotationSystem.ncard_isolatedVerts_deleteEdges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.ncard_isolatedVerts_deleteEdges

/--
info: 'MonoidProduct.Graph.RotationSystem.completedFaceCount_deleteEdge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.completedFaceCount_deleteEdge

/--
info: 'MonoidProduct.Graph.RotationSystem.completedFaceCount_deleteEdge_of_sameCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.completedFaceCount_deleteEdge_of_sameCycle

/--
info: 'MonoidProduct.Graph.RotationSystem.completedFaceCount_deleteEdge_of_not_sameCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.completedFaceCount_deleteEdge_of_not_sameCycle

/-- info: 'MonoidProduct.Graph.reachable_iff_deleteEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.reachable_iff_deleteEdges

/--
info: 'MonoidProduct.Graph.natCard_connectedComponent_deleteEdges_of_isBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.natCard_connectedComponent_deleteEdges_of_isBridge

/--
info: 'MonoidProduct.Graph.natCard_connectedComponent_deleteEdges_of_not_isBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.natCard_connectedComponent_deleteEdges_of_not_isBridge

/-- info: 'MonoidProduct.Graph.ncard_edgeSet_deleteEdges_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_edgeSet_deleteEdges_add_one

/--
info: 'MonoidProduct.Graph.RotationSystem.sameCycle_face_of_isBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.sameCycle_face_of_isBridge

/--
info: 'MonoidProduct.Graph.RotationSystem.eulerDefect_deleteEdge_of_isBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.eulerDefect_deleteEdge_of_isBridge

/--
info: 'MonoidProduct.Graph.RotationSystem.eulerDefect_deleteEdge_of_not_sameCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.eulerDefect_deleteEdge_of_not_sameCycle

/--
info: 'MonoidProduct.Graph.RotationSystem.eulerDefect_deleteEdge_of_sameCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.eulerDefect_deleteEdge_of_sameCycle

/--
info: 'MonoidProduct.Graph.RotationSystem.eulerDefect_deleteEdge_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.eulerDefect_deleteEdge_le

/--
info: 'MonoidProduct.Graph.RotationSystem.eulerDefect_eq_zero_of_edgeSet_eq_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.eulerDefect_eq_zero_of_edgeSet_eq_empty

/-- info: 'MonoidProduct.Graph.RotationSystem.eulerDefect_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.eulerDefect_nonneg

/-- info: 'MonoidProduct.Graph.sum_ncard_inter_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sum_ncard_inter_preimage

/-- info: 'MonoidProduct.Graph.eq_of_reachable_of_mem_isolatedVerts' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.eq_of_reachable_of_mem_isolatedVerts

/-- info: 'MonoidProduct.Graph.isolatedVerts_inter_supp_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isolatedVerts_inter_supp_eq_empty

/-- info: 'MonoidProduct.Graph.supp_subset_isolatedVerts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.supp_subset_isolatedVerts

/-- info: 'MonoidProduct.Graph.RotationSystem.facesIn_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.facesIn_eq_empty

/--
info: 'MonoidProduct.Graph.RotationSystem.componentDefect_of_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.componentDefect_of_nonempty

/--
info: 'MonoidProduct.Graph.RotationSystem.componentDefect_of_not_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.componentDefect_of_not_nonempty

/-- info: 'MonoidProduct.Graph.RotationSystem.eulerDefect_eq_finsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.eulerDefect_eq_finsum

/--
info: 'MonoidProduct.Graph.RotationSystem.isSpherical_iff_forall_componentDefect_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.isSpherical_iff_forall_componentDefect_eq_zero

/-- info: 'MonoidProduct.Graph.exists_reachable_induce_of_walk_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_reachable_induce_of_walk_closed

/-- info: 'MonoidProduct.Graph.induceComponentMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.induceComponentMap_mk

/-- info: 'MonoidProduct.Graph.supp_induceComponentMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.supp_induceComponentMap

/-- info: 'MonoidProduct.Graph.componentEdges_induceComponentMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.componentEdges_induceComponentMap

/-- info: 'MonoidProduct.Graph.RotationSystem.fst_face_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.fst_face_mem_iff

/-- info: 'MonoidProduct.Graph.RotationSystem.restrict_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.restrict_face

/--
info: 'MonoidProduct.Graph.RotationSystem.sameCycle_restrict_face_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.sameCycle_restrict_face_iff

/--
info: 'MonoidProduct.Graph.RotationSystem.restrictFaceMap_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.restrictFaceMap_injective

/--
info: 'MonoidProduct.Graph.RotationSystem.facesIn_induceComponentMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.facesIn_induceComponentMap

/-- info: 'MonoidProduct.Graph.RotationSystem.componentDefect_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.componentDefect_restrict

/-- info: 'MonoidProduct.Graph.RotationSystem.IsSpherical.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.IsSpherical.restrict

/-- info: 'MonoidProduct.Graph.RotationSystem.componentDefect_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.componentDefect_nonneg

/--
info: 'MonoidProduct.Graph.RotationSystem.ncard_supp_add_ncard_facesIn_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.ncard_supp_add_ncard_facesIn_le

/--
info: 'MonoidProduct.Graph.RotationSystem.isSpherical_iff_eulerDefect_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.isSpherical_iff_eulerDefect_eq_zero

/-- info: 'MonoidProduct.Graph.RotationSystem.IsSpherical.deleteEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.IsSpherical.deleteEdge

/--
info: 'MonoidProduct.Graph.RotationSystem.IsSpherical.sameCycle_face_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.IsSpherical.sameCycle_face_iff

/--
info: 'MonoidProduct.Graph.RotationSystem.eulerDefect_eq_zero_of_isAcyclic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.eulerDefect_eq_zero_of_isAcyclic

/-- info: 'MonoidProduct.Graph.RotationSystem.IsSpherical.of_isAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.IsSpherical.of_isAcyclic

/-- info: 'MonoidProduct.Graph.IsPlanar.deleteEdges_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsPlanar.deleteEdges_singleton

/-- info: 'MonoidProduct.Graph.IsPlanar.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsPlanar.mono

/-- info: 'MonoidProduct.Graph.IsPlanar.deleteEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsPlanar.deleteEdges

/-- info: 'MonoidProduct.Graph.IsPlanar.induce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsPlanar.induce

/-- info: 'MonoidProduct.Graph.isSpherical_k4Rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isSpherical_k4Rotation

/-! ## Planar minors: contraction and the easy direction of Wagner's theorem -/

/-- info: 'MonoidProduct.Graph.contractVertex_of_ne' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.contractVertex_of_ne

/-- info: 'MonoidProduct.Graph.contractVertex_self' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.contractVertex_self

/-- info: 'MonoidProduct.Graph.contractVertex_val' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.contractVertex_val

/-- info: 'MonoidProduct.Graph.val_contractVertex' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.val_contractVertex

/-- info: 'MonoidProduct.Graph.contractVertex_eq_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.contractVertex_eq_iff

/-- info: 'MonoidProduct.Graph.contractEdge_adj_contractVertex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.contractEdge_adj_contractVertex

/-- info: 'MonoidProduct.Graph.contractVertex_eq_or_adj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.contractVertex_eq_or_adj

/-- info: 'MonoidProduct.Graph.reachable_contractVertex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.reachable_contractVertex

/-- info: 'MonoidProduct.Graph.reachable_of_reachable_contractEdge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.reachable_of_reachable_contractEdge

/-- info: 'MonoidProduct.Graph.reachable_val_contractVertex' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.reachable_val_contractVertex

/-- info: 'MonoidProduct.Graph.natCard_connectedComponent_contractEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.natCard_connectedComponent_contractEdge

/-- info: 'MonoidProduct.Graph.IsConnectedSet.image_of_eq_or_adj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsConnectedSet.image_of_eq_or_adj

/-- info: 'MonoidProduct.Graph.IsConnectedSet.exists_adj_of_ne' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsConnectedSet.exists_adj_of_ne

/-- info: 'MonoidProduct.Graph.MinorModel.branch_contractEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.MinorModel.branch_contractEdge

/-- info: 'MonoidProduct.Graph.natCard_subtype_ne_and_ne_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.natCard_subtype_ne_and_ne_add_two

/-- info: 'MonoidProduct.Graph.natCard_subtype_ne_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.natCard_subtype_ne_add_one

/-- info: 'MonoidProduct.Graph.two_mul_ncard_edgeSet_eq_natCard_dart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.two_mul_ncard_edgeSet_eq_natCard_dart

/-- info: 'MonoidProduct.Graph.contractEdge_adj_of_dart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.contractEdge_adj_of_dart

/-- info: 'MonoidProduct.Graph.contractDart_survivorSymm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.contractDart_survivorSymm

/-- info: 'MonoidProduct.Graph.contractDart_surjective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.contractDart_surjective

/-- info: 'MonoidProduct.Graph.contractDart_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.contractDart_injective

/-- info: 'MonoidProduct.Graph.contractDartEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.contractDartEquiv_apply

/--
info: 'MonoidProduct.Graph.RotationSystem.contractVertex_fst_rot_mul_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.contractVertex_fst_rot_mul_swap

/-- info: 'MonoidProduct.Graph.RotationSystem.contract_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.contract_rot

/--
info: 'MonoidProduct.Graph.RotationSystem.bypass_bypass_rot_mul_swap_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.bypass_bypass_rot_mul_swap_symm

/-- info: 'MonoidProduct.Graph.RotationSystem.contract_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.contract_face

/--
info: 'MonoidProduct.Graph.RotationSystem.natCard_face_contract_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.natCard_face_contract_add

/-- info: 'MonoidProduct.Graph.RotationSystem.rot_eq_self_and_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.rot_eq_self_and_iff

/--
info: 'MonoidProduct.Graph.RotationSystem.ncard_isolatedVerts_contractEdge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.ncard_isolatedVerts_contractEdge

/--
info: 'MonoidProduct.Graph.RotationSystem.natCard_contractEdge_vertices_add_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.natCard_contractEdge_vertices_add_one

/--
info: 'MonoidProduct.Graph.RotationSystem.ncard_edgeSet_contractEdge_add_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.ncard_edgeSet_contractEdge_add_one

/--
info: 'MonoidProduct.Graph.RotationSystem.completedFaceCount_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.completedFaceCount_contract

/-- info: 'MonoidProduct.Graph.RotationSystem.eulerDefect_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.eulerDefect_contract

/-- info: 'MonoidProduct.Graph.RotationSystem.IsSpherical.contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.IsSpherical.contract

/-- info: 'MonoidProduct.Graph.deleteEdges_thinEdges_adj_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.deleteEdges_thinEdges_adj_iff

/-- info: 'MonoidProduct.Graph.deleteEdges_thinEdges_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.deleteEdges_thinEdges_adj

/--
info: 'MonoidProduct.Graph.disjoint_neighborSet_deleteEdges_thinEdges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.disjoint_neighborSet_deleteEdges_thinEdges

/-- info: 'MonoidProduct.Graph.contractEdge_deleteEdges_thinEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.contractEdge_deleteEdges_thinEdges

/-- info: 'MonoidProduct.Graph.IsPlanar.contractEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsPlanar.contractEdge

/-- info: 'MonoidProduct.Graph.IsPlanar.of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsPlanar.of_injective

/-- info: 'MonoidProduct.Graph.IsPlanar.of_minor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsPlanar.of_minor

/-- info: 'MonoidProduct.Graph.IsPlanar.not_isMinor_top_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsPlanar.not_isMinor_top_five

/--
info: 'MonoidProduct.Graph.IsPlanar.not_isMinor_completeBipartite_three_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsPlanar.not_isMinor_completeBipartite_three_three

/-- info: 'MonoidProduct.Graph.IsPlanar.wagner_easy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsPlanar.wagner_easy

/-- info: 'MonoidProduct.Graph.isMinorClosed_isPlanar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isMinorClosed_isPlanar

/-- info: 'MonoidProduct.Graph.isProperClass_isPlanar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isProperClass_isPlanar

/-! ## Connectivity, separations and cyclic arcs -/

/-- info: 'MonoidProduct.Graph.IsConnectedSet.insert_of_adj' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsConnectedSet.insert_of_adj

/-- info: 'MonoidProduct.Graph.isConnectedSet_of_isChain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isConnectedSet_of_isChain

/-- info: 'MonoidProduct.Graph.rotate_eq_rotate_of_getElem?_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.rotate_eq_rotate_of_getElem?_zero

/-- info: 'MonoidProduct.Graph.take_rotate_of_add_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.take_rotate_of_add_le

/-- info: 'MonoidProduct.Graph.mem_take_iff_idxOf_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_take_iff_idxOf_lt

/-- info: 'MonoidProduct.Graph.length_startAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.length_startAt

/-- info: 'MonoidProduct.Graph.mem_startAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_startAt

/-- info: 'MonoidProduct.Graph.nodup_startAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.nodup_startAt

/-- info: 'MonoidProduct.Graph.getElem?_startAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.getElem?_startAt_zero

/-- info: 'MonoidProduct.Graph.startAt_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.startAt_rotate

/-- info: 'MonoidProduct.Graph.cycDist_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycDist_rotate

/-- info: 'MonoidProduct.Graph.arc_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.arc_rotate

/-- info: 'MonoidProduct.Graph.closedArc_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.closedArc_rotate

/-- info: 'MonoidProduct.Graph.cycDist_lt_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycDist_lt_length

/-- info: 'MonoidProduct.Graph.getElem?_startAt_cycDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.getElem?_startAt_cycDist

/-- info: 'MonoidProduct.Graph.getElem_startAt_cycDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.getElem_startAt_cycDist

/-- info: 'MonoidProduct.Graph.cycDist_eq_of_getElem?' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycDist_eq_of_getElem?

/-- info: 'MonoidProduct.Graph.cycDist_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycDist_self

/-- info: 'MonoidProduct.Graph.cycDist_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycDist_eq_zero_iff

/-- info: 'MonoidProduct.Graph.cycDist_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycDist_pos

/-- info: 'MonoidProduct.Graph.eq_of_cycDist_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.eq_of_cycDist_eq

/-- info: 'MonoidProduct.Graph.startAt_eq_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.startAt_eq_rotate

/-- info: 'MonoidProduct.Graph.cycDist_add_cycDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycDist_add_cycDist

/-- info: 'MonoidProduct.Graph.cycDist_add_cycDist_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycDist_add_cycDist_of_lt

/-- info: 'MonoidProduct.Graph.cycDist_add_cycDist_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycDist_add_cycDist_comm

/-- info: 'MonoidProduct.Graph.mem_arc_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_arc_iff

/-- info: 'MonoidProduct.Graph.mem_closedArc_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_closedArc_iff

/-- info: 'MonoidProduct.Graph.nodup_arc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.nodup_arc

/-- info: 'MonoidProduct.Graph.nodup_closedArc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.nodup_closedArc

/-- info: 'MonoidProduct.Graph.mem_of_mem_arc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_of_mem_arc

/-- info: 'MonoidProduct.Graph.mem_of_mem_closedArc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_of_mem_closedArc

/-- info: 'MonoidProduct.Graph.left_mem_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.left_mem_arc

/-- info: 'MonoidProduct.Graph.right_not_mem_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.right_not_mem_arc

/-- info: 'MonoidProduct.Graph.arc_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.arc_ne_nil

/-- info: 'MonoidProduct.Graph.left_mem_closedArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.left_mem_closedArc

/-- info: 'MonoidProduct.Graph.right_mem_closedArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.right_mem_closedArc

/-- info: 'MonoidProduct.Graph.closedArc_eq_arc_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.closedArc_eq_arc_append

/-- info: 'MonoidProduct.Graph.arc_append_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.arc_append_arc

/-- info: 'MonoidProduct.Graph.arc_append_arc_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.arc_append_arc_self

/-- info: 'MonoidProduct.Graph.disjoint_arc_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.disjoint_arc_arc

/-- info: 'MonoidProduct.Graph.disjoint_arc_arc_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.disjoint_arc_arc_self

/-- info: 'MonoidProduct.Graph.mem_arc_or_mem_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_arc_or_mem_arc

/-- info: 'MonoidProduct.Graph.arc_append_arc_append_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.arc_append_arc_append_arc

/-- info: 'MonoidProduct.Graph.arc_append_arc_append_arc_append_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.arc_append_arc_append_arc_append_arc

/-- info: 'MonoidProduct.Graph.exists_isConsecutive_mem_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_isConsecutive_mem_arc

/-- info: 'MonoidProduct.Graph.IsConsecutive.right_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsConsecutive.right_eq

/-- info: 'MonoidProduct.Graph.IsConsecutive.eq_of_mem_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsConsecutive.eq_of_mem_arc

/-- info: 'MonoidProduct.Graph.IsCycleList.rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsCycleList.rotate

/-- info: 'MonoidProduct.Graph.IsCycleList.isChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsCycleList.isChain

/-- info: 'MonoidProduct.Graph.IsCycleList.isChain_startAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsCycleList.isChain_startAt

/-- info: 'MonoidProduct.Graph.IsCycleList.isConnectedSet_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsCycleList.isConnectedSet_arc

/-- info: 'MonoidProduct.Graph.IsCycleList.isConnectedSet_closedArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsCycleList.isConnectedSet_closedArc

/-- info: 'MonoidProduct.Graph.IsCycleList.exists_mem_arc_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsCycleList.exists_mem_arc_adj

/-- info: 'MonoidProduct.Graph.NoKuratowskiMinor.of_isMinor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.NoKuratowskiMinor.of_isMinor

/-- info: 'MonoidProduct.Graph.reachable_induce_iff_restrictTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.reachable_induce_iff_restrictTo

/-- info: 'MonoidProduct.Graph.mem_of_reachable_of_forall_adj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_of_reachable_of_forall_adj

/-- info: 'MonoidProduct.Graph.isConnectedSet_setOf_reachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isConnectedSet_setOf_reachable

/--
info: 'MonoidProduct.Graph.isVertexConnected_eq_true_iff_isKConnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.isVertexConnected_eq_true_iff_isKConnected

/-- info: 'MonoidProduct.Graph.IsKConnected.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsKConnected.mono

/-- info: 'MonoidProduct.Graph.IsKConnected.connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsKConnected.connected

/-- info: 'MonoidProduct.Graph.IsKConnected.le_ncard_neighborSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsKConnected.le_ncard_neighborSet

/-- info: 'MonoidProduct.Graph.IsKConnected.induce_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsKConnected.induce_ne

/-- info: 'MonoidProduct.Graph.exists_minimum_separator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_minimum_separator

/-- info: 'MonoidProduct.Graph.IsProperSeparation.symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsProperSeparation.symm

/-- info: 'MonoidProduct.Graph.IsProperSeparation.natCard_lt_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsProperSeparation.natCard_lt_left

/-- info: 'MonoidProduct.Graph.IsProperSeparation.natCard_lt_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsProperSeparation.natCard_lt_right

/-- info: 'MonoidProduct.Graph.IsProperSeparation.mem_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsProperSeparation.mem_of_reachable

/-- info: 'MonoidProduct.Graph.IsProperSeparation.not_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsProperSeparation.not_reachable

/-- info: 'MonoidProduct.Graph.exists_isProperSeparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_isProperSeparation

/-- info: 'MonoidProduct.Graph.exists_adj_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_adj_reachable

/-- info: 'MonoidProduct.Graph.isMinor_sup_edge_induce_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isMinor_sup_edge_induce_left

/-- info: 'MonoidProduct.Graph.isMinor_sup_edge_induce_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isMinor_sup_edge_induce_right

/-! ## Face walks of rotation systems -/

/-- info: 'MonoidProduct.Graph.length_orbitList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.length_orbitList

/-- info: 'MonoidProduct.Graph.getElem_orbitList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.getElem_orbitList

/-- info: 'MonoidProduct.Graph.pow_minimalPeriod_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.pow_minimalPeriod_apply

/-- info: 'MonoidProduct.Graph.pow_apply_eq_pow_mod_minimalPeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.pow_apply_eq_pow_mod_minimalPeriod

/-- info: 'MonoidProduct.Graph.mem_periodicPts_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_periodicPts_perm

/-- info: 'MonoidProduct.Graph.minimalPeriod_perm_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.minimalPeriod_perm_pos

/-- info: 'MonoidProduct.Graph.orbitList_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.orbitList_ne_nil

/-- info: 'MonoidProduct.Graph.nodup_orbitList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.nodup_orbitList

/-- info: 'MonoidProduct.Graph.mem_orbitList_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_orbitList_iff

/-- info: 'MonoidProduct.Graph.mem_orbitList_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_orbitList_self

/-- info: 'MonoidProduct.Graph.getElem_orbitList_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.getElem_orbitList_zero

/-- info: 'MonoidProduct.Graph.getElem_orbitList_succ_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.getElem_orbitList_succ_mod

/-- info: 'MonoidProduct.Graph.minimalPeriod_perm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.minimalPeriod_perm_apply

/-- info: 'MonoidProduct.Graph.orbitList_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.orbitList_apply

/-- info: 'MonoidProduct.Graph.orbitList_pow_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.orbitList_pow_apply

/-- info: 'MonoidProduct.Graph.isRotated_orbitList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isRotated_orbitList

/-- info: 'MonoidProduct.Graph.orbitList_eq_of_getElem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.orbitList_eq_of_getElem

/-- info: 'MonoidProduct.Graph.isRotated_orbitList_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isRotated_orbitList_of_mem

/-- info: 'MonoidProduct.Graph.orbitList_permCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.orbitList_permCongr

/-- info: 'MonoidProduct.Graph.RotationSystem.length_faceDarts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.length_faceDarts

/-- info: 'MonoidProduct.Graph.RotationSystem.length_faceWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.length_faceWalk

/-- info: 'MonoidProduct.Graph.RotationSystem.getElem_faceDarts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.getElem_faceDarts

/-- info: 'MonoidProduct.Graph.RotationSystem.getElem_faceWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.getElem_faceWalk

/-- info: 'MonoidProduct.Graph.RotationSystem.getElem_faceWalk_eq_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.getElem_faceWalk_eq_fst

/-- info: 'MonoidProduct.Graph.RotationSystem.nodup_faceDarts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.nodup_faceDarts

/-- info: 'MonoidProduct.Graph.RotationSystem.two_le_length_faceDarts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.two_le_length_faceDarts

/-- info: 'MonoidProduct.Graph.RotationSystem.two_le_length_faceWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.two_le_length_faceWalk

/-- info: 'MonoidProduct.Graph.RotationSystem.mem_faceDarts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.mem_faceDarts_iff

/-- info: 'MonoidProduct.Graph.RotationSystem.mem_faceWalk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.mem_faceWalk_iff

/-- info: 'MonoidProduct.Graph.RotationSystem.fst_mem_faceWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.fst_mem_faceWalk

/-- info: 'MonoidProduct.Graph.RotationSystem.fst_mem_faceWalk_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.fst_mem_faceWalk_self

/--
info: 'MonoidProduct.Graph.RotationSystem.getElem_faceDarts_succ_mod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.getElem_faceDarts_succ_mod

/-- info: 'MonoidProduct.Graph.RotationSystem.snd_getElem_faceDarts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.snd_getElem_faceDarts

/-- info: 'MonoidProduct.Graph.RotationSystem.adj_getElem_faceWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.adj_getElem_faceWalk

/-- info: 'MonoidProduct.Graph.RotationSystem.isCycleList_faceWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.isCycleList_faceWalk

/-- info: 'MonoidProduct.Graph.RotationSystem.nodup_faceWalk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.nodup_faceWalk_iff

/-- info: 'MonoidProduct.Graph.RotationSystem.faceDarts_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.faceDarts_face

/-- info: 'MonoidProduct.Graph.RotationSystem.faceWalk_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.faceWalk_face

/-- info: 'MonoidProduct.Graph.RotationSystem.isRotated_faceDarts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.isRotated_faceDarts

/-- info: 'MonoidProduct.Graph.RotationSystem.isRotated_faceWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.isRotated_faceWalk

/-- info: 'MonoidProduct.Graph.RotationSystem.faceDarts_mapIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.faceDarts_mapIso

/-- info: 'MonoidProduct.Graph.RotationSystem.faceWalk_mapIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.faceWalk_mapIso

/-! ## Obstructions on a cycle: the `K₅` and `K₃,₃` models and the interval lemma -/

/-- info: 'MonoidProduct.Graph.mem_arc_iff_of_cycDist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_arc_iff_of_cycDist_le

/-- info: 'MonoidProduct.Graph.mem_arc_iff_cycDist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_arc_iff_cycDist_le

/--
info: 'MonoidProduct.Graph.exists_isConsecutive_subset_closedArc_of_cyclic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_isConsecutive_subset_closedArc_of_cyclic

/-- info: 'MonoidProduct.Graph.isMinor_top_five_of_three_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isMinor_top_five_of_three_common

/-- info: 'MonoidProduct.Graph.isMinor_top_five_of_three_common'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isMinor_top_five_of_three_common'

/--
info: 'MonoidProduct.Graph.isMinor_completeBipartite_of_alternating' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.isMinor_completeBipartite_of_alternating

/-- info: 'MonoidProduct.Graph.exists_isConsecutive_subset_closedArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_isConsecutive_subset_closedArc

/-! ## A contractible edge in a `3`-connected graph -/

/-- info: 'MonoidProduct.Graph.connected_induce_contractEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.connected_induce_contractEdge

/-- info: 'MonoidProduct.Graph.isKConnected_contractEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isKConnected_contractEdge

/-- info: 'MonoidProduct.Graph.isKConnected_contractEdge_three_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isKConnected_contractEdge_three_iff

/-- info: 'MonoidProduct.Graph.exists_separating_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_separating_triple

/-- info: 'MonoidProduct.Graph.setOf_reachable_subset' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.setOf_reachable_subset

/-- info: 'MonoidProduct.Graph.exists_ncard_setOf_reachable_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_ncard_setOf_reachable_lt

/-- info: 'MonoidProduct.Graph.exists_contractEdge_isKConnected_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_contractEdge_isKConnected_three

/-! ## Faces of `2`-connected spherical rotation systems, and vertex deletion -/

/-- info: 'MonoidProduct.Graph.swap_mul_eq_permCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.swap_mul_eq_permCongr

/-- info: 'MonoidProduct.Graph.sameCycle_swap_mul_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sameCycle_swap_mul_iff

/-- info: 'MonoidProduct.Graph.not_sameCycle_swap_mul_of_sameCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.not_sameCycle_swap_mul_of_sameCycle

/-- info: 'MonoidProduct.Graph.cycleCount_swap_mul_of_sameCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycleCount_swap_mul_of_sameCycle

/-- info: 'MonoidProduct.Graph.sameCycle_swap_mul_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sameCycle_swap_mul_or

/-- info: 'MonoidProduct.Graph.dartGraph_adj' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.dartGraph_adj

/-- info: 'MonoidProduct.Graph.fst_toDartGraph' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.fst_toDartGraph

/-- info: 'MonoidProduct.Graph.snd_toDartGraph' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.snd_toDartGraph

/-- info: 'MonoidProduct.Graph.toDartGraph_symm' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toDartGraph_symm

/-- info: 'MonoidProduct.Graph.toDartGraph_surjective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toDartGraph_surjective

/-- info: 'MonoidProduct.Graph.toDartGraph_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toDartGraph_injective

/-- info: 'MonoidProduct.Graph.dartGraphEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.dartGraphEquiv_apply

/-- info: 'MonoidProduct.Graph.ncard_edgeSet_dartGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_edgeSet_dartGraph

/-- info: 'MonoidProduct.Graph.RotationSystem.ofDartGraph_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.ofDartGraph_rot

/-- info: 'MonoidProduct.Graph.RotationSystem.ofDartGraph_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.ofDartGraph_face

/-- info: 'MonoidProduct.Graph.RotationSystem.natCard_face_ofDartGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.natCard_face_ofDartGraph

/-- info: 'MonoidProduct.Graph.natCard_connectedComponent_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.natCard_connectedComponent_eq_one

/-- info: 'MonoidProduct.Graph.RotationSystem.splitTail_eq_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.splitTail_eq_none

/-- info: 'MonoidProduct.Graph.RotationSystem.splitTail_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.splitTail_eq_some

/-- info: 'MonoidProduct.Graph.RotationSystem.splitTail_of_fst_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.splitTail_of_fst_ne

/-- info: 'MonoidProduct.Graph.RotationSystem.splitTail_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.splitTail_self

/-- info: 'MonoidProduct.Graph.RotationSystem.fst_eq_of_splitTail_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.fst_eq_of_splitTail_eq

/-- info: 'MonoidProduct.Graph.RotationSystem.splitTail_ne_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.splitTail_ne_symm

/-- info: 'MonoidProduct.Graph.RotationSystem.splitTail_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.splitTail_inj

/-- info: 'MonoidProduct.Graph.RotationSystem.fst_swap_mul_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.fst_swap_mul_rot

/-- info: 'MonoidProduct.Graph.RotationSystem.splitTail_swap_mul_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.splitTail_swap_mul_rot

/--
info: 'MonoidProduct.Graph.RotationSystem.sameCycle_of_splitTail_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.sameCycle_of_splitTail_eq

/-- info: 'MonoidProduct.Graph.RotationSystem.splitTail_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.splitTail_left

/-- info: 'MonoidProduct.Graph.RotationSystem.splitGraph_adj_some_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.splitGraph_adj_some_some

/-- info: 'MonoidProduct.Graph.RotationSystem.splitGraph_adj_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.splitGraph_adj_none

/-- info: 'MonoidProduct.Graph.RotationSystem.splitGraph_adj_some_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.splitGraph_adj_some_fst

/-- info: 'MonoidProduct.Graph.RotationSystem.splitGraph_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.splitGraph_connected

/-- info: 'MonoidProduct.Graph.RotationSystem.isolatedVerts_splitGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.isolatedVerts_splitGraph

/-- info: 'MonoidProduct.Graph.RotationSystem.ncard_edgeSet_splitGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.ncard_edgeSet_splitGraph

/--
info: 'MonoidProduct.Graph.RotationSystem.natCard_face_splitRotation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.natCard_face_splitRotation

/--
info: 'MonoidProduct.Graph.RotationSystem.eulerDefect_splitRotation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.eulerDefect_splitRotation

/-- info: 'MonoidProduct.Graph.RotationSystem.fst_injective_on_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.fst_injective_on_face

/--
info: 'MonoidProduct.Graph.RotationSystem.nodup_faceWalk_of_isKConnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.nodup_faceWalk_of_isKConnected

/--
info: 'MonoidProduct.Graph.RotationSystem.isCycleList_faceWalk_of_isKConnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.isCycleList_faceWalk_of_isKConnected

/-- info: 'MonoidProduct.Graph.fst_ofInduceDart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.fst_ofInduceDart

/-- info: 'MonoidProduct.Graph.snd_ofInduceDart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.snd_ofInduceDart

/-- info: 'MonoidProduct.Graph.ofInduceDart_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ofInduceDart_symm

/-- info: 'MonoidProduct.Graph.ofInduceDart_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ofInduceDart_injective

/-- info: 'MonoidProduct.Graph.exists_rotationSystem_induce_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_rotationSystem_induce_ne

/-- info: 'MonoidProduct.Graph.exists_mem_faceWalk_induce_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_mem_faceWalk_induce_ne

/-- info: 'MonoidProduct.Graph.exists_induce_ne_faceWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_induce_ne_faceWalk

/-- info: 'MonoidProduct.Graph.exists_induce_ne_isCycleList_faceWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_induce_ne_isCycleList_faceWalk

/-! ## Inserting chords, leaves and vertices into faces -/

/-- info: 'MonoidProduct.Graph.chord_extendDomain_apply_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_extendDomain_apply_left

/-- info: 'MonoidProduct.Graph.chord_extendDomain_apply_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_extendDomain_apply_right

/-- info: 'MonoidProduct.Graph.chord_not_sameCycle_of_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_not_sameCycle_of_apply_eq

/-- info: 'MonoidProduct.Graph.chord_sameCycle_mul_swap_of_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_sameCycle_mul_swap_of_apply_eq

/--
info: 'MonoidProduct.Graph.chord_sameCycle_mul_swap_self_of_apply_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_sameCycle_mul_swap_self_of_apply_eq

/-- info: 'MonoidProduct.Graph.chord_cycleCount_extendDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_cycleCount_extendDomain

/-- info: 'MonoidProduct.Graph.chord_not_sameCycle_extendDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_not_sameCycle_extendDomain

/--
info: 'MonoidProduct.Graph.chord_not_sameCycle_extendDomain_mul_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_not_sameCycle_extendDomain_mul_swap

/--
info: 'MonoidProduct.Graph.chord_cycleCount_extendDomain_mul_swap_mul_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_cycleCount_extendDomain_mul_swap_mul_swap

/--
info: 'MonoidProduct.Graph.chord_cycleCount_extendDomain_mul_swap_mul_swap_mul_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_cycleCount_extendDomain_mul_swap_mul_swap_mul_swap

/-- info: 'MonoidProduct.Graph.chord_eq_extendDomain_mul_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_eq_extendDomain_mul_swap

/--
info: 'MonoidProduct.Graph.chord_extendDomain_mul_swap_mul_swap_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_extendDomain_mul_swap_mul_swap_mul

/-- info: 'MonoidProduct.Graph.chord_extendDomain_mul_swap_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_extendDomain_mul_swap_mul

/-- info: 'MonoidProduct.Graph.chord_orbitList_eq_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_orbitList_eq_cons

/--
info: 'MonoidProduct.Graph.chord_getElem_left_of_orbitList_eq_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_getElem_left_of_orbitList_eq_append

/--
info: 'MonoidProduct.Graph.chord_getElem_right_of_orbitList_eq_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_getElem_right_of_orbitList_eq_append

/--
info: 'MonoidProduct.Graph.chord_apply_getElem_of_orbitList_eq_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_apply_getElem_of_orbitList_eq_append

/--
info: 'MonoidProduct.Graph.chord_apply_getLast_of_orbitList_eq_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_apply_getLast_of_orbitList_eq_append

/--
info: 'MonoidProduct.Graph.chord_apply_getLast_right_of_orbitList_eq_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_apply_getLast_right_of_orbitList_eq_append

/--
info: 'MonoidProduct.Graph.chord_orbitList_head_of_orbitList_eq_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_orbitList_head_of_orbitList_eq_append

/-- info: 'MonoidProduct.Graph.chord_orbitList_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_orbitList_splice

/-- info: 'MonoidProduct.Graph.chord_reachable_map_of_adj' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.chord_reachable_map_of_adj

/-- info: 'MonoidProduct.Graph.isAddEdge_sup_edge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isAddEdge_sup_edge

/-- info: 'MonoidProduct.Graph.IsAddEdge.le' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.le

/-- info: 'MonoidProduct.Graph.IsAddEdge.adj' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.adj

/-- info: 'MonoidProduct.Graph.IsAddEdge.ne' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.ne

/-- info: 'MonoidProduct.Graph.IsAddEdge.fst_dart' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.fst_dart

/-- info: 'MonoidProduct.Graph.IsAddEdge.snd_dart' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.snd_dart

/-- info: 'MonoidProduct.Graph.IsAddEdge.fst_incl' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.fst_incl

/-- info: 'MonoidProduct.Graph.IsAddEdge.snd_incl' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.snd_incl

/-- info: 'MonoidProduct.Graph.IsAddEdge.incl_symm' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.incl_symm

/-- info: 'MonoidProduct.Graph.IsAddEdge.incl_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.incl_injective

/-- info: 'MonoidProduct.Graph.IsAddEdge.dart_symm_ne' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.dart_symm_ne

/-- info: 'MonoidProduct.Graph.IsAddEdge.eq_sup_edge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.eq_sup_edge

/-- info: 'MonoidProduct.Graph.IsAddEdge.incl_ne_dart' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.incl_ne_dart

/-- info: 'MonoidProduct.Graph.IsAddEdge.incl_ne_dart_symm' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.incl_ne_dart_symm

/-- info: 'MonoidProduct.Graph.IsAddEdge.coe_dartEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.coe_dartEquiv

/-- info: 'MonoidProduct.Graph.IsAddEdge.eq_dart_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.eq_dart_or

/-- info: 'MonoidProduct.Graph.IsAddEdge.ncard_edgeSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.ncard_edgeSet

/-- info: 'MonoidProduct.Graph.IsAddEdge.natCard_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.natCard_connectedComponent

/-- info: 'MonoidProduct.Graph.IsAddEdge.isolatedVerts_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsAddEdge.isolatedVerts_eq

/-- info: 'MonoidProduct.Graph.RotationSystem.chord_fst_rot_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.chord_fst_rot_symm

/-- info: 'MonoidProduct.Graph.RotationSystem.chord_face_symm_rot_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.chord_face_symm_rot_symm

/--
info: 'MonoidProduct.Graph.RotationSystem.chord_sameCycle_face_symm_rot_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.chord_sameCycle_face_symm_rot_symm

/--
info: 'MonoidProduct.Graph.RotationSystem.chord_fst_extendDomain_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.chord_fst_extendDomain_rot

/-- info: 'MonoidProduct.Graph.RotationSystem.fst_chordRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.fst_chordRot

/-- info: 'MonoidProduct.Graph.RotationSystem.sameCycle_chordRot_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.sameCycle_chordRot_incl

/-- info: 'MonoidProduct.Graph.RotationSystem.sameCycle_chordRot_dart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.sameCycle_chordRot_dart

/--
info: 'MonoidProduct.Graph.RotationSystem.sameCycle_chordRot_dart_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.sameCycle_chordRot_dart_symm

/--
info: 'MonoidProduct.Graph.RotationSystem.exists_sameCycle_chordRot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.exists_sameCycle_chordRot

/-- info: 'MonoidProduct.Graph.RotationSystem.chordRot_apply_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.chordRot_apply_incl

/-- info: 'MonoidProduct.Graph.RotationSystem.chordRot_apply_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.chordRot_apply_left

/-- info: 'MonoidProduct.Graph.RotationSystem.chordRot_apply_dart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.chordRot_apply_dart

/-- info: 'MonoidProduct.Graph.RotationSystem.chordRot_apply_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.chordRot_apply_right

/-- info: 'MonoidProduct.Graph.RotationSystem.chordRot_apply_dart_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.chordRot_apply_dart_symm

/-- info: 'MonoidProduct.Graph.RotationSystem.insertChord_face_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.insertChord_face_incl

/-- info: 'MonoidProduct.Graph.RotationSystem.insertChord_face_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.insertChord_face_left

/-- info: 'MonoidProduct.Graph.RotationSystem.insertChord_face_dart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.insertChord_face_dart

/-- info: 'MonoidProduct.Graph.RotationSystem.insertChord_face_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.insertChord_face_right

/--
info: 'MonoidProduct.Graph.RotationSystem.insertChord_face_dart_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.insertChord_face_dart_symm

/-- info: 'MonoidProduct.Graph.RotationSystem.insertChord_face_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.insertChord_face_eq

/-- info: 'MonoidProduct.Graph.RotationSystem.natCard_face_insertChord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.natCard_face_insertChord

/-- info: 'MonoidProduct.Graph.RotationSystem.eulerDefect_insertChord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.eulerDefect_insertChord

/-- info: 'MonoidProduct.Graph.RotationSystem.IsSpherical.insertChord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.IsSpherical.insertChord

/-- info: 'MonoidProduct.Graph.RotationSystem.faceDarts_insertChord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.faceDarts_insertChord

/--
info: 'MonoidProduct.Graph.RotationSystem.faceDarts_insertChord_of_not_sameCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.faceDarts_insertChord_of_not_sameCycle

/-- info: 'MonoidProduct.Graph.RotationSystem.faceWalk_insertChord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.faceWalk_insertChord

/-- info: 'MonoidProduct.Graph.isPlanar_sup_edge_of_sameCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isPlanar_sup_edge_of_sameCycle

/-- info: 'MonoidProduct.Graph.attachVertex_adj_none_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.attachVertex_adj_none_some

/-- info: 'MonoidProduct.Graph.attachVertex_adj_some_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.attachVertex_adj_some_none

/-- info: 'MonoidProduct.Graph.attachVertex_adj_some_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.attachVertex_adj_some_some

/-- info: 'MonoidProduct.Graph.attachVertex_adj_none_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.attachVertex_adj_none_none

/-- info: 'MonoidProduct.Graph.fst_attachDart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.fst_attachDart

/-- info: 'MonoidProduct.Graph.snd_attachDart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.snd_attachDart

/-- info: 'MonoidProduct.Graph.attachDart_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.attachDart_injective

/-- info: 'MonoidProduct.Graph.attachDart_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.attachDart_symm

/-- info: 'MonoidProduct.Graph.isAddEdge_attachVertex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isAddEdge_attachVertex

/-- info: 'MonoidProduct.Graph.attachVertex_insert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.attachVertex_insert

/-- info: 'MonoidProduct.Graph.fst_leafDart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.fst_leafDart

/-- info: 'MonoidProduct.Graph.snd_leafDart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.snd_leafDart

/-- info: 'MonoidProduct.Graph.leafDart_symm_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.leafDart_symm_ne

/-- info: 'MonoidProduct.Graph.attachDart_ne_leafDart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.attachDart_ne_leafDart

/-- info: 'MonoidProduct.Graph.attachDart_ne_leafDart_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.attachDart_ne_leafDart_symm

/-- info: 'MonoidProduct.Graph.eq_leafDart_or' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.eq_leafDart_or

/-- info: 'MonoidProduct.Graph.coe_leafDartEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.coe_leafDartEquiv

/--
info: 'MonoidProduct.Graph.natCard_connectedComponent_attachVertex_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.natCard_connectedComponent_attachVertex_leaf

/-- info: 'MonoidProduct.Graph.isolatedVerts_attachVertex_leaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isolatedVerts_attachVertex_leaf

/-- info: 'MonoidProduct.Graph.RotationSystem.fst_extendDomain_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.fst_extendDomain_leaf

/-- info: 'MonoidProduct.Graph.RotationSystem.fst_leafRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.fst_leafRot

/--
info: 'MonoidProduct.Graph.RotationSystem.sameCycle_leafRot_attachDart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.sameCycle_leafRot_attachDart

/--
info: 'MonoidProduct.Graph.RotationSystem.sameCycle_leafRot_leafDart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.sameCycle_leafRot_leafDart

/-- info: 'MonoidProduct.Graph.RotationSystem.leafRot_apply_attachDart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.leafRot_apply_attachDart

/-- info: 'MonoidProduct.Graph.RotationSystem.leafRot_apply_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.leafRot_apply_left

/-- info: 'MonoidProduct.Graph.RotationSystem.leafRot_apply_leafDart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.leafRot_apply_leafDart

/--
info: 'MonoidProduct.Graph.RotationSystem.leafRot_apply_leafDart_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.leafRot_apply_leafDart_symm

/--
info: 'MonoidProduct.Graph.RotationSystem.insertLeaf_face_attachDart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.insertLeaf_face_attachDart

/-- info: 'MonoidProduct.Graph.RotationSystem.insertLeaf_face_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.insertLeaf_face_left

/-- info: 'MonoidProduct.Graph.RotationSystem.insertLeaf_face_leafDart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.insertLeaf_face_leafDart

/--
info: 'MonoidProduct.Graph.RotationSystem.insertLeaf_face_leafDart_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.insertLeaf_face_leafDart_symm

/-- info: 'MonoidProduct.Graph.RotationSystem.insertLeaf_face_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.insertLeaf_face_eq

/-- info: 'MonoidProduct.Graph.RotationSystem.natCard_face_insertLeaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.natCard_face_insertLeaf

/-- info: 'MonoidProduct.Graph.RotationSystem.eulerDefect_insertLeaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.eulerDefect_insertLeaf

/-- info: 'MonoidProduct.Graph.RotationSystem.IsSpherical.insertLeaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.IsSpherical.insertLeaf

/-- info: 'MonoidProduct.Graph.RotationSystem.faceDarts_insertLeaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.faceDarts_insertLeaf

/-- info: 'MonoidProduct.Graph.RotationSystem.exists_fan_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.exists_fan_aux

/--
info: 'MonoidProduct.Graph.RotationSystem.fan_exists_faceWalk_eq_startAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.fan_exists_faceWalk_eq_startAt

/--
info: 'MonoidProduct.Graph.exists_isSpherical_attachVertex_faceWalk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_isSpherical_attachVertex_faceWalk

/--
info: 'MonoidProduct.Graph.isPlanar_attachVertex_of_subset_faceWalk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.isPlanar_attachVertex_of_subset_faceWalk

/-! ## Gluing planar graphs across separators of size zero, one and two -/

/-- info: 'MonoidProduct.Graph.sumDart_bijective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sumDart_bijective

/-- info: 'MonoidProduct.Graph.sumDartEquiv_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sumDartEquiv_symm

/-- info: 'MonoidProduct.Graph.RotationSystem.sum_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.sum_face

/-- info: 'MonoidProduct.Graph.RotationSystem.sameCycle_sum_face_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.sameCycle_sum_face_inl

/-- info: 'MonoidProduct.Graph.RotationSystem.sameCycle_sum_face_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.sameCycle_sum_face_inr

/-- info: 'MonoidProduct.Graph.RotationSystem.natCard_face_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.natCard_face_sum

/-- info: 'MonoidProduct.Graph.natCard_connectedComponent_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.natCard_connectedComponent_sum

/-- info: 'MonoidProduct.Graph.ncard_edgeSet_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_edgeSet_sum

/-- info: 'MonoidProduct.Graph.isolatedVerts_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isolatedVerts_sum

/-- info: 'MonoidProduct.Graph.ncard_isolatedVerts_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_isolatedVerts_sum

/-- info: 'MonoidProduct.Graph.RotationSystem.eulerDefect_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.eulerDefect_sum

/-- info: 'MonoidProduct.Graph.RotationSystem.IsSpherical.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.IsSpherical.sum

/-- info: 'MonoidProduct.Graph.IsPlanar.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsPlanar.sum

/-- info: 'MonoidProduct.Graph.identify_ne_of_not_reachable' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.identify_ne_of_not_reachable

/--
info: 'MonoidProduct.Graph.natCard_connectedComponent_contractEdge_add_one_of_not_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.natCard_connectedComponent_contractEdge_add_one_of_not_reachable

/-- info: 'MonoidProduct.Graph.contractEdge_adj_contractVertex_of_not_reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.contractEdge_adj_contractVertex_of_not_reachable

/-- info: 'MonoidProduct.Graph.identifyDart_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.identifyDart_injective

/-- info: 'MonoidProduct.Graph.identifyDart_surjective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.identifyDart_surjective

/-- info: 'MonoidProduct.Graph.fst_identifyDartEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.fst_identifyDartEquiv

/-- info: 'MonoidProduct.Graph.identifyDartEquiv_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.identifyDartEquiv_symm

/-- info: 'MonoidProduct.Graph.identifyDartEquiv_symm_apply_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.identifyDartEquiv_symm_apply_symm

/--
info: 'MonoidProduct.Graph.ncard_edgeSet_contractEdge_of_not_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_edgeSet_contractEdge_of_not_reachable

/--
info: 'MonoidProduct.Graph.mem_isolatedVerts_contractEdge_iff_of_not_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_isolatedVerts_contractEdge_iff_of_not_reachable

/--
info: 'MonoidProduct.Graph.ncard_isolatedVerts_contractEdge_add_one_of_not_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_isolatedVerts_contractEdge_add_one_of_not_reachable

/--
info: 'MonoidProduct.Graph.ncard_isolatedVerts_contractEdge_of_not_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_isolatedVerts_contractEdge_of_not_reachable

/-- info: 'MonoidProduct.Graph.RotationSystem.identifyPlain_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.identifyPlain_face

/-- info: 'MonoidProduct.Graph.RotationSystem.identifySplice_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.identifySplice_face

/--
info: 'MonoidProduct.Graph.RotationSystem.natCard_face_identifySplice_add_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.natCard_face_identifySplice_add_one

/--
info: 'MonoidProduct.Graph.RotationSystem.sameCycle_identifySplice_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.sameCycle_identifySplice_face

/--
info: 'MonoidProduct.Graph.RotationSystem.eulerDefect_identifyPlain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.eulerDefect_identifyPlain

/--
info: 'MonoidProduct.Graph.RotationSystem.eulerDefect_identifySplice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.eulerDefect_identifySplice

/-- info: 'MonoidProduct.Graph.fst_glueDartLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.fst_glueDartLeft

/-- info: 'MonoidProduct.Graph.fst_glueDartRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.fst_glueDartRight

/-- info: 'MonoidProduct.Graph.exists_isSpherical_glueVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_isSpherical_glueVertex

/-- info: 'MonoidProduct.Graph.IsPlanar.glueVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsPlanar.glueVertex

/-- info: 'MonoidProduct.Graph.glueSide_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.glueSide_of_mem

/-- info: 'MonoidProduct.Graph.glueSide_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.glueSide_of_notMem

/-- info: 'MonoidProduct.Graph.elim_glueSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.elim_glueSide

/-- info: 'MonoidProduct.Graph.glueSide_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.glueSide_injective

/-- info: 'MonoidProduct.Graph.sum_adj_glueSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sum_adj_glueSide

/-- info: 'MonoidProduct.Graph.isPlanar_of_induce_of_inter_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isPlanar_of_induce_of_inter_eq_empty

/-- info: 'MonoidProduct.Graph.glueSide_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.glueSide_ne

/-- info: 'MonoidProduct.Graph.glueVertexMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.glueVertexMap_injective

/-- info: 'MonoidProduct.Graph.glueVertexMap_adj_of_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.glueVertexMap_adj_of_side

/-- info: 'MonoidProduct.Graph.glueVertexMap_adj_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.glueVertexMap_adj_self

/--
info: 'MonoidProduct.Graph.isPlanar_of_induce_of_inter_eq_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.isPlanar_of_induce_of_inter_eq_singleton

/-- info: 'MonoidProduct.Graph.isPlanar_of_induce_of_inter_eq_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isPlanar_of_induce_of_inter_eq_pair

/-! ## The converse of Wagner's theorem, and the equivalence -/

/-- info: 'MonoidProduct.Graph.idxOf_map_of_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.idxOf_map_of_injective

/-- info: 'MonoidProduct.Graph.startAt_map_of_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.startAt_map_of_injective

/-- info: 'MonoidProduct.Graph.cycDist_map_of_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.cycDist_map_of_injective

/-- info: 'MonoidProduct.Graph.arc_map_of_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.arc_map_of_injective

/-- info: 'MonoidProduct.Graph.closedArc_map_of_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.closedArc_map_of_injective

/-- info: 'MonoidProduct.Graph.isConsecutive_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isConsecutive_map_iff

/-- info: 'MonoidProduct.Graph.IsCycleList.map_of_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsCycleList.map_of_injective

/-- info: 'MonoidProduct.Graph.isPlanar_of_natCard_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isPlanar_of_natCard_le_four

/-- info: 'MonoidProduct.Graph.wagner_threeConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.wagner_threeConnected

/-- info: 'MonoidProduct.Graph.wagner_hard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.wagner_hard

/-- info: 'MonoidProduct.Graph.wagner_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.wagner_iff

/-! ## Minor-closed and sparse graph classes (Section 6, `sec:graph-certificates`) -/

/-- info: 'MonoidProduct.Graph.restrictTo_adj' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.restrictTo_adj

/-- info: 'MonoidProduct.Graph.restrictTo_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.restrictTo_mono

/-- info: 'MonoidProduct.Graph.isConnectedSet_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isConnectedSet_iff

/-- info: 'MonoidProduct.Graph.isConnectedSet_singleton' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isConnectedSet_singleton

/-- info: 'MonoidProduct.Graph.isConnectedSet_pair' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isConnectedSet_pair

/-- info: 'MonoidProduct.Graph.IsConnectedSet.image' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsConnectedSet.image

/-- info: 'MonoidProduct.Graph.reachable_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.reachable_biUnion

/-- info: 'MonoidProduct.Graph.IsMinor.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsMinor.refl

/-- info: 'MonoidProduct.Graph.IsMinor.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsMinor.trans

/-- info: 'MonoidProduct.Graph.isMinor_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isMinor_of_le

/-- info: 'MonoidProduct.Graph.isMinor_induce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isMinor_induce

/-- info: 'MonoidProduct.Graph.Iso.isMinor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.Iso.isMinor

/-- info: 'MonoidProduct.Graph.isMinor_top_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isMinor_top_of_equiv

/-- info: 'MonoidProduct.Graph.contractEdge_adj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.contractEdge_adj

/-- info: 'MonoidProduct.Graph.isMinor_contractEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isMinor_contractEdge

/-- info: 'MonoidProduct.Graph.two_mul_ncard_edgeSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.two_mul_ncard_edgeSet

/-- info: 'MonoidProduct.Graph.ncard_neighborSet_induce_neighborSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_neighborSet_induce_neighborSet

/-- info: 'MonoidProduct.Graph.ncard_edgeSet_le_contractEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_edgeSet_le_contractEdge

/-- info: 'MonoidProduct.Graph.isMinor_top_succ_of_induce_neighborSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isMinor_top_succ_of_induce_neighborSet

/-- info: 'MonoidProduct.Graph.isMinor_top_two_of_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isMinor_top_two_of_adj

/-- info: 'MonoidProduct.Graph.isMinor_top_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isMinor_top_of_le

/-- info: 'MonoidProduct.Graph.ncard_edgeSet_le_of_not_isMinor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_edgeSet_le_of_not_isMinor

/-- info: 'MonoidProduct.Graph.IsMinorClosed.exists_ncard_edgeSet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsMinorClosed.exists_ncard_edgeSet_le

/-- info: 'MonoidProduct.Graph.apex_adj_none_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.apex_adj_none_some

/-- info: 'MonoidProduct.Graph.apex_adj_some_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.apex_adj_some_some

/-- info: 'MonoidProduct.Graph.apex_adj_some_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.apex_adj_some_none

/-- info: 'MonoidProduct.Graph.apex_not_adj_none_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.apex_not_adj_none_none

/-- info: 'MonoidProduct.Graph.edgeSet_apex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeSet_apex

/-- info: 'MonoidProduct.Graph.ncard_edgeSet_apex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_edgeSet_apex

/-- info: 'MonoidProduct.Graph.IsOuterplanar.ncard_edgeSet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsOuterplanar.ncard_edgeSet_le

/-- info: 'MonoidProduct.Graph.not_isOuterplanar_top_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.not_isOuterplanar_top_four

/-- info: 'MonoidProduct.Graph.apex_top_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.apex_top_three

/-- info: 'MonoidProduct.Graph.isOuterplanar_top_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isOuterplanar_top_three

/-- info: 'MonoidProduct.Graph.ncard_edgeSet_top_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_edgeSet_top_three

/-- info: 'MonoidProduct.Graph.ncard_edgeSet_le_of_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_edgeSet_le_of_decomposition

/-- info: 'MonoidProduct.Graph.TreewidthLE.ncard_edgeSet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.TreewidthLE.ncard_edgeSet_le

/-- info: 'MonoidProduct.Graph.treewidthLE_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.treewidthLE_top

/-- info: 'MonoidProduct.Graph.treewidthLE_one_path3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.treewidthLE_one_path3

/-- info: 'MonoidProduct.Graph.EmbeddingScheme.fst_traceStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.EmbeddingScheme.fst_traceStep

/--
info: 'MonoidProduct.Graph.EmbeddingScheme.connectedComponentMk_fst_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.EmbeddingScheme.connectedComponentMk_fst_trace

/-- info: 'MonoidProduct.Graph.GenusLE.eulerGenusLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.GenusLE.eulerGenusLE

/-- info: 'MonoidProduct.Graph.ncard_supp_le_two_of_rot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ncard_supp_le_two_of_rot_eq

/-- info: 'MonoidProduct.Graph.EmbeddingScheme.trace_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.EmbeddingScheme.trace_apply

/-- info: 'MonoidProduct.Graph.EmbeddingScheme.trace_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.EmbeddingScheme.trace_ne

/-- info: 'MonoidProduct.Graph.EmbeddingScheme.trace_trace_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.EmbeddingScheme.trace_trace_ne

/--
info: 'MonoidProduct.Graph.EmbeddingScheme.three_le_ncard_sameCycle_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.EmbeddingScheme.three_le_ncard_sameCycle_trace

/-- info: 'MonoidProduct.Graph.EmbeddingScheme.ncard_statesIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.EmbeddingScheme.ncard_statesIn

/-- info: 'MonoidProduct.Graph.EmbeddingScheme.mul_ncard_orbitsIn_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.EmbeddingScheme.mul_ncard_orbitsIn_le

/-- info: 'MonoidProduct.Graph.mul_ncard_edgeSet_add_le_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mul_ncard_edgeSet_add_le_add

/-- info: 'MonoidProduct.Graph.EmbeddingScheme.edges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.EmbeddingScheme.edges_le

/-- info: 'MonoidProduct.Graph.EulerGenusLE.ncard_edgeSet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.EulerGenusLE.ncard_edgeSet_le

/-- info: 'MonoidProduct.Graph.sameCycle_iff_of_semiconj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.sameCycle_iff_of_semiconj

/-- info: 'MonoidProduct.Graph.RotationSystem.trace_toScheme_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.trace_toScheme_false

/-- info: 'MonoidProduct.Graph.RotationSystem.trace_toScheme_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.trace_toScheme_true

/-- info: 'MonoidProduct.Graph.RotationSystem.snd_trace_toScheme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.snd_trace_toScheme

/-- info: 'MonoidProduct.Graph.RotationSystem.two_mul_ncard_facesIn_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.two_mul_ncard_facesIn_le

/-- info: 'MonoidProduct.Graph.IsPlanar.genusLE_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsPlanar.genusLE_zero

/-- info: 'MonoidProduct.Graph.GenusLE.ncard_edgeSet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.GenusLE.ncard_edgeSet_le

/-- info: 'MonoidProduct.Graph.fst_dartEquivOfIso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.fst_dartEquivOfIso

/-- info: 'MonoidProduct.Graph.fst_dartEquivOfIso_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.fst_dartEquivOfIso_symm

/-- info: 'MonoidProduct.Graph.dartEquivOfIso_symm_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.dartEquivOfIso_symm_symm

/-- info: 'MonoidProduct.Graph.RotationSystem.mapIso_rot_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.mapIso_rot_apply

/-- info: 'MonoidProduct.Graph.RotationSystem.mapIso_face_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.mapIso_face_apply

/-- info: 'MonoidProduct.Graph.RotationSystem.face_mapIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.face_mapIso

/-- info: 'MonoidProduct.Graph.RotationSystem.IsSpherical.mapIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.RotationSystem.IsSpherical.mapIso

/-- info: 'MonoidProduct.Graph.IsPlanar.of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.IsPlanar.of_iso

/-- info: 'MonoidProduct.Graph.isPlanar_iff_of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isPlanar_iff_of_iso

/-- info: 'MonoidProduct.Graph.strongCertificateSize_le_mul_of_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.strongCertificateSize_le_mul_of_linear

/-- info: 'MonoidProduct.Graph.classIndicator_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.classIndicator_eq_true_iff

/--
info: 'MonoidProduct.Graph.minorClosed_strongCertificateSize_le_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.minorClosed_strongCertificateSize_le_linear

/-- info: 'MonoidProduct.Graph.isMinorClosed_not_isMinor_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isMinorClosed_not_isMinor_top

/-- info: 'MonoidProduct.Graph.isProperClass_not_isMinor_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isProperClass_not_isMinor_top

/-- info: 'MonoidProduct.Graph.isOuterplanar_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isOuterplanar_eq_true_iff

/-- info: 'MonoidProduct.Graph.hasTreewidthLE_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasTreewidthLE_eq_true_iff

/-- info: 'MonoidProduct.Graph.hasEulerGenusLE_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasEulerGenusLE_eq_true_iff

/-- info: 'MonoidProduct.Graph.hasGenusLE_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasGenusLE_eq_true_iff

/-- info: 'MonoidProduct.Graph.outerplanarity_strongCertificateSize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.outerplanarity_strongCertificateSize_le

/--
info: 'MonoidProduct.Graph.outerplanarity_strongCertificateSize_le_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.outerplanarity_strongCertificateSize_le_linear

/-- info: 'MonoidProduct.Graph.treewidth_strongCertificateSize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.treewidth_strongCertificateSize_le

/--
info: 'MonoidProduct.Graph.treewidth_strongCertificateSize_le_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.treewidth_strongCertificateSize_le_linear

/-- info: 'MonoidProduct.Graph.EulerGenusLE.ncard_edgeSet_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.EulerGenusLE.ncard_edgeSet_le_mul

/--
info: 'MonoidProduct.Graph.surfaceEmbedding_strongCertificateSize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.surfaceEmbedding_strongCertificateSize_le

/-- info: 'MonoidProduct.Graph.genus_strongCertificateSize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.genus_strongCertificateSize_le

/-- info: 'MonoidProduct.Graph.genusLE_zero_top_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.genusLE_zero_top_four

/-- info: 'MonoidProduct.Graph.not_eulerGenusLE_zero_top_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.not_eulerGenusLE_zero_top_five

/-- info: 'MonoidProduct.Graph.eulerGenusLE_zero_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.eulerGenusLE_zero_bot

/-- info: 'MonoidProduct.Graph.minorClosed_query_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.minorClosed_query_le

/-- info: 'MonoidProduct.Graph.outerplanarity_query_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.outerplanarity_query_le

/-- info: 'MonoidProduct.Graph.treewidth_query_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.treewidth_query_le

/-- info: 'MonoidProduct.Graph.surfaceEmbedding_query_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.surfaceEmbedding_query_le

/-- info: 'MonoidProduct.Graph.k7_face_face_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.k7_face_face_face

/-- info: 'MonoidProduct.Graph.k7_sameCycle_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.k7_sameCycle_iff

/-- info: 'MonoidProduct.Graph.natCard_k7Face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.natCard_k7Face

/-- info: 'MonoidProduct.Graph.twiceEulerGenus_k7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.twiceEulerGenus_k7

/-- info: 'MonoidProduct.Graph.genusLE_one_top_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.genusLE_one_top_seven

/-- info: 'MonoidProduct.Graph.not_eulerGenusLE_one_top_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.not_eulerGenusLE_one_top_seven

/-! ## Edge-failure profiles (Section 6, `sec:failure-profiles`) -/

/--
info: 'MonoidProduct.Certificates.IsStrongCertificate.of_determined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.IsStrongCertificate.of_determined

/--
info: 'MonoidProduct.Certificates.HasStrongCertificateBound.of_determined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.HasStrongCertificateBound.of_determined

/--
info: 'MonoidProduct.Certificates.strongCertificateSize_le_of_determined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Certificates.strongCertificateSize_le_of_determined

/-- info: 'MonoidProduct.Graph.mem_edgeFailureProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_edgeFailureProfile

/-- info: 'MonoidProduct.Graph.edgeFailureProfile_union_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeFailureProfile_union_congr

/-- info: 'MonoidProduct.Graph.extensionEquiv_edgeFailureProfile_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.extensionEquiv_edgeFailureProfile_iff

/-- info: 'MonoidProduct.Graph.isStrongCertificate_edgeFailureProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isStrongCertificate_edgeFailureProfile

/-- info: 'MonoidProduct.Graph.forestStack_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.forestStack_subset

/-- info: 'MonoidProduct.Graph.forestStack_eq_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.forestStack_eq_biUnion

/-- info: 'MonoidProduct.Graph.isAcyclic_forestLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isAcyclic_forestLayer

/-- info: 'MonoidProduct.Graph.reachable_forestLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.reachable_forestLayer

/-- info: 'MonoidProduct.Graph.disjoint_forestLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.disjoint_forestLayer

/-- info: 'MonoidProduct.Graph.card_forestStack_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_forestStack_le

/-- info: 'MonoidProduct.Graph.exists_disjoint_forestLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_disjoint_forestLayer

/-- info: 'MonoidProduct.Graph.connectedComponents_forestStack_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.connectedComponents_forestStack_sdiff

/-- info: 'MonoidProduct.Graph.edgeFailureProfile_forestStack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeFailureProfile_forestStack

/-- info: 'MonoidProduct.Graph.isStrongCertificate_forestStack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isStrongCertificate_forestStack

/--
info: 'MonoidProduct.Graph.hasStrongCertificateBound_edgeFailureProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_edgeFailureProfile

/--
info: 'MonoidProduct.Graph.edgeFailureProfile_strongCertificateSize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeFailureProfile_strongCertificateSize_le

/--
info: 'MonoidProduct.Graph.hasStrongCertificateBound_min_edgeFailureProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_min_edgeFailureProfile

/-- info: 'MonoidProduct.Graph.edgeFailureProfile_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeFailureProfile_of_le

/--
info: 'MonoidProduct.Graph.edgeFailureProfile_strongCertificateSize_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeFailureProfile_strongCertificateSize_mono

/--
info: 'MonoidProduct.Graph.edgeFailureProfile_zero_strongCertificateSize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeFailureProfile_zero_strongCertificateSize

/-- info: 'MonoidProduct.Graph.edgeFailureProfile_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeFailureProfile_one

/-- info: 'MonoidProduct.Graph.edgeFailureProfile_one_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeFailureProfile_one_eq_iff

/--
info: 'MonoidProduct.Graph.edgeFailureProfile_one_strongCertificateSize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeFailureProfile_one_strongCertificateSize

/-- info: 'MonoidProduct.Graph.mem_bridges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_bridges

/-- info: 'MonoidProduct.Graph.isBridge_iff_not_reachable_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isBridge_iff_not_reachable_sdiff

/-- info: 'MonoidProduct.Graph.mem_bridges_iff_edgeFailureProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_bridges_iff_edgeFailureProfile

/-- info: 'MonoidProduct.Graph.mem_bridges_iff_card_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_bridges_iff_card_lt

/-- info: 'MonoidProduct.Graph.bridges_eq_of_edgeFailureProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bridges_eq_of_edgeFailureProfile

/-- info: 'MonoidProduct.Graph.bridges_strongCertificateSize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bridges_strongCertificateSize_le

/-- info: 'MonoidProduct.Graph.hasStrongCertificateBound_bridges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_bridges

/-- info: 'MonoidProduct.Graph.bridgePartitions_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bridgePartitions_eq_some_iff

/-- info: 'MonoidProduct.Graph.bridgePartitions_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bridgePartitions_eq_none_iff

/--
info: 'MonoidProduct.Graph.bridgePartitions_eq_of_edgeFailureProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.bridgePartitions_eq_of_edgeFailureProfile

/--
info: 'MonoidProduct.Graph.bridgePartitions_strongCertificateSize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.bridgePartitions_strongCertificateSize_le

/--
info: 'MonoidProduct.Graph.hasStrongCertificateBound_bridgePartitions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_bridgePartitions

/-- info: 'MonoidProduct.Graph.isEdgeConnected_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isEdgeConnected_eq_true_iff

/-- info: 'MonoidProduct.Graph.isEdgeConnected_iff_edgeFailureProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isEdgeConnected_iff_edgeFailureProfile

/--
info: 'MonoidProduct.Graph.isEdgeConnected_eq_of_edgeFailureProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.isEdgeConnected_eq_of_edgeFailureProfile

/--
info: 'MonoidProduct.Graph.edgeConnectivity_strongCertificateSize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeConnectivity_strongCertificateSize_le

/--
info: 'MonoidProduct.Graph.hasStrongCertificateBound_isEdgeConnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_isEdgeConnected

/-- info: 'MonoidProduct.Graph.qMatrix_le_mul_min_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qMatrix_le_mul_min_of_le

/-- info: 'MonoidProduct.Graph.qMatrix_le_two_pow_mul_sqrt_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qMatrix_le_two_pow_mul_sqrt_of_le

/-- info: 'MonoidProduct.Graph.edgeFailureProfile_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeFailureProfile_qList_le

/-- info: 'MonoidProduct.Graph.edgeFailureProfile_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeFailureProfile_qMatrix_le

/-- info: 'MonoidProduct.Graph.edgeFailureProfile_qMatrix_le_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeFailureProfile_qMatrix_le_min

/-- info: 'MonoidProduct.Graph.edgeFailureProfile_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeFailureProfile_qAdjEdges_le

/-- info: 'MonoidProduct.Graph.bridges_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bridges_qList_le

/-- info: 'MonoidProduct.Graph.bridges_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bridges_qMatrix_le

/-- info: 'MonoidProduct.Graph.bridges_qMatrix_le_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bridges_qMatrix_le_mul_sqrt

/-- info: 'MonoidProduct.Graph.bridges_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bridges_qAdjEdges_le

/-- info: 'MonoidProduct.Graph.bridgePartitions_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bridgePartitions_qList_le

/-- info: 'MonoidProduct.Graph.bridgePartitions_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bridgePartitions_qMatrix_le

/-- info: 'MonoidProduct.Graph.bridgePartitions_qMatrix_le_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bridgePartitions_qMatrix_le_mul_sqrt

/-- info: 'MonoidProduct.Graph.bridgePartitions_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.bridgePartitions_qAdjEdges_le

/-- info: 'MonoidProduct.Graph.edgeConnectivity_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeConnectivity_qList_le

/-- info: 'MonoidProduct.Graph.edgeConnectivity_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeConnectivity_qMatrix_le

/-- info: 'MonoidProduct.Graph.edgeConnectivity_qMatrix_le_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeConnectivity_qMatrix_le_min

/-- info: 'MonoidProduct.Graph.edgeConnectivity_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeConnectivity_qAdjEdges_le

/-- info: 'MonoidProduct.Graph.spanningForest_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.spanningForest_subset

/-- info: 'MonoidProduct.Graph.reachable_spanningForest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.reachable_spanningForest

/-- info: 'MonoidProduct.Graph.isAcyclic_spanningForest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isAcyclic_spanningForest

/-- info: 'MonoidProduct.Graph.card_spanningForest_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_spanningForest_le

/-- info: 'MonoidProduct.Graph.forestStack_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.forestStack_succ

/-- info: 'MonoidProduct.Graph.forestLayer_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.forestLayer_subset

/-- info: 'MonoidProduct.Graph.forestStack_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.forestStack_mono

/-- info: 'MonoidProduct.Graph.forestLayer_subset_forestStack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.forestLayer_subset_forestStack

/-- info: 'MonoidProduct.Graph.exists_edge_eq_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_edge_eq_mk

/-- info: 'MonoidProduct.Graph.toGraph_sdiff_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toGraph_sdiff_singleton

/-! ## Failure-profile lower bounds (Section 6, `prop:failure-profile-complexity`) -/

/-- info: 'MonoidProduct.Graph.reachable_induce_of_walk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.reachable_induce_of_walk

/-- info: 'MonoidProduct.Graph.reachable_of_induce' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.reachable_of_induce

/-- info: 'MonoidProduct.Graph.eq_of_reachable_of_forall_not_adj' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.eq_of_reachable_of_forall_not_adj

/-- info: 'MonoidProduct.Graph.mem_vertexFailureProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_vertexFailureProfile

/-- info: 'MonoidProduct.Graph.fst_notMem_of_mem_vertexFailureProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.fst_notMem_of_mem_vertexFailureProfile

/-- info: 'MonoidProduct.Graph.vertexFailureProfile_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_of_le

/-- info: 'MonoidProduct.Graph.mem_vertexFailureProfile_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_vertexFailureProfile_empty

/-- info: 'MonoidProduct.Graph.vertexFailureProfile_one_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_one_eq_iff

/-- info: 'MonoidProduct.Graph.vertexFailureProfile_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_zero

/-- info: 'MonoidProduct.Graph.two_mul_abs_mul_le_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.two_mul_abs_mul_le_weighted

/-- info: 'MonoidProduct.Graph.l2_opNorm_le_of_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.l2_opNorm_le_of_weighted

/-- info: 'MonoidProduct.Graph.nonempty_jTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.nonempty_jTuple

/-- info: 'MonoidProduct.Graph.card_insert_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_insert_erase

/-- info: 'MonoidProduct.Graph.exch_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exch_self

/-- info: 'MonoidProduct.Graph.exch_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exch_ne

/-- info: 'MonoidProduct.Graph.exch_exch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exch_exch

/-- info: 'MonoidProduct.Graph.eq_exch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.eq_exch

/-- info: 'MonoidProduct.Graph.Exch.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.Exch.symm

/-- info: 'MonoidProduct.Graph.Exch.ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.Exch.ne

/-- info: 'MonoidProduct.Graph.card_exch_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_exch_ge

/-- info: 'MonoidProduct.Graph.card_maskedExch_le_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_maskedExch_le_of_mem

/-- info: 'MonoidProduct.Graph.card_maskedExch_le_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_maskedExch_le_of_notMem

/-- info: 'MonoidProduct.Graph.johnsonΓ_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.johnsonΓ_symm

/-- info: 'MonoidProduct.Graph.johnsonΓ_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.johnsonΓ_isHermitian

/-- info: 'MonoidProduct.Graph.johnsonΓ_norm_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.johnsonΓ_norm_ge

/-- info: 'MonoidProduct.Graph.johnsonΓ_hadamard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.johnsonΓ_hadamard_le

/-- info: 'MonoidProduct.Graph.enumeration_advPMOn_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.enumeration_advPMOn_ge

/-- info: 'MonoidProduct.Graph.enumeration_qQuery_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.enumeration_qQuery_ge

/-- info: 'MonoidProduct.Graph.one_le_advPMOn_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.one_le_advPMOn_of_ne

/-- info: 'MonoidProduct.Graph.qMatrix_postcomp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qMatrix_postcomp_le

/-- info: 'MonoidProduct.Graph.qMatrix_ge_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qMatrix_ge_of_ne

/-- info: 'MonoidProduct.Graph.qMatrix_ge_of_enumeration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qMatrix_ge_of_enumeration

/-- info: 'MonoidProduct.Graph.FailureLower.position_of_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.position_of_base

/-- info: 'MonoidProduct.Graph.FailureLower.adj_aVert_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.adj_aVert_iff

/-- info: 'MonoidProduct.Graph.FailureLower.isolated_sdiff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.isolated_sdiff_iff

/-- info: 'MonoidProduct.Graph.FailureLower.isolated_induce_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.isolated_induce_iff

/--
info: 'MonoidProduct.Graph.FailureLower.edgeFailureProfile_baseGraph_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.edgeFailureProfile_baseGraph_injective

/--
info: 'MonoidProduct.Graph.FailureLower.vertexFailureProfile_baseGraph_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.vertexFailureProfile_baseGraph_injective

/--
info: 'MonoidProduct.Graph.FailureLower.mem_connectedComponents_star' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.mem_connectedComponents_star

/--
info: 'MonoidProduct.Graph.FailureLower.connectedComponents_starGraph_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.connectedComponents_starGraph_injective

/-- info: 'MonoidProduct.Graph.qMatrix_ge_clique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qMatrix_ge_clique

/-- info: 'MonoidProduct.Graph.qMatrix_ge_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qMatrix_ge_star

/-- info: 'MonoidProduct.Graph.edgeFailureProfile_qMatrix_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeFailureProfile_qMatrix_ge

/-- info: 'MonoidProduct.Graph.vertexFailureProfile_qMatrix_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_qMatrix_ge

/-- info: 'MonoidProduct.Graph.edgeFailureProfile_qMatrix_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgeFailureProfile_qMatrix_theta

/-- info: 'MonoidProduct.Graph.johnsonΓ_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.johnsonΓ_apply

/-- info: 'MonoidProduct.Graph.FailureLower.aVert_ne_bVert' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.aVert_ne_bVert

/-- info: 'MonoidProduct.Graph.FailureLower.aVert_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.aVert_injective

/-- info: 'MonoidProduct.Graph.FailureLower.bVert_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.bVert_injective

/-- info: 'MonoidProduct.Graph.FailureLower.mk_aVert_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.mk_aVert_eq_iff

/-- info: 'MonoidProduct.Graph.FailureLower.crossEdge_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.crossEdge_injective

/-- info: 'MonoidProduct.Graph.FailureLower.mem_crossEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.mem_crossEdges

/-- info: 'MonoidProduct.Graph.FailureLower.crossEdge_mem_crossEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.crossEdge_mem_crossEdges

/--
info: 'MonoidProduct.Graph.FailureLower.aVert_notMem_of_mem_bClique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.aVert_notMem_of_mem_bClique

/-- info: 'MonoidProduct.Graph.FailureLower.crossEdge_notMem_bClique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.crossEdge_notMem_bClique

/-- info: 'MonoidProduct.Graph.FailureLower.aVert_notMem_image_bVert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.aVert_notMem_image_bVert

/-- info: 'MonoidProduct.Graph.FailureLower.mem_of_reachable_of_closed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.FailureLower.mem_of_reachable_of_closed

/-! ## Vertex-failure certificates (Section 6, `sec:failure-profiles`) -/

/-- info: 'MonoidProduct.Graph.two_mul_choose_two_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.two_mul_choose_two_le_sq

/-- info: 'MonoidProduct.Graph.qMatrix_le_mul_min_of_le_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qMatrix_le_mul_min_of_le_two_mul

/-- info: 'MonoidProduct.Graph.qMatrix_le_two_pow_mul_sqrt_of_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.qMatrix_le_two_pow_mul_sqrt_of_le_four

/-- info: 'MonoidProduct.Graph.vertexFailureProfile_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_qList_le

/-- info: 'MonoidProduct.Graph.failureProfiles_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.failureProfiles_qList_le

/-- info: 'MonoidProduct.Graph.vertexFailureProfile_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_qMatrix_le

/-- info: 'MonoidProduct.Graph.vertexFailureProfile_qMatrix_le_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_qMatrix_le_min

/-- info: 'MonoidProduct.Graph.vertexFailureProfile_qMatrix_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_qMatrix_theta

/-- info: 'MonoidProduct.Graph.failureProfiles_qMatrix_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.failureProfiles_qMatrix_theta

/-- info: 'MonoidProduct.Graph.vertexFailureProfile_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_qAdjEdges_le

/-- info: 'MonoidProduct.Graph.articulationPoints_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.articulationPoints_qList_le

/-- info: 'MonoidProduct.Graph.articulationPoints_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.articulationPoints_qMatrix_le

/-- info: 'MonoidProduct.Graph.articulationPoints_qMatrix_le_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.articulationPoints_qMatrix_le_mul_sqrt

/-- info: 'MonoidProduct.Graph.articulationPoints_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.articulationPoints_qAdjEdges_le

/-- info: 'MonoidProduct.Graph.articulationPartitions_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.articulationPartitions_qList_le

/-- info: 'MonoidProduct.Graph.articulationPartitions_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.articulationPartitions_qMatrix_le

/--
info: 'MonoidProduct.Graph.articulationPartitions_qMatrix_le_mul_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.articulationPartitions_qMatrix_le_mul_sqrt

/-- info: 'MonoidProduct.Graph.articulationPartitions_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.articulationPartitions_qAdjEdges_le

/-- info: 'MonoidProduct.Graph.vertexConnectivity_qList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexConnectivity_qList_le

/-- info: 'MonoidProduct.Graph.vertexConnectivity_qMatrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexConnectivity_qMatrix_le

/-- info: 'MonoidProduct.Graph.vertexConnectivity_qMatrix_le_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexConnectivity_qMatrix_le_min

/-- info: 'MonoidProduct.Graph.vertexConnectivity_qAdjEdges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexConnectivity_qAdjEdges_le

/-- info: 'MonoidProduct.Graph.natCard_connectedComponent_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.natCard_connectedComponent_congr

/-- info: 'MonoidProduct.Graph.mem_articulationPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_articulationPoints

/-- info: 'MonoidProduct.Graph.mem_articulationPoints_iff_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_articulationPoints_iff_separates

/-- info: 'MonoidProduct.Graph.reachable_induce_ne_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.reachable_induce_ne_iff

/--
info: 'MonoidProduct.Graph.mem_articulationPoints_iff_vertexFailureProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_articulationPoints_iff_vertexFailureProfile

/--
info: 'MonoidProduct.Graph.articulationPoints_eq_of_vertexFailureProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.articulationPoints_eq_of_vertexFailureProfile

/--
info: 'MonoidProduct.Graph.vertexFailureProfile_two_strongCertificateSize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_two_strongCertificateSize_le

/--
info: 'MonoidProduct.Graph.articulationPoints_strongCertificateSize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.articulationPoints_strongCertificateSize_le

/--
info: 'MonoidProduct.Graph.hasStrongCertificateBound_articulationPoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_articulationPoints

/-- info: 'MonoidProduct.Graph.mem_deletionPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_deletionPartition

/--
info: 'MonoidProduct.Graph.deletionPartition_eq_vertexFailureProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.deletionPartition_eq_vertexFailureProfile

/-- info: 'MonoidProduct.Graph.articulationPartitions_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.articulationPartitions_eq_some_iff

/-- info: 'MonoidProduct.Graph.articulationPartitions_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.articulationPartitions_eq_none_iff

/--
info: 'MonoidProduct.Graph.articulationPartitions_eq_of_vertexFailureProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.articulationPartitions_eq_of_vertexFailureProfile

/--
info: 'MonoidProduct.Graph.articulationPartitions_strongCertificateSize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.articulationPartitions_strongCertificateSize_le

/--
info: 'MonoidProduct.Graph.hasStrongCertificateBound_articulationPartitions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_articulationPartitions

/-- info: 'MonoidProduct.Graph.isVertexConnected_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isVertexConnected_eq_true_iff

/--
info: 'MonoidProduct.Graph.isVertexConnected_iff_vertexFailureProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.isVertexConnected_iff_vertexFailureProfile

/--
info: 'MonoidProduct.Graph.isVertexConnected_eq_of_vertexFailureProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.isVertexConnected_eq_of_vertexFailureProfile

/-- info: 'MonoidProduct.Graph.isVertexConnected_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isVertexConnected_one_iff

/--
info: 'MonoidProduct.Graph.vertexConnectivity_strongCertificateSize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexConnectivity_strongCertificateSize_le

/--
info: 'MonoidProduct.Graph.hasStrongCertificateBound_isVertexConnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_isVertexConnected

/-- info: 'MonoidProduct.Graph.mem_edgesWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_edgesWithin

/-- info: 'MonoidProduct.Graph.mem_edgesWithin_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_edgesWithin_of_eq

/-- info: 'MonoidProduct.Graph.edgesWithin_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgesWithin_subset

/-- info: 'MonoidProduct.Graph.edgesWithin_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgesWithin_mono

/-- info: 'MonoidProduct.Graph.toGraph_edgesWithin_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toGraph_edgesWithin_adj

/-- info: 'MonoidProduct.Graph.edgesWithin_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgesWithin_union

/-- info: 'MonoidProduct.Graph.edgesWithin_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.edgesWithin_univ

/-- info: 'MonoidProduct.Graph.exists_reachable_induce_of_walk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_reachable_induce_of_walk

/-- info: 'MonoidProduct.Graph.reachable_induce_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.reachable_induce_iff

/-- info: 'MonoidProduct.Graph.toGraph_edgesWithin_compl_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.toGraph_edgesWithin_compl_adj

/-- info: 'MonoidProduct.Graph.eq_of_reachable_edgesWithin_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.eq_of_reachable_edgesWithin_compl

/-- info: 'MonoidProduct.Graph.reachable_induce_compl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.reachable_induce_compl_iff

/--
info: 'MonoidProduct.Graph.mem_vertexFailureProfile_iff_edgesWithin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_vertexFailureProfile_iff_edgesWithin

/-- info: 'MonoidProduct.Graph.reachable_edgesWithin_compl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.reachable_edgesWithin_compl_iff

/-- info: 'MonoidProduct.Graph.vertexFailureProfile_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_eq_iff

/-- info: 'MonoidProduct.Graph.vertexFailureProfile_union_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_union_congr

/-- info: 'MonoidProduct.Graph.extensionEquiv_vertexFailureProfile_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.extensionEquiv_vertexFailureProfile_iff

/--
info: 'MonoidProduct.Graph.isStrongCertificate_vertexFailureProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.isStrongCertificate_vertexFailureProfile

/-- info: 'MonoidProduct.Graph.not_separable_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.not_separable_of_mem

/-- info: 'MonoidProduct.Graph.Separable.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.Separable.mono

/-- info: 'MonoidProduct.Graph.blocking_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.blocking_empty

/-- info: 'MonoidProduct.Graph.greedyStep_of_separable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.greedyStep_of_separable

/-- info: 'MonoidProduct.Graph.greedyStep_of_not_separable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.greedyStep_of_not_separable

/-- info: 'MonoidProduct.Graph.subset_greedyStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.subset_greedyStep

/-- info: 'MonoidProduct.Graph.greedyStep_subset_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.greedyStep_subset_insert

/-- info: 'MonoidProduct.Graph.mem_or_not_separable_greedyStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_or_not_separable_greedyStep

/-- info: 'MonoidProduct.Graph.Blocking.greedyStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.Blocking.greedyStep

/-- info: 'MonoidProduct.Graph.foldl_greedyStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.foldl_greedyStep

/-- info: 'MonoidProduct.Graph.greedyCert_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.greedyCert_subset

/-- info: 'MonoidProduct.Graph.blocking_greedyCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.blocking_greedyCert

/-- info: 'MonoidProduct.Graph.mem_or_not_separable_greedyCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_or_not_separable_greedyCert

/-- info: 'MonoidProduct.Graph.vertexFailureProfile_greedyCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_greedyCert

/-- info: 'MonoidProduct.Graph.isStrongCertificate_greedyCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.isStrongCertificate_greedyCert

/-- info: 'MonoidProduct.Graph.card_edgesWithin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_edgesWithin_le

/-- info: 'MonoidProduct.Graph.card_edgesWithin_erase_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_edgesWithin_erase_add

/-- info: 'MonoidProduct.Graph.card_filter_mem_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_filter_mem_le

/-- info: 'MonoidProduct.Graph.ne_of_edge_eq_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.ne_of_edge_eq_mk

/-- info: 'MonoidProduct.Graph.mem_of_mem_edgesWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.mem_of_mem_edgesWithin

/-- info: 'MonoidProduct.Graph.card_edgesWithin_le_of_blocking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_edgesWithin_le_of_blocking

/-- info: 'MonoidProduct.Graph.card_le_of_blocking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_le_of_blocking

/-- info: 'MonoidProduct.Graph.card_greedyCert_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.card_greedyCert_le

/-- info: 'MonoidProduct.Graph.exists_vertexFailureCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Graph.exists_vertexFailureCertificate

/--
info: 'MonoidProduct.Graph.hasStrongCertificateBound_vertexFailureProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_vertexFailureProfile

/--
info: 'MonoidProduct.Graph.vertexFailureProfile_strongCertificateSize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_strongCertificateSize_le

/--
info: 'MonoidProduct.Graph.hasStrongCertificateBound_min_vertexFailureProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.hasStrongCertificateBound_min_vertexFailureProfile

/--
info: 'MonoidProduct.Graph.vertexFailureProfile_strongCertificateSize_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_strongCertificateSize_mono

/--
info: 'MonoidProduct.Graph.vertexFailureProfile_zero_strongCertificateSize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_zero_strongCertificateSize

/--
info: 'MonoidProduct.Graph.vertexFailureProfile_one_strongCertificateSize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MonoidProduct.Graph.vertexFailureProfile_one_strongCertificateSize

/-! ## Ordered monoid products (Section 7, `sec:beta`) -/

/-- info: 'MonoidProduct.ordered_qQuery_third_le_five_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ordered_qQuery_third_le_five_halves

/-- info: 'MonoidProduct.median_frontier_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.median_frontier_covers

/-- info: 'MonoidProduct.tree_sampling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.tree_sampling

/-- info: 'MonoidProduct.ordered_qQuery_third_le_logrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ordered_qQuery_third_le_logrank

/-! ## The sampling and rank-doubling lemmas (Section 7, `lem:beta-sampling`, `lem:beta-rank-doubling`) -/

/-- info: 'MonoidProduct.beta_sampling_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.beta_sampling_explicit

/-- info: 'MonoidProduct.beta_sampling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.beta_sampling

/-- info: 'MonoidProduct.amp_fail_le_of_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.amp_fail_le_of_weight

/-- info: 'MonoidProduct.copy_fail_le_of_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.copy_fail_le_of_weight

/-- info: 'MonoidProduct.path_sum_le_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.path_sum_le_of

/-- info: 'MonoidProduct.all_sum_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.all_sum_eq_of

/-- info: 'MonoidProduct.path_cost_le_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.path_cost_le_of

/-- info: 'MonoidProduct.dblCost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.dblCost_le

/-- info: 'MonoidProduct.isWeight_dblW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.isWeight_dblW

/-- info: 'MonoidProduct.dblFamily_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.dblFamily_spec

/-- info: 'MonoidProduct.dblFamily_fail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.dblFamily_fail_le

/-- info: 'MonoidProduct.hasDual_copyOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.hasDual_copyOut

/-- info: 'MonoidProduct.hasDual_dblFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.hasDual_dblFamily

/-- info: 'MonoidProduct.summary2_succ_succ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.summary2_succ_succ_eq

/-- info: 'MonoidProduct.summary2_succ_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.summary2_succ_zero_eq

/-- info: 'MonoidProduct.rank_doubling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.rank_doubling

/-! ## Stock and unitriangular products (Sections 8 and 9) -/

/-- info: 'MonoidProduct.GenStock.gstockProfit_qQuery_third_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.GenStock.gstockProfit_qQuery_third_le

/-- info: 'MonoidProduct.utrop_qQuery_third_le_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.utrop_qQuery_third_le_paper

/-- info: 'MonoidProduct.but_qQuery_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.but_qQuery_theta

/-- info: 'MonoidProduct.jtrivial_qQuery_le_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.jtrivial_qQuery_le_min

/-! ## The AGS bound and the Dyck obstruction (Section 10, `sec:ags`) -/

/-- info: 'MonoidProduct.orderedProd_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.orderedProd_eq_iff

/-- info: 'MonoidProduct.ags_oneHotQQuery_le_display_logb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ags_oneHotQQuery_le_display_logb

/-- info: 'MonoidProduct.dyckLB_qQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.dyckLB_qQuery

/-- info: 'MonoidProduct.breadth_dyck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.breadth_dyck

/-- info: 'MonoidProduct.envD_dyck_qQuery_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.envD_dyck_qQuery_lower

/-- info: 'MonoidProduct.dyckNL_nearLinear_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.dyckNL_nearLinear_lower

/-! ## The cube-root bound and the envelope (Section 11, `sec:ags-cuberoot-size`) -/

/-- info: 'MonoidProduct.solvRec_qQuery_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.solvRec_qQuery_le

/-- info: 'MonoidProduct.Infix.brandt_two_colour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.brandt_two_colour

/-- info: 'MonoidProduct.envD_aperiodic_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.envD_aperiodic_envelope

/-- info: 'MonoidProduct.aperiodic_envelope_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.aperiodic_envelope_linear

/-! ## Displayed forms of further statements -/

/-- info: 'MonoidProduct.idealRank_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.idealRank_mono

/-- info: 'MonoidProduct.prop_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.prop_identity

/-- info: 'MonoidProduct.fixed_monoid_trichotomy_qQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.fixed_monoid_trichotomy_qQuery

/-- info: 'MonoidProduct.fixed_semigroup_trichotomy_qQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.fixed_semigroup_trichotomy_qQuery

/-- info: 'MonoidProduct.qQuery_prodFun_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.qQuery_prodFun_of_subsingleton

/-- info: 'MonoidProduct.cappedLen_qQuery_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.cappedLen_qQuery_size

/-- info: 'MonoidProduct.hasDual_eqProd_localStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.hasDual_eqProd_localStep

/-- info: 'MonoidProduct.qQuery_eqProd_localStep_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.qQuery_eqProd_localStep_paper

/-- info: 'MonoidProduct.rtrivial_qQuery_le_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.rtrivial_qQuery_le_paper

/-- info: 'QuantumQueryComplexity.AncTree.qQuery_third_treeSearch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumQueryComplexity.AncTree.qQuery_third_treeSearch

/-- info: 'MonoidProduct.Matroid.eRank_graphicMatroid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.eRank_graphicMatroid

/-- info: 'MonoidProduct.Matroid.weightedSpanningForest_breadth_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.weightedSpanningForest_breadth_eq

/-- info: 'MonoidProduct.Matroid.ex_spanning_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Matroid.ex_spanning_forest

/-- info: 'MonoidProduct.hasDual_badInfixFor_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.hasDual_badInfixFor_paper

/-- info: 'MonoidProduct.ags_oneHotQQuery_le_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ags_oneHotQQuery_le_paper

/-- info: 'MonoidProduct.ags_qQuery_le_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ags_qQuery_le_paper

/-! ## Adaptive separators: unconditional square-root upper bounds -/

-- Generic intermediate interfaces retain their explicit hypotheses.
-- SquareRootUpperBound discharges them with the concrete separator construction.

/-- info: 'MonoidProduct.Infix.Purification.geometricKernel_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.Purification.geometricKernel_posSemidef

/-- info: 'MonoidProduct.Infix.Purification.purify_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.Purification.purify_labels

/-- info: 'MonoidProduct.Infix.Purification.exists_purified_label_vectors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.Purification.exists_purified_label_vectors

/-- info: 'MonoidProduct.Infix.Purification.exists_kernel_vectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.Purification.exists_kernel_vectors

/-- info: 'MonoidProduct.Infix.QueryGram.filteredSum_eq_one_sub_final_gram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.QueryGram.filteredSum_eq_one_sub_final_gram

/-- info: 'MonoidProduct.Infix.QueryGram.loads_eq_twice_activeMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.QueryGram.loads_eq_twice_activeMass

/-- info: 'MonoidProduct.Infix.hasDual_of_separator_grams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.hasDual_of_separator_grams

/-- info: 'MonoidProduct.Infix.inf_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.inf_split

/-- info: 'MonoidProduct.Infix.SeparatorLabel.common_valid_of_opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.SeparatorLabel.common_valid_of_opposite

/-- info: 'MonoidProduct.Infix.dominated_sqrt_distance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.dominated_sqrt_distance_le

/-- info: 'MonoidProduct.Infix.valid_progress_mass_le_conditioned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.valid_progress_mass_le_conditioned

/-- info: 'MonoidProduct.Infix.separatorScale_negative_pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.separatorScale_negative_pair_bound

/-- info: 'MonoidProduct.Infix.separatorProfile_bound_of_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.separatorProfile_bound_of_recurrence

/-- info: 'MonoidProduct.Infix.A2_qQuery_sqrt_sandwich_of_infix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.A2_qQuery_sqrt_sandwich_of_infix

/-- info: 'MonoidProduct.Infix.B2_qQuery_sqrt_sandwich_of_infix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.B2_qQuery_sqrt_sandwich_of_infix

/-! ### Native primitives, recursive construction, and unconditional endpoints -/

/-- info: 'MonoidProduct.Infix.CappedQuery.preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.CappedQuery.preparation

/-- info: 'MonoidProduct.Infix.CappedQueryStopped.Preparation.firstOf_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.CappedQueryStopped.Preparation.firstOf_cost

/-- info: 'MonoidProduct.Infix.CappedQueryStopped.Preparation.bind_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.CappedQueryStopped.Preparation.bind_cost

/-- info: 'MonoidProduct.Infix.CappedQueryStopped.Preparation.gram_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.CappedQueryStopped.Preparation.gram_data

/-- info: 'MonoidProduct.Infix.VerifiedSearch.verified_search_guarantees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.VerifiedSearch.verified_search_guarantees

/-- info: 'MonoidProduct.Infix.VerifiedSearch.Indexed.indexedSearch_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.VerifiedSearch.Indexed.indexedSearch_cap

/-- info: 'MonoidProduct.Infix.SuccessorSearch.minimum_guarantees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.SuccessorSearch.minimum_guarantees

/-- info: 'MonoidProduct.Infix.SuccessorWindows.successor_cost_of_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.SuccessorWindows.successor_cost_of_exists

/-- info: 'MonoidProduct.Infix.SuccessorWindows.successor_reward_of_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.SuccessorWindows.successor_reward_of_exists

/-- info: 'MonoidProduct.Infix.lowInv_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.lowInv_scan

/-- info: 'MonoidProduct.Infix.hasDual_labelValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.hasDual_labelValid

/-- info: 'MonoidProduct.Infix.SeparatorRanks.central_successor_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.SeparatorRanks.central_successor_progress

/-- info: 'MonoidProduct.Infix.MarkedEnumeration.collect_empty_failure_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.MarkedEnumeration.collect_empty_failure_le

/-- info: 'MonoidProduct.Infix.splitFamily_constraint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.splitFamily_constraint

/-- info: 'MonoidProduct.Infix.splitFamily_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.splitFamily_profile

/-- info: 'MonoidProduct.Infix.hasDual_inf_sqrt_of_separatorData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.hasDual_inf_sqrt_of_separatorData

/-- info: 'MonoidProduct.Infix.separatorData_of_preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.separatorData_of_preparation

/-- info: 'MonoidProduct.Infix.ConcreteSeparator.procedure_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.ConcreteSeparator.procedure_budget

/-- info: 'MonoidProduct.Infix.ConcreteSeparatorProgress.procedure_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.ConcreteSeparatorProgress.procedure_progress

/-- info: 'MonoidProduct.Infix.ConcreteSeparatorProgress.procedure_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.ConcreteSeparatorProgress.procedure_success

/-- info: 'MonoidProduct.Infix.concrete_separator_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.concrete_separator_bounds

/-- info: 'MonoidProduct.Infix.hasDual_inf_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.hasDual_inf_sqrt

/-- info: 'MonoidProduct.Infix.A2_qQuery_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.A2_qQuery_sqrt

/-- info: 'MonoidProduct.Infix.B2_qQuery_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.B2_qQuery_sqrt

/-- info: 'MonoidProduct.Infix.A2_qQuery_sqrt_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.A2_qQuery_sqrt_sandwich

/-- info: 'MonoidProduct.Infix.B2_qQuery_sqrt_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.B2_qQuery_sqrt_sandwich

/-- info: 'MonoidProduct.Infix.A2_qQuery_isBigO_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.A2_qQuery_isBigO_sqrt

/-- info: 'MonoidProduct.Infix.B2_qQuery_isBigO_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Infix.B2_qQuery_isBigO_sqrt


/-! ## Colored-inversion stock proof: checked components -/

/-- info: 'MonoidProduct.ColoredInversion.guarded_erasure_cip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.guarded_erasure_cip

/-- info: 'MonoidProduct.ColoredInversion.subword_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.subword_potential

/-- info: 'MonoidProduct.ColoredInversion.child_potential_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.child_potential_le

/-- info: 'MonoidProduct.ColoredInversion.guarded_child_potential_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.guarded_child_potential_loss

/-- info: 'MonoidProduct.ColoredInversion.canonical_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.canonical_outcome

/-- info: 'MonoidProduct.ColoredInversion.average_band_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.average_band_size

/-- info: 'MonoidProduct.ColoredInversion.StochasticWeights.reciprocal_weight_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.StochasticWeights.reciprocal_weight_bound

/-- info: 'MonoidProduct.ColoredInversion.StochasticWeights.deterministic_weight_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.StochasticWeights.deterministic_weight_bound

/-- info: 'MonoidProduct.ColoredInversion.ContinuationBudget.small_erasure_saving' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.ContinuationBudget.small_erasure_saving

/-- info: 'MonoidProduct.ColoredInversion.ContinuationBudget.large_erasure_saving' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.ContinuationBudget.large_erasure_saving

/-- info: 'MonoidProduct.ColoredInversion.RadiusSchedule.sum_sqrt_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.RadiusSchedule.sum_sqrt_point

/-- info: 'MonoidProduct.Stock.PreparationOutput.hasDual_of_valid_preparation_arbitrary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.PreparationOutput.hasDual_of_valid_preparation_arbitrary

/-- info: 'MonoidProduct.Stock.ThresholdReduction.threshold_hasDual_of_finite_cip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.ThresholdReduction.threshold_hasDual_of_finite_cip

/-- info: 'MonoidProduct.Stock.Optimization.maximumWithIndex_queryCounts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Optimization.maximumWithIndex_queryCounts

/-- info: 'MonoidProduct.Stock.Chan.expected_recordCalls_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Chan.expected_recordCalls_le

/-- info: 'MonoidProduct.Stock.Chan.branchingHarmonic_256_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Chan.branchingHarmonic_256_lt

/-- info: 'MonoidProduct.Stock.Chan.Machine.run_cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Chan.Machine.run_cost_le

/-- info: 'MonoidProduct.Stock.Chan.Reference.honest_capped_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Chan.Reference.honest_capped_success

/-- info: 'MonoidProduct.ColoredInversion.hasDual_CIP_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.hasDual_CIP_sqrt

/-- info: 'MonoidProduct.ColoredInversion.coloredFamily_profile_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.coloredFamily_profile_exists

/-- info: 'MonoidProduct.ColoredInversion.coloredSeparatorData_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.coloredSeparatorData_exists

/-- info: 'MonoidProduct.ColoredInversion.augmentedPreparation_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.augmentedPreparation_cost

/-- info: 'MonoidProduct.ColoredInversion.hasDual_primaryValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.hasDual_primaryValid

/-- info: 'MonoidProduct.ColoredInversion.erasureSamples_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.erasureSamples_mean

/-- info: 'MonoidProduct.ColoredInversion.erasureSamples_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.erasureSamples_second_moment

/-- info: 'MonoidProduct.ColoredInversion.weightedErasureFamily_expected_load' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.weightedErasureFamily_expected_load

/-- info: 'MonoidProduct.ColoredInversion.CIP_queryCounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.CIP_queryCounts

/-- info: 'MonoidProduct.ColoredInversion.CIP_qQuery_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.CIP_qQuery_sqrt

/-- info: 'MonoidProduct.ColoredInversion.CIP_qQuery_isBigO_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.CIP_qQuery_isBigO_sqrt

/-- info: 'MonoidProduct.Stock.Optimization.exactStock_queryCounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Optimization.exactStock_queryCounts

/-- info: 'MonoidProduct.Stock.Optimization.exactStock_qQuery_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Optimization.exactStock_qQuery_le

/-- info: 'MonoidProduct.Stock.Optimization.exactStockOutput_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Optimization.exactStockOutput_attained

/-- info: 'MonoidProduct.Stock.Optimization.gain_le_exactStockOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Optimization.gain_le_exactStockOutput

/-- info: 'MonoidProduct.Stock.Optimization.finiteCIPBound_coloredSqrtConstant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Optimization.finiteCIPBound_coloredSqrtConstant

/-- info: 'MonoidProduct.Stock.Optimization.canonicalStock_hasDual_of_cip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Optimization.canonicalStock_hasDual_of_cip

/-- info: 'MonoidProduct.Stock.Optimization.optionalStock_queryCounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Optimization.optionalStock_queryCounts

/-- info: 'MonoidProduct.Stock.Optimization.optionalStock_qQuery_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Optimization.optionalStock_qQuery_le

/-- info: 'MonoidProduct.Stock.Optimization.optionalStockOutput_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Optimization.optionalStockOutput_gain

/-- info: 'MonoidProduct.Stock.Optimization.optionalStockOutput_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Optimization.optionalStockOutput_optimal

/-- info: 'MonoidProduct.Stock.Optimization.optionalStockOutput_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Optimization.optionalStockOutput_some

/-- info: 'MonoidProduct.Stock.Optimization.exactStock_qQuery_isBigO_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Optimization.exactStock_qQuery_isBigO_sqrt

/-- info: 'MonoidProduct.Stock.Optimization.optionalStock_qQuery_isBigO_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Stock.Optimization.optionalStock_qQuery_isBigO_sqrt

/-- info: 'MonoidProduct.ColoredInversion.extremumRecord_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.extremumRecord_hasDual

/-- info: 'MonoidProduct.ColoredInversion.witness_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.witness_split

/-- info: 'MonoidProduct.ColoredInversion.witnessOutput_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.witnessOutput_valid

/-- info: 'MonoidProduct.ColoredInversion.witnessOutput_some_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.witnessOutput_some_sound

/-- info: 'MonoidProduct.ColoredInversion.witnessOutput_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.witnessOutput_none_iff

/-- info: 'MonoidProduct.ColoredInversion.witnessDescriptor_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.witnessDescriptor_hasDual

/-- info: 'MonoidProduct.ColoredInversion.witnessTranscript_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.witnessTranscript_hasDual

/-- info: 'MonoidProduct.ColoredInversion.witnessCanonical_some_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.witnessCanonical_some_sound

/-- info: 'MonoidProduct.ColoredInversion.witnessCanonical_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.witnessCanonical_none_iff

/-- info: 'MonoidProduct.ColoredInversion.witnessCanonical_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.witnessCanonical_hasDual

/-- info: 'MonoidProduct.ColoredInversion.exists_verifiedWitnessAlgorithm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.exists_verifiedWitnessAlgorithm

/-- info: 'MonoidProduct.ColoredInversion.witnessPreparation_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.witnessPreparation_cost

/-- info: 'MonoidProduct.ColoredInversion.witnessPreparation_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.witnessPreparation_correct

/-- info: 'MonoidProduct.ColoredInversion.witnessPreparation_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.witnessPreparation_verified

/-- info: 'MonoidProduct.ColoredInversion.witnessPreparation_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.witnessPreparation_negative

/-- info: 'MonoidProduct.ColoredInversion.witness_queryCounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.witness_queryCounts

/-- info: 'MonoidProduct.ColoredInversion.witness_qQuery_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.witness_qQuery_le

/-- info: 'MonoidProduct.ColoredInversion.exists_oneSidedWitnessAlgorithm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.ColoredInversion.exists_oneSidedWitnessAlgorithm


/-! ## Unconditional M₂ square-root product bound -/

/-- info: 'MonoidProduct.M2.exists_inputwiseBooleanGram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.exists_inputwiseBooleanGram

/-- info: 'MonoidProduct.M2.boundaryPredicate_physical_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.boundaryPredicate_physical_reset

/-- info: 'MonoidProduct.M2.boundarySplitFamily_constraint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.boundarySplitFamily_constraint

/-- info: 'MonoidProduct.M2.exists_volumeSensitiveFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.exists_volumeSensitiveFamily

/-- info: 'MonoidProduct.M2.exists_stratifiedDetectorFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.exists_stratifiedDetectorFamily

/-- info: 'MonoidProduct.M2.eligibleFinder_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.eligibleFinder_correct

/-- info: 'MonoidProduct.M2.eligibleFinderSpec_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.eligibleFinderSpec_valid

/-- info: 'MonoidProduct.M2.eligibleFinder_work_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.eligibleFinder_work_bound

/-- info: 'MonoidProduct.M2.stratifiedEligibleFinder_work_sqrt_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.stratifiedEligibleFinder_work_sqrt_div

/-- info: 'MonoidProduct.M2.stratifiedScalePreparation_cost_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.stratifiedScalePreparation_cost_envelope

/-- info: 'MonoidProduct.M2.stratifiedScalePreparation_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.stratifiedScalePreparation_good

/-- info: 'MonoidProduct.M2.stratifiedIsolationFinder_central_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.stratifiedIsolationFinder_central_constant

/-- info: 'MonoidProduct.M2.rootResetPreparation_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.rootResetPreparation_good

/-- info: 'MonoidProduct.M2.rootResetPreparation_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.rootResetPreparation_valid

/-- info: 'MonoidProduct.M2.exists_resetOutputValidityGram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.exists_resetOutputValidityGram

/-- info: 'MonoidProduct.M2.rootResetPreparation_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.rootResetPreparation_budget

/-- info: 'MonoidProduct.M2.exists_rootResetPreparation_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.exists_rootResetPreparation_budget

/-- info: 'MonoidProduct.M2.exists_rootSeparatorGramData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.exists_rootSeparatorGramData

/-- info: 'MonoidProduct.M2.exists_hasDual_boundary_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.exists_hasDual_boundary_sqrt

/-- info: 'MonoidProduct.M2.exists_hasDual_lazyZero_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.exists_hasDual_lazyZero_sqrt

/-- info: 'MonoidProduct.M2.hasDual_lazyZero_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.hasDual_lazyZero_sqrt

/-- info: 'MonoidProduct.M2.product_hasDual_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.product_hasDual_sqrt

/-- info: 'MonoidProduct.M2.product_queryCounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.product_queryCounts

/-- info: 'MonoidProduct.M2.product_qQuery_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.product_qQuery_sqrt

/-- info: 'MonoidProduct.M2.product_qQuery_isBigO_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M2.product_qQuery_isBigO_sqrt

/-- info: 'MonoidProduct.FixedHeight.code_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.code_product

/-- info: 'MonoidProduct.FixedHeight.zeroProfile_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.zeroProfile_injective

/-- info: 'MonoidProduct.FixedHeight.event_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.event_order

/-- info: 'MonoidProduct.FixedHeight.isEvent_restrict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.isEvent_restrict_iff

/-- info: 'MonoidProduct.FixedHeight.crossingStarts_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.crossingStarts_card_le

/-- info: 'MonoidProduct.FixedHeight.eventVolume_le_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.eventVolume_le_length

/-- info: 'MonoidProduct.FixedHeight.lowerEventVolume_children_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.lowerEventVolume_children_le

/-- info: 'MonoidProduct.FixedHeight.opposite_event_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.opposite_event_split

/-- info: 'MonoidProduct.FixedHeight.last_event_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.last_event_end

/-- info: 'MonoidProduct.FixedHeight.CarrierBase.exists_closedVolumeSensitivePhysicalFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierBase.exists_closedVolumeSensitivePhysicalFamily

/-- info: 'MonoidProduct.FixedHeight.CarrierBase.exists_concreteEligiblePromiseCircuits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierBase.exists_concreteEligiblePromiseCircuits

/-- info: 'MonoidProduct.FixedHeight.CarrierBase.exists_concreteEligibleDyadicSystems' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierBase.exists_concreteEligibleDyadicSystems

/-- info: 'MonoidProduct.FixedHeight.CarrierBase.exists_eventOnePromiseCircuits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierBase.exists_eventOnePromiseCircuits

/-- info: 'MonoidProduct.FixedHeight.physicalProduct_two_zero_iff_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.physicalProduct_two_zero_iff_event

/-- info: 'MonoidProduct.FixedHeight.isEvent_two_iff_minimalZeroHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.isEvent_two_iff_minimalZeroHull

/-- info: 'MonoidProduct.FixedHeight.event_two_product_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.event_two_product_singleton

/-- info: 'MonoidProduct.FixedHeight.physicalProduct_three_of_no_event_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.physicalProduct_three_of_no_event_two

/-- info: 'MonoidProduct.FixedHeight.purify_labels_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.purify_labels_pointwise

/-- info: 'MonoidProduct.FixedHeight.purified_good_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.purified_good_mass

/-- info: 'MonoidProduct.FixedHeight.countProfile_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.countProfile_close

/-- info: 'MonoidProduct.FixedHeight.multiplicityContinuation_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.multiplicityContinuation_good

/-- info: 'MonoidProduct.FixedHeight.volumeMixture_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.volumeMixture_cost

/-- info: 'MonoidProduct.FixedHeight.budget_average_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.budget_average_cost

/-- info: 'MonoidProduct.M3.hasDual_lazyZero_sqrt_of_separatorData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M3.hasDual_lazyZero_sqrt_of_separatorData

/-- info: 'MonoidProduct.M3.product_qQuery_isBigO_sqrt_of_lazyZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M3.product_qQuery_isBigO_sqrt_of_lazyZero

/-- info: 'MonoidProduct.FixedHeight.CarrierThinning.density_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierThinning.density_thin

/-- info: 'MonoidProduct.FixedHeight.CarrierThinning.eventCount_average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierThinning.eventCount_average

/-- info: 'MonoidProduct.FixedHeight.CarrierThinning.lowerEventVolume_average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierThinning.lowerEventVolume_average

/-- info: 'MonoidProduct.FixedHeight.CarrierThinning.event_central_low_volume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierThinning.event_central_low_volume

/-- info: 'MonoidProduct.FixedHeight.CarrierDetectorStage.boundedScalePreparation_cost_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierDetectorStage.boundedScalePreparation_cost_log

/-- info: 'MonoidProduct.FixedHeight.CarrierDetectorStage.boundedScalePreparation_good_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierDetectorStage.boundedScalePreparation_good_nonzero

/-- info: 'MonoidProduct.FixedHeight.CarrierDetectorStage.boundedScalePreparation_first_no_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierDetectorStage.boundedScalePreparation_first_no_log

/-- info: 'MonoidProduct.FixedHeight.CarrierDetectorStage.boundedScalePreparation_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierDetectorStage.boundedScalePreparation_empty

/-- info: 'MonoidProduct.FixedHeight.CarrierBase.cappedFinder_valid_pair_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierBase.cappedFinder_valid_pair_mass

/-- info: 'MonoidProduct.FixedHeight.CarrierBase.cappedFinder_negative_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierBase.cappedFinder_negative_none

/-- info: 'MonoidProduct.FixedHeight.CarrierBase.cappedFinder_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierBase.cappedFinder_cost

/-- info: 'MonoidProduct.FixedHeight.CarrierBase.cappedFinder_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierBase.cappedFinder_output

/-- info: 'MonoidProduct.FixedHeight.CarrierBase.cappedFinder_pair_hasDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierBase.cappedFinder_pair_hasDual

/-- info: 'MonoidProduct.FixedHeight.CarrierBase.cappedFinder_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierBase.cappedFinder_work

/-- info: 'MonoidProduct.FixedHeight.CarrierBase.cappedFinderSpec_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierBase.cappedFinderSpec_first

/-- info: 'MonoidProduct.FixedHeight.eventOneSearch_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.eventOneSearch_correct

/-- info: 'MonoidProduct.FixedHeight.eventOneSearch_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.eventOneSearch_cost

/-- info: 'MonoidProduct.FixedHeight.eventOneSearchSpec_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.eventOneSearchSpec_pair

/-- info: 'MonoidProduct.FixedHeight.eventOneSearchSpec_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.eventOneSearchSpec_zero

/-- info: 'MonoidProduct.FixedHeight.consecutive_event_in_cappedWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.consecutive_event_in_cappedWindow

/-- info: 'MonoidProduct.FixedHeight.last_event_cappedWindow_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.last_event_cappedWindow_full

/-- info: 'MonoidProduct.FixedHeight.eventTwoPairValid_queryCounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.eventTwoPairValid_queryCounts

/-- info: 'MonoidProduct.FixedHeight.eventTwoEndValid_queryCounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.eventTwoEndValid_queryCounts

/-- info: 'MonoidProduct.FixedHeight.eventHullLabel_outputValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.eventHullLabel_outputValid

/-- info: 'MonoidProduct.FixedHeight.lift_split_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.lift_split_geometry

/-- info: 'MonoidProduct.FixedHeight.lift_end_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.lift_end_geometry

/-- info: 'MonoidProduct.FixedHeight.exists_eligibleLiftProfileFamily_of_rawData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_eligibleLiftProfileFamily_of_rawData

/-- info: 'MonoidProduct.FixedHeight.exists_eligibleLiftVolumeMultiplicityFamily_of_prepData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_eligibleLiftVolumeMultiplicityFamily_of_prepData

/-- info: 'MonoidProduct.FixedHeight.EligibleLiftParameters.ofBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleLiftParameters.ofBudget

/-- info: 'MonoidProduct.FixedHeight.exists_liftTargetCircuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_liftTargetCircuit

/-- info: 'MonoidProduct.FixedHeight.preparationCharge_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.preparationCharge_bind

/-- info: 'MonoidProduct.FixedHeight.EligibleLiftRawData.ofPreparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleLiftRawData.ofPreparation

/-- info: 'MonoidProduct.FixedHeight.volume_good_funds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.volume_good_funds

/-- info: 'MonoidProduct.FixedHeight.dense_good_funds_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.dense_good_funds_root

/-- info: 'MonoidProduct.FixedHeight.eventOneSuccessor_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.eventOneSuccessor_correct

/-- info: 'MonoidProduct.FixedHeight.eventOneSuccessorSpec_valid_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.eventOneSuccessorSpec_valid_original

/-- info: 'MonoidProduct.FixedHeight.eventOneSuccessor_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.eventOneSuccessor_charge

/-- info: 'MonoidProduct.FixedHeight.exists_liftOneNonemptyValidityGram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_liftOneNonemptyValidityGram

/-- info: 'MonoidProduct.FixedHeight.exists_emptyOneValidityGram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_emptyOneValidityGram

/-- info: 'MonoidProduct.FixedHeight.exists_emptyOneVerifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_emptyOneVerifier

/-- info: 'MonoidProduct.FixedHeight.boundedScalePreparation_falseEmpty_charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.boundedScalePreparation_falseEmpty_charge

/-- info: 'MonoidProduct.FixedHeight.EligibleOneIsolation.preparation_central_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneIsolation.preparation_central_constant

/-- info: 'MonoidProduct.FixedHeight.EligibleOneIsolation.pivotSampler_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneIsolation.pivotSampler_good

/-- info: 'MonoidProduct.FixedHeight.EligibleOneIsolation.pivotSampler_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneIsolation.pivotSampler_cost

/-- info: 'MonoidProduct.FixedHeight.EligibleOneIsolation.sampler_progress_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneIsolation.sampler_progress_probability

/-- info: 'MonoidProduct.FixedHeight.EligibleOneIsolation.exists_finalValidityGrams' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneIsolation.exists_finalValidityGrams

/-- info: 'MonoidProduct.FixedHeight.EligibleOneIsolation.sampler_charge_positive_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneIsolation.sampler_charge_positive_log

/-- info: 'MonoidProduct.FixedHeight.EligibleOneIsolation.sampler_empty_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneIsolation.sampler_empty_probability

/-- info: 'MonoidProduct.FixedHeight.EligibleOneIsolation.prepEventMass_good_source_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneIsolation.prepEventMass_good_source_zero

/-- info: 'MonoidProduct.FixedHeight.EligibleOneIsolation.sampler_charge_with_original_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneIsolation.sampler_charge_with_original_empty

/-- info: 'MonoidProduct.FixedHeight.EligibleOneIsolation.sampler_progress_probability_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneIsolation.sampler_progress_probability_zero

/-- info: 'MonoidProduct.FixedHeight.EligibleOneDenseFallback.eventCount_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneDenseFallback.eventCount_mask

/-- info: 'MonoidProduct.FixedHeight.EligibleOneDenseFallback.lowerEventVolume_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneDenseFallback.lowerEventVolume_mask

/-- info: 'MonoidProduct.FixedHeight.EligibleOneDenseFallback.progress_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneDenseFallback.progress_original

/-- info: 'MonoidProduct.FixedHeight.EligibleOneDenseFallback.sampler_progress_probability_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneDenseFallback.sampler_progress_probability_all

/-- info: 'MonoidProduct.FixedHeight.EligibleOneDenseFallback.sampler_weighted_charge_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneDenseFallback.sampler_weighted_charge_positive

/-- info: 'MonoidProduct.FixedHeight.volumeBudgetDepth_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.volumeBudgetDepth_covers

/-- info: 'MonoidProduct.FixedHeight.volumeBudgetDepth_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.volumeBudgetDepth_log

/-- info: 'MonoidProduct.FixedHeight.adequate_volume_budget_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.adequate_volume_budget_weight

/-- info: 'MonoidProduct.FixedHeight.volumeScale_dyadic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.volumeScale_dyadic_le

/-- info: 'MonoidProduct.FixedHeight.EligibleOneIsolation.volumeSampler_progress_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneIsolation.volumeSampler_progress_probability

/-- info: 'MonoidProduct.FixedHeight.EligibleOneIsolation.volumeSampler_charge_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneIsolation.volumeSampler_charge_positive

/-- info: 'MonoidProduct.FixedHeight.EligibleOneIsolation.augmentedSampler_progress_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneIsolation.augmentedSampler_progress_bounds

/-- info: 'MonoidProduct.FixedHeight.EligibleOneIsolation.augmentedSampler_charge_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneIsolation.augmentedSampler_charge_positive

/-- info: 'MonoidProduct.FixedHeight.EligibleOneIsolation.augmentedSampler_funded_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneIsolation.augmentedSampler_funded_positive

/-- info: 'MonoidProduct.FixedHeight.EligibleLiftRawData.emptyCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleLiftRawData.emptyCarrier

/-- info: 'MonoidProduct.FixedHeight.EligibleOneIsolation.augmentedSampler_funded_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleOneIsolation.augmentedSampler_funded_zero

/-- info: 'MonoidProduct.FixedHeight.exists_eligibleTwoRawData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_eligibleTwoRawData

/-- info: 'MonoidProduct.FixedHeight.exists_eligibleTwoFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_eligibleTwoFamily

/-- info: 'MonoidProduct.FixedHeight.exists_eligibleTwoNativeFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_eligibleTwoNativeFamily

/-- info: 'MonoidProduct.FixedHeight.eligibleTwoNativeFamily_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.eligibleTwoNativeFamily_exponent

/-- info: 'MonoidProduct.FixedHeight.CarrierBase.rightmostFinder_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierBase.rightmostFinder_correct

/-- info: 'MonoidProduct.FixedHeight.CarrierBase.rightmostFinder_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierBase.rightmostFinder_cost

/-- info: 'MonoidProduct.FixedHeight.CarrierBase.rightmostFinderSpec_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierBase.rightmostFinderSpec_zero_iff

/-- info: 'MonoidProduct.FixedHeight.CarrierBase.rightmostFinderSpec_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.CarrierBase.rightmostFinderSpec_last

/-- info: 'MonoidProduct.FixedHeight.exists_concreteEligibleTwoDyadicSystems' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_concreteEligibleTwoDyadicSystems

/-- info: 'MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.preparation_cost_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.preparation_cost_uniform

/-- info: 'MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.preparation_no_envelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.preparation_no_envelope

/-- info: 'MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.first_stage_no' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.first_stage_no

/-- info: 'MonoidProduct.FixedHeight.twoScale_log_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.twoScale_log_sum_le

/-- info: 'MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.boundedScalePreparation_cost_envelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.boundedScalePreparation_cost_envelope

/-- info: 'MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.boundedScalePreparation_good_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.boundedScalePreparation_good_nonzero

/-- info: 'MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.boundedScalePreparation_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.boundedScalePreparation_empty

/-- info: 'MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.denseScalePreparation_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.denseScalePreparation_cost

/-- info: 'MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.denseScalePreparation_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.denseScalePreparation_good

/-- info: 'MonoidProduct.FixedHeight.EligibleTwoFinder.physicalFinder_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleTwoFinder.physicalFinder_correct

/-- info: 'MonoidProduct.FixedHeight.EligibleTwoFinder.physicalFinder_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleTwoFinder.physicalFinder_cost

/-- info: 'MonoidProduct.FixedHeight.EligibleTwoFinder.physicalFinderSpec_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleTwoFinder.physicalFinderSpec_none_iff

/-- info: 'MonoidProduct.FixedHeight.EligibleTwoFinder.physicalFinderSpec_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleTwoFinder.physicalFinderSpec_first

/-- info: 'MonoidProduct.FixedHeight.EligibleTwoFinder.physicalFinder_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleTwoFinder.physicalFinder_span

/-- info: 'MonoidProduct.FixedHeight.exists_m3SeparatorGramData_of_preparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_m3SeparatorGramData_of_preparation

/-- info: 'MonoidProduct.FixedHeight.m3FinalHulls_dense_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalHulls_dense_charge

/-- info: 'MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.scale_stop_log_weight_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.EligibleTwoPhysicalStage.scale_stop_log_weight_sum

/-- info: 'MonoidProduct.M3.exists_nativeProduct_sqrt_of_separatorData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M3.exists_nativeProduct_sqrt_of_separatorData

/-- info: 'MonoidProduct.FixedHeight.m3RootPreparation_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3RootPreparation_charge

/-- info: 'MonoidProduct.FixedHeight.m3RootPreparation_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3RootPreparation_good

/-- info: 'MonoidProduct.FixedHeight.m3RootPreparation_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3RootPreparation_valid

/-- info: 'MonoidProduct.M3.product_hasDual_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M3.product_hasDual_sqrt

/-- info: 'MonoidProduct.M3.product_qQuery_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.M3.product_qQuery_sqrt

/-- info: 'MonoidProduct.FixedHeight.m3FinalValidity_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalValidity_hasDual

/-- info: 'MonoidProduct.FixedHeight.m3FinalValidity_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalValidity_sound

/-- info: 'MonoidProduct.FixedHeight.exists_m3FinalValidityGrams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_m3FinalValidityGrams

/-- info: 'MonoidProduct.FixedHeight.m3FinalSamplerHistory_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalSamplerHistory_prob

/-- info: 'MonoidProduct.FixedHeight.m3FinalSampler_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalSampler_prob

/-- info: 'MonoidProduct.FixedHeight.m3FinalSampler_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalSampler_cost

/-- info: 'MonoidProduct.FixedHeight.m3FinalSampler_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalSampler_charge

/-- info: 'MonoidProduct.FixedHeight.m3FinalSampler_terminal_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalSampler_terminal_prob

/-- info: 'MonoidProduct.FixedHeight.m3FinalTerminal_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalTerminal_correct

/-- info: 'MonoidProduct.FixedHeight.m3FinalTerminal_good_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalTerminal_good_mass

/-- info: 'MonoidProduct.FixedHeight.m3FinalSampler_good_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalSampler_good_mass

/-- info: 'MonoidProduct.FixedHeight.m3FinalSampledHullHistory_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalSampledHullHistory_event

/-- info: 'MonoidProduct.FixedHeight.m3FinalSampledHulls_isolation_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalSampledHulls_isolation_probability

/-- info: 'MonoidProduct.FixedHeight.m3FinalSampledHulls_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalSampledHulls_span

/-- info: 'MonoidProduct.FixedHeight.m3FinalSampledHulls_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalSampledHulls_cost

/-- info: 'MonoidProduct.FixedHeight.m3FinalSampledHulls_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalSampledHulls_charge

/-- info: 'MonoidProduct.FixedHeight.m3FinalHull_child_rank_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalHull_child_rank_bounds

/-- info: 'MonoidProduct.FixedHeight.m3FinalHull_central_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalHull_central_good

/-- info: 'MonoidProduct.FixedHeight.m3FinalSampledHulls_central_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalSampledHulls_central_constant

/-- info: 'MonoidProduct.FixedHeight.m3FinalHullParameters_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalHullParameters_density

/-- info: 'MonoidProduct.FixedHeight.m3FinalFinish_good_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalFinish_good_scale

/-- info: 'MonoidProduct.FixedHeight.m3FinalConcreteSampler_good_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalConcreteSampler_good_positive

/-- info: 'MonoidProduct.FixedHeight.m3FinalConcreteSampler_good_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.m3FinalConcreteSampler_good_zero

/-! ## Uniform cubic-exponential height bound for full partial translations -/


/-- info: 'MonoidProduct.FixedHeight.exists_heightData_exp_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_heightData_exp_cubic

/-- info: 'MonoidProduct.FixedHeight.exists_nativeProduct_exp_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_nativeProduct_exp_cubic

/-- info: 'MonoidProduct.FixedHeight.exists_nativeProduct_exp_cubic_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_nativeProduct_exp_cubic_positive

/-- info: 'MonoidProduct.FixedHeight.product_qQuery_exp_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.product_qQuery_exp_cubic

/-- info: 'MonoidProduct.FixedHeight.product_qQuery_isBigO_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.product_qQuery_isBigO_sqrt

/-- info: 'MonoidProduct.FixedHeight.exists_heightData_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_heightData_all

/-- info: 'MonoidProduct.FixedHeight.HeightData.nextEligible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.HeightData.nextEligible

/-- info: 'MonoidProduct.FixedHeight.HeightData.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.HeightData.step

/-- info: 'MonoidProduct.FixedHeight.exists_heightStepCoefficient_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_heightStepCoefficient_bound

/-- info: 'MonoidProduct.FixedHeight.heightStepCoefficient_actual_dyadic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.heightStepCoefficient_actual_dyadic

/-- info: 'MonoidProduct.FixedHeight.heightRawCoefficient_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.heightRawCoefficient_dyadic

/-- info: 'MonoidProduct.FixedHeight.GeneralAugmented.RawInputs.exists_rawData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralAugmented.RawInputs.exists_rawData

/-- info: 'MonoidProduct.FixedHeight.GeneralAugmented.RawInputs.funding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralAugmented.RawInputs.funding

/-- info: 'MonoidProduct.FixedHeight.GeneralAugmented.RawInputs.nonempty_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralAugmented.RawInputs.nonempty_work

/-- info: 'MonoidProduct.FixedHeight.GeneralAugmented.RawInputs.empty_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralAugmented.RawInputs.empty_positive

/-- info: 'MonoidProduct.FixedHeight.GeneralAugmented.RawInputs.empty_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralAugmented.RawInputs.empty_zero

/-- info: 'MonoidProduct.FixedHeight.GeneralTerminal.product_hasDual_from_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralTerminal.product_hasDual_from_lower

/-- info: 'MonoidProduct.FixedHeight.GeneralTerminal.exists_nativeProduct_from_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralTerminal.exists_nativeProduct_from_lower

/-- info: 'MonoidProduct.FixedHeight.GeneralTerminal.exists_productResources_from_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralTerminal.exists_productResources_from_lower

/-- info: 'MonoidProduct.FixedHeight.GeneralTerminal.LowerProductDual.exists_nativeProduct_cubic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralTerminal.LowerProductDual.exists_nativeProduct_cubic

/-- info: 'MonoidProduct.FixedHeight.GeneralFinish.sampler_charge_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralFinish.sampler_charge_profile

/-- info: 'MonoidProduct.FixedHeight.GeneralFinish.sampler_charge_dense_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralFinish.sampler_charge_dense_profile

/-- info: 'MonoidProduct.FixedHeight.GeneralFinish.sampler_progress_all_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralFinish.sampler_progress_all_counts

/-- info: 'MonoidProduct.FixedHeight.GeneralIsolation.pivotSampler_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralIsolation.pivotSampler_good

/-- info: 'MonoidProduct.FixedHeight.GeneralIsolation.pivotSampler_cost_from_duals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralIsolation.pivotSampler_cost_from_duals

/-- info: 'MonoidProduct.FixedHeight.GeneralFinder.extremal_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralFinder.extremal_correct

/-- info: 'MonoidProduct.FixedHeight.GeneralFinder.extremal_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralFinder.extremal_cost

/-- info: 'MonoidProduct.FixedHeight.GeneralFinder.extremalSpec_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralFinder.extremalSpec_none_iff

/-- info: 'MonoidProduct.FixedHeight.GeneralFinder.extremalSpec_some_extremal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralFinder.extremalSpec_some_extremal

/-- info: 'MonoidProduct.FixedHeight.physicalProduct_q_zero_iff_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.physicalProduct_q_zero_iff_event

/-- info: 'MonoidProduct.FixedHeight.isEvent_q_iff_minimalZeroHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.isEvent_q_iff_minimalZeroHull

/-- info: 'MonoidProduct.FixedHeight.event_q_product_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.event_q_product_singleton

/-- info: 'MonoidProduct.FixedHeight.exists_generalBaseDetector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.exists_generalBaseDetector

/-- info: 'MonoidProduct.FixedHeight.GeneralCarrier.thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.GeneralCarrier.thin

/-- info: 'MonoidProduct.FixedHeight.heightIterateCoefficient_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.FixedHeight.heightIterateCoefficient_cubic

/-! ## Jones weighted overlap continuation geometry -/

/-- info: 'MonoidProduct.Jones.split_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.split_mass_le

/-- info: 'MonoidProduct.Jones.split_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.split_admissible

/-- info: 'MonoidProduct.Jones.mass_card_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.mass_card_comparison

/-- info: 'MonoidProduct.Jones.split_eligible_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.split_eligible_count

/-- info: 'MonoidProduct.Jones.end_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.end_admissible

/-- info: 'MonoidProduct.Jones.end_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.end_mass_le

/-- info: 'MonoidProduct.Jones.end_eligible_card_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.end_eligible_card_lt

section JonesOverlapExamples
open MonoidProduct.Jones

-- Three full source hulls overlap. Their starts stay in original coordinates.
example : coverage {⟨0, 4⟩, ⟨2, 6⟩, ⟨4, 8⟩} {0, 2, 4} 3 = 2 := by decide

-- Both children retain overlap addresses 2 and 3 at half weight.
example :
    mass (leftBase (Finset.range 8) ⟨0, 4⟩)
        (splitDepth (fun _ => 0) ⟨0, 4⟩ ⟨2, 6⟩) +
      mass (rightBase (Finset.range 8) ⟨2, 6⟩)
        (splitDepth (fun _ => 0) ⟨0, 4⟩ ⟨2, 6⟩) = 8 := by
  norm_num [mass, leftBase, rightBase, splitDepth, weight, Finset.sum_range_succ,
    Finset.sum_filter]

-- The pivot is deleted; the two remaining eligible sources go to the right.
example :
    (eligibleSources (leftSources {⟨0, 4⟩, ⟨2, 6⟩, ⟨4, 8⟩} ⟨0, 4⟩)
      (leftEligible (Finset.range 8) {0, 2, 4} ⟨0, 4⟩ ⟨2, 6⟩)).card = 0 ∧
    (eligibleSources (rightSources {⟨0, 4⟩, ⟨2, 6⟩, ⟨4, 8⟩} ⟨2, 6⟩)
      (rightEligible (Finset.range 8) {0, 2, 4} ⟨2, 6⟩)).card = 2 := by decide

-- Empty bases have zero mass; no reciprocal of this mass is introduced here.
example (depth : ℕ → ℕ) : mass ∅ depth = 0 := by simp [mass]

-- Source count is NOT bounded by weighted mass, even on an admissible input.
example : Admissible 2 {⟨0, 0⟩, ⟨1, 1⟩} {0, 1} {0, 1} (fun _ => 1) := by
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> decide

example : ¬ (2 : ℝ) ≤ mass {0, 1} (fun _ => 1) := by
  norm_num [mass, weight]

end JonesOverlapExamples

/-! ## Jones concrete planar pairings -/

/-- info: 'MonoidProduct.Jones.Diagram.rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rank_le

/-- info: 'MonoidProduct.Jones.Diagram.rank_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rank_identity

/-- info: 'MonoidProduct.Jones.Diagram.through_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.through_order

/-- info: 'MonoidProduct.Jones.Diagram.rank_eq_iff_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.rank_eq_iff_identity

section JonesDiagramExamples
open MonoidProduct.Jones

-- The empty boundary is admitted and has a unique pairing.
example (d : Diagram 0) : d = Diagram.identity 0 := by
  apply d.rank_eq_iff_identity.mp
  exact Nat.eq_zero_of_le_zero d.rank_le

-- Upper and lower columns are paired correctly, including arbitrary width.
example {n : ℕ} (i : Fin n) :
    (Diagram.identity n).mate (Diagram.upper i) = Diagram.lower i := by simp

/-- The width-two diagram with a cup in each row has no through strings. -/
private def jonesTwoCups : Diagram 2 where
  mate i := if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2
  involutive := by intro i; fin_cases i <;> decide
  no_fixed := by decide
  noncrossing := by decide

example : jonesTwoCups.rank = 0 := by decide

-- The model includes genuine nonidentity pairings.
example : jonesTwoCups ≠ Diagram.identity 2 := by
  intro h
  have hr := congrArg Diagram.rank h
  have hz : jonesTwoCups.rank = 0 := by decide
  rw [hz, Diagram.rank_identity] at hr
  omega

end JonesDiagramExamples

/-! ## Jones exact valid-output purification -/

/-- info: 'MonoidProduct.Jones.SamplerPurification.validMass_pos_of_useful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SamplerPurification.validMass_pos_of_useful

/-- info: 'MonoidProduct.Jones.SamplerPurification.useful_mass_conditioning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SamplerPurification.useful_mass_conditioning

/-- info: 'MonoidProduct.Jones.SamplerPurification.exists_purified_query_gram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SamplerPurification.exists_purified_query_gram

/-- info: 'MonoidProduct.Jones.SamplerPurification.exists_simultaneously_funded_gram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SamplerPurification.exists_simultaneously_funded_gram

/-- info: 'MonoidProduct.Jones.SamplerPurification.exists_purified_vectors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SamplerPurification.exists_purified_vectors

/-- info: 'MonoidProduct.Jones.SamplerPurification.validMass_eq_empty_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SamplerPurification.validMass_eq_empty_probability

/-- info: 'MonoidProduct.Jones.SamplerPurification.empty_verification_cancels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SamplerPurification.empty_verification_cancels

/-- info: 'MonoidProduct.Jones.SamplerPurification.charge_decomposition_of_only_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SamplerPurification.charge_decomposition_of_only_empty

/-! ## Jones fresh public-mask isolation -/

/-- info: 'MonoidProduct.Jones.SourceIsolation.starts_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SourceIsolation.starts_card

/-- info: 'MonoidProduct.Jones.SourceIsolation.selectedSources_singleton_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SourceIsolation.selectedSources_singleton_iff

/-- info: 'MonoidProduct.Jones.SourceIsolation.selected_sourceWeight_average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SourceIsolation.selected_sourceWeight_average

/-- info: 'MonoidProduct.Jones.SourceIsolation.goodMask_probability_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SourceIsolation.goodMask_probability_lower

/-- info: 'MonoidProduct.Jones.SourceIsolation.freshMask_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SourceIsolation.freshMask_cost

/-- info: 'MonoidProduct.Jones.SourceIsolation.freshMask_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SourceIsolation.freshMask_prob

/-- info: 'MonoidProduct.Jones.SourceIsolation.freshMask_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SourceIsolation.freshMask_event

/-- info: 'MonoidProduct.Jones.SourceIsolation.afterMask_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SourceIsolation.afterMask_prob

/-- info: 'MonoidProduct.Jones.SourceIsolation.afterMask_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SourceIsolation.afterMask_cost

/-- info: 'MonoidProduct.Jones.SourceIsolation.afterMask_rawCharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SourceIsolation.afterMask_rawCharge

/-- info: 'MonoidProduct.Jones.SourceIsolation.afterMask_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SourceIsolation.afterMask_event

/-- info: 'MonoidProduct.Jones.SourceIsolation.afterMask_good_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SourceIsolation.afterMask_good_probability

/-- info: 'MonoidProduct.Jones.SourceIsolation.GoodMask.selected_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SourceIsolation.GoodMask.selected_nonempty

/-- info: 'MonoidProduct.Jones.SourceIsolation.guardedFinder_empty_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SourceIsolation.guardedFinder_empty_cost

/-- info: 'MonoidProduct.Jones.SourceIsolation.guardedFinder_empty_charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SourceIsolation.guardedFinder_empty_charge

/-- info: 'MonoidProduct.Jones.SourceIsolation.guarded_afterMask_good_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.SourceIsolation.guarded_afterMask_good_probability

section JonesSourceIsolationExamples

attribute [local instance] Classical.propDecidable

open MonoidProduct.Jones MonoidProduct.Jones.SourceIsolation
open MonoidProduct.Jones.SamplerPurification
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.FixedHeight.CarrierThinning MonoidProduct.M2


-- Positive-length hull overlap does not affect the unconditional volume average.
example : stratifiedAverage (fun σ : Mask (Finset.range 7) 4 =>
    sourceWeight (selectedSources {⟨0, 4⟩, ⟨2, 6⟩} (by decide) σ) (fun _ => 5)) = 5 / 2 := by
  rw [selected_sourceWeight_average _ _ _ (by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide)]
  norm_num [sourceWeight]

-- Both starts may be in the same block. No independence of source indicators is assumed.
example : (5 / 32 : ℝ) ≤ stratifiedAverage (fun σ : Mask (Finset.range 7) 8 =>
    if GoodMask {⟨0, 4⟩, ⟨2, 6⟩} {⟨0, 4⟩, ⟨2, 6⟩} (by decide) (fun _ => 5) 40 σ
      then 1 else 0) := by
  classical
  have h := goodMask_probability_lower (P := Finset.range 7)
    {⟨0, 4⟩, ⟨2, 6⟩} {⟨0, 4⟩, ⟨2, 6⟩} (by decide : 0 < 8) (fun _ => 5) 40
    (by intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> decide)
    (fun _ h => h)
    (by intro e he f hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at he hf
        rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simp)
    (by intro e he; norm_num) (by norm_num)
  norm_num [sourceWeight] at h
  exact h

-- An empty public base never invokes the supplied finder.
example (σ : Mask ∅ 2) (x : Fin 1 → Bool) :
    (guardedFinder ∅ (by decide) false
      (fun _ => (Preparation.pure true : Preparation (Fin 1) Bool Bool)) σ).cost x = 0 := by
  apply guardedFinder_empty_cost
  simp [selectedCarrier]

-- Failure outputs do not silently discard a nonzero verification charge.
example (σ : Mask ∅ 2) (x : Fin 1 → Bool) :
    rawCharge (guardedFinder ∅ (by decide) false
      (fun _ => (Preparation.pure true : Preparation (Fin 1) Bool Bool)) σ)
      (fun _ _ => 7) x = 7 := by
  apply guardedFinder_empty_charge
  simp [selectedCarrier]

end JonesSourceIsolationExamples

/-! ## Jones constructed base finders -/

/-- info: 'MonoidProduct.Jones.BaseFinder.localFinder_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.localFinder_verified

/-- info: 'MonoidProduct.Jones.BaseFinder.localFinder_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.localFinder_empty

/-- info: 'MonoidProduct.Jones.BaseFinder.localFinder_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.localFinder_correct

/-- info: 'MonoidProduct.Jones.BaseFinder.localFinder_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.localFinder_cost

/-- info: 'MonoidProduct.Jones.BaseFinder.coordinate_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.coordinate_injective

/-- info: 'MonoidProduct.Jones.BaseFinder.finder_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.finder_verified

/-- info: 'MonoidProduct.Jones.BaseFinder.finder_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.finder_empty

/-- info: 'MonoidProduct.Jones.BaseFinder.finder_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.finder_correct

/-- info: 'MonoidProduct.Jones.BaseFinder.finder_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.finder_cost

/-- info: 'MonoidProduct.Jones.BaseFinder.canonical_extremal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.canonical_extremal

/-- info: 'MonoidProduct.Jones.BaseFinder.canonical_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.canonical_none_iff

/-- info: 'MonoidProduct.Jones.BaseFinder.finder_gram_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.finder_gram_data

/-- info: 'MonoidProduct.Jones.BaseFinder.publicCoordinate_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.publicCoordinate_strictMono

/-- info: 'MonoidProduct.Jones.BaseFinder.publicCoordinate_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.publicCoordinate_mem

/-- info: 'MonoidProduct.Jones.BaseFinder.exists_publicCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.exists_publicCoordinate

/-- info: 'MonoidProduct.Jones.BaseFinder.eligibleFinder_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.eligibleFinder_verified

/-- info: 'MonoidProduct.Jones.BaseFinder.eligibleCanonical_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.eligibleCanonical_some_iff

/-- info: 'MonoidProduct.Jones.BaseFinder.eligibleFinder_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.eligibleFinder_correct

/-- info: 'MonoidProduct.Jones.BaseFinder.eligibleFinder_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.eligibleFinder_empty

/-- info: 'MonoidProduct.Jones.BaseFinder.eligibleFinder_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.eligibleFinder_unique

/-- info: 'MonoidProduct.Jones.BaseFinder.eligibleFinder_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.eligibleFinder_cost

/-- info: 'MonoidProduct.Jones.BaseFinder.hookFinder_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BaseFinder.hookFinder_verified

section JonesBaseFinderExamples

open MonoidProduct.Jones.BaseFinder
open MonoidProduct.Infix.CappedQueryStopped


-- Sparse eligibility keeps original physical coordinates: first active is 2.
example : eligibleCanonical ({0, 2, 4} : Finset (Fin 5)) false id
    (fun i => decide (i = 2 ∨ i = 4)) = some 2 := by
  rw [eligibleCanonical_some_iff]
  decide

-- Reversing only the public list gives the true last active address, 4.
example : eligibleCanonical ({0, 2, 4} : Finset (Fin 5)) true id
    (fun i => decide (i = 2 ∨ i = 4)) = some 4 := by
  rw [eligibleCanonical_some_iff]
  decide

-- The wholly-left level-zero search includes an eligible cut coordinate itself.
example : eligibleCanonical ({0, 1, 2} : Finset (Fin 5)) true id
    (fun i => decide (i = 2)) = some 2 := by
  rw [eligibleCanonical_some_iff]
  decide

-- Noneligible active letters do not produce an eligible pivot.
example (t : ℕ) : (eligibleFinder ({0, 2, 4} : Finset (Fin 5)) false id t).prob
    (fun i => decide (i = 1)) none = 1 := by
  apply eligibleFinder_empty
  decide

-- An empty public set is handled directly without any physical query.
example (t : ℕ) (x : Fin 5 → Bool) : (eligibleFinder ∅ true id t).cost x = 0 := by
  simp [eligibleFinder, finder, Preparation.pure]

-- Unique active source correctness follows from the actual finder, not an axiom.
example (t : ℕ) : 1 - (1 / 6561 : ℝ) ^ (t + 1) ≤
    (eligibleFinder ({0, 2, 4} : Finset (Fin 5)) true id t).prob
      (fun i => decide (i = 2)) (some 2) := by
  apply eligibleFinder_unique <;> decide

end JonesBaseFinderExamples

/-! ## Jones finite consecutive-pair event hierarchy -/

/-- info: 'MonoidProduct.Jones.EventHierarchy.mem_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.mem_pairs

/-- info: 'MonoidProduct.Jones.EventHierarchy.mem_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.mem_next

/-- info: 'MonoidProduct.Jones.EventHierarchy.consecutive_successor_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.consecutive_successor_unique

/-- info: 'MonoidProduct.Jones.EventHierarchy.finish_le_of_start_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.finish_le_of_start_le

/-- info: 'MonoidProduct.Jones.EventHierarchy.next_strictlyOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.next_strictlyOrdered

/-- info: 'MonoidProduct.Jones.EventHierarchy.next_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.next_valid

/-- info: 'MonoidProduct.Jones.EventHierarchy.lastLeft_card_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.lastLeft_card_le_one

/-- info: 'MonoidProduct.Jones.EventHierarchy.lastLeft_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.lastLeft_nonempty

/-- info: 'MonoidProduct.Jones.EventHierarchy.candidates_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.candidates_subset

/-- info: 'MonoidProduct.Jones.EventHierarchy.candidates_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.candidates_card_le

/-- info: 'MonoidProduct.Jones.EventHierarchy.crossing_first_mem_candidates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.crossing_first_mem_candidates

/-- info: 'MonoidProduct.Jones.EventHierarchy.mem_crossingPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.mem_crossingPairs

/-- info: 'MonoidProduct.Jones.EventHierarchy.crossing_next_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.crossing_next_eq

/-- info: 'MonoidProduct.Jones.EventHierarchy.crossingPairs_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.crossingPairs_card_le

/-- info: 'MonoidProduct.Jones.EventHierarchy.crossing_next_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.crossing_next_card_le

/-- info: 'MonoidProduct.Jones.EventHierarchy.points_strictlyOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.points_strictlyOrdered

/-- info: 'MonoidProduct.Jones.EventHierarchy.crossing_points_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.crossing_points_eq_empty

/-- info: 'MonoidProduct.Jones.EventHierarchy.level_strictlyOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.level_strictlyOrdered

/-- info: 'MonoidProduct.Jones.EventHierarchy.level_crossing_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.level_crossing_card_le

/-- info: 'MonoidProduct.Jones.EventHierarchy.ending_card_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.ending_card_le_one

/-- info: 'MonoidProduct.Jones.EventHierarchy.coverage_le_crossing_add_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.coverage_le_crossing_add_one

/-- info: 'MonoidProduct.Jones.EventHierarchy.level_coverage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.level_coverage_le

/-- info: 'MonoidProduct.Jones.EventHierarchy.consecutive_restrict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.consecutive_restrict_iff

/-- info: 'MonoidProduct.Jones.EventHierarchy.pairHull_within_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.pairHull_within_iff

/-- info: 'MonoidProduct.Jones.EventHierarchy.next_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.next_restrict

/-- info: 'MonoidProduct.Jones.EventHierarchy.points_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.points_restrict

/-- info: 'MonoidProduct.Jones.EventHierarchy.level_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.level_restrict

/-- info: 'MonoidProduct.Jones.EventHierarchy.level_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.level_valid

/-- info: 'MonoidProduct.Jones.EventHierarchy.level_initial_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.EventHierarchy.level_initial_admissible

section JonesEventHierarchyExamples

open MonoidProduct.Jones MonoidProduct.Jones.EventHierarchy


-- A singleton at the cut is not crossing but must remain a wholly-left candidate.
example : pointHull 2 ∈ candidates {pointHull 0, pointHull 2, pointHull 4} {2} 2 := by
  norm_num [candidates, crossing, whollyLeft, lastLeft, eligibleSources, Crosses, pointHull]

-- The successor is found in the entire source list, even when it is ineligible.
example : (pointHull 0, pointHull 2) ∈
    crossingPairs {pointHull 0, pointHull 2, pointHull 4} {0} 1 (fun _ _ => True) := by
  have ho : StrictlyOrdered {pointHull 0, pointHull 2, pointHull 4} := by
    norm_num [StrictlyOrdered, pointHull]
  rw [mem_crossingPairs ho]
  norm_num [Consecutive, Crosses, pointHull, pairHull]

-- Two consecutive source hulls can overlap in a positive-length interval.
example : Consecutive {⟨0, 4⟩, ⟨2, 6⟩, ⟨4, 8⟩} ⟨0, 4⟩ ⟨2, 6⟩ := by norm_num [Consecutive]

-- Such an overlapping first child is in the complete crossing candidate list.
example : (⟨0, 4⟩ : Hull) ∈ candidates {⟨0, 4⟩, ⟨2, 6⟩, ⟨4, 8⟩} {0} 3 := by
  norm_num [candidates, crossing, whollyLeft, lastLeft, eligibleSources, Crosses]

-- Fully contained consecutive children remain consecutive under restriction.
example : Consecutive (restrict {⟨0, 4⟩, ⟨2, 6⟩, ⟨4, 8⟩} 0 6) ⟨0, 4⟩ ⟨2, 6⟩ := by
  apply (consecutive_restrict_iff
    (by norm_num [StrictlyOrdered] : StrictlyOrdered {⟨0, 4⟩, ⟨2, 6⟩, ⟨4, 8⟩})
    (by decide) (by decide)).mpr
  norm_num [Consecutive]

-- Closed endpoint coverage includes a level-zero singleton at the cut.
example : coverage (level {2} (fun _ _ _ => True) 0) {2} 2 = 1 := by
  norm_num [level, points, pointHull, coverage, covering, Finset.filter_singleton]

-- The depth-zero weighted promise now follows for every constructed level.
example (A P E : Finset ℕ) (bridge : ℕ → Hull → Hull → Prop) :
    Admissible 4 (level A bridge 3) P E (fun _ => 0) :=
  level_initial_admissible A P E bridge 3

end JonesEventHierarchyExamples

/-! ## Exponential-width tropical foundations -/

/-- info: 'MonoidProduct.Tropical.AdjacentSaturation.widest_le_selfCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.AdjacentSaturation.widest_le_selfCross

/-- info: 'MonoidProduct.Tropical.AdjacentSaturation.selfCross_of_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.AdjacentSaturation.selfCross_of_saturation

/-- info: 'MonoidProduct.Tropical.AdjacentSaturation.row_mono_of_no_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.AdjacentSaturation.row_mono_of_no_adjacent

/-- info: 'MonoidProduct.Tropical.AdjacentSaturation.cross_le_of_no_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.AdjacentSaturation.cross_le_of_no_adjacent

/-- info: 'MonoidProduct.Tropical.AdjacentSaturation.hasCross_iff_hasAdjacentCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.AdjacentSaturation.hasCross_iff_hasAdjacentCross

/-- info: 'MonoidProduct.Tropical.AdjacentSaturation.internal_or_cross_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.AdjacentSaturation.internal_or_cross_iff

/-- info: 'MonoidProduct.Tropical.AdjacentSaturation.unsaturated_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.AdjacentSaturation.unsaturated_counterexample

/-- info: 'MonoidProduct.Tropical.sum_sq_weighted_sqrt_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.sum_sq_weighted_sqrt_choose

/-- info: 'MonoidProduct.Tropical.sum_weighted_sqrt_choose_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.sum_weighted_sqrt_choose_le

/-- info: 'MonoidProduct.Tropical.batched_coefficient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.batched_coefficient_le

/-- info: 'MonoidProduct.Tropical.batched_coefficient_distance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.batched_coefficient_distance_le

/-- info: 'MonoidProduct.Tropical.quadratic_le_four_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.quadratic_le_four_pow

/-- info: 'MonoidProduct.Tropical.recurrence_quadratic_le_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.recurrence_quadratic_le_exponential

/-- info: 'MonoidProduct.Tropical.log_additive_le_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.log_additive_le_quadratic

/-- info: 'MonoidProduct.Tropical.recurrence_log_le_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.recurrence_log_le_exponential

/-- info: 'MonoidProduct.Tropical.recurrence_log_from_three_le_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.recurrence_log_from_three_le_exponential

/-- info: 'MonoidProduct.Tropical.recurrence_log_width_le_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.recurrence_log_width_le_exponential

/-- info: 'MonoidProduct.Tropical.polynomial_mul_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.polynomial_mul_pow_le

/-- info: 'MonoidProduct.Tropical.sqrt_mul_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.sqrt_mul_pow_le

/-- info: 'MonoidProduct.Tropical.NeighborPotential.pathFlag_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPotential.pathFlag_split

/-- info: 'MonoidProduct.Tropical.NeighborPotential.pathFlag_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPotential.pathFlag_erase

/-- info: 'MonoidProduct.Tropical.NeighborPotential.neighbor_young' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPotential.neighbor_young

/-- info: 'MonoidProduct.Tropical.NeighborPotential.forward_neighbor_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPotential.forward_neighbor_sum_le

/-- info: 'MonoidProduct.Tropical.NeighborPotential.backward_neighbor_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPotential.backward_neighbor_sum_le

/-- info: 'MonoidProduct.Tropical.NeighborPotential.total_neighbor_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPotential.total_neighbor_load_le

/-- info: 'MonoidProduct.Tropical.NeighborPotential.erased_potential_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPotential.erased_potential_le

/-- info: 'MonoidProduct.Tropical.NeighborPotential.average_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPotential.average_load_le

/-- info: 'MonoidProduct.Tropical.NeighborPotential.auxiliary_first_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPotential.auxiliary_first_moment

/-- info: 'MonoidProduct.Tropical.NeighborPotential.auxiliary_second_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPotential.auxiliary_second_moment_le

section TropicalExponentialExamples

open MonoidProduct.Tropical.AdjacentSaturation
open MonoidProduct.Tropical.NeighborPotential

-- With no blocks or one block there is no ordered/adjacent positive cross.
example {T : Type*} (r c : ℕ → T → ℝ) (τ : ℝ) : ¬ HasCross 1 r c τ := by
  rintro ⟨i, j, t, hij, hjn, h⟩
  omega

-- A singleton host has no edge, even if every edge flag is true.
example : ¬ pathFlag 0 1 (fun _ => False) (fun _ => True) := by
  rintro (⟨i, hlo, hhi, h⟩ | ⟨i, hlo, hhi, h⟩)
  · exact h
  · omega

-- The stated recurrence envelope covers the first inductive width.
example (C : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hstep : ∀ w, 3 ≤ w → C (w + 1) ≤
      K * (C w + ((w : ℝ) + 1) * Real.log ((w : ℝ) + 2))) :
    C 4 ≤ max 16 (C 3) * max 4 (2 * K) := by
  simpa using MonoidProduct.Tropical.recurrence_log_from_three_le_exponential C K hK hstep 1

end TropicalExponentialExamples

/-! Pure tropical path linkage and mass normalization. -/

/-- info: 'MonoidProduct.Tropical.NeighborPotential.mass_weights_sum_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPotential.mass_weights_sum_one

/-- info: 'MonoidProduct.IsPure.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.IsPure.step

/-- info: 'MonoidProduct.tpathWeight_ne_bot_pure_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.tpathWeight_ne_bot_pure_steps

/-- info: 'MonoidProduct.tpathWeight_ne_bot_pure_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.tpathWeight_ne_bot_pure_monotone

/-- info: 'MonoidProduct.nearestNeighbor_paths_intersect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.nearestNeighbor_paths_intersect

/-- info: 'MonoidProduct.pure_tpaths_intersect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.pure_tpaths_intersect

/-- info: 'MonoidProduct.exists_optimal_pure_tpath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.exists_optimal_pure_tpath

/-- info: 'MonoidProduct.linProd_eq_sup_tpathPure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.linProd_eq_sup_tpathPure

/-! ## Block upper triangular max-plus products: block algebra, block paths and Green classes -/

/-- info: 'MonoidProduct.BlockTriangular.BMat.mul_entry_eq_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BMat.mul_entry_eq_true

/-- info: 'MonoidProduct.BlockTriangular.BMat.one_entry_eq_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BMat.one_entry_eq_true

/-- info: 'MonoidProduct.BlockTriangular.BMat.toTrop_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BMat.toTrop_apply

/-- info: 'MonoidProduct.BlockTriangular.BMat.toTrop_eq_zero_or_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BMat.toTrop_eq_zero_or_bot

/-- info: 'MonoidProduct.BlockTriangular.BMat.toTrop_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BMat.toTrop_mul

/-- info: 'MonoidProduct.BlockTriangular.BMat.toTrop_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BMat.toTrop_one

/-- info: 'MonoidProduct.BlockTriangular.BMat.ofTrop_toTrop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BMat.ofTrop_toTrop

/-- info: 'MonoidProduct.BlockTriangular.BMat.toTrop_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BMat.toTrop_injective

/-- info: 'MonoidProduct.BlockTriangular.BlockConfig.blk_idx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockConfig.blk_idx

/-- info: 'MonoidProduct.BlockTriangular.BlockConfig.idx_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockConfig.idx_symm

/-- info: 'MonoidProduct.BlockTriangular.BlockConfig.sup_univ_eq_sup_idx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockConfig.sup_univ_eq_sup_idx

/-- info: 'MonoidProduct.BlockTriangular.isBlockLetter_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.isBlockLetter_iff

/-- info: 'MonoidProduct.BlockTriangular.isBlockUpper_tone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.isBlockUpper_tone

/-- info: 'MonoidProduct.BlockTriangular.diagBlock_tone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.diagBlock_tone

/-- info: 'MonoidProduct.BlockTriangular.IsBlockUpper.tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.IsBlockUpper.tmul

/-- info: 'MonoidProduct.BlockTriangular.diagBlock_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.diagBlock_tmul

/-- info: 'MonoidProduct.BlockTriangular.isBlockLetter_tone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.isBlockLetter_tone

/-- info: 'MonoidProduct.BlockTriangular.IsBlockLetter.tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.IsBlockLetter.tmul

/-- info: 'MonoidProduct.BlockTriangular.IsBlockLetter.eq_zero_or_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.IsBlockLetter.eq_zero_or_bot

/-- info: 'MonoidProduct.BlockTriangular.BlockLetter.mul_mat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockLetter.mul_mat

/-- info: 'MonoidProduct.BlockTriangular.BlockLetter.one_mat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockLetter.one_mat

/-- info: 'MonoidProduct.BlockTriangular.BlockLetter.diagBlock_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockLetter.diagBlock_eq

/-- info: 'MonoidProduct.BlockTriangular.BlockLetter.mat_idx_idx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockLetter.mat_idx_idx

/-- info: 'MonoidProduct.BlockTriangular.BlockLetter.mat_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockLetter.mat_eq_bot

/-- info: 'MonoidProduct.BlockTriangular.BlockLetter.diagHom_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockLetter.diagHom_apply

/-- info: 'MonoidProduct.BlockTriangular.BlockLetter.diagBlock_eq_diagHom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockLetter.diagBlock_eq_diagHom

/-- info: 'MonoidProduct.BlockTriangular.BlockLetter.diagEntry_mk_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockLetter.diagEntry_mk_mk

/-- info: 'MonoidProduct.BlockTriangular.BlockLetter.buildEntry_idx_idx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockLetter.buildEntry_idx_idx

/-- info: 'MonoidProduct.BlockTriangular.BlockLetter.isBlockLetter_buildEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockLetter.isBlockLetter_buildEntry

/-- info: 'MonoidProduct.BlockTriangular.BlockLetter.build_mat_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockLetter.build_mat_of_lt

/-- info: 'MonoidProduct.BlockTriangular.BlockLetter.build_mat_idx_idx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockLetter.build_mat_idx_idx

/-- info: 'MonoidProduct.BlockTriangular.BlockLetter.diagHom_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockLetter.diagHom_build

/-- info: 'MonoidProduct.BlockTriangular.BlockLetter.build_diagHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.BlockLetter.build_diagHom

/-- info: 'MonoidProduct.BlockTriangular.linProd_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.linProd_comp

/-- info: 'MonoidProduct.BlockTriangular.wordMat_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.wordMat_zero

/-- info: 'MonoidProduct.BlockTriangular.wordMat_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.wordMat_succ

/-- info: 'MonoidProduct.BlockTriangular.wordMat_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.wordMat_one

/-- info: 'MonoidProduct.BlockTriangular.blockProd_mat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.blockProd_mat

/-- info: 'MonoidProduct.BlockTriangular.wordMat_const_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.wordMat_const_one

/-- info: 'MonoidProduct.BlockTriangular.isBlockLetter_wordMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.isBlockLetter_wordMat

/-- info: 'MonoidProduct.BlockTriangular.wordMat_eq_bot_of_blk_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.wordMat_eq_bot_of_blk_lt

/-- info: 'MonoidProduct.BlockTriangular.diagHom_blockProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.diagHom_blockProd

/-- info: 'MonoidProduct.BlockTriangular.diagBlock_wordMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.diagBlock_wordMat

/-- info: 'MonoidProduct.BlockTriangular.fullProd_eq_linProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.fullProd_eq_linProd

/-- info: 'MonoidProduct.BlockTriangular.fullProd_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.fullProd_zero

/-- info: 'MonoidProduct.BlockTriangular.productSqrtBound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.productSqrtBound_iff

/-- info: 'MonoidProduct.BlockTriangular.zero_mem_queryCounts_fullProd_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.zero_mem_queryCounts_fullProd_zero

/-- info: 'MonoidProduct.BlockTriangular.mem_bpathMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.mem_bpathMono

/-- info: 'MonoidProduct.BlockTriangular.mem_bchanges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.mem_bchanges

/-- info: 'MonoidProduct.BlockTriangular.bpathMono_subset_tpathAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.bpathMono_subset_tpathAll

/-- info: 'MonoidProduct.BlockTriangular.bchanges_eq_tpathStrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.bchanges_eq_tpathStrict

/-- info: 'MonoidProduct.BlockTriangular.tpathWeight_eq_bot_of_blk_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.tpathWeight_eq_bot_of_blk_lt

/-- info: 'MonoidProduct.BlockTriangular.wordMat_eq_sup_bpathMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.wordMat_eq_sup_bpathMono

/-- info: 'MonoidProduct.BlockTriangular.card_bchanges_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.card_bchanges_add_le

/-- info: 'MonoidProduct.BlockTriangular.card_bchanges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.card_bchanges_le

/-- info: 'MonoidProduct.BlockTriangular.card_bchanges_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.card_bchanges_lt

/-- info: 'MonoidProduct.BlockTriangular.blk_eq_of_not_mem_bchanges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.blk_eq_of_not_mem_bchanges

/-- info: 'MonoidProduct.BlockTriangular.tpathWeight_eq_sum_bchanges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.tpathWeight_eq_sum_bchanges

/-- info: 'MonoidProduct.BlockTriangular.tpathWeight_eq_bot_of_stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.tpathWeight_eq_bot_of_stay

/-- info: 'MonoidProduct.BlockTriangular.tpathWeight_eq_ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.tpathWeight_eq_ite

/-- info: 'MonoidProduct.BlockTriangular.wordMat_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.wordMat_eq_bot_iff

/-- info: 'MonoidProduct.BlockTriangular.exists_optimal_bpath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.exists_optimal_bpath

/-- info: 'MonoidProduct.BlockTriangular.fullProd_eq_sup_bpathMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.fullProd_eq_sup_bpathMono

/-- info: 'MonoidProduct.BlockTriangular.tmul_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.tmul_reindex

/-- info: 'MonoidProduct.BlockTriangular.tone_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.tone_reindex

/-- info: 'MonoidProduct.BlockTriangular.blk_scalarEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.blk_scalarEquiv

/-- info: 'MonoidProduct.BlockTriangular.scalarEquiv_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.scalarEquiv_symm

/-- info: 'MonoidProduct.BlockTriangular.isUtri_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.isUtri_scalar

/-- info: 'MonoidProduct.BlockTriangular.isBlockLetter_ofUtri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.isBlockLetter_ofUtri

/-- info: 'MonoidProduct.BlockTriangular.scalarMulEquiv_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.scalarMulEquiv_val

/-- info: 'MonoidProduct.BlockTriangular.scalarMulEquiv_blockProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.scalarMulEquiv_blockProd

/-- info: 'MonoidProduct.BlockTriangular.wordMat_scalarEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.wordMat_scalarEquiv

/-- info: 'MonoidProduct.BlockTriangular.oneBlock_idx_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.oneBlock_idx_symm

/-- info: 'MonoidProduct.BlockTriangular.oneBlock_mat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.oneBlock_mat

/-- info: 'MonoidProduct.BlockTriangular.isBlockLetter_oneBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.isBlockLetter_oneBlock

/-- info: 'MonoidProduct.BlockTriangular.oneBlockMulEquiv_blockProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.oneBlockMulEquiv_blockProd

/-- info: 'MonoidProduct.BlockTriangular.oneBlockMulEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.oneBlockMulEquiv_apply

/-- info: 'MonoidProduct.BlockTriangular.rangeProd_succ_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.rangeProd_succ_self

/-- info: 'MonoidProduct.BlockTriangular.rEq_mul_of_twoIdeal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.rEq_mul_of_twoIdeal_eq

/-- info: 'MonoidProduct.BlockTriangular.lEq_mul_of_twoIdeal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.lEq_mul_of_twoIdeal_eq

/-- info: 'MonoidProduct.BlockTriangular.eq_of_rEq_of_lEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.eq_of_rEq_of_lEq

/-- info: 'MonoidProduct.BlockTriangular.isRegularClass_iff_exists_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.isRegularClass_iff_exists_mul

/-- info: 'MonoidProduct.BlockTriangular.rEq_list_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.rEq_list_prod

/-- info: 'MonoidProduct.BlockTriangular.lEq_list_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.lEq_list_prod

/-- info: 'MonoidProduct.BlockTriangular.list_prod_eq_of_rEq_of_lEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.list_prod_eq_of_rEq_of_lEq

/-- info: 'MonoidProduct.BlockTriangular.list_prod_eq_of_forall_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.list_prod_eq_of_forall_mem

/-- info: 'MonoidProduct.BlockTriangular.mem_endpointCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.mem_endpointCell

/-- info: 'MonoidProduct.BlockTriangular.card_endpointCell_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.card_endpointCell_le_one

/-- info: 'MonoidProduct.BlockTriangular.endpoint_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.endpoint_eq_some_iff

/-- info: 'MonoidProduct.BlockTriangular.endpoint_list_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.endpoint_list_prod

/-- info: 'MonoidProduct.BlockTriangular.endpoint_rangeProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.endpoint_rangeProd

/-- info: 'MonoidProduct.BlockTriangular.gapProd_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.gapProd_eq_some

/-- info: 'MonoidProduct.BlockTriangular.numAbove_lt_of_ssubset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.numAbove_lt_of_ssubset

/-- info: 'MonoidProduct.BlockTriangular.numAbove_lt_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.numAbove_lt_card

/-- info: 'MonoidProduct.BlockTriangular.jClass_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.jClass_induction

/-- info: 'MonoidProduct.BlockTriangular.endpoint_diagHom_blockProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.endpoint_diagHom_blockProd

/-- info: 'MonoidProduct.BlockTriangular.diagBlock_wordMat_eq_of_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.diagBlock_wordMat_eq_of_endpoint

/-- info: 'MonoidProduct.BlockTriangular.AlgebraChecks.resetMat_mul_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.AlgebraChecks.resetMat_mul_self

/-- info: 'MonoidProduct.BlockTriangular.AlgebraChecks.fin2_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.AlgebraChecks.fin2_cases

/-- info: 'MonoidProduct.BlockTriangular.AlgebraChecks.resetLetter_mat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.AlgebraChecks.resetLetter_mat

/-- info: 'MonoidProduct.BlockTriangular.AlgebraChecks.jumpLetter_mat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.AlgebraChecks.jumpLetter_mat

/-- info: 'MonoidProduct.BlockTriangular.AlgebraChecks.entry_reset_down' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.AlgebraChecks.entry_reset_down

/-- info: 'MonoidProduct.BlockTriangular.AlgebraChecks.entry_jump_direct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.AlgebraChecks.entry_jump_direct

/-- info: 'MonoidProduct.BlockTriangular.AlgebraChecks.wordMat_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.AlgebraChecks.wordMat_pair

/-- info: 'MonoidProduct.BlockTriangular.AlgebraChecks.wordMat_reset_jump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.AlgebraChecks.wordMat_reset_jump

/-- info: 'MonoidProduct.BlockTriangular.AlgebraChecks.reset_jump_middle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.AlgebraChecks.reset_jump_middle

/-- info: 'MonoidProduct.BlockTriangular.AlgebraChecks.st_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.AlgebraChecks.st_lt

/-- info: 'MonoidProduct.BlockTriangular.AlgebraChecks.wordMat_reset_jump_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.AlgebraChecks.wordMat_reset_jump_missing

/-- info: 'MonoidProduct.BlockTriangular.AlgebraChecks.all_bpaths_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.AlgebraChecks.all_bpaths_missing

/-- info: 'MonoidProduct.BlockTriangular.GreenChecks.B2.pow_two_eq_pow_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.GreenChecks.B2.pow_two_eq_pow_three

/-- info: 'MonoidProduct.BlockTriangular.GreenChecks.twoIdeal_e12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.GreenChecks.twoIdeal_e12

/-- info: 'MonoidProduct.BlockTriangular.GreenChecks.isRegularClass_e12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.GreenChecks.isRegularClass_e12

/-- info: 'MonoidProduct.BlockTriangular.GreenChecks.e12_mul_e12_ssubset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.GreenChecks.e12_mul_e12_ssubset

/-- info: 'MonoidProduct.BlockTriangular.GreenChecks.endpoint_e12_e12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.GreenChecks.endpoint_e12_e12

/-- info: 'MonoidProduct.BlockTriangular.GreenChecks.endpoint_ne_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.GreenChecks.endpoint_ne_prod

/-- info: 'MonoidProduct.BlockTriangular.GreenChecks.gapProd_examples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.GreenChecks.gapProd_examples

/-- info: 'MonoidProduct.BlockTriangular.GreenChecks.toBMat_entry' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.GreenChecks.toBMat_entry

/-- info: 'MonoidProduct.BlockTriangular.GreenChecks.toBMat_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.GreenChecks.toBMat_mul

/-- info: 'MonoidProduct.BlockTriangular.GreenChecks.toBMat_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.GreenChecks.toBMat_injective

/-! ## Block upper triangular max-plus products: the finite local stream reduction -/

/-- info: 'MonoidProduct.BlockTriangular.Clusters.eq_range_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.eq_range_card

/-- info: 'MonoidProduct.BlockTriangular.Clusters.sum_range_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.sum_range_sum

/-- info: 'MonoidProduct.BlockTriangular.Clusters.IsSel.add_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.IsSel.add_le

/-- info: 'MonoidProduct.BlockTriangular.Clusters.IsSel.lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.IsSel.lt

/-- info: 'MonoidProduct.BlockTriangular.Clusters.IsSel.le_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.IsSel.le_self

/-- info: 'MonoidProduct.BlockTriangular.Clusters.IsSel.eq_shift_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.IsSel.eq_shift_add

/-- info: 'MonoidProduct.BlockTriangular.Clusters.IsSel.shift_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.IsSel.shift_mono

/-- info: 'MonoidProduct.BlockTriangular.Clusters.cval_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.cval_mem

/-- info: 'MonoidProduct.BlockTriangular.Clusters.cval_lt_cval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.cval_lt_cval

/-- info: 'MonoidProduct.BlockTriangular.Clusters.exists_cval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.exists_cval

/-- info: 'MonoidProduct.BlockTriangular.Clusters.shift_mem_vals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.shift_mem_vals

/-- info: 'MonoidProduct.BlockTriangular.Clusters.exists_mem_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.exists_mem_fiber

/-- info: 'MonoidProduct.BlockTriangular.Clusters.ncl_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.ncl_le

/-- info: 'MonoidProduct.BlockTriangular.Clusters.ncl_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.ncl_pos

/-- info: 'MonoidProduct.BlockTriangular.Clusters.cstart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.cstart_zero

/-- info: 'MonoidProduct.BlockTriangular.Clusters.below_eq_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.below_eq_range

/-- info: 'MonoidProduct.BlockTriangular.Clusters.upto_eq_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.upto_eq_range

/-- info: 'MonoidProduct.BlockTriangular.Clusters.mem_fiber_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.mem_fiber_iff

/-- info: 'MonoidProduct.BlockTriangular.Clusters.cstart_add_clen_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.cstart_add_clen_le

/-- info: 'MonoidProduct.BlockTriangular.Clusters.eq_cval_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.eq_cval_add

/-- info: 'MonoidProduct.BlockTriangular.Clusters.cstart_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.cstart_succ

/-- info: 'MonoidProduct.BlockTriangular.Clusters.cstart_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.cstart_last

/-- info: 'MonoidProduct.BlockTriangular.Clusters.clen_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.clen_pos

/-- info: 'MonoidProduct.BlockTriangular.Clusters.cstart_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.cstart_eq_sum

/-- info: 'MonoidProduct.BlockTriangular.Clusters.sum_clen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.sum_clen

/-- info: 'MonoidProduct.BlockTriangular.Clusters.mem_fiber_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.mem_fiber_last

/-- info: 'MonoidProduct.BlockTriangular.Clusters.mem_fiber_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.mem_fiber_first

/-- info: 'MonoidProduct.BlockTriangular.Clusters.add_two_le_cstart_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.add_two_le_cstart_succ

/-- info: 'MonoidProduct.BlockTriangular.Clusters.succ_eq_of_mem_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Clusters.succ_eq_of_mem_fiber

/-- info: 'MonoidProduct.BlockTriangular.le_orderedObjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.le_orderedObjective

/-- info: 'MonoidProduct.BlockTriangular.orderedObjective_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.orderedObjective_le

/-- info: 'MonoidProduct.BlockTriangular.readWindow_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.readWindow_window

/-- info: 'MonoidProduct.BlockTriangular.optEntry_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.optEntry_none

/-- info: 'MonoidProduct.BlockTriangular.optEntry_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.optEntry_some

/-- info: 'MonoidProduct.BlockTriangular.diagMat_eq_bot_of_blk_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.diagMat_eq_bot_of_blk_ne

/-- info: 'MonoidProduct.BlockTriangular.mat_eq_diagMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.mat_eq_diagMat

/-- info: 'MonoidProduct.BlockTriangular.Pattern.cstart_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Pattern.cstart_succ

/-- info: 'MonoidProduct.BlockTriangular.Pattern.cstart_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Pattern.cstart_mono

/-- info: 'MonoidProduct.BlockTriangular.stream_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.stream_window

/-- info: 'MonoidProduct.BlockTriangular.patternObjective_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.patternObjective_eq

/-- info: 'MonoidProduct.BlockTriangular.wordMat_eq_rangeProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.wordMat_eq_rangeProd

/-- info: 'MonoidProduct.BlockTriangular.rangeProd_mat_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.rangeProd_mat_add_le

/-- info: 'MonoidProduct.BlockTriangular.letterAt_natCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.letterAt_natCast

/-- info: 'MonoidProduct.BlockTriangular.letterAt_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.letterAt_eq_some

/-- info: 'MonoidProduct.BlockTriangular.letterAt_eq_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.letterAt_eq_none

/-- info: 'MonoidProduct.BlockTriangular.diagHom_padAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.diagHom_padAt

/-- info: 'MonoidProduct.BlockTriangular.diagHom_rangeProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.diagHom_rangeProd

/-- info: 'MonoidProduct.BlockTriangular.diagHom_blockProd_eq_rangeProd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.diagHom_blockProd_eq_rangeProd

/-- info: 'MonoidProduct.BlockTriangular.twoIdeal_rangeProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.twoIdeal_rangeProd

/-- info: 'MonoidProduct.BlockTriangular.endpoint_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.endpoint_interval

/-- info: 'MonoidProduct.BlockTriangular.rangeProd_mat_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.rangeProd_mat_eq_zero

/-- info: 'MonoidProduct.BlockTriangular.sum_le_rangeProd_mat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.sum_le_rangeProd_mat

/-- info: 'MonoidProduct.BlockTriangular.sum_eq_bot_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.sum_eq_bot_of_mem

/-- info: 'MonoidProduct.BlockTriangular.clusterVal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.clusterVal_spec

/-- info: 'MonoidProduct.BlockTriangular.prefix_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.prefix_eq_zero

/-- info: 'MonoidProduct.BlockTriangular.suffix_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.suffix_eq_zero

/-- info: 'MonoidProduct.BlockTriangular.gap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.gap_eq_zero

/-- info: 'MonoidProduct.BlockTriangular.patternObjective_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.patternObjective_le

/-- info: 'MonoidProduct.BlockTriangular.pathAt_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.pathAt_of_le

/-- info: 'MonoidProduct.BlockTriangular.pathAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.pathAt_zero

/-- info: 'MonoidProduct.BlockTriangular.pathAt_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.pathAt_last

/-- info: 'MonoidProduct.BlockTriangular.pathAt_castSucc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.pathAt_castSucc

/-- info: 'MonoidProduct.BlockTriangular.pathAt_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.pathAt_succ

/-- info: 'MonoidProduct.BlockTriangular.chgPos_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.chgPos_of_lt

/-- info: 'MonoidProduct.BlockTriangular.chgPos_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.chgPos_lt

/-- info: 'MonoidProduct.BlockTriangular.isSel_chgPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.isSel_chgPos

/-- info: 'MonoidProduct.BlockTriangular.chgPos_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.chgPos_mem

/-- info: 'MonoidProduct.BlockTriangular.exists_chgPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.exists_chgPos

/-- info: 'MonoidProduct.BlockTriangular.not_mem_bchanges_of_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.not_mem_bchanges_of_between

/-- info: 'MonoidProduct.BlockTriangular.segment_of_no_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.segment_of_no_change

/-- info: 'MonoidProduct.BlockTriangular.blk_eq_of_nchg_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.blk_eq_of_nchg_eq_zero

/-- info: 'MonoidProduct.BlockTriangular.clen_le_nchg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.clen_le_nchg

/-- info: 'MonoidProduct.BlockTriangular.ncl_lt_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.ncl_lt_k

/-- info: 'MonoidProduct.BlockTriangular.pathPattern_nc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.pathPattern_nc

/-- info: 'MonoidProduct.BlockTriangular.pathPattern_clen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.pathPattern_clen

/-- info: 'MonoidProduct.BlockTriangular.pathPattern_cstart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.pathPattern_cstart

/-- info: 'MonoidProduct.BlockTriangular.pathPattern_nsel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.pathPattern_nsel

/-- info: 'MonoidProduct.BlockTriangular.pathPattern_selSrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.pathPattern_selSrc

/-- info: 'MonoidProduct.BlockTriangular.pathPattern_selDst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.pathPattern_selDst

/-- info: 'MonoidProduct.BlockTriangular.pathPattern_rlab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.pathPattern_rlab

/-- info: 'MonoidProduct.BlockTriangular.pathPattern_llab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.pathPattern_llab

/-- info: 'MonoidProduct.BlockTriangular.chgPos_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.chgPos_le

/-- info: 'MonoidProduct.BlockTriangular.gap_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.gap_facts

/-- info: 'MonoidProduct.BlockTriangular.prefix_no_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.prefix_no_change

/-- info: 'MonoidProduct.BlockTriangular.suffix_no_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.suffix_no_change

/-- info: 'MonoidProduct.BlockTriangular.pathPattern_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.pathPattern_valid

/-- info: 'MonoidProduct.BlockTriangular.clusterVal_pathPattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.clusterVal_pathPattern

/-- info: 'MonoidProduct.BlockTriangular.tpathWeight_le_patternObjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.tpathWeight_le_patternObjective

/-- info: 'MonoidProduct.BlockTriangular.Pattern.strict_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Pattern.strict_shift

/-- info: 'MonoidProduct.BlockTriangular.Pattern.Valid.nc_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.Pattern.Valid.nc_lt

/-- info: 'MonoidProduct.BlockTriangular.card_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.card_pattern

/-- info: 'MonoidProduct.BlockTriangular.wordMat_eq_sup_patternObjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.wordMat_eq_sup_patternObjective

/-- info: 'MonoidProduct.BlockTriangular.wordMat_entry_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.wordMat_entry_cases

/-- info: 'MonoidProduct.BlockTriangular.exists_stream_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.exists_stream_reduction

/-- info: 'MonoidProduct.BlockTriangular.StreamChecks.orderedObjective_eq_bot_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.StreamChecks.orderedObjective_eq_bot_of_lt

/-- info: 'MonoidProduct.BlockTriangular.StreamChecks.orderedObjective_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.StreamChecks.orderedObjective_zero

/-- info: 'MonoidProduct.BlockTriangular.StreamChecks.letterAt_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.StreamChecks.letterAt_neg

/-- info: 'MonoidProduct.BlockTriangular.StreamChecks.letterAt_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.StreamChecks.letterAt_length

/-- info: 'MonoidProduct.BlockTriangular.StreamChecks.window_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.StreamChecks.window_zero_left

/-- info: 'MonoidProduct.BlockTriangular.StreamChecks.strict_shift_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.StreamChecks.strict_shift_example

/-- info: 'MonoidProduct.BlockTriangular.StreamChecks.endpoint_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.StreamChecks.endpoint_self

/-- info: 'MonoidProduct.BlockTriangular.StreamChecks.endpoint_one_letter_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.StreamChecks.endpoint_one_letter_gap

/-- info: 'MonoidProduct.BlockTriangular.StreamChecks.isSel_sel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.StreamChecks.isSel_sel

/-- info: 'MonoidProduct.BlockTriangular.StreamChecks.vals_sel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.StreamChecks.vals_sel

/-- info: 'MonoidProduct.BlockTriangular.StreamChecks.ncl_sel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.StreamChecks.ncl_sel

/-- info: 'MonoidProduct.BlockTriangular.StreamChecks.cval_sel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.StreamChecks.cval_sel

/-- info: 'MonoidProduct.BlockTriangular.StreamChecks.clusters_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.StreamChecks.clusters_example
