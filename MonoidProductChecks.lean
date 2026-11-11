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
import MonoidProduct.Tropical.HiddenAtoms.InterfaceChecks
import MonoidProduct.Tropical.HiddenAtoms.InflationChecks
import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Checks
import MonoidProduct.Tropical.BlockCrossChecks
import MonoidProduct.Tropical.CappedProductChecks
import MonoidProduct.Tropical.ContextualDeletionChecks
import MonoidProduct.Tropical.NeighborBlocksChecks
import MonoidProduct.Tropical.TropicalAdjacentChecks
import MonoidProduct.Tropical.PureAntiMongeChecks
import MonoidProduct.Tropical.PureSwitchingChecks

import MonoidProduct.Tropical.DyadicHullsChecks
import MonoidProduct.Tropical.DyadicCutLocatorChecks
import MonoidProduct.Tropical.PhysicalBlocksChecks
import MonoidProduct.Tropical.ExactHistoryChecks
import MonoidProduct.Tropical.DyadicDescentChecks
import MonoidProduct.Tropical.DyadicScansChecks
import MonoidProduct.Tropical.DyadicPhysicalChecks
import MonoidProduct.Tropical.PhysicalLocatorScanChecks
import MonoidProduct.Tropical.DyadicWindowSearchChecks
import MonoidProduct.Tropical.LocalQueryChecks
import MonoidProduct.Tropical.DyadicLocalProductChecks
import MonoidProduct.Tropical.DyadicMidpointChecks
import MonoidProduct.Tropical.LocalQueryReadChecks
import MonoidProduct.Tropical.NodeProgramProfilesChecks
import MonoidProduct.Tropical.SaturationFactorsChecks
import MonoidProduct.Tropical.SaturationFactorsWidthFourChecks
import MonoidProduct.Tropical.WidthThreeChecks
import MonoidProduct.Tropical.WidthThreeProductChecks
import MonoidProduct.Tropical.ExactHistorySupportChecks
import MonoidProduct.Tropical.GapPayloadChecks
import MonoidProduct.Tropical.NeighborORContinuationChecks
import MonoidProduct.Tropical.NeighborORPreparationChecks
import MonoidProduct.Tropical.NeighborSamplingChecks
import MonoidProduct.Tropical.NodeProgramSupportChecks
import MonoidProduct.Tropical.OrderedGapCoverChecks
import MonoidProduct.Tropical.PaidBlockLocatorChecks
import MonoidProduct.Tropical.PaidBlockLocatorSupportChecks
import MonoidProduct.Tropical.ReciprocalWeightChecks
import MonoidProduct.Tropical.DyadicIntegralCutsChecks
import MonoidProduct.Tropical.ExactHistorySupportRandomChecks
import MonoidProduct.Tropical.NeighborBlockGeometryChecks
import MonoidProduct.Tropical.NeighborORRecursionChecks
import MonoidProduct.Tropical.PaidBlockDoublingChecks
import MonoidProduct.Tropical.PaidBlockDoublingMassChecks
import MonoidProduct.Tropical.PaidBlockSentinelsChecks
import MonoidProduct.Tropical.PaidRightContextChecks
import MonoidProduct.Tropical.CappedPathRecordsChecks
import MonoidProduct.Tropical.NeighborAuxiliaryLedgerChecks
import MonoidProduct.Tropical.NeighborAuxiliaryPublicSeedsChecks
import MonoidProduct.Tropical.NeighborLocalAlgorithmChecks
import MonoidProduct.Tropical.NeighborNestedSeedsChecks
import MonoidProduct.Tropical.NeighborPrimaryHistoryChecks
import MonoidProduct.Tropical.PaidBlockAccessChecks
import MonoidProduct.Tropical.PaidCanonicalPayloadChecks
import MonoidProduct.Tropical.PublicCellSeedsChecks
import MonoidProduct.Tropical.PublicCentralSeedsChecks
import MonoidProduct.Tropical.CappedChunkPathsChecks
import MonoidProduct.Tropical.NeighborContinuationCasesChecks
import MonoidProduct.Tropical.PaidAuxiliaryCallsChecks
import MonoidProduct.Tropical.PaidHullPathsChecks
import MonoidProduct.Tropical.PaidNeighborCallsChecks
import MonoidProduct.Tropical.PaidPhysicalPayloadChecks
import MonoidProduct.Tropical.PaidBlockValidationChecks
import MonoidProduct.Tropical.PaidGapPathsChecks
import MonoidProduct.Tropical.PaidPrimaryHistoryChecks
import MonoidProduct.Tropical.PaidRetainedHostsChecks
import MonoidProduct.Tropical.PaidValidationMassChecks

import MonoidProduct.Tropical.PaidAuxiliaryHistoryChecks
import MonoidProduct.Tropical.PaidBlockTablesChecks
import MonoidProduct.Tropical.PaidCanonicalContextChecks
import MonoidProduct.Tropical.PaidContextTablesChecks
import MonoidProduct.Tropical.PaidDerivedAuxiliaryChecks
import MonoidProduct.Tropical.PaidGapTablesChecks
import MonoidProduct.Tropical.PaidRichValidationChecks
import MonoidProduct.Tropical.PaidTileTablesChecks
import MonoidProduct.Tropical.NeighborGatedContinuationChecks
import MonoidProduct.Tropical.PaidDescriptorPayloadChecks
import MonoidProduct.Tropical.PaidFinalBlockMassChecks
import MonoidProduct.Tropical.PaidFinalValidationChecks
import MonoidProduct.Tropical.PaidGatedPrimaryAuxiliaryChecks
import MonoidProduct.Tropical.PaidPrimaryAuxiliaryChecks
import MonoidProduct.Tropical.PaidPrimaryAverageChecks
import MonoidProduct.Tropical.PaidSmallAuxiliaryChecks
import MonoidProduct.Tropical.PaidAllDescriptorPayloadChecks
import MonoidProduct.Tropical.PaidCentralDiscoveryChecks
import MonoidProduct.Tropical.PaidGatedContinuationChecks
import MonoidProduct.Tropical.ExactHistoryFiniteRangeChecks
import MonoidProduct.Tropical.NeighborORPromisedChecks
import MonoidProduct.Tropical.PaidFullPreparationChecks
import MonoidProduct.Tropical.PaidPrimaryPayloadChecks
import MonoidProduct.Tropical.PaidRootCasesChecks
import MonoidProduct.Tropical.PaidTerminationChecks
import MonoidProduct.Tropical.NeighborPromisedSeedsChecks
import MonoidProduct.Tropical.PaidPrimaryTerminationChecks
import MonoidProduct.Tropical.PaidRecursionBudgetChecks
import MonoidProduct.Tropical.PaidSharedWeightsChecks
import MonoidProduct.Tropical.PaidShortHostChecks
import MonoidProduct.Tropical.PaidStatePromisesChecks
import MonoidProduct.Tropical.PaidShortBaseChecks
import MonoidProduct.Tropical.PaidRootThresholdChecks
import MonoidProduct.Tropical.PaidNonBaseContinuationChecks
import MonoidProduct.Tropical.PaidNonBaseRecursionChecks
import MonoidProduct.Tropical.PaidRecursiveProfileChecks
import MonoidProduct.Tropical.PaidRootCompositionChecks
import MonoidProduct.Tropical.PaidThresholdAllLengthsChecks
import MonoidProduct.Tropical.PaidThresholdPaddingChecks
import MonoidProduct.Tropical.PaidWidthFourThresholdChecks
import MonoidProduct.Tropical.CanonicalFirstTransitionChecks
import MonoidProduct.Tropical.FiniteScalarValidationChecks
import MonoidProduct.Tropical.FiniteThresholdBottomChecks
import MonoidProduct.Tropical.FiniteTiePerturbationChecks
import MonoidProduct.Tropical.ProperProductInterfaceChecks
import MonoidProduct.Tropical.PureOptimizationSplitChecks
import MonoidProduct.Tropical.WidthFiveLocalAccessChecks
import MonoidProduct.Tropical.WidthFourCanonicalChecks
import MonoidProduct.Tropical.WidthFourCanonicalSemanticsChecks
import MonoidProduct.Tropical.WidthFourCrossingCallsChecks
import MonoidProduct.Tropical.WidthFourEntryAlphabetChecks
import MonoidProduct.Tropical.WidthFourFullProductChecks
import MonoidProduct.Tropical.WidthFourNativeScheduleChecks
import MonoidProduct.Tropical.WidthFourPathCodesChecks
import MonoidProduct.Tropical.WidthFourScalarAllLengthsChecks
import MonoidProduct.Tropical.WidthFourScalarOptimizerChecks
import MonoidProduct.Tropical.WidthFourScalarTreeChecks
import MonoidProduct.Tropical.WidthFourScalarValuesChecks
import MonoidProduct.Tropical.GenericCanonicalChecks
import MonoidProduct.Tropical.GenericScalarChecks
import MonoidProduct.Tropical.PureTransitionCodesChecks
import MonoidProduct.Tropical.PureTransitionProductChecks
import MonoidProduct.Tropical.WidthParametricCanonicalChecks
import MonoidProduct.Tropical.WidthParametricCoefficientChecks
import MonoidProduct.Tropical.WidthParametricPathInstancesChecks
import MonoidProduct.Tropical.WidthParametricPathTablesChecks
import MonoidProduct.Tropical.WidthParametricPayloadChecks
import MonoidProduct.Tropical.WidthParametricPayloadValidationChecks
import MonoidProduct.Tropical.ParametricContextTablesChecks
import MonoidProduct.Tropical.ParametricDescriptorPayloadChecks
import MonoidProduct.Tropical.ParametricDescriptorPayloadFinalChecks
import MonoidProduct.Tropical.ParametricDescriptorPayloadRichChecks
import MonoidProduct.Tropical.ParametricFinalWitnessTablesChecks
import MonoidProduct.Tropical.ParametricNonBaseContinuationChecks
import MonoidProduct.Tropical.ParametricNonBaseDataChecks
import MonoidProduct.Tropical.ParametricNonBaseRecursionChecks
import MonoidProduct.Tropical.ParametricPaidHistoryAuxiliaryChecks
import MonoidProduct.Tropical.ParametricPaidHistoryChecks
import MonoidProduct.Tropical.ParametricPaidHistoryFullAuxiliaryChecks
import MonoidProduct.Tropical.ParametricPaidHistoryFullBlocksChecks
import MonoidProduct.Tropical.ParametricPaidHistoryFullPreparationChecks
import MonoidProduct.Tropical.ParametricPaidHistoryFullPrimaryChecks
import MonoidProduct.Tropical.ParametricPreparationBudgetChecks
import MonoidProduct.Tropical.ParametricRecursionBudgetChecks
import MonoidProduct.Tropical.ParametricRecursiveProfileChecks
import MonoidProduct.Tropical.ParametricRootCasesChecks
import MonoidProduct.Tropical.ParametricRootCompositionChecks
import MonoidProduct.Tropical.ParametricRootThresholdChecks
import MonoidProduct.Tropical.ParametricShortBaseChecks
import MonoidProduct.Tropical.ParametricShortHostChecks
import MonoidProduct.Tropical.ParametricTerminationBlocksChecks
import MonoidProduct.Tropical.ParametricTerminationChecks
import MonoidProduct.Tropical.ParametricTerminationPrimaryChecks
import MonoidProduct.Tropical.ParametricThresholdAllLengthsChecks
import MonoidProduct.Tropical.ParametricThresholdDyadicChecks
import MonoidProduct.Tropical.ParametricThresholdPaddingChecks
import MonoidProduct.Tropical.ParametricWitnessAssemblyChecks
import MonoidProduct.Tropical.PureWidthInductionChecks
import MonoidProduct.Tropical.PureWidthRecurrenceChecks
import MonoidProduct.Tropical.WidthCanonicalTableBoundaryChecks
import MonoidProduct.Tropical.WidthCanonicalTableChecks
import MonoidProduct.Tropical.UtriChainChecks
import MonoidProduct.Tropical.UtriChainQueryChecks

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

/-- info: 'MonoidProduct.tpathSwap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.tpathSwap_zero

/-- info: 'MonoidProduct.tpathSwap_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.tpathSwap_last

/-- info: 'MonoidProduct.tpathWeight_swap_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.tpathWeight_swap_add

/-- info: 'MonoidProduct.pure_linProd_antiMonge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.pure_linProd_antiMonge

/-- info: 'MonoidProduct.pure_linProd_uncrossed_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.pure_linProd_uncrossed_ne_bot

/-- info: 'MonoidProduct.Tropical.Deletion.boundaryDelete_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.boundaryDelete_le

/-- info: 'MonoidProduct.Tropical.Deletion.boundaryDelete_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.boundaryDelete_diag

/-- info: 'MonoidProduct.Tropical.Deletion.boundaryDelete_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.boundaryDelete_row

/-- info: 'MonoidProduct.Tropical.Deletion.boundaryDelete_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.boundaryDelete_col

/-- info: 'MonoidProduct.Tropical.Deletion.boundaryDelete_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.boundaryDelete_top

/-- info: 'MonoidProduct.Tropical.Deletion.boundaryDelete_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.boundaryDelete_interior

/-- info: 'MonoidProduct.Tropical.Deletion.isUtri_boundaryDelete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.isUtri_boundaryDelete

/-- info: 'MonoidProduct.Tropical.Deletion.context_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.context_term_le

/-- info: 'MonoidProduct.Tropical.Deletion.context_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.context_le_iff

/-- info: 'MonoidProduct.Tropical.Deletion.interior_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.interior_term_le

/-- info: 'MonoidProduct.Tropical.Deletion.boundaryDelete_context_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.boundaryDelete_context_le_iff

/-- info: 'MonoidProduct.Tropical.Deletion.boundaryDelete_context_gt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.boundaryDelete_context_gt_iff

/-- info: 'MonoidProduct.switchingValue_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.switchingValue_ne_bot

/-- info: 'MonoidProduct.switchingBound_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.switchingBound_ne_bot

/-- info: 'MonoidProduct.le_switchingValue_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.le_switchingValue_iff

/-- info: 'MonoidProduct.IsPure.switchingBound_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.IsPure.switchingBound_eq_bot

/-- info: 'MonoidProduct.pure_linProd_subentry_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.pure_linProd_subentry_ne_bot

/-- info: 'MonoidProduct.pure_linProd_le_switchingBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.pure_linProd_le_switchingBound

/-- info: 'MonoidProduct.pure_linProd_switchingBound_widen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.pure_linProd_switchingBound_widen

/-- info: 'MonoidProduct.pure_linProd_switchingBound_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.pure_linProd_switchingBound_isLeast

/-- info: 'MonoidProduct.switchingBound_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.switchingBound_diag

/-- info: 'MonoidProduct.pure_linProd_switchingBound_le_selfCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.pure_linProd_switchingBound_le_selfCross

/-- info: 'MonoidProduct.pure_linProd_switchingBound_tmul_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.pure_linProd_switchingBound_tmul_right

/-- info: 'MonoidProduct.pure_linProd_switchingBound_tmul_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.pure_linProd_switchingBound_tmul_left

/-- info: 'MonoidProduct.pureSwitching_linProd_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.pureSwitching_linProd_append

/-- info: 'MonoidProduct.pure_linProd_switchingBound_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.pure_linProd_switchingBound_extend

/-- info: 'MonoidProduct.switchingBound_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.switchingBound_threshold

/-- info: 'MonoidProduct.pure_linProd_switchingBound_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.pure_linProd_switchingBound_threshold

/-- info: 'MonoidProduct.Tropical.Deletion.pure_saturation_deletion_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.pure_saturation_deletion_inequality

/-- info: 'MonoidProduct.Tropical.Deletion.pure_saturation_context_gt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.pure_saturation_context_gt_iff

/-- info: 'MonoidProduct.Tropical.Deletion.pure_saturation_selfCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.pure_saturation_selfCross

/-- info: 'MonoidProduct.Tropical.Deletion.block_entry_le_linProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.block_entry_le_linProd

/-- info: 'MonoidProduct.Tropical.Deletion.block_cross_le_linProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.block_cross_le_linProd

/-- info: 'MonoidProduct.Tropical.Deletion.boundaryDelete_linProd_context_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.boundaryDelete_linProd_context_le_iff

/-- info: 'MonoidProduct.Tropical.Deletion.boundaryDelete_linProd_le_of_cross_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.boundaryDelete_linProd_le_of_cross_le

/-- info: 'MonoidProduct.Tropical.Deletion.linProd_le_iff_block_cross_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.linProd_le_iff_block_cross_le

/-- info: 'MonoidProduct.Tropical.Deletion.linProd_gt_iff_block_cross_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.linProd_gt_iff_block_cross_gt

/-- info: 'MonoidProduct.Tropical.Adjacent.self_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Adjacent.self_finite

/-- info: 'MonoidProduct.Tropical.Adjacent.row_monotone_of_no_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Adjacent.row_monotone_of_no_adjacent

/-- info: 'MonoidProduct.Tropical.Adjacent.cross_le_of_no_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Adjacent.cross_le_of_no_adjacent

/-- info: 'MonoidProduct.Tropical.Adjacent.hasCross_iff_hasAdjacentCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Adjacent.hasCross_iff_hasAdjacentCross

/-- info: 'MonoidProduct.Tropical.Adjacent.internal_or_cross_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Adjacent.internal_or_cross_iff

/-- info: 'MonoidProduct.Tropical.Deletion.linProd_gt_iff_adjacent_cross_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.linProd_gt_iff_adjacent_cross_gt

/-- info: 'MonoidProduct.Tropical.Deletion.pure_blocks_gt_iff_neighbor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.Deletion.pure_blocks_gt_iff_neighbor

/-- info: 'MonoidProduct.Tropical.CappedProduct.capValue_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.capValue_bot

/-- info: 'MonoidProduct.Tropical.CappedProduct.capValue_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.capValue_of_gt

/-- info: 'MonoidProduct.Tropical.CappedProduct.capValue_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.capValue_of_le

/-- info: 'MonoidProduct.Tropical.CappedProduct.capValue_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.capValue_idempotent

/-- info: 'MonoidProduct.Tropical.CappedProduct.capValue_gt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.capValue_gt_iff

/-- info: 'MonoidProduct.Tropical.CappedProduct.capValue_ne_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.capValue_ne_bot_iff

/-- info: 'MonoidProduct.Tropical.CappedProduct.capValue_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.capValue_sup

/-- info: 'MonoidProduct.Tropical.CappedProduct.capValue_finset_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.capValue_finset_sup

/-- info: 'MonoidProduct.Tropical.CappedProduct.cap_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cap_top

/-- info: 'MonoidProduct.Tropical.CappedProduct.cap_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cap_proper

/-- info: 'MonoidProduct.Tropical.CappedProduct.cap_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cap_diag

/-- info: 'MonoidProduct.Tropical.CappedProduct.cap_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cap_idempotent

/-- info: 'MonoidProduct.Tropical.CappedProduct.isUtri_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.isUtri_cap

/-- info: 'MonoidProduct.Tropical.CappedProduct.cap_tone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cap_tone

/-- info: 'MonoidProduct.Tropical.CappedProduct.cap_top_gt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cap_top_gt_iff

/-- info: 'MonoidProduct.Tropical.CappedProduct.cap_top_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cap_top_of_gt

/-- info: 'MonoidProduct.Tropical.CappedProduct.cap_top_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cap_top_of_le

/-- info: 'MonoidProduct.Tropical.CappedProduct.cap_top_ne_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cap_top_ne_bot_iff

/-- info: 'MonoidProduct.Tropical.CappedProduct.tmul_cap_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.tmul_cap_proper

/-- info: 'MonoidProduct.Tropical.CappedProduct.capValue_tmul_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.capValue_tmul_top

/-- info: 'MonoidProduct.Tropical.CappedProduct.cap_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cap_tmul

/-- info: 'MonoidProduct.Tropical.CappedProduct.cap_tmul_cap_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cap_tmul_cap_left

/-- info: 'MonoidProduct.Tropical.CappedProduct.cap_tmul_cap_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cap_tmul_cap_right

/-- info: 'MonoidProduct.Tropical.CappedProduct.isUtri_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.isUtri_mul

/-- info: 'MonoidProduct.Tropical.CappedProduct.mul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.mul_assoc

/-- info: 'MonoidProduct.Tropical.CappedProduct.tone_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.tone_mul

/-- info: 'MonoidProduct.Tropical.CappedProduct.mul_tone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.mul_tone

/-- info: 'MonoidProduct.Tropical.CappedProduct.cappedLinProd_eq_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cappedLinProd_eq_cap

/-- info: 'MonoidProduct.Tropical.CappedProduct.isUtri_cappedLinProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.isUtri_cappedLinProd

/-- info: 'MonoidProduct.Tropical.CappedProduct.cappedLinProd_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cappedLinProd_proper

/-- info: 'MonoidProduct.Tropical.CappedProduct.cappedLinProd_top_gt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cappedLinProd_top_gt_iff

/-- info: 'MonoidProduct.Tropical.CappedProduct.cappedLinProd_top_ne_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cappedLinProd_top_ne_bot_iff

/-- info: 'MonoidProduct.Tropical.CappedProduct.cappedLinProd_top_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cappedLinProd_top_of_gt

/-- info: 'MonoidProduct.Tropical.CappedProduct.cappedLinProd_exists_original_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cappedLinProd_exists_original_path

/-! ## Block upper triangular max-plus products: profile composition, the diagonal family and the hidden-atom interface -/

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasProfile.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasProfile.nonneg

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasProfile.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasProfile.pair

/-- info: 'MonoidProduct.Tropical.ExactHistory.substDual_sum_u_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.substDual_sum_u_sq

/-- info: 'MonoidProduct.Tropical.ExactHistory.substDual_sum_v_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.substDual_sum_v_sq

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasProfile.substitute_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasProfile.substitute_weighted

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasProfile.substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasProfile.substitute

/-- info: 'MonoidProduct.BlockTriangular.DiagonalRootFamily.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.DiagonalRootFamily.nonneg

/-- info: 'MonoidProduct.BlockTriangular.DiagonalRootFamily.window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.DiagonalRootFamily.window

/-- info: 'MonoidProduct.BlockTriangular.DiagonalRootFamily.promise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.DiagonalRootFamily.promise

/-- info: 'MonoidProduct.BlockTriangular.DiagonalRootFamily.diagonal_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.DiagonalRootFamily.diagonal_window

/-- info: 'MonoidProduct.BlockTriangular.DiagonalRootFamily.diagonal_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.BlockTriangular.DiagonalRootFamily.diagonal_full

/-- info: 'MonoidProduct.HiddenAtoms.Partition.lo_le_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.lo_le_of_mem

/-- info: 'MonoidProduct.HiddenAtoms.Partition.le_hi_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.le_hi_of_mem

/-- info: 'MonoidProduct.HiddenAtoms.Partition.le_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.le_start

/-- info: 'MonoidProduct.HiddenAtoms.Partition.start_le_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.start_le_self

/-- info: 'MonoidProduct.HiddenAtoms.Partition.start_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.start_mem

/-- info: 'MonoidProduct.HiddenAtoms.Partition.lo_le_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.lo_le_start

/-- info: 'MonoidProduct.HiddenAtoms.Partition.stop_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.stop_le

/-- info: 'MonoidProduct.HiddenAtoms.Partition.stop_le_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.stop_le_hi

/-- info: 'MonoidProduct.HiddenAtoms.Partition.stop_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.stop_mem

/-- info: 'MonoidProduct.HiddenAtoms.Partition.lt_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.lt_stop

/-- info: 'MonoidProduct.HiddenAtoms.Partition.not_mem_of_lt_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.not_mem_of_lt_of_lt

/-- info: 'MonoidProduct.HiddenAtoms.Partition.start_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.start_eq_of

/-- info: 'MonoidProduct.HiddenAtoms.Partition.stop_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.stop_eq_of

/-- info: 'MonoidProduct.HiddenAtoms.Partition.start_stop_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.start_stop_eq_of

/-- info: 'MonoidProduct.HiddenAtoms.Partition.start_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.start_of_mem

/-- info: 'MonoidProduct.HiddenAtoms.Partition.start_lt_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.start_lt_stop

/-- info: 'MonoidProduct.HiddenAtoms.Partition.mass_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.mass_pos

/-- info: 'MonoidProduct.HiddenAtoms.Partition.start_eq_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.start_eq_start

/-- info: 'MonoidProduct.HiddenAtoms.Partition.stop_eq_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.stop_eq_stop

/-- info: 'MonoidProduct.HiddenAtoms.Partition.stop_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.stop_start

/-- info: 'MonoidProduct.HiddenAtoms.Partition.mem_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.mem_starts

/-- info: 'MonoidProduct.HiddenAtoms.Partition.mass_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.mass_of_mem

/-- info: 'MonoidProduct.HiddenAtoms.Partition.start_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.start_eq_iff

/-- info: 'MonoidProduct.HiddenAtoms.Partition.sum_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.sum_mass

/-- info: 'MonoidProduct.HiddenAtoms.Partition.start_lt_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.start_lt_center

/-- info: 'MonoidProduct.HiddenAtoms.Partition.center_lt_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.center_lt_stop

/-- info: 'MonoidProduct.HiddenAtoms.Partition.mem_candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.mem_candidates

/-- info: 'MonoidProduct.HiddenAtoms.Partition.candidates_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.candidates_subset

/-- info: 'MonoidProduct.HiddenAtoms.Partition.min'_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.min'_congr

/-- info: 'MonoidProduct.HiddenAtoms.Partition.max'_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.max'_congr

/-- info: 'MonoidProduct.HiddenAtoms.Partition.firstIn_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.firstIn_congr

/-- info: 'MonoidProduct.HiddenAtoms.Partition.lastIn_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.lastIn_congr

/-- info: 'MonoidProduct.HiddenAtoms.Partition.firstIn_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.firstIn_eq_some

/-- info: 'MonoidProduct.HiddenAtoms.Partition.lastIn_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.lastIn_eq_some

/-- info: 'MonoidProduct.HiddenAtoms.Partition.firstIn_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.firstIn_eq_none_iff

/-- info: 'MonoidProduct.HiddenAtoms.Partition.lastIn_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.lastIn_eq_none_iff

/-- info: 'MonoidProduct.HiddenAtoms.Partition.firstIn_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.firstIn_eq_of

/-- info: 'MonoidProduct.HiddenAtoms.Partition.lastIn_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.lastIn_eq_of

/-- info: 'MonoidProduct.HiddenAtoms.Partition.candidates_clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.candidates_clip

/-- info: 'MonoidProduct.HiddenAtoms.Partition.firstIn_clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.firstIn_clip

/-- info: 'MonoidProduct.HiddenAtoms.Partition.lastIn_clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.lastIn_clip

/-- info: 'MonoidProduct.HiddenAtoms.Partition.comap_locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.comap_locate

/-- info: 'MonoidProduct.HiddenAtoms.Partition.comap_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.comap_mass

/-- info: 'MonoidProduct.HiddenAtoms.Partition.comap_firstIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.comap_firstIn

/-- info: 'MonoidProduct.HiddenAtoms.Partition.comap_lastIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.comap_lastIn

/-- info: 'MonoidProduct.HiddenAtoms.Partition.mem_restrict_bd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.mem_restrict_bd

/-- info: 'MonoidProduct.HiddenAtoms.Partition.restrict_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.restrict_start

/-- info: 'MonoidProduct.HiddenAtoms.Partition.restrict_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.restrict_stop

/-- info: 'MonoidProduct.HiddenAtoms.Partition.restrict_locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.restrict_locate

/-- info: 'MonoidProduct.HiddenAtoms.Partition.restrict_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.restrict_mass

/-- info: 'MonoidProduct.HiddenAtoms.Partition.le_of_le_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.le_of_le_center

/-- info: 'MonoidProduct.HiddenAtoms.Partition.lt_of_center_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.lt_of_center_lt

/-- info: 'MonoidProduct.HiddenAtoms.Partition.restrict_candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.restrict_candidates

/-- info: 'MonoidProduct.HiddenAtoms.Partition.restrict_locate_of_mem_candidates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.restrict_locate_of_mem_candidates

/-- info: 'MonoidProduct.HiddenAtoms.Partition.restrict_firstIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.restrict_firstIn

/-- info: 'MonoidProduct.HiddenAtoms.Partition.restrict_lastIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.restrict_lastIn

/-- info: 'MonoidProduct.HiddenAtoms.Partition.padRight_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.padRight_start

/-- info: 'MonoidProduct.HiddenAtoms.Partition.padRight_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.padRight_stop

/-- info: 'MonoidProduct.HiddenAtoms.Partition.padRight_locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.padRight_locate

/-- info: 'MonoidProduct.HiddenAtoms.Partition.padRight_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.padRight_mass

/-- info: 'MonoidProduct.HiddenAtoms.Partition.padRight_locate_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.padRight_locate_pad

/-- info: 'MonoidProduct.HiddenAtoms.Partition.padRight_mass_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.padRight_mass_pad

/-- info: 'MonoidProduct.HiddenAtoms.Partition.padRight_mem_candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.padRight_mem_candidates

/-- info: 'MonoidProduct.HiddenAtoms.Partition.padRight_firstIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.padRight_firstIn

/-- info: 'MonoidProduct.HiddenAtoms.Partition.padRight_lastIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.padRight_lastIn

/-- info: 'MonoidProduct.HiddenAtoms.Partition.refine_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.refine_start

/-- info: 'MonoidProduct.HiddenAtoms.Partition.refine_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.refine_stop

/-- info: 'MonoidProduct.HiddenAtoms.Partition.refine_locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.refine_locate

/-- info: 'MonoidProduct.HiddenAtoms.Partition.refine_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.refine_mass

/-- info: 'MonoidProduct.HiddenAtoms.Partition.refine_stop_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.refine_stop_mul

/-- info: 'MonoidProduct.HiddenAtoms.Partition.refine_candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.refine_candidates

/-- info: 'MonoidProduct.HiddenAtoms.Partition.scaleOut_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.scaleOut_injective

/-- info: 'MonoidProduct.HiddenAtoms.Partition.refine_locate_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.refine_locate_mul

/-- info: 'MonoidProduct.HiddenAtoms.Partition.refine_firstIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.refine_firstIn

/-- info: 'MonoidProduct.HiddenAtoms.Partition.refine_lastIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.refine_lastIn

/-- info: 'MonoidProduct.HiddenAtoms.Partition.floor_mem_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.floor_mem_atom

/-- info: 'MonoidProduct.HiddenAtoms.Partition.floor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.floor_spec

/-- info: 'MonoidProduct.HiddenAtoms.Partition.rightClosed_mem_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.rightClosed_mem_atom

/-- info: 'MonoidProduct.HiddenAtoms.Partition.rightClosed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.rightClosed_spec

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasLocator.atomAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasLocator.atomAt

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasLocator.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasLocator.comap

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasScanner.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasScanner.comap

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasStrongInterface.comap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasStrongInterface.comap

/-- info: 'MonoidProduct.HiddenAtoms.Partition.hasProfile_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.hasProfile_of_isEmpty

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasLocator.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasLocator.restrict

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasScanner.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasScanner.restrict

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasStrongInterface.restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasStrongInterface.restrict

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasLocator.padRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasLocator.padRight

/-- info: 'MonoidProduct.HiddenAtoms.Partition.firstIn_fst_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.firstIn_fst_lt

/-- info: 'MonoidProduct.HiddenAtoms.Partition.or_pad_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.or_pad_iff

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasScanner.padRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasScanner.padRight

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasStrongInterface.padRight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasStrongInterface.padRight

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasLocator.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasLocator.refine

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasScanner.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasScanner.refine

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasStrongInterface.refine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasStrongInterface.refine

/-- info: 'MonoidProduct.HiddenAtoms.hasProfile_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.hasProfile_read

/-- info: 'MonoidProduct.HiddenAtoms.hasProfile_of_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.hasProfile_of_read

/-- info: 'MonoidProduct.HiddenAtoms.unit_mem_bd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.unit_mem_bd

/-- info: 'MonoidProduct.HiddenAtoms.unit_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.unit_start

/-- info: 'MonoidProduct.HiddenAtoms.unit_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.unit_stop

/-- info: 'MonoidProduct.HiddenAtoms.unit_locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.unit_locate

/-- info: 'MonoidProduct.HiddenAtoms.unit_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.unit_mass

/-- info: 'MonoidProduct.HiddenAtoms.unit_candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.unit_candidates

/-- info: 'MonoidProduct.HiddenAtoms.unit_hasLocator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.unit_hasLocator

/-- info: 'MonoidProduct.HiddenAtoms.unit_hasScanner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.unit_hasScanner

/-- info: 'MonoidProduct.HiddenAtoms.unit_hasStrongInterface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.unit_hasStrongInterface

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.ex_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.ex_atom

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.ex_locate_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.ex_locate_cut

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.ex_locate_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.ex_locate_inside

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.ex_stop0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.ex_stop0

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.ex_stop1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.ex_stop1

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.ex_stop9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.ex_stop9

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.ex_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.ex_starts

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.ex_sum_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.ex_sum_mass

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.ex_mem_candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.ex_mem_candidates

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.ex_huge_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.ex_huge_excluded

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.ex_small_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.ex_small_found

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.ex_clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.ex_clip

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.ex_radius_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.ex_radius_zero

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.ex_rightClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.ex_rightClosed

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.ex_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.ex_pad

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.ex_refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.ex_refine

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.pair_hasLocator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.pair_hasLocator

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.two_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.two_reads

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.substitute_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.substitute_example

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.diagonalRootFamily_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.diagonalRootFamily_unit

/-- info: 'MonoidProduct.HiddenAtoms.InterfaceChecks.diagonal_window_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InterfaceChecks.diagonal_window_empty


/-! ## Block upper triangular max-plus products: fixed-neighbourhood closure by mass inflation -/

/-- info: 'MonoidProduct.HiddenAtoms.Partition.stop_of_hi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.stop_of_hi_le

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_mem

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_le_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_le_hi

/-- info: 'MonoidProduct.HiddenAtoms.Partition.lt_nextB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.lt_nextB

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_of_hi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_of_hi_le

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_le

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_mono

/-- info: 'MonoidProduct.HiddenAtoms.Partition.le_nextB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.le_nextB

/-- info: 'MonoidProduct.HiddenAtoms.Partition.prevB_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.prevB_mem

/-- info: 'MonoidProduct.HiddenAtoms.Partition.lo_le_prevB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.lo_le_prevB

/-- info: 'MonoidProduct.HiddenAtoms.Partition.prevB_of_le_lo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.prevB_of_le_lo

/-- info: 'MonoidProduct.HiddenAtoms.Partition.prevB_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.prevB_lt

/-- info: 'MonoidProduct.HiddenAtoms.Partition.prevB_le_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.prevB_le_self

/-- info: 'MonoidProduct.HiddenAtoms.Partition.le_prevB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.le_prevB

/-- info: 'MonoidProduct.HiddenAtoms.Partition.prevB_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.prevB_mono

/-- info: 'MonoidProduct.HiddenAtoms.Partition.prevB_nextB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.prevB_nextB

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_prevB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_prevB

/-- info: 'MonoidProduct.HiddenAtoms.Partition.not_mem_between_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.not_mem_between_next

/-- info: 'MonoidProduct.HiddenAtoms.Partition.not_mem_between_prev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.not_mem_between_prev

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_iter_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_iter_mem

/-- info: 'MonoidProduct.HiddenAtoms.Partition.prevB_iter_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.prevB_iter_mem

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_iter_le_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_iter_le_succ

/-- info: 'MonoidProduct.HiddenAtoms.Partition.prevB_iter_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.prevB_iter_succ_le

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_iter_mono_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_iter_mono_k

/-- info: 'MonoidProduct.HiddenAtoms.Partition.prevB_iter_anti_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.prevB_iter_anti_k

/-- info: 'MonoidProduct.HiddenAtoms.Partition.prevB_iter_le_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.prevB_iter_le_self

/-- info: 'MonoidProduct.HiddenAtoms.Partition.self_le_nextB_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.self_le_nextB_iter

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_iter_le_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_iter_le_hi

/-- info: 'MonoidProduct.HiddenAtoms.Partition.lo_le_prevB_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.lo_le_prevB_iter

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_iter_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_iter_succ

/-- info: 'MonoidProduct.HiddenAtoms.Partition.prevB_iter_nextB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.prevB_iter_nextB

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflY_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflY_mono

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflY_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflY_lt

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflY_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflY_injective

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflY_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflY_bounds

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflMass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflMass_eq

/-- info: 'MonoidProduct.HiddenAtoms.Partition.prevB_iter_lo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.prevB_iter_lo

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_iter_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_iter_hi

/-- info: 'MonoidProduct.HiddenAtoms.Partition.sub_le_inflY_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.sub_le_inflY_sub

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflY_host_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflY_host_bounds

/-- info: 'MonoidProduct.HiddenAtoms.Partition.preY_inflY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.preY_inflY

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflate_lo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflate_lo_eq

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflate_hi_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflate_hi_eq

/-- info: 'MonoidProduct.HiddenAtoms.Partition.mem_inflate_bd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.mem_inflate_bd

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflate_locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflate_locate

/-- info: 'MonoidProduct.HiddenAtoms.Partition.exists_inflate_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.exists_inflate_atom

/-- info: 'MonoidProduct.HiddenAtoms.Partition.mem_inflate_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.mem_inflate_starts

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflate_stop_inflY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflate_stop_inflY

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflate_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflate_mass

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflate_eligible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflate_eligible_iff

/-- info: 'MonoidProduct.HiddenAtoms.Partition.mem_inflate_candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.mem_inflate_candidates

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflate_firstIn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflate_firstIn_eq

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflate_lastIn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflate_lastIn_eq

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflate_scan_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflate_scan_none

/-- info: 'MonoidProduct.HiddenAtoms.Partition.center_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.center_of_mem

/-- info: 'MonoidProduct.HiddenAtoms.Partition.mass_eq_nextB_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.mass_eq_nextB_sub

/-- info: 'MonoidProduct.HiddenAtoms.Partition.center_lt_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.center_lt_of_lt

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_lt_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_lt_center

/-- info: 'MonoidProduct.HiddenAtoms.Partition.stepR_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.stepR_eq

/-- info: 'MonoidProduct.HiddenAtoms.Partition.stepL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.stepL_eq

/-- info: 'MonoidProduct.HiddenAtoms.Partition.walkR_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.walkR_succ

/-- info: 'MonoidProduct.HiddenAtoms.Partition.walkL_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.walkL_succ

/-- info: 'MonoidProduct.HiddenAtoms.Partition.walkR_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.walkR_length_le

/-- info: 'MonoidProduct.HiddenAtoms.Partition.walkL_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.walkL_length_le

/-- info: 'MonoidProduct.HiddenAtoms.Partition.walkR_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.walkR_get

/-- info: 'MonoidProduct.HiddenAtoms.Partition.walkR_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.walkR_stop

/-- info: 'MonoidProduct.HiddenAtoms.Partition.walkL_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.walkL_get

/-- info: 'MonoidProduct.HiddenAtoms.Partition.walkL_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.walkL_stop

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_iter_prevB_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_iter_prevB_iter

/-- info: 'MonoidProduct.HiddenAtoms.Partition.segment_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.segment_cert

/-- info: 'MonoidProduct.HiddenAtoms.Partition.hasProfile_walkR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.hasProfile_walkR

/-- info: 'MonoidProduct.HiddenAtoms.Partition.hasProfile_walkL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.hasProfile_walkL

/-- info: 'MonoidProduct.HiddenAtoms.Partition.segBounds_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.segBounds_length

/-- info: 'MonoidProduct.HiddenAtoms.Partition.Cert.fst_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.Cert.fst_eq

/-- info: 'MonoidProduct.HiddenAtoms.Partition.Cert.snd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.Cert.snd_eq

/-- info: 'MonoidProduct.HiddenAtoms.Partition.Cert.segBounds_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.Cert.segBounds_get

/-- info: 'MonoidProduct.HiddenAtoms.Partition.Cert.segBounds_get_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.Cert.segBounds_get_none

/-- info: 'MonoidProduct.HiddenAtoms.Partition.Cert.head_segBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.Cert.head_segBounds

/-- info: 'MonoidProduct.HiddenAtoms.Partition.Cert.getLast_segBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.Cert.getLast_segBounds

/-- info: 'MonoidProduct.HiddenAtoms.Partition.Cert.prevB_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.Cert.prevB_iter

/-- info: 'MonoidProduct.HiddenAtoms.Partition.Cert.leftBd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.Cert.leftBd_eq

/-- info: 'MonoidProduct.HiddenAtoms.Partition.Cert.rightBd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.Cert.rightBd_eq

/-- info: 'MonoidProduct.HiddenAtoms.Partition.Cert.leftAtom_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.Cert.leftAtom_eq

/-- info: 'MonoidProduct.HiddenAtoms.Partition.Cert.rightAtom_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.Cert.rightAtom_eq

/-- info: 'MonoidProduct.HiddenAtoms.Partition.Cert.start_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.Cert.start_mem

/-- info: 'MonoidProduct.HiddenAtoms.Partition.getD_of_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.getD_of_isSome

/-- info: 'MonoidProduct.HiddenAtoms.Partition.Cert.decYs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.Cert.decYs_eq

/-- info: 'MonoidProduct.HiddenAtoms.Partition.Cert.decYt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.Cert.decYt_eq

/-- info: 'MonoidProduct.HiddenAtoms.Partition.Cert.decW_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.Cert.decW_eq

/-- info: 'MonoidProduct.HiddenAtoms.Partition.exists_nextB_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.exists_nextB_iter

/-- info: 'MonoidProduct.HiddenAtoms.Partition.prevB_iter_nextB_iter'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.prevB_iter_nextB_iter'

/-- info: 'MonoidProduct.HiddenAtoms.Partition.walkR_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.walkR_covers

/-- info: 'MonoidProduct.HiddenAtoms.Partition.walkL_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.walkL_covers

/-- info: 'MonoidProduct.HiddenAtoms.Partition.cast_sub_lt_of_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.cast_sub_lt_of_span

/-- info: 'MonoidProduct.HiddenAtoms.Partition.mass_lt_of_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.mass_lt_of_span

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_iter_walkL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_iter_walkL

/-- info: 'MonoidProduct.HiddenAtoms.Partition.segment_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.segment_length

/-- info: 'MonoidProduct.HiddenAtoms.Partition.Cert.known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.Cert.known

/-- info: 'MonoidProduct.HiddenAtoms.Partition.known_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.known_segment

/-- info: 'MonoidProduct.HiddenAtoms.Partition.known_of_anchor_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.known_of_anchor_left

/-- info: 'MonoidProduct.HiddenAtoms.Partition.known_of_anchor_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.known_of_anchor_right

/-- info: 'MonoidProduct.HiddenAtoms.Partition.center_le_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.center_le_stop

/-- info: 'MonoidProduct.HiddenAtoms.Partition.anchor_of_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.anchor_of_between

/-- info: 'MonoidProduct.HiddenAtoms.Partition.anchorF_of_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.anchorF_of_before

/-- info: 'MonoidProduct.HiddenAtoms.Partition.anchorL_of_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.anchorL_of_after

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_iter_lt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_iter_lt_of

/-- info: 'MonoidProduct.HiddenAtoms.Partition.offset_of_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.offset_of_within

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflY_cast_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflY_cast_bounds

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflY_nextB_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflY_nextB_le

/-- info: 'MonoidProduct.HiddenAtoms.Partition.span_eq_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.span_eq_sub

/-- info: 'MonoidProduct.HiddenAtoms.Partition.firstTarget_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.firstTarget_loc

/-- info: 'MonoidProduct.HiddenAtoms.Partition.lastTarget_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.lastTarget_loc

/-- info: 'MonoidProduct.HiddenAtoms.Partition.mass_le_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.mass_le_span

/-- info: 'MonoidProduct.HiddenAtoms.Partition.covered_of_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.covered_of_offset

/-- info: 'MonoidProduct.HiddenAtoms.Partition.covered_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.covered_first

/-- info: 'MonoidProduct.HiddenAtoms.Partition.covered_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.covered_last

/-- info: 'MonoidProduct.HiddenAtoms.sum_sqrt_two_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.sum_sqrt_two_pow_le

/-- info: 'MonoidProduct.HiddenAtoms.sum_sqrt_two_pow_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.sum_sqrt_two_pow_le_of_le

/-- info: 'MonoidProduct.HiddenAtoms.Partition.locate_eq_of_mem_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.locate_eq_of_mem_starts

/-- info: 'MonoidProduct.HiddenAtoms.Partition.eq_locate_of_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.eq_locate_of_covers

/-- info: 'MonoidProduct.HiddenAtoms.Partition.locate_eq_of_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.locate_eq_of_hits

/-- info: 'MonoidProduct.HiddenAtoms.Partition.hits_of_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.hits_of_mass_le

/-- info: 'MonoidProduct.HiddenAtoms.Partition.not_found_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.not_found_zero

/-- info: 'MonoidProduct.HiddenAtoms.Partition.found_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.found_succ

/-- info: 'MonoidProduct.HiddenAtoms.Partition.exists_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.exists_first

/-- info: 'MonoidProduct.HiddenAtoms.Partition.found_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.found_congr

/-- info: 'MonoidProduct.HiddenAtoms.Partition.history_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.history_eq_iff

/-- info: 'MonoidProduct.HiddenAtoms.Partition.two_pow_le_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.two_pow_le_mass

/-- info: 'MonoidProduct.HiddenAtoms.Partition.stageCost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.stageCost_le

/-- info: 'MonoidProduct.HiddenAtoms.Partition.sum_stageCost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.sum_stageCost_le

/-- info: 'MonoidProduct.HiddenAtoms.Partition.hasProfile_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.hasProfile_stage

/-- info: 'MonoidProduct.HiddenAtoms.Partition.hasProfile_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.hasProfile_history

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasScanner.hasLocator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasScanner.hasLocator

/-- info: 'MonoidProduct.HiddenAtoms.Partition.mass_le_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.mass_le_host

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_iter_succ_of_hi_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_iter_succ_of_hi_le

/-- info: 'MonoidProduct.HiddenAtoms.Partition.prevB_iter_succ_of_le_lo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.prevB_iter_succ_of_le_lo

/-- info: 'MonoidProduct.HiddenAtoms.Partition.nextB_iter_eq_of_locWalkR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.nextB_iter_eq_of_locWalkR

/-- info: 'MonoidProduct.HiddenAtoms.Partition.prevB_iter_eq_of_locWalkL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.prevB_iter_eq_of_locWalkL

/-- info: 'MonoidProduct.HiddenAtoms.Partition.rootCtx_eq_of_locWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.rootCtx_eq_of_locWalk

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasLocator.hasProfile_locate_host' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasLocator.hasProfile_locate_host

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasLocator.hasProfile_locWalkR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasLocator.hasProfile_locWalkR

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasLocator.hasProfile_locWalkL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasLocator.hasProfile_locWalkL

/-- info: 'MonoidProduct.HiddenAtoms.Partition.HasLocator.hasProfile_rootCtx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.HasLocator.hasProfile_rootCtx

/-- info: 'MonoidProduct.HiddenAtoms.Partition.segOf_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.segOf_some

/-- info: 'MonoidProduct.HiddenAtoms.Partition.decElig_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.decElig_iff

/-- info: 'MonoidProduct.HiddenAtoms.Partition.mem_candData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.mem_candData

/-- info: 'MonoidProduct.HiddenAtoms.Partition.candData_of_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.candData_of_known

/-- info: 'MonoidProduct.HiddenAtoms.Partition.anchor_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.anchor_cases

/-- info: 'MonoidProduct.HiddenAtoms.Partition.mem_candData_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.mem_candData_anchor

/-- info: 'MonoidProduct.HiddenAtoms.Partition.mem_pool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.mem_pool

/-- info: 'MonoidProduct.HiddenAtoms.Partition.mem_pool_of_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.mem_pool_of_covered

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflate_firstIn_eq_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflate_firstIn_eq_out

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflate_lastIn_eq_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflate_lastIn_eq_out

/-- info: 'MonoidProduct.HiddenAtoms.Partition.hasProfile_anchorWalks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.hasProfile_anchorWalks

/-- info: 'MonoidProduct.HiddenAtoms.Partition.hasProfile_explore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.hasProfile_explore

/-- info: 'MonoidProduct.HiddenAtoms.Partition.explore_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.explore_bound

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflate_hasScanner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflate_hasScanner

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflate_hasLocator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflate_hasLocator

/-- info: 'MonoidProduct.HiddenAtoms.Partition.inflate_hasStrongInterface' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.inflate_hasStrongInterface

/-- info: 'MonoidProduct.HiddenAtoms.Partition.massInflation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.Partition.massInflation

/-- info: 'MonoidProduct.HiddenAtoms.InflationChecks.ex_nextB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InflationChecks.ex_nextB

/-- info: 'MonoidProduct.HiddenAtoms.InflationChecks.ex_prevB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InflationChecks.ex_prevB

/-- info: 'MonoidProduct.HiddenAtoms.InflationChecks.ex_inflY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InflationChecks.ex_inflY

/-- info: 'MonoidProduct.HiddenAtoms.InflationChecks.ex_inflMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InflationChecks.ex_inflMass

/-- info: 'MonoidProduct.HiddenAtoms.InflationChecks.inflY_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InflationChecks.inflY_zero

/-- info: 'MonoidProduct.HiddenAtoms.InflationChecks.ex_mass1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InflationChecks.ex_mass1

/-- info: 'MonoidProduct.HiddenAtoms.InflationChecks.ex_stepR_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InflationChecks.ex_stepR_refuses

/-- info: 'MonoidProduct.HiddenAtoms.InflationChecks.ex_stepR_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InflationChecks.ex_stepR_accepts

/-- info: 'MonoidProduct.HiddenAtoms.InflationChecks.ex_stepL_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InflationChecks.ex_stepL_refuses

/-- info: 'MonoidProduct.HiddenAtoms.InflationChecks.ex_stepL_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InflationChecks.ex_stepL_accepts

/-- info: 'MonoidProduct.HiddenAtoms.InflationChecks.ex_walkR_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InflationChecks.ex_walkR_stops

/-- info: 'MonoidProduct.HiddenAtoms.InflationChecks.ex_window_sentinel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InflationChecks.ex_window_sentinel

/-- info: 'MonoidProduct.HiddenAtoms.InflationChecks.unit_massInflation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.InflationChecks.unit_massInflation

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasProfile.seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasProfile.seq


/-! ## Block upper triangular max-plus products: hidden neighbour OR -/

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.mem_subStarts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.mem_subStarts

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.lo_le_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.lo_le_of_valid

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.lt_hi_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.lt_hi_of_valid

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.locate_fst'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.locate_fst'

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.locate_snd_fst'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.locate_snd_fst'

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.locate_eq_locate'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.locate_eq_locate'

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.locate_start'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.locate_start'

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.mass_start_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.mass_start_eq

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.start_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.start_ge

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.stop_le'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.stop_le'

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.start_mem_subStarts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.start_mem_subStarts

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.sum_mass_subStarts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.sum_mass_subStarts

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.potential_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.potential_nonneg

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.potential_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.potential_le

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.valid_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.valid_left

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.valid_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.valid_right

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.rank_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.rank_split

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.subStarts_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.subStarts_split

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.sum_subStarts_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.sum_subStarts_split

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.potential_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.potential_split

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.hit_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.hit_mono

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.target_of_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.target_of_hits

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.target_split_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.target_split_of

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.pivot_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.pivot_eq

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.qLen_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.qLen_eq

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.pivot_mem_geom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.pivot_mem_geom

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.start_pivot_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.start_pivot_mem

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.target_of_tested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.target_of_tested

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.target_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.target_split

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.qLen_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.qLen_pos

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.qLen_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.qLen_ge

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.child_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.child_contract

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.child_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.child_large

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.pivot_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.pivot_count

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.pivot_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.pivot_mem

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.sampleTick_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.sampleTick_mem

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.sampleTick_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.sampleTick_eq

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.mass_le_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.mass_le_rank

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.sum_Ico_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.sum_Ico_mass

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.sample_expect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.sample_expect

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.sample_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.sample_mean

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.sample_cost_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.sample_cost_mean

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.sample_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.sample_nonneg

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.sample_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.sample_le_one

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.sample_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.sample_sq_le

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.hasProfile_optLocate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.hasProfile_optLocate

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.hasProfile_primary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.hasProfile_primary

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.hasProfile_auxiliary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.hasProfile_auxiliary

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.kappa_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.kappa_pos

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.clip_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.clip_range

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.clip_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.clip_eq

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.observe_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.observe_range

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.weights_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.weights_pos

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.weights_of_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.weights_of_not

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.expect_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.expect_fst

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.expect_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.expect_snd

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.expect_le_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.expect_le_const

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.masses_primary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.masses_primary

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.valid_left'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.valid_left'

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.valid_right'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.valid_right'

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.samples_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.samples_range

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.weights_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.weights_reached

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.samples_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.samples_mean

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.samples_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.samples_second

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.unit_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.unit_load_le

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.load_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.load_eq_zero

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.continuation_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.continuation_saved

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.mass_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.mass_start

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.sum_pivot_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.sum_pivot_le

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.sum_left_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.sum_left_le

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.sum_right_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.sum_right_le

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.nbrRoot_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.nbrRoot_nonneg

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.sum_nbrRoot_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.sum_nbrRoot_le

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.primaryCost_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.primaryCost_eq

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.auxCost_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.auxCost_eq

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.aux_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.aux_mean

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.child_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.child_term_le

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.aux_mean_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.aux_mean_le

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.preparation

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.base_le_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.base_le_budget

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.target_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.target_congr

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.ticks_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.ticks_eq_iff

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.branch_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.branch_some

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.rank_children_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.rank_children_lt

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.family_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.family_of_profile

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.hasProfile_ticks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.hasProfile_ticks

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.base_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.base_family

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.history

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.exists_localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.exists_localData

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.hasProfile_neighborOr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.hasProfile_neighborOr

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.Checks.unit_neighborOr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.Checks.unit_neighborOr

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.Checks.ex_subStarts_host' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.Checks.ex_subStarts_host

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.Checks.ex_subStarts_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.Checks.ex_subStarts_sub

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.Checks.ex_target_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.Checks.ex_target_host

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.Checks.ex_target_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.Checks.ex_target_sub

/-- info: 'MonoidProduct.HiddenAtoms.NeighborOr.Checks.target_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.HiddenAtoms.NeighborOr.Checks.target_empty


/-! ## Fixed dyadic access geometry and exact-history profiles -/

/-- info: 'MonoidProduct.DyadicNode.Below.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.Below.refl

/-- info: 'MonoidProduct.DyadicNode.Below.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.Below.trans

/-- info: 'MonoidProduct.DyadicNode.positions_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.positions_nonempty

/-- info: 'MonoidProduct.DyadicNode.eq_of_height_eq_of_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.eq_of_height_eq_of_common

/-- info: 'MonoidProduct.DyadicNode.eq_of_below_of_height_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.eq_of_below_of_height_eq

/-- info: 'MonoidProduct.DyadicNode.Below.antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.Below.antisymm

/-- info: 'MonoidProduct.DyadicNode.div_pow_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.div_pow_of_le

/-- info: 'MonoidProduct.DyadicNode.below_of_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.below_of_common

/-- info: 'MonoidProduct.DyadicNode.disjoint_or_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.disjoint_or_below

/-- info: 'MonoidProduct.DyadicNode.positions_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.positions_root

/-- info: 'MonoidProduct.DyadicNode.below_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.below_root

/-- info: 'MonoidProduct.DyadicNode.positions_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.positions_split

/-- info: 'MonoidProduct.DyadicNode.left_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.left_below

/-- info: 'MonoidProduct.DyadicNode.right_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.right_below

/-- info: 'MonoidProduct.DyadicNode.below_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.below_child

/-- info: 'MonoidProduct.DyadicNode.exists_minimal_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.exists_minimal_below

/-- info: 'MonoidProduct.DyadicNode.Minimal.antichain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.Minimal.antichain

/-- info: 'MonoidProduct.DyadicNode.Minimal.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.Minimal.disjoint

/-- info: 'MonoidProduct.DyadicNode.minimal_iff_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.minimal_iff_children

/-- info: 'MonoidProduct.DyadicNode.hereditary_of_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.hereditary_of_children

/-- info: 'MonoidProduct.DyadicNode.marked_iff_contains_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.marked_iff_contains_minimal

/-- info: 'MonoidProduct.nodeProd_eq_linProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.nodeProd_eq_linProd

/-- info: 'MonoidProduct.DyadicNode.product_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.product_split

/-- info: 'MonoidProduct.DyadicNode.not_saturated_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.not_saturated_leaf

/-- info: 'MonoidProduct.DyadicNode.saturated_of_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.saturated_of_left

/-- info: 'MonoidProduct.DyadicNode.saturated_of_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.saturated_of_right

/-- info: 'MonoidProduct.DyadicNode.saturated_hereditary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.saturated_hereditary

/-- info: 'MonoidProduct.DyadicNode.minimalSaturated_iff_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.minimalSaturated_iff_children

/-- info: 'MonoidProduct.DyadicNode.exists_minimalSaturated_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.exists_minimalSaturated_below

/-- info: 'MonoidProduct.DyadicNode.saturated_iff_contains_minimalSaturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.saturated_iff_contains_minimalSaturated

/-- info: 'MonoidProduct.DyadicNode.minimalSaturated_antichain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.minimalSaturated_antichain

/-- info: 'MonoidProduct.DyadicNode.minimalSaturated_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.minimalSaturated_disjoint

/-- info: 'MonoidProduct.DyadicNode.product_top_le_switchingBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.product_top_le_switchingBound

/-- info: 'MonoidProduct.DyadicNode.unsaturated_top_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.unsaturated_top_le

/-- info: 'MonoidProduct.DyadicNode.minimalSaturated_top_gt_iff_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.minimalSaturated_top_gt_iff_cross

/-- info: 'MonoidProduct.sum_sqrt_two_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.sum_sqrt_two_pow_le

/-- info: 'MonoidProduct.sum_sqrt_dyadic_lengths_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.sum_sqrt_dyadic_lengths_le

/-- info: 'MonoidProduct.DyadicNode.lo_lt_hi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.lo_lt_hi

/-- info: 'MonoidProduct.DyadicNode.hi_le_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.hi_le_length

/-- info: 'MonoidProduct.DyadicNode.mem_positions_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.mem_positions_iff

/-- info: 'MonoidProduct.DyadicNode.image_positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.image_positions

/-- info: 'MonoidProduct.DyadicNode.card_positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.card_positions

/-- info: 'MonoidProduct.DyadicNode.mem_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.mem_window

/-- info: 'MonoidProduct.DyadicNode.positions_subset_window_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.positions_subset_window_iff

/-- info: 'MonoidProduct.DyadicNode.mem_maximalCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.mem_maximalCover

/-- info: 'MonoidProduct.DyadicNode.exists_maximal_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.exists_maximal_above

/-- info: 'MonoidProduct.DyadicNode.positions_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.positions_leaf

/-- info: 'MonoidProduct.DyadicNode.biUnion_maximalCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.biUnion_maximalCover

/-- info: 'MonoidProduct.DyadicNode.maximalCover_pairwise_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.maximalCover_pairwise_disjoint

/-- info: 'MonoidProduct.DyadicNode.window_contains_minimal_iff_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.window_contains_minimal_iff_cover

/-- info: 'MonoidProduct.DyadicNode.maximalCover_unmarked_of_no_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.maximalCover_unmarked_of_no_minimal

/-- info: 'MonoidProduct.DyadicNode.below_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.below_parent

/-- info: 'MonoidProduct.DyadicNode.not_three_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.not_three_maximal

/-- info: 'MonoidProduct.DyadicNode.maximalCover_count_height_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.maximalCover_count_height_le_two

/-- info: 'MonoidProduct.DyadicNode.maximalCover_sum_sqrt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.maximalCover_sum_sqrt_le

/-- info: 'MonoidProduct.DyadicNode.card_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.card_window

/-- info: 'MonoidProduct.DyadicNode.maximalCover_sum_sqrt_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.maximalCover_sum_sqrt_length_le

/-- info: 'MonoidProduct.DyadicNode.window_contains_minimalSaturated_iff_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.window_contains_minimalSaturated_iff_cover

/-- info: 'MonoidProduct.DyadicNode.maximalCover_unsaturated_of_no_minimalSaturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.maximalCover_unsaturated_of_no_minimalSaturated

/-- info: 'MonoidProduct.DyadicNode.maximalCover_top_le_of_no_minimalSaturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.maximalCover_top_le_of_no_minimalSaturated

/-- info: 'MonoidProduct.DyadicNode.positions_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.positions_convex

/-- info: 'MonoidProduct.DyadicNode.cut_mem_of_crosses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.cut_mem_of_crosses

/-- info: 'MonoidProduct.DyadicNode.below_of_crosses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.below_of_crosses

/-- info: 'MonoidProduct.DyadicNode.crossing_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.crossing_chain

/-- info: 'MonoidProduct.DyadicNode.eq_of_crosses_of_height_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.eq_of_crosses_of_height_eq

/-- info: 'MonoidProduct.DyadicNode.minimal_crossing_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.minimal_crossing_unique

/-- info: 'MonoidProduct.DyadicNode.positions_distance_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.positions_distance_lt

/-- info: 'MonoidProduct.DyadicNode.crossing_support_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.crossing_support_local

/-- info: 'MonoidProduct.DyadicNode.minimal_crossing_iff_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.minimal_crossing_iff_first

/-- info: 'MonoidProduct.DyadicNode.minimal_crossing_iff_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.minimal_crossing_iff_children

/-- info: 'MonoidProduct.DyadicNode.crossing_scan_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.crossing_scan_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.not_crosses_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.not_crosses_outer

/-- info: 'MonoidProduct.DyadicNode.minimalSaturated_crossing_iff_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.minimalSaturated_crossing_iff_children

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalCut_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalCut_zero

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.logicalCut_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.logicalCut_zero

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.supportLeft_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.supportLeft_zero

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalCut_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalCut_succ

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.logicalCut_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.logicalCut_succ

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalCut_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalCut_last

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.logicalCut_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.logicalCut_last

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.hullLength_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.hullLength_pos

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.midpoint_internal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.midpoint_internal

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.midpoint_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.midpoint_strict

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalCut_le_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalCut_le_left

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.right_le_physicalCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.right_le_physicalCut

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.logicalCut_le_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.logicalCut_le_left

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalCut_lt_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalCut_lt_succ

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.logicalCut_lt_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.logicalCut_lt_succ

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalCut_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalCut_mono

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.logicalCut_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.logicalCut_mono

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.logicalCut_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.logicalCut_strict

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.hull_subset_physicalBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.hull_subset_physicalBlock

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalBlocks_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalBlocks_disjoint

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalBlocks_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalBlocks_cover

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalBlock_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalBlock_unique

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.original_position_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.original_position_unique

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.logicalBlocks_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.logicalBlocks_cover

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.mass_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.mass_pos

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.interior_mass_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.interior_mass_decomposition

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.sum_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.sum_mass

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalBlock_subset_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.physicalBlock_subset_support

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.support_length_le_two_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.support_length_le_two_mass

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.payload_length_le_two_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.payload_length_le_two_mass

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.own_hull_length_le_two_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.own_hull_length_le_two_mass

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.half_le_mass_of_unit_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.half_le_mass_of_unit_hull

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.right_incident_length_le_two_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.right_incident_length_le_two_mass

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.left_incident_length_le_two_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.left_incident_length_le_two_mass

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.known_context_subset_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.known_context_subset_last

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.single_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.single_block

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.right_le_logicalCut_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.right_le_logicalCut_of_gap

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.omitted_hull_contained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.omitted_hull_contained

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.omitted_hull_length_le_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.omitted_hull_length_le_separation

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.omitted_hull_length_le_two_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.omitted_hull_length_le_two_radius

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.capped_nearest_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.capped_nearest_consecutive

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.capped_nearest_identifies_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.capped_nearest_identifies_block

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.containing_block_endpoint_distances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.containing_block_endpoint_distances

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.containing_block_boundaries_eligible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.containing_block_boundaries_eligible

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.containing_block_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.containing_block_nearest

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.doubling_radius_suffices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.doubling_radius_suffices

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.doubling_radius_suffices_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.doubling_radius_suffices_real

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.doubling_radius_suffices_unit_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.doubling_radius_suffices_unit_hull

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasProfile.of_hasDualOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasProfile.of_hasDualOn

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasProfile.const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasProfile.const

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasProfile.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasProfile.comap

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasProfile.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasProfile.mono

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasProfile.ofKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasProfile.ofKer

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasProfile.hasDualOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasProfile.hasDualOn

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasProfile.descriptorCompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasProfile.descriptorCompose

/-- info: 'MonoidProduct.Tropical.ExactHistory.maskOutput_sum_u_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.maskOutput_sum_u_sq

/-- info: 'MonoidProduct.Tropical.ExactHistory.maskOutput_sum_v_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.maskOutput_sum_v_sq

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasProfile.output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasProfile.output

/-- info: 'MonoidProduct.Tropical.ExactHistory.prefixLoad_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.prefixLoad_zero

/-- info: 'MonoidProduct.Tropical.ExactHistory.prefixLoad_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.prefixLoad_succ

/-- info: 'MonoidProduct.Tropical.ExactHistory.prefixLoad_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.prefixLoad_full

/-- info: 'MonoidProduct.Tropical.ExactHistory.profile_preTrans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.profile_preTrans

/-- info: 'MonoidProduct.Tropical.ExactHistory.profile_transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.profile_transcript

/-- info: 'MonoidProduct.Tropical.ExactHistory.profile_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.profile_output

/-- info: 'MonoidProduct.Tropical.ExactHistory.averageDual_sum_u_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.averageDual_sum_u_sq

/-- info: 'MonoidProduct.Tropical.ExactHistory.averageDual_sum_v_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.averageDual_sum_v_sq

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasProfile.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasProfile.average

/-- info: 'MonoidProduct.Tropical.ExactHistory.profile_publicSeed_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.profile_publicSeed_output

/-! ## Canonical original-tree locators and concrete local query factors -/

/-- info: 'MonoidProduct.DyadicNode.descendLeft_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descendLeft_below

/-- info: 'MonoidProduct.DyadicNode.descendLeft_marked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descendLeft_marked

/-- info: 'MonoidProduct.DyadicNode.descendLeft_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descendLeft_minimal

/-- info: 'MonoidProduct.DyadicNode.Below.endpoint_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.Below.endpoint_bounds

/-- info: 'MonoidProduct.DyadicNode.child_endpoint_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.child_endpoint_eq

/-- info: 'MonoidProduct.DyadicNode.left_descendant_hi_le_right_lo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.left_descendant_hi_le_right_lo

/-- info: 'MonoidProduct.DyadicNode.descendLeft_leftmost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descendLeft_leftmost

/-- info: 'MonoidProduct.DyadicNode.descentTrace_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descentTrace_below

/-- info: 'MonoidProduct.DyadicNode.descentTrace_charge_le_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descentTrace_charge_le_geometric

/-- info: 'MonoidProduct.DyadicNode.descentTrace_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descentTrace_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.descendRight_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descendRight_below

/-- info: 'MonoidProduct.DyadicNode.descendRight_marked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descendRight_marked

/-- info: 'MonoidProduct.DyadicNode.descendRight_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descendRight_minimal

/-- info: 'MonoidProduct.DyadicNode.descendRight_rightmost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descendRight_rightmost

/-- info: 'MonoidProduct.DyadicNode.descentRightTrace_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descentRightTrace_below

/-- info: 'MonoidProduct.DyadicNode.descentRightTrace_charge_le_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descentRightTrace_charge_le_geometric

/-- info: 'MonoidProduct.DyadicNode.descentRightTrace_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descentRightTrace_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.run_descendLeftProgram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.run_descendLeftProgram

/-- info: 'MonoidProduct.DyadicNode.descendLeftProgram_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descendLeftProgram_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.run_descendRightProgram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.run_descendRightProgram

/-- info: 'MonoidProduct.DyadicNode.descendRightProgram_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descendRightProgram_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.run_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.run_bind

/-- info: 'MonoidProduct.DyadicNode.run_childrenProgram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.run_childrenProgram

/-- info: 'MonoidProduct.DyadicNode.run_crossingProgramOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.run_crossingProgramOn

/-- info: 'MonoidProduct.DyadicNode.run_crossingProgram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.run_crossingProgram

/-- info: 'MonoidProduct.DyadicNode.crossingProgram_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.crossingProgram_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.run_selectMinProgram' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.run_selectMinProgram

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.run_firstCoverProgram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.run_firstCoverProgram

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.firstCoverProgram_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.firstCoverProgram_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.run_lastCoverProgram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.run_lastCoverProgram

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.lastCoverProgram_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.lastCoverProgram_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.crosses_iff_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.crosses_iff_endpoints

/-- info: 'MonoidProduct.DyadicNode.mem_crossingNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.mem_crossingNodes

/-- info: 'MonoidProduct.DyadicNode.crossingNodes_pairwise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.crossingNodes_pairwise

/-- info: 'MonoidProduct.DyadicNode.crossingNodes_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.crossingNodes_nodup

/-- info: 'MonoidProduct.DyadicNode.childrenUnmarked_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.childrenUnmarked_iff

/-- info: 'MonoidProduct.DyadicNode.scanCrossing_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.scanCrossing_eq_some_iff

/-- info: 'MonoidProduct.DyadicNode.scanCrossing_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.scanCrossing_unique

/-- info: 'MonoidProduct.DyadicNode.scanCrossing_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.scanCrossing_eq_none_iff

/-- info: 'MonoidProduct.DyadicNode.firstTestTrace_sublist' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.firstTestTrace_sublist

/-- info: 'MonoidProduct.DyadicNode.firstTestTrace_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.firstTestTrace_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.childTestTrace_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.childTestTrace_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.crossingTestTrace_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.crossingTestTrace_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.crossingTestTrace_support_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.crossingTestTrace_support_local

/-- info: 'MonoidProduct.DyadicNode.scanCrossing_saturated_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.scanCrossing_saturated_eq_some_iff

/-- info: 'MonoidProduct.DyadicNode.hi_le_lo_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.hi_le_lo_of_disjoint

/-- info: 'MonoidProduct.DyadicNode.Minimal.eq_of_lo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.Minimal.eq_of_lo_eq

/-- info: 'MonoidProduct.DyadicNode.minimalHull_lo_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.minimalHull_lo_injective

/-- info: 'MonoidProduct.DyadicNode.orderedHulls_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.orderedHulls_minimal

/-- info: 'MonoidProduct.DyadicNode.orderedHulls_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.orderedHulls_exact

/-- info: 'MonoidProduct.DyadicNode.orderedHulls_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.orderedHulls_strict

/-- info: 'MonoidProduct.DyadicNode.orderedHulls_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.orderedHulls_separated

/-- info: 'MonoidProduct.DyadicNode.hullCount_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.hullCount_eq_zero_iff

/-- info: 'MonoidProduct.DyadicNode.hullCount_pred_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.hullCount_pred_add_one

/-- info: 'MonoidProduct.DyadicNode.physicalHull_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_eq

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_N

/-- info: 'MonoidProduct.DyadicNode.physicalHull_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_minimal

/-- info: 'MonoidProduct.DyadicNode.physicalHull_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_exact

/-- info: 'MonoidProduct.DyadicNode.physicalHull_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_injective

/-- info: 'MonoidProduct.DyadicNode.physicalHull_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_last

/-- info: 'MonoidProduct.DyadicNode.physicalHull_tail_hull_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_tail_hull_free

/-- info: 'MonoidProduct.DyadicNode.physicalHull_prefix_hull_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_prefix_hull_free

/-- info: 'MonoidProduct.DyadicNode.physicalHull_gap_hull_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_gap_hull_free

/-- info: 'MonoidProduct.DyadicNode.physicalHull_gap_cover_unmarked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_gap_cover_unmarked

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_hullLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_hullLength

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_hullLength_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_hullLength_ge_one

/-- info: 'MonoidProduct.DyadicNode.mem_physicalHull_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.mem_physicalHull_iff

/-- info: 'MonoidProduct.DyadicNode.physicalHull_positions_in_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_positions_in_block

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_blocks_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_blocks_cover

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_original_position_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_original_position_unique

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_blocks_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_blocks_disjoint

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_sum_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_sum_mass

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_support_length_le_two_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_support_length_le_two_mass

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_known_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_known_context

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_doubling_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_doubling_radius

/-- info: 'MonoidProduct.DyadicNode.hullCount_pos_of_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.hullCount_pos_of_marked

/-- info: 'MonoidProduct.DyadicNode.minimalSaturated_count_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.minimalSaturated_count_eq_zero_iff

/-- info: 'MonoidProduct.DyadicNode.minimalSaturated_empty_top_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.minimalSaturated_empty_top_le

/-- info: 'MonoidProduct.DyadicNode.saturatedPhysicalFamily_hullLength_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.saturatedPhysicalFamily_hullLength_ge_one

/-- info: 'MonoidProduct.DyadicNode.saturatedPhysicalFamily_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.saturatedPhysicalFamily_exact

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_bounded_doubling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_bounded_doubling

/-- info: 'MonoidProduct.DyadicNode.saturatedPhysicalFamily_bounded_doubling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.saturatedPhysicalFamily_bounded_doubling

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.BoundaryTests.scanLeft_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.BoundaryTests.scanLeft_spec

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.BoundaryTests.scanRight_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.BoundaryTests.scanRight_spec

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.BoundaryTests.scanLeft_eq_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.BoundaryTests.scanLeft_eq_none_iff

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.BoundaryTests.scanRight_eq_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.BoundaryTests.scanRight_eq_none_iff

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.BoundaryTests.scan_eq_some_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.BoundaryTests.scan_eq_some_iff

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.BoundaryTests.firstSuccessful_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.BoundaryTests.firstSuccessful_spec

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.BoundaryTests.firstSuccessful_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.BoundaryTests.firstSuccessful_complete

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.scan_nearest_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.scan_nearest_sound

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.nearest_brackets_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.nearest_brackets_unique

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.scan_nearest_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.scan_nearest_complete

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.scan_nearest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.scan_nearest_iff

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.scan_identifies_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.scan_identifies_block

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.scan_containing_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.scan_containing_block

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.scan_success_is_containing_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.scan_success_is_containing_block

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.bounded_doubling_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.bounded_doubling_terminates

/-- info: 'MonoidProduct.Tropical.PhysicalBlocks.HullFamily.bounded_doubling_unit_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PhysicalBlocks.HullFamily.bounded_doubling_unit_hull

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.mem_enumerate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.mem_enumerate

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.minimalTest_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.minimalTest_eq_true_iff

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.candidateTest_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.candidateTest_eq_true_iff

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.selectMin_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.selectMin_some

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.selectMin_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.selectMin_none_iff

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.first_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.first_sound

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.last_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.last_sound

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.first_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.first_none_iff

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.last_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.last_none_iff

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.minimal_eq_of_lo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.minimal_eq_of_lo_eq

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.minimal_eq_of_hi_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.minimal_eq_of_hi_eq

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.First.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.First.unique

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.Last.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.Last.unique

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.first_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.first_eq_some_iff

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.last_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.last_eq_some_iff

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.first_saturated_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.first_saturated_eq_some_iff

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.last_saturated_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.last_saturated_eq_some_iff

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.publicMaximalTest_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.publicMaximalTest_eq_true_iff

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.mem_publicCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.mem_publicCover

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.publicCover_nodup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.publicCover_nodup

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.publicCover_toFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.publicCover_toFinset

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.hi_le_lo_of_disjoint_of_lo_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.hi_le_lo_of_disjoint_of_lo_le

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.firstViaCover_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.firstViaCover_sound

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.firstViaCover_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.firstViaCover_none_iff

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.firstViaCover_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.firstViaCover_eq_some_iff

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.publicCover_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.publicCover_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.firstCoverTrace_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.firstCoverTrace_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.hi_le_lo_of_disjoint_of_hi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.hi_le_lo_of_disjoint_of_hi_le

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.lastViaCover_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.lastViaCover_sound

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.lastViaCover_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.lastViaCover_none_iff

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.lastViaCover_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.lastViaCover_eq_some_iff

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.lastCoverTrace_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.lastCoverTrace_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.firstViaCover_eq_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.firstViaCover_eq_first

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.lastViaCover_eq_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.lastViaCover_eq_last

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.saturated_cover_search_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.saturated_cover_search_spec

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.first_valid_iff_detector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.first_valid_iff_detector

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.last_valid_iff_detector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.last_valid_iff_detector

/-- info: 'MonoidProduct.Tropical.LocalQuery.HasSupportedDual.hasDualOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.HasSupportedDual.hasDualOn

/-- info: 'MonoidProduct.Tropical.LocalQuery.HasSupportedDual.hasProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.HasSupportedDual.hasProfile

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_of_local

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_sup_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_sup_field

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_adjacent

/-- info: 'MonoidProduct.Tropical.LocalQuery.widthTwo_product_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.widthTwo_product_eq_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_widthTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_widthTwo

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_widthTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_widthTwo

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_adjacent

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_pair

/-- info: 'MonoidProduct.Tropical.LocalQuery.properWidthThree_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.properWidthThree_eq_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_properWidthThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_properWidthThree

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_properWidthThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_properWidthThree

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_max_field_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_max_field_family

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_sup_field_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_sup_field_family

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_canonicalMaxRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_canonicalMaxRecord

/-- info: 'MonoidProduct.Tropical.LocalQuery.maxRecordField_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.maxRecordField_le_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.maxRecordField_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.maxRecordField_eq_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.canonicalMaxRecord_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.canonicalMaxRecord_eq_bot_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.canonicalMaxRecord_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.canonicalMaxRecord_eq_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.maxRecordValue_canonicalMaxRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.maxRecordValue_canonicalMaxRecord

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_canonicalWidthTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_canonicalWidthTwo

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_canonicalWidthTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_canonicalWidthTwo

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_canonicalProperWidthThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_canonicalProperWidthThree

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_canonicalProperWidthThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_canonicalProperWidthThree

/-- info: 'MonoidProduct.Tropical.LocalQuery.HasSupportedDual.qQueryOn_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.HasSupportedDual.qQueryOn_upper

/-- info: 'MonoidProduct.Tropical.LocalQuery.canonicalWidthTwo_qQueryOn_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.canonicalWidthTwo_qQueryOn_upper

/-- info: 'MonoidProduct.Tropical.LocalQuery.canonicalProperWidthThree_qQueryOn_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.canonicalProperWidthThree_qQueryOn_upper

/-! ## Full pure width-three base and paid dyadic access -/

/-- info: 'MonoidProduct.intervalWord_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.intervalWord_append

/-- info: 'MonoidProduct.linProd_intervalWord_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.linProd_intervalWord_append

/-- info: 'MonoidProduct.linProd_intervalWord_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.linProd_intervalWord_congr

/-- info: 'MonoidProduct.nodeProd_eq_intervalWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.nodeProd_eq_intervalWord

/-- info: 'MonoidProduct.DyadicNode.localAddress_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.localAddress_injective

/-- info: 'MonoidProduct.DyadicNode.localAddress_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.localAddress_strictMono

/-- info: 'MonoidProduct.DyadicNode.range_localAddress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.range_localAddress

/-- info: 'MonoidProduct.DyadicNode.product_eq_linProd_localAddress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.product_eq_linProd_localAddress

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_nodeWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_nodeWord

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_nodeProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_nodeProduct

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.hi_le_knownLast_lo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.hi_le_knownLast_lo

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.eligible_clip_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.eligible_clip_iff

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.extreme_clip_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.extreme_clip_iff

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.search_clip_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.search_clip_eq_some_iff

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.search_clip_of_lastCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.search_clip_of_lastCover

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.clipped_program_four_width_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.clipped_program_four_width_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.run_wholeProgram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.run_wholeProgram

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.run_program' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.run_program

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.program_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.program_eq_some_iff

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.wholeTrace_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.wholeTrace_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.trace_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.trace_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.card_window_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.card_window_le

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.trace_sqrt_length_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.trace_sqrt_length_bound

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.program_four_width_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.program_four_width_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.fitsTest_eq_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.fitsTest_eq_true

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.minimal_height_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.minimal_height_pos

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.midpoint2_le_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.midpoint2_le_length

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.midpoint2_le_of_lo_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.midpoint2_le_of_lo_le

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.midpoint2_le_of_hi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.midpoint2_le_of_hi_le

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.key_injective_on_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.key_injective_on_minimal

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.fits_contained_or_crosses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.fits_contained_or_crosses

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.fits_of_contained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.fits_of_contained

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.whole_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.whole_sound

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.whole_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.whole_exists

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.candidates_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.candidates_length_le

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.candidates_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.candidates_minimal

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.candidates_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.candidates_cover

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.Extreme.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.Extreme.unique

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.search_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.search_sound

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.search_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.search_eq_none_iff

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.search_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.search_eq_some_iff

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.extreme_first_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.extreme_first_iff

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.extreme_last_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.extreme_last_iff

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.search_four_width_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.search_four_width_eq_some_iff

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.search_saturated_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.search_saturated_eq_some_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.readDual_loads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.readDual_loads

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_read

/-- info: 'MonoidProduct.Tropical.LocalQuery.selectedRead_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.selectedRead_fiber

/-- info: 'MonoidProduct.Tropical.LocalQuery.profile_append_selectedRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.profile_append_selectedRead

/-- info: 'MonoidProduct.Tropical.LocalQuery.dual_append_selectedRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.dual_append_selectedRead

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.state_pure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.state_pure

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.state_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.state_succ

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.state_query_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.state_query_succ

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.horizon_next_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.horizon_next_lt

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.state_of_horizon_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.state_of_horizon_le

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.step_eq_of_reply_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.step_eq_of_reply_eq

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.state_eq_of_preTrans_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.state_eq_of_preTrans_eq

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.output_eq_of_answer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.output_eq_of_answer_eq

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.sum_charge_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.sum_charge_state

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.sum_stageCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.sum_stageCost

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.localProfiles_of_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.localProfiles_of_node

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.profile_answer_on_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.profile_answer_on_history

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.profile_transcript_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.profile_transcript_of_local

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.profile_run_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.profile_run_of_local

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.profile_run_of_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.profile_run_of_node

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.profile_run_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.profile_run_bound

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.profile_publicSeed_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.profile_publicSeed_run

/-- info: 'MonoidProduct.DyadicNode.crossingProgram_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.crossingProgram_profile

/-- info: 'MonoidProduct.DyadicNode.descendLeftProgram_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descendLeftProgram_profile

/-- info: 'MonoidProduct.DyadicNode.descendRightProgram_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.descendRightProgram_profile

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.firstCoverProgram_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.firstCoverProgram_profile

/-- info: 'MonoidProduct.DyadicNode.WindowHullSearch.lastCoverProgram_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.WindowHullSearch.lastCoverProgram_profile

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.clipped_program_four_width_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.clipped_program_four_width_profile

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.clipped_saturation_program_four_width_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.clipped_saturation_program_four_width_profile

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.program_four_width_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.program_four_width_profile

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.saturation_program_four_width_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.saturation_program_four_width_profile

/-- info: 'MonoidProduct.IsUtri.leadingPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.IsUtri.leadingPrincipal

/-- info: 'MonoidProduct.IsUtri.trailingPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.IsUtri.trailingPrincipal

/-- info: 'MonoidProduct.IsPure.leadingPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.IsPure.leadingPrincipal

/-- info: 'MonoidProduct.IsPure.trailingPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.IsPure.trailingPrincipal

/-- info: 'MonoidProduct.leadingPrincipal_tone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.leadingPrincipal_tone

/-- info: 'MonoidProduct.trailingPrincipal_tone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.trailingPrincipal_tone

/-- info: 'MonoidProduct.leadingPrincipal_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.leadingPrincipal_tmul

/-- info: 'MonoidProduct.trailingPrincipal_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.trailingPrincipal_tmul

/-- info: 'MonoidProduct.leadingPrincipal_linProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.leadingPrincipal_linProd

/-- info: 'MonoidProduct.trailingPrincipal_linProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.trailingPrincipal_linProd

/-- info: 'MonoidProduct.leadingPrincipal_nodeProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.leadingPrincipal_nodeProd

/-- info: 'MonoidProduct.trailingPrincipal_nodeProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.trailingPrincipal_nodeProd

/-- info: 'MonoidProduct.Tropical.LocalQuery.HasSupportedDual.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.HasSupportedDual.pair

/-- info: 'MonoidProduct.Tropical.LocalQuery.HasSupportedDual.boolOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.HasSupportedDual.boolOutput

/-- info: 'MonoidProduct.Tropical.LocalQuery.saturationBit_eq_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.saturationBit_eq_true

/-- info: 'MonoidProduct.Tropical.LocalQuery.widestSwitch_eq_previousSwitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.widestSwitch_eq_previousSwitch

/-- info: 'MonoidProduct.Tropical.LocalQuery.widestSwitch_linProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.widestSwitch_linProd

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_saturation_of_previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_saturation_of_previous

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_saturation

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_saturation

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_saturation_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_saturation_sqrt

/-- info: 'MonoidProduct.Tropical.LocalQuery.saturationBit_product_eq_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.saturationBit_product_eq_true

/-- info: 'MonoidProduct.Tropical.LocalQuery.widestSwitch_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.widestSwitch_product

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_nodeSaturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_nodeSaturation

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_nodeSaturation_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_nodeSaturation_sqrt

/-- info: 'MonoidProduct.Tropical.LocalQuery.widthFourSaturationConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.widthFourSaturationConstant_nonneg

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_widthFourSaturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_widthFourSaturation

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_widthFourSaturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_widthFourSaturation

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_widthFour_nodeSaturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_widthFour_nodeSaturation

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_nodeSaturation_of_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_nodeSaturation_of_linear

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.widthFour_saturation_program_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.widthFour_saturation_program_profile

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.widthFour_clipped_saturation_program_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.widthFour_clipped_saturation_program_profile

/-- info: 'MonoidProduct.Tropical.WidthThree.widthThreeRecords_determines_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.widthThreeRecords_determines_product

/-- info: 'MonoidProduct.Tropical.WidthThree.canonicalWidthThree_top_record_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.canonicalWidthThree_top_record_value

/-- info: 'MonoidProduct.Tropical.WidthThree.canonicalWidthThree_top_record_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.canonicalWidthThree_top_record_path

/-- info: 'MonoidProduct.Tropical.WidthThree.fullDualConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.fullDualConstant_nonneg

/-- info: 'MonoidProduct.Tropical.WidthThree.hasDual_widthThreeRecords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.hasDual_widthThreeRecords

/-- info: 'MonoidProduct.Tropical.WidthThree.hasDual_canonicalWidthThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.hasDual_canonicalWidthThree

/-- info: 'MonoidProduct.Tropical.WidthThree.supported_canonicalWidthThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.supported_canonicalWidthThree

/-- info: 'MonoidProduct.Tropical.WidthThree.hasDual_widthThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.hasDual_widthThree

/-- info: 'MonoidProduct.Tropical.WidthThree.canonicalWidthThree_qQueryOn_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.canonicalWidthThree_qQueryOn_upper

/-- info: 'MonoidProduct.Tropical.WidthThree.priceWord_red' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.priceWord_red

/-- info: 'MonoidProduct.Tropical.WidthThree.priceWord_blue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.priceWord_blue

/-- info: 'MonoidProduct.Tropical.WidthThree.redSlot_lt_blueSlot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.redSlot_lt_blueSlot_iff

/-- info: 'MonoidProduct.Tropical.WidthThree.blue_sub_red' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.blue_sub_red

/-- info: 'MonoidProduct.Tropical.WidthThree.priceWord_tag_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.priceWord_tag_bounds

/-- info: 'MonoidProduct.Tropical.WidthThree.priceWord_tag_eq_neg_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.priceWord_tag_eq_neg_one_iff

/-- info: 'MonoidProduct.Tropical.WidthThree.priceWord_tag_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.priceWord_tag_eq_one_iff

/-- info: 'MonoidProduct.Tropical.WidthThree.gain_tag_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.gain_tag_two_iff

/-- info: 'MonoidProduct.Tropical.WidthThree.pairRecord_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.pairRecord_le

/-- info: 'MonoidProduct.Tropical.WidthThree.gain_le_bestGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.gain_le_bestGain

/-- info: 'MonoidProduct.Tropical.WidthThree.bestGain_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.bestGain_attained

/-- info: 'MonoidProduct.Tropical.WidthThree.bestGain_tag_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.bestGain_tag_le_two

/-- info: 'MonoidProduct.Tropical.WidthThree.pairScore_le_maskGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.pairScore_le_maskGain

/-- info: 'MonoidProduct.Tropical.WidthThree.canonicalPairRecord_eq_maskGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.canonicalPairRecord_eq_maskGain

/-- info: 'MonoidProduct.le_widthThreePairValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.le_widthThreePairValue

/-- info: 'MonoidProduct.widthThreePairValue_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.widthThreePairValue_le

/-- info: 'MonoidProduct.widthThreePairValue_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.widthThreePairValue_succ

/-- info: 'MonoidProduct.linProd_pure_widthThree_top_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.linProd_pure_widthThree_top_eq

/-- info: 'MonoidProduct.exists_widthThreePairValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.exists_widthThreePairValue_eq

/-- info: 'MonoidProduct.exists_pure_widthThree_top_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.exists_pure_widthThree_top_pair

/-- info: 'MonoidProduct.widthThree_matrix_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.widthThree_matrix_eq_iff

/-- info: 'MonoidProduct.widthThreePairPath_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.widthThreePairPath_first

/-- info: 'MonoidProduct.widthThreePairPath_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.widthThreePairPath_second

/-- info: 'MonoidProduct.widthThreePairPath_stay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.widthThreePairPath_stay

/-- info: 'MonoidProduct.widthThreePairPath_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.widthThreePairPath_mem

/-- info: 'MonoidProduct.tpathStrict_widthThreePairPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.tpathStrict_widthThreePairPath

/-- info: 'MonoidProduct.tpathWeight_widthThreePairPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.tpathWeight_widthThreePairPath

/-- info: 'MonoidProduct.exists_pure_widthThree_optimal_pair_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.exists_pure_widthThree_optimal_pair_path

/-- info: 'MonoidProduct.widthThreePairValue_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.widthThreePairValue_eq_bot_iff

/-- info: 'MonoidProduct.widthThreePairValue_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.widthThreePairValue_zero

/-- info: 'MonoidProduct.widthThreePairValue_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.widthThreePairValue_one

/-- info: 'MonoidProduct.widthThreePairValue_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.widthThreePairValue_two

/-- info: 'MonoidProduct.pure_widthThree_top_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.pure_widthThree_top_eq_bot_iff

/-- info: 'MonoidProduct.Tropical.WidthThree.exactStock_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.exactStock_hasDual

/-- info: 'MonoidProduct.Tropical.WidthThree.pairDualConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.pairDualConstant_nonneg

/-- info: 'MonoidProduct.Tropical.WidthThree.hasDual_canonicalPairRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.hasDual_canonicalPairRecord

/-- info: 'MonoidProduct.Tropical.WidthThree.supported_canonicalPairRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.supported_canonicalPairRecord

/-- info: 'MonoidProduct.Tropical.WidthThree.pairRecordValue_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.pairRecordValue_monotone

/-- info: 'MonoidProduct.Tropical.WidthThree.pairRecordValue_pairRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.pairRecordValue_pairRecord

/-- info: 'MonoidProduct.Tropical.WidthThree.pairRecordValue_canonicalPairRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.pairRecordValue_canonicalPairRecord

/-- info: 'MonoidProduct.Tropical.WidthThree.pairRecord_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.pairRecord_eq_bot_iff

/-- info: 'MonoidProduct.Tropical.WidthThree.canonicalPairRecord_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.canonicalPairRecord_eq_bot_iff

/-- info: 'MonoidProduct.Tropical.WidthThree.canonicalPairRecord_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.canonicalPairRecord_attained

/-- info: 'MonoidProduct.Tropical.WidthThree.pairScore_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.pairScore_eq_iff

/-- info: 'MonoidProduct.Tropical.WidthThree.canonicalPairRecord_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.canonicalPairRecord_eq_iff

/-- info: 'MonoidProduct.Tropical.WidthThree.canonicalPairRecord_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.canonicalPairRecord_optimal

/-- info: 'MonoidProduct.Tropical.WidthThree.canonicalPairRecord_earliest_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.canonicalPairRecord_earliest_first

/-- info: 'MonoidProduct.Tropical.WidthThree.canonicalPairRecord_earliest_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthThree.canonicalPairRecord_earliest_second

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.hasProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.hasProfile

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.const

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.mono

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.comap

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.ofKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.ofKer

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.descriptorCompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.descriptorCompose

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.output

/-- info: 'MonoidProduct.Tropical.ExactHistory.supported_preTrans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.supported_preTrans

/-- info: 'MonoidProduct.Tropical.ExactHistory.supported_transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.supported_transcript

/-- info: 'MonoidProduct.Tropical.LocalQuery.HasSupportedDual.output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.HasSupportedDual.output

/-- info: 'MonoidProduct.Tropical.LocalQuery.cap_eq_of_principals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.cap_eq_of_principals

/-- info: 'MonoidProduct.Tropical.LocalQuery.validatedTile_eq_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.validatedTile_eq_none

/-- info: 'MonoidProduct.Tropical.LocalQuery.validatedTile_of_unsaturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.validatedTile_of_unsaturated

/-- info: 'MonoidProduct.Tropical.LocalQuery.validatedTile_eq_of_previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.validatedTile_eq_of_previous

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_validatedTile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_validatedTile

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_widthFour_validatedTile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_widthFour_validatedTile

/-- info: 'MonoidProduct.Tropical.LocalQuery.validatedTile_of_hullFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.validatedTile_of_hullFree

/-- info: 'MonoidProduct.Tropical.LocalQuery.HasSupportedDual.support_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.HasSupportedDual.support_mono

/-- info: 'MonoidProduct.Tropical.LocalQuery.joinTiles_validated_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.joinTiles_validated_eq

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_joinTiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_joinTiles

/-- info: 'MonoidProduct.Tropical.LocalQuery.HasSupportedDual.ofKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.HasSupportedDual.ofKer

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_list

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_foldTiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_foldTiles

/-- info: 'MonoidProduct.Tropical.LocalQuery.HasSupportedDual.cost_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.HasSupportedDual.cost_mono

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_widthFour_coverPayload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_widthFour_coverPayload

/-- info: 'MonoidProduct.Tropical.LocalQuery.isUtri_tileProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.isUtri_tileProduct

/-- info: 'MonoidProduct.Tropical.LocalQuery.foldTiles_validated_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.foldTiles_validated_eq

/-- info: 'MonoidProduct.Tropical.LocalQuery.foldTiles_cover_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.foldTiles_cover_eq

/-- info: 'MonoidProduct.Tropical.LocalQuery.joinTiles_eq_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.joinTiles_eq_none

/-- info: 'MonoidProduct.Tropical.LocalQuery.foldTiles_validated_eq_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.foldTiles_validated_eq_none

/-- info: 'MonoidProduct.Tropical.NeighborORContinuation.Family.load_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORContinuation.Family.load_nonneg

/-- info: 'MonoidProduct.Tropical.NeighborORContinuation.continuation_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORContinuation.continuation_load

/-- info: 'MonoidProduct.Tropical.NeighborORContinuation.continuation_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORContinuation.continuation_cross

/-- info: 'MonoidProduct.Tropical.NeighborORContinuation.continuation_constraint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORContinuation.continuation_constraint

/-- info: 'MonoidProduct.Tropical.NeighborORContinuation.continuation_negative_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORContinuation.continuation_negative_load

/-- info: 'MonoidProduct.Tropical.NeighborORContinuation.continuation_positive_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORContinuation.continuation_positive_load

/-- info: 'MonoidProduct.Tropical.NeighborORContinuation.labeledContinuation_constraint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORContinuation.labeledContinuation_constraint

/-- info: 'MonoidProduct.Tropical.NeighborORContinuation.labeledContinuation_negative_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORContinuation.labeledContinuation_negative_load_le

/-- info: 'MonoidProduct.Tropical.NeighborORContinuation.labeledContinuation_positive_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORContinuation.labeledContinuation_positive_load_le

/-- info: 'MonoidProduct.Tropical.NeighborORContinuation.path_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORContinuation.path_decomposition

/-- info: 'MonoidProduct.Tropical.NeighborORContinuation.tagged_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORContinuation.tagged_load

/-- info: 'MonoidProduct.Tropical.NeighborORContinuation.tagged_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORContinuation.tagged_cross

/-- info: 'MonoidProduct.Tropical.NeighborORContinuation.tagged_constraint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORContinuation.tagged_constraint

/-- info: 'MonoidProduct.Tropical.NeighborORContinuation.prepared_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORContinuation.prepared_load

/-- info: 'MonoidProduct.Tropical.NeighborORContinuation.prepared_constraint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORContinuation.prepared_constraint

/-- info: 'MonoidProduct.Tropical.NeighborORPreparation.oriented_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPreparation.oriented_cross

/-- info: 'MonoidProduct.Tropical.NeighborORPreparation.oriented_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPreparation.oriented_load_le

/-- info: 'MonoidProduct.Tropical.NeighborORPreparation.labelAmplitude_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPreparation.labelAmplitude_gram

/-- info: 'MonoidProduct.Tropical.NeighborORPreparation.oriented_preparation_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPreparation.oriented_preparation_gram

/-- info: 'MonoidProduct.Tropical.NeighborORPreparation.historyPrepared_constraint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPreparation.historyPrepared_constraint

/-- info: 'MonoidProduct.Tropical.NeighborORPreparation.historyPrepared_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPreparation.historyPrepared_load

/-- info: 'MonoidProduct.Tropical.NeighborORPreparation.historyPrepared_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPreparation.historyPrepared_load_le

/-- info: 'MonoidProduct.Tropical.NeighborORPreparation.exists_historyPrepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPreparation.exists_historyPrepared

/-- info: 'MonoidProduct.Tropical.NeighborORPreparation.zeroFamily_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPreparation.zeroFamily_terminal

/-- info: 'MonoidProduct.Tropical.NeighborORPreparation.zeroFamily_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPreparation.zeroFamily_load

/-- info: 'MonoidProduct.Tropical.NeighborORPreparation.seedMixture_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPreparation.seedMixture_load

/-- info: 'MonoidProduct.Tropical.NeighborORPreparation.seedMixture_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPreparation.seedMixture_cross

/-- info: 'MonoidProduct.Tropical.NeighborORPreparation.seedMixture_constraint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPreparation.seedMixture_constraint

/-- info: 'MonoidProduct.Tropical.NeighborORPreparation.seedMixture_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPreparation.seedMixture_load_le

/-- info: 'MonoidProduct.Tropical.NeighborORPreparation.seedHistoryPrepared_constraint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPreparation.seedHistoryPrepared_constraint

/-- info: 'MonoidProduct.Tropical.NeighborORPreparation.seedHistoryPrepared_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPreparation.seedHistoryPrepared_load_le

/-- info: 'MonoidProduct.Tropical.NeighborSampling.cellMass_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.cellMass_nonneg

/-- info: 'MonoidProduct.Tropical.NeighborSampling.cellMass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.cellMass_le

/-- info: 'MonoidProduct.Tropical.NeighborSampling.sum_by_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.sum_by_block

/-- info: 'MonoidProduct.Tropical.NeighborSampling.sum_cellMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.sum_cellMass

/-- info: 'MonoidProduct.Tropical.NeighborSampling.cell_potential_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.cell_potential_bounds

/-- info: 'MonoidProduct.Tropical.NeighborSampling.uniformWeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.uniformWeight_nonneg

/-- info: 'MonoidProduct.Tropical.NeighborSampling.uniformWeight_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.uniformWeight_total

/-- info: 'MonoidProduct.Tropical.NeighborSampling.uniformWeight_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.uniformWeight_sum

/-- info: 'MonoidProduct.Tropical.NeighborSampling.cellMass_weights_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.cellMass_weights_sum

/-- info: 'MonoidProduct.Tropical.NeighborSampling.sum_root_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.sum_root_load

/-- info: 'MonoidProduct.Tropical.NeighborSampling.auxiliary_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.auxiliary_range

/-- info: 'MonoidProduct.Tropical.NeighborSampling.auxiliary_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.auxiliary_mean

/-- info: 'MonoidProduct.Tropical.NeighborSampling.auxiliary_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.auxiliary_second_moment

/-- info: 'MonoidProduct.Tropical.NeighborSampling.auxiliary_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.auxiliary_load_le

/-- info: 'MonoidProduct.Tropical.NeighborSampling.central_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.central_load_le

/-- info: 'MonoidProduct.Tropical.NeighborSampling.central_neighbor_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.central_neighbor_load_le

/-- info: 'MonoidProduct.Tropical.NeighborSampling.central_block_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.central_block_contraction

/-- info: 'MonoidProduct.Tropical.NeighborSampling.central_small_block_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborSampling.central_small_block_lower

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.localSupportedProfiles_of_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.localSupportedProfiles_of_node

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.supported_answer_on_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.supported_answer_on_history

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.supported_transcript_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.supported_transcript_of_local

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.supported_run_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.supported_run_of_local

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.supported_run_of_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.supported_run_of_node

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.supported_run_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.supported_run_bound

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.nodeSupport_state_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.nodeSupport_state_subset

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.supported_run_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.supported_run_trace

/-- info: 'MonoidProduct.Tropical.LocalQuery.HasSupportedDual.supportedProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.HasSupportedDual.supportedProfile

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.program_four_width_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.program_four_width_supported

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.clipped_program_four_width_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.clipped_program_four_width_supported

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.saturation_program_four_width_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.saturation_program_four_width_supported

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.widthFour_saturation_program_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.widthFour_saturation_program_supported

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.widthFour_clipped_saturation_program_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.widthFour_clipped_saturation_program_supported

/-- info: 'MonoidProduct.DyadicNode.mem_orderedCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.mem_orderedCover

/-- info: 'MonoidProduct.DyadicNode.orderedCover_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.orderedCover_nodup

/-- info: 'MonoidProduct.DyadicNode.orderedCover_toFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.orderedCover_toFinset

/-- info: 'MonoidProduct.DyadicNode.orderedCover_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.orderedCover_pairwise

/-- info: 'MonoidProduct.DyadicNode.Tiles.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.Tiles.le

/-- info: 'MonoidProduct.DyadicNode.tiles_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.tiles_of_cover

/-- info: 'MonoidProduct.DyadicNode.orderedCover_tiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.orderedCover_tiles

/-- info: 'MonoidProduct.DyadicNode.intervalProduct_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.intervalProduct_split

/-- info: 'MonoidProduct.DyadicNode.Tiles.tileProduct_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.Tiles.tileProduct_eq

/-- info: 'MonoidProduct.DyadicNode.orderedCover_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.orderedCover_product

/-- info: 'MonoidProduct.DyadicNode.validatedGap_eq_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.validatedGap_eq_none

/-- info: 'MonoidProduct.DyadicNode.validatedGap_eq_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.validatedGap_eq_cap

/-- info: 'MonoidProduct.DyadicNode.supported_validatedGap_of_previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.supported_validatedGap_of_previous

/-- info: 'MonoidProduct.DyadicNode.supported_widthFour_validatedGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.supported_widthFour_validatedGap

/-- info: 'MonoidProduct.DyadicNode.supported_widthFour_gapProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.supported_widthFour_gapProduct

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.separated_of_midpoint_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.separated_of_midpoint_lt

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.unknown_extremes_no_omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.unknown_extremes_no_omitted

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.round_hulls_no_omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.round_hulls_no_omitted

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.physicalHull_midpoint_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.physicalHull_midpoint_strict

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.round_hulls_physical_neighbors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.round_hulls_physical_neighbors

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.knownLast_eq_physical_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.knownLast_eq_physical_last

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.round_hulls_containing_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.round_hulls_containing_block

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.saturation_round_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.saturation_round_profile

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.widthFour_round_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.widthFour_round_profile

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.run_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.run_round

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.minimal_midpoint_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.minimal_midpoint_even

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.integer_pivot_ownership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.integer_pivot_ownership

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.left_hull_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.left_hull_iff

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.right_hull_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.right_hull_iff

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.clipped_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.clipped_none_iff

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.left_sentinel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.left_sentinel_iff

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.right_sentinel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.right_sentinel_iff

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.round_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.round_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.round_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.round_profile

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.round_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.round_supported

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.saturation_round_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.saturation_round_supported

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.widthFour_round_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.widthFour_round_supported

/-- info: 'MonoidProduct.Tropical.ReciprocalWeightBudget.exact_reciprocal_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ReciprocalWeightBudget.exact_reciprocal_bounds

/-- info: 'MonoidProduct.Tropical.ReciprocalWeightBudget.loss_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ReciprocalWeightBudget.loss_of_exact

/-- info: 'MonoidProduct.Tropical.ReciprocalWeightBudget.geometric_saving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ReciprocalWeightBudget.geometric_saving

/-- info: 'MonoidProduct.Tropical.ReciprocalWeightBudget.proportion_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ReciprocalWeightBudget.proportion_lower

/-- info: 'MonoidProduct.Tropical.ReciprocalWeightBudget.small_continuations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ReciprocalWeightBudget.small_continuations

/-- info: 'MonoidProduct.Tropical.ReciprocalWeightBudget.large_positive_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ReciprocalWeightBudget.large_positive_continuation

/-- info: 'MonoidProduct.Tropical.ReciprocalWeightBudget.large_negative_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ReciprocalWeightBudget.large_negative_continuation

/-- info: 'MonoidProduct.Tropical.ReciprocalWeightBudget.terminal_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ReciprocalWeightBudget.terminal_continuation

/-- info: 'MonoidProduct.Tropical.ReciprocalWeightBudget.large_single_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ReciprocalWeightBudget.large_single_child

/-- info: 'MonoidProduct.Tropical.ReciprocalWeightBudget.pay_preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ReciprocalWeightBudget.pay_preparation

/-- info: 'MonoidProduct.DyadicNode.physicalBoundary_coordinate_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalBoundary_coordinate_even

/-- info: 'MonoidProduct.DyadicNode.naturalLogicalCut_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.naturalLogicalCut_zero

/-- info: 'MonoidProduct.DyadicNode.naturalLogicalCut_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.naturalLogicalCut_last

/-- info: 'MonoidProduct.DyadicNode.naturalLogicalCut_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.naturalLogicalCut_agrees

/-- info: 'MonoidProduct.DyadicNode.physical_mass_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physical_mass_one_le

/-- info: 'MonoidProduct.DyadicNode.physical_cellMass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physical_cellMass_eq

/-- info: 'MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.HasSupportedProfile.average

/-- info: 'MonoidProduct.Tropical.ExactHistory.supported_publicSeed_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.supported_publicSeed_output

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.sum_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.sum_mass

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.length_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.length_empty

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.potential_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.potential_empty

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.length_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.length_pos

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.length_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.length_nonneg

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.length_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.length_split

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.potential_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.potential_split

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.potential_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.potential_bounds

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.central_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.central_contraction

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.central_small_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.central_small_lower

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.containing_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.containing_unique

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.mono

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.length_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.length_eq

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.cell_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.cell_exists

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.block_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.block_spec

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.block_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.block_eq_iff

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.cellMass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.cellMass_eq

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.cellMass_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.cellMass_outside

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.sum_cell_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.sum_cell_potential

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.auxiliary_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.auxiliary_mean

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.auxiliary_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.auxiliary_second_moment

/-- info: 'MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.central_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborBlockGeometry.IntegralCuts.central_coordinates

/-- info: 'MonoidProduct.Tropical.NeighborORRecursion.pullback_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORRecursion.pullback_load

/-- info: 'MonoidProduct.Tropical.NeighborORRecursion.pullback_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORRecursion.pullback_feasible

/-- info: 'MonoidProduct.Tropical.NeighborORRecursion.cross_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORRecursion.cross_comm

/-- info: 'MonoidProduct.Tropical.NeighborORRecursion.toDual_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORRecursion.toDual_profile

/-- info: 'MonoidProduct.Tropical.NeighborORRecursion.hasProfile_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORRecursion.hasProfile_of_family

/-- info: 'MonoidProduct.Tropical.NeighborORRecursion.small_continuation_expected_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORRecursion.small_continuation_expected_load

/-- info: 'MonoidProduct.Tropical.NeighborORRecursion.preparation_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORRecursion.preparation_paid

/-- info: 'MonoidProduct.Tropical.NeighborORRecursion.branchFamily_constraint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORRecursion.branchFamily_constraint

/-- info: 'MonoidProduct.Tropical.NeighborORRecursion.branchFamily_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORRecursion.branchFamily_load_le

/-- info: 'MonoidProduct.Tropical.NeighborORRecursion.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORRecursion.step

/-- info: 'MonoidProduct.Tropical.NeighborORRecursion.family_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORRecursion.family_exists

/-- info: 'MonoidProduct.Tropical.NeighborORRecursion.profile_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORRecursion.profile_exists

/-- info: 'MonoidProduct.DyadicNode.NodeProgram.supported_publicSeed_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.supported_publicSeed_run

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.run_doublingFrom_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.run_doublingFrom_succ

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.final_round_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.final_round_complete

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doublingRound_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doublingRound_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doublingFrom_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doublingFrom_complete

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doubling_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doubling_complete

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doublingFrom_sqrt_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doublingFrom_sqrt_sum

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.run_doublingFrom_truncate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.run_doublingFrom_truncate

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doublingFrom_first_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doublingFrom_first_success

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doubling_sqrt_bound_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doubling_sqrt_bound_of_success

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doubling_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doubling_sqrt_bound

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.exists_success_radius_le_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.exists_success_radius_le_mass

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doubling_profile_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doubling_profile_of_success

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doubling_profile_of_mass_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doubling_profile_of_mass_radius

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doubling_mass_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doubling_mass_radius

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doubling_sqrt_mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doubling_sqrt_mass_bound

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doubling_eq_physical_boundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doubling_eq_physical_boundaries

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doubling_profile_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doubling_profile_mass

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.saturation_doubling_profile_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.saturation_doubling_profile_of_success

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.widthFour_doubling_profile_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.widthFour_doubling_profile_of_success

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.widthFour_doubling_profile_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.widthFour_doubling_profile_mass

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.doubling_supported_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.doubling_supported_mass

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.widthFour_doubling_supported_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.widthFour_doubling_supported_mass

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.saturation_doubling_supported_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.saturation_doubling_supported_mass

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.physicalBoundary_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.physicalBoundary_coordinate

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.unknown_physical_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.unknown_physical_index

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.physicalHull_ne_knownLast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.physicalHull_ne_knownLast

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.physicalHull_midpoint_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.physicalHull_midpoint_cast

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.left_success_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.left_success_index

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.right_success_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.right_success_index

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.round_success_containing_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.round_success_containing_block

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.round_success_unique_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.round_success_unique_block

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.physicalBoundary_eq_left_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.physicalBoundary_eq_left_iff

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.physicalBoundary_eq_right_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.physicalBoundary_eq_right_iff

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.round_both_sentinels_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.round_both_sentinels_singleton

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.logicalBlock_index_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.logicalBlock_index_unique

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.left_incident_eligible_of_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.left_incident_eligible_of_mass

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.right_incident_eligible_of_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.right_incident_eligible_of_mass

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.round_mass_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.round_mass_success

/-- info: 'MonoidProduct.DyadicNode.PaidBlockLocator.round_mass_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockLocator.round_mass_complete

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.discover_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.discover_sound

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.tail_hullFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.tail_hullFree

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.tail_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.tail_exact

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.supported_discover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.supported_discover

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.supported_descriptor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.supported_descriptor

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.discover_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.discover_none_iff

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.root_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.root_negative

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.hull_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.hull_exact

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.payload_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.payload_exact

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.supported_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.supported_hull

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.supported_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.supported_payload

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.supported_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.supported_context

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.node_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.node_interval

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.payload_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.payload_interval

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.widest_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.widest_cap

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.payload_saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.payload_saturated

/-- info: 'MonoidProduct.DyadicNode.PaidRightContext.payload_positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRightContext.payload_positive_iff

/-- info: 'MonoidProduct.Tropical.CappedProduct.retained_entry_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.retained_entry_eq

/-- info: 'MonoidProduct.Tropical.CappedProduct.pathRecord_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.pathRecord_nonempty

/-- info: 'MonoidProduct.Tropical.CappedProduct.PathRecord.support_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.PathRecord.support_card

/-- info: 'MonoidProduct.Tropical.CappedProduct.PathRecord.mask_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.PathRecord.mask_eq

/-- info: 'MonoidProduct.Tropical.CappedProduct.snoc_mem_tpathMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.snoc_mem_tpathMono

/-- info: 'MonoidProduct.Tropical.CappedProduct.PathRecord.snoc_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.PathRecord.snoc_prefix

/-- info: 'MonoidProduct.Tropical.CappedProduct.snoc_strict_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.snoc_strict_prefix

/-- info: 'MonoidProduct.Tropical.CappedProduct.snoc_strict_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.snoc_strict_last

/-- info: 'MonoidProduct.Tropical.CappedProduct.cap_entry_eq_of_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cap_entry_eq_of_ne_bot

/-- info: 'MonoidProduct.Tropical.CappedProduct.exists_snoc_pathRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.exists_snoc_pathRecord

/-- info: 'MonoidProduct.Tropical.CappedProduct.exists_canonical_pathRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.exists_canonical_pathRecord

/-- info: 'MonoidProduct.Tropical.CappedProduct.canonical_path_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.canonical_path_unique

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.Host.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryLedger.Host.total

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.Host.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryLedger.Host.nonneg

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.Host.range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryLedger.Host.range

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.Host.mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryLedger.Host.mean

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.Host.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryLedger.Host.second

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.Host.locator_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryLedger.Host.locator_load

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.marginal_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryLedger.marginal_left

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.marginal_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryLedger.marginal_right

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.weight_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryLedger.weight_total

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.weight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryLedger.weight_nonneg

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.sample_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryLedger.sample_range

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.sample_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryLedger.sample_mean

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.sample_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryLedger.sample_second

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.continuation_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryLedger.continuation_saved

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.sampled_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryLedger.sampled_balance

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryLedger.sampled_continuation_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryLedger.sampled_continuation_saved

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.observe_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.observe_range

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.host_marginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.host_marginal

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.observe_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.observe_mean

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.observe_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.observe_second

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.locator_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.locator_load

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.pair_locator_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.pair_locator_load

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.observations_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.observations_mean

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.observations_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.observations_second

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.continuation_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.continuation_saved

/-- info: 'MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.sampled_continuation_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds.sampled_continuation_saved

/-- info: 'MonoidProduct.Tropical.NeighborLocalAlgorithm.children_smaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborLocalAlgorithm.children_smaller

/-- info: 'MonoidProduct.Tropical.NeighborLocalAlgorithm.cut_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborLocalAlgorithm.cut_lt

/-- info: 'MonoidProduct.Tropical.NeighborLocalAlgorithm.cut_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborLocalAlgorithm.cut_le

/-- info: 'MonoidProduct.Tropical.NeighborLocalAlgorithm.physicalPath_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborLocalAlgorithm.physicalPath_cuts

/-- info: 'MonoidProduct.Tropical.NeighborLocalAlgorithm.physicalPath_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborLocalAlgorithm.physicalPath_empty

/-- info: 'MonoidProduct.Tropical.NeighborLocalAlgorithm.physical_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborLocalAlgorithm.physical_erase

/-- info: 'MonoidProduct.Tropical.NeighborLocalAlgorithm.shared_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborLocalAlgorithm.shared_children

/-- info: 'MonoidProduct.Tropical.NeighborLocalAlgorithm.descriptor_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborLocalAlgorithm.descriptor_split

/-- info: 'MonoidProduct.Tropical.NeighborNestedSeeds.weight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborNestedSeeds.weight_nonneg

/-- info: 'MonoidProduct.Tropical.NeighborNestedSeeds.weight_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborNestedSeeds.weight_sum

/-- info: 'MonoidProduct.Tropical.NeighborNestedSeeds.expectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborNestedSeeds.expectation

/-- info: 'MonoidProduct.Tropical.NeighborNestedSeeds.preparation_expectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborNestedSeeds.preparation_expectation

/-- info: 'MonoidProduct.Tropical.NeighborNestedSeeds.expectation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborNestedSeeds.expectation_le

/-- info: 'MonoidProduct.Tropical.NeighborNestedSeeds.primaryBranch_independent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborNestedSeeds.primaryBranch_independent

/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.terminal_history' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.terminal_history

/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.descriptor_terminal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.descriptor_terminal

/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.path_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.path_split

/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.path_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.path_erase

/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.child_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.child_rank

/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.physical_child_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.physical_child_rank

/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.shared_child_sources' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.shared_child_sources

/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.paid_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.paid_history

/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.paid_descriptorHistory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.paid_descriptorHistory

/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.rootLoad_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.rootLoad_nonneg

/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.weighted_rootLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.weighted_rootLoad

/-- info: 'MonoidProduct.Tropical.NeighborPrimaryHistory.central_rootLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPrimaryHistory.central_rootLoad

/-- info: 'MonoidProduct.DyadicNode.PaidBlockAccess.supported_access' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockAccess.supported_access

/-- info: 'MonoidProduct.DyadicNode.PaidBlockAccess.supported_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockAccess.supported_context

/-- info: 'MonoidProduct.DyadicNode.PaidBlockAccess.access_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockAccess.access_exact

/-- info: 'MonoidProduct.DyadicNode.PaidBlockAccess.access_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockAccess.access_none

/-- info: 'MonoidProduct.DyadicNode.PaidBlockAccess.context_matrix_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockAccess.context_matrix_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.shorter_determines_tile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.shorter_determines_tile

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_tile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_tile

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_packedTile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_packedTile

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.gap_matrix_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.gap_matrix_readout

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_gap

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.gap_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.gap_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_hull

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.hull_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.hull_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.leading_pair_authentic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.leading_pair_authentic

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailing_pair_authentic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailing_pair_authentic

/-- info: 'MonoidProduct.Tropical.PublicCellSeeds.weight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PublicCellSeeds.weight_nonneg

/-- info: 'MonoidProduct.Tropical.PublicCellSeeds.weight_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PublicCellSeeds.weight_sum

/-- info: 'MonoidProduct.Tropical.PublicCellSeeds.weighted_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PublicCellSeeds.weighted_sum_eq

/-- info: 'MonoidProduct.Tropical.PublicCellSeeds.coordinate_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PublicCellSeeds.coordinate_mean

/-- info: 'MonoidProduct.Tropical.PublicCellSeeds.cell_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PublicCellSeeds.cell_mean

/-- info: 'MonoidProduct.Tropical.PublicCellSeeds.inputwise_cell_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PublicCellSeeds.inputwise_cell_mean

/-- info: 'MonoidProduct.Tropical.PublicCellSeeds.draw_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PublicCellSeeds.draw_mean

/-- info: 'MonoidProduct.Tropical.PublicCellSeeds.centralCell_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PublicCellSeeds.centralCell_card_le

/-- info: 'MonoidProduct.Tropical.PublicCellSeeds.centralCell_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PublicCellSeeds.centralCell_nonempty

/-- info: 'MonoidProduct.Tropical.PublicCellSeeds.central_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PublicCellSeeds.central_spec

/-- info: 'MonoidProduct.Tropical.PublicCellSeeds.central_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PublicCellSeeds.central_mean

/-- info: 'MonoidProduct.Tropical.PublicCellSeeds.central_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PublicCellSeeds.central_load_le

/-- info: 'MonoidProduct.Tropical.NeighborNestedSeeds.localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborNestedSeeds.localData

/-- info: 'MonoidProduct.Tropical.CappedProduct.chunkPath_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.chunkPath_left

/-- info: 'MonoidProduct.Tropical.CappedProduct.chunkPath_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.chunkPath_right

/-- info: 'MonoidProduct.Tropical.CappedProduct.chunkPath_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.chunkPath_mem

/-- info: 'MonoidProduct.Tropical.CappedProduct.chunkPath_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.chunkPath_weight

/-- info: 'MonoidProduct.Tropical.CappedProduct.chunkPath_strict_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.chunkPath_strict_left

/-- info: 'MonoidProduct.Tropical.CappedProduct.chunkPath_strict_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.chunkPath_strict_right

/-- info: 'MonoidProduct.Tropical.CappedProduct.cappedLinProd_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.cappedLinProd_append

/-- info: 'MonoidProduct.Tropical.CappedProduct.exists_append_pathRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.exists_append_pathRecord

/-- info: 'MonoidProduct.Tropical.NeighborContinuationCases.large_continuation_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborContinuationCases.large_continuation_load

/-- info: 'MonoidProduct.Tropical.NeighborContinuationCases.edge_erasure_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborContinuationCases.edge_erasure_large

/-- info: 'MonoidProduct.Tropical.NeighborContinuationCases.right_single_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborContinuationCases.right_single_load

/-- info: 'MonoidProduct.Tropical.NeighborContinuationCases.left_single_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborContinuationCases.left_single_load

/-- info: 'MonoidProduct.Tropical.NeighborContinuationCases.terminal_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborContinuationCases.terminal_load

/-- info: 'MonoidProduct.Tropical.NeighborContinuationCases.empty_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborContinuationCases.empty_load

/-- info: 'MonoidProduct.Tropical.NeighborContinuationCases.sampled_two_child_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborContinuationCases.sampled_two_child_saved

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.observation_determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.observation_determined

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.mass_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.mass_physical

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.cell_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.cell_labels

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.cell_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.cell_observation

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.call_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.call_observation

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.expected_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.expected_trace

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.RetainedHost.index_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.RetainedHost.index_lt

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.RetainedHost.contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.RetainedHost.contains

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.RetainedHost.expected_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.RetainedHost.expected_profile

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.widthFour_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.widthFour_supported

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryCalls.saturation_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryCalls.saturation_supported

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Triple.path_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Triple.path_mem

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Triple.path_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Triple.path_strict

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Triple.path_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Triple.path_weight

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.positiveReadout_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.positiveReadout_spec

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.encodes_authentic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.encodes_authentic

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.positiveReadout_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.positiveReadout_path

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.leading_single_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.leading_single_value

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailing_single_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailing_single_value

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.leading_pair_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.leading_pair_value

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailing_pair_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailing_pair_value

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.positiveReadout_ne_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.positiveReadout_ne_none_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.encodes_of_cross_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.encodes_of_cross_one

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.encodes_of_cross_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.encodes_of_cross_two

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.positiveReadout_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.positiveReadout_complete

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_hullWithPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_hullWithPath

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.left_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.left_point

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.right_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.right_point

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.left_absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.left_absent

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.right_absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.right_absent

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.left_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.left_exact

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.right_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.right_exact

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.widthFour_left_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.widthFour_left_supported

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.widthFour_right_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.widthFour_right_supported

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.left_enabled_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.left_enabled_iff

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.right_enabled_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.right_enabled_iff

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.left_absent_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.left_absent_supported

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.right_absent_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.right_absent_supported

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.widthFour_left_on_pivot_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.widthFour_left_on_pivot_fiber

/-- info: 'MonoidProduct.DyadicNode.PaidNeighborCalls.widthFour_right_on_pivot_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNeighborCalls.widthFour_right_on_pivot_fiber

/-- info: 'MonoidProduct.DyadicNode.PaidPhysicalPayload.source_physicalBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPhysicalPayload.source_physicalBoundary

/-- info: 'MonoidProduct.DyadicNode.PaidPhysicalPayload.source_le_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPhysicalPayload.source_le_hull

/-- info: 'MonoidProduct.DyadicNode.PaidPhysicalPayload.source_gap_hullFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPhysicalPayload.source_gap_hullFree

/-- info: 'MonoidProduct.DyadicNode.PaidPhysicalPayload.source_gap_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPhysicalPayload.source_gap_length_le

/-- info: 'MonoidProduct.DyadicNode.PaidPhysicalPayload.sqrt_le_two_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPhysicalPayload.sqrt_le_two_sqrt

/-- info: 'MonoidProduct.DyadicNode.PaidPhysicalPayload.supported_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPhysicalPayload.supported_payload

/-- info: 'MonoidProduct.DyadicNode.PaidPhysicalPayload.payload_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPhysicalPayload.payload_exact

/-- info: 'MonoidProduct.DyadicNode.PaidPhysicalPayload.supported_intrinsic_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPhysicalPayload.supported_intrinsic_payload

/-- info: 'MonoidProduct.DyadicNode.PaidPhysicalPayload.intrinsic_payload_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPhysicalPayload.intrinsic_payload_exact

/-- info: 'MonoidProduct.DyadicNode.PaidBlockValidation.minimalTest_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockValidation.minimalTest_exact

/-- info: 'MonoidProduct.DyadicNode.PaidBlockValidation.supported_minimalTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockValidation.supported_minimalTest

/-- info: 'MonoidProduct.DyadicNode.PaidBlockValidation.validate_bad_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockValidation.validate_bad_geometry

/-- info: 'MonoidProduct.DyadicNode.PaidBlockValidation.validate_ne_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockValidation.validate_ne_none_iff

/-- info: 'MonoidProduct.DyadicNode.PaidBlockValidation.validate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockValidation.validate_exact

/-- info: 'MonoidProduct.DyadicNode.PaidBlockValidation.supported_validate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockValidation.supported_validate

/-- info: 'MonoidProduct.DyadicNode.PaidBlockValidation.budgeted_ne_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockValidation.budgeted_ne_none_iff

/-- info: 'MonoidProduct.DyadicNode.PaidBlockValidation.supported_budgeted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockValidation.supported_budgeted

/-- info: 'MonoidProduct.Tropical.CappedProduct.RetainedTable.append_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.RetainedTable.append_matrix

/-- info: 'MonoidProduct.Tropical.CappedProduct.RetainedTable.Valid.append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.RetainedTable.Valid.append

/-- info: 'MonoidProduct.Tropical.CappedProduct.RetainedTable.Valid.positive_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.RetainedTable.Valid.positive_path

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryHistory.left_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryHistory.left_supported

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryHistory.right_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryHistory.right_supported

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryHistory.descriptor_eq_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryHistory.descriptor_eq_run

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryHistory.widthFour_history_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryHistory.widthFour_history_supported

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.cut_eq_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.cut_eq_boundary

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.right_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.right_eq

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.label_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.label_geometry

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.label_children_smaller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.label_children_smaller

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.fiber_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.fiber_labels

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.root_localAddress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.root_localAddress

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.shorter_root_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.shorter_root_local

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.root_product_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.root_product_local

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.local_leading_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.local_leading_correct

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.local_trailing_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.local_trailing_correct

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.local_adjacent_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.local_adjacent_correct

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.local_leading_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.local_leading_complete

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.local_trailing_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.local_trailing_complete

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.local_adjacent_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.local_adjacent_complete

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_tileWithLocalPaths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_tileWithLocalPaths

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.pairAddresses_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.pairAddresses_spec

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.pairAddresses_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.pairAddresses_complete

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.leadingPairPath_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.leadingPairPath_mem

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.leadingPairPath_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.leadingPairPath_strict

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.leadingPairPath_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.leadingPairPath_weight

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.leadingTilePath_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.leadingTilePath_correct

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.leadingTilePath_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.leadingTilePath_complete

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_tileWithLeadingPath' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_tileWithLeadingPath

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailingPairPath_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailingPairPath_mem

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailingPairPath_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailingPairPath_strict

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailingPairPath_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailingPairPath_weight

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailingTilePath_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailingTilePath_correct

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailingTilePath_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailingTilePath_complete

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.singlePath_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.singlePath_mem

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.singlePath_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.singlePath_weight

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.singleAddress_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.singleAddress_finite

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.adjacentRecord_shorter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.adjacentRecord_shorter

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.adjacentTilePath_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.adjacentTilePath_correct

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.adjacentTilePath_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.adjacentTilePath_complete

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_tileWithProperPaths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_tileWithProperPaths

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_gapWithProperPaths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_gapWithProperPaths

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.predecessor_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.predecessor_cut

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.predecessorCost_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.predecessorCost_le

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.cost_le

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.span_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.span_le

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.supportSize_le_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.supportSize_le_span

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.intrinsic_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.intrinsic_valid

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.intrinsic_budget_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.intrinsic_budget_accepts

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.supported_intrinsic_validate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.supported_intrinsic_validate

/-- info: 'MonoidProduct.DyadicNode.PaidValidationMass.supported_intrinsic_budgeted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidValidationMass.supported_intrinsic_budgeted

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.rootHost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.rootHost

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.left

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.RetainedHost.right

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.leftOnFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.leftOnFiber

/-- info: 'MonoidProduct.DyadicNode.PaidRetainedHosts.rightOnFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRetainedHosts.rightOnFiber

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryHistory.expected_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryHistory.expected_profile

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryHistory.expected_pair_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryHistory.expected_pair_profile

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryHistory.observation_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryHistory.observation_true

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryHistory.widthFour_optional_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryHistory.widthFour_optional_supported

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryHistory.widthFour_pair_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryHistory.widthFour_pair_supported

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryHistory.saturation_optional_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryHistory.saturation_optional_supported

/-- info: 'MonoidProduct.DyadicNode.PaidAuxiliaryHistory.saturation_pair_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAuxiliaryHistory.saturation_pair_supported

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.tiles_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.tiles_append

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.children_tiles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.children_tiles

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.blockTiles_tiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.blockTiles_tiles

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.table_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.table_valid

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.payload_determines_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.payload_determines_table

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.supported_withTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.supported_withTable

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.positive_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.positive_path

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.table_valid_of_rich_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.table_valid_of_rich_accepted

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.supported_intrinsic_withTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.supported_intrinsic_withTable

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.richOutput_determines_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.richOutput_determines_table

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.supported_richWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.supported_richWithTable

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.supported_intrinsic_richWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.supported_intrinsic_richWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.hull_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.hull_matrix

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.payload_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.payload_matrix

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.payload_interval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.payload_interval

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.payload_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.payload_none_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_hull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_hull

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_payload

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_context

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.tiles_tiles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.tiles_tiles

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.tiles_unsaturated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.tiles_unsaturated

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.table_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.table_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.payload_determines_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.payload_determines_table

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.tableOutput_discovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.tableOutput_discovered

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.table_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.table_matrix

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_payloadWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_payloadWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_contextWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_contextWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.table_positive_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.table_positive_path

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.tiles_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.tiles_append

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.finalTiles_tiles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.finalTiles_tiles

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.finalTable_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.finalTable_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.finalTable_determined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.finalTable_determined

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_finalWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_finalWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.finalTable_positive_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.finalTable_positive_path

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.singleBlock_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.singleBlock_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_singleOutput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_singleOutput

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_singleContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_singleContext

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.singleContext_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.singleContext_valid

/-- info: 'MonoidProduct.DyadicNode.PaidDerivedAuxiliary.left_present_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDerivedAuxiliary.left_present_iff

/-- info: 'MonoidProduct.DyadicNode.PaidDerivedAuxiliary.right_present_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDerivedAuxiliary.right_present_iff

/-- info: 'MonoidProduct.DyadicNode.PaidDerivedAuxiliary.fiber_iff_paid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDerivedAuxiliary.fiber_iff_paid

/-- info: 'MonoidProduct.DyadicNode.PaidDerivedAuxiliary.widthFour_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDerivedAuxiliary.widthFour_supported

/-- info: 'MonoidProduct.DyadicNode.PaidDerivedAuxiliary.expected_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDerivedAuxiliary.expected_profile

/-- info: 'MonoidProduct.Tropical.CappedProduct.RetainedTable.empty_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.RetainedTable.empty_valid

/-- info: 'MonoidProduct.Tropical.CappedProduct.RetainedTable.Valid.cast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.CappedProduct.RetainedTable.Valid.cast

/-- info: 'MonoidProduct.DyadicNode.foldTables_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.foldTables_valid

/-- info: 'MonoidProduct.DyadicNode.foldTables_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.foldTables_congr

/-- info: 'MonoidProduct.DyadicNode.Tiles.tableLength_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.Tiles.tableLength_eq

/-- info: 'MonoidProduct.DyadicNode.Tiles.tableWord_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.Tiles.tableWord_apply

/-- info: 'MonoidProduct.DyadicNode.Tiles.tableWord_eq_interval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.Tiles.tableWord_eq_interval

/-- info: 'MonoidProduct.DyadicNode.Tiles.foldTables_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.Tiles.foldTables_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.gapTable_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.gapTable_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.packedTiles_determines_foldTables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.packedTiles_determines_foldTables

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.gap_determines_gapTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.gap_determines_gapTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.gapTable_valid_of_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.gapTable_valid_of_accepted

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_gapWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_gapWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.gapTable_positive_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.gapTable_positive_path

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.gapTable_positive_path_of_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.gapTable_positive_path_of_accepted

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.matrix_eq_validate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.matrix_eq_validate

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.bad_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.bad_geometry

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.records_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.records_exact

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.accepted_iff

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.supported_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.supported_output

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.checkClaim_eq_true_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.checkClaim_eq_true_iff

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.supported_checkClaim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.supported_checkClaim

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.supported_intrinsic_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.supported_intrinsic_output

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.budgetedOutput_accepted_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.budgetedOutput_accepted_iff

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.supported_budgetedOutput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.supported_budgetedOutput

/-- info: 'MonoidProduct.DyadicNode.PaidRichValidation.checkClaim_rejected_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRichValidation.checkClaim_rejected_matrix

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.tileTable_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.tileTable_matrix

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.tileTable_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.tileTable_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.retainedTile_of_unsaturated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.retainedTile_of_unsaturated

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.retainedTile_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.retainedTile_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_tileWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_tileWithTable

/-- info: 'MonoidProduct.Tropical.NeighborGatedContinuation.observations_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborGatedContinuation.observations_false

/-- info: 'MonoidProduct.Tropical.NeighborGatedContinuation.observations_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborGatedContinuation.observations_range

/-- info: 'MonoidProduct.Tropical.NeighborGatedContinuation.two_child_saved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborGatedContinuation.two_child_saved

/-- info: 'MonoidProduct.DyadicNode.PaidDescriptorPayload.labels_descriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDescriptorPayload.labels_descriptor

/-- info: 'MonoidProduct.DyadicNode.PaidDescriptorPayload.output_bad_labels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDescriptorPayload.output_bad_labels

/-- info: 'MonoidProduct.DyadicNode.PaidDescriptorPayload.output_bad_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDescriptorPayload.output_bad_geometry

/-- info: 'MonoidProduct.DyadicNode.PaidDescriptorPayload.supported_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDescriptorPayload.supported_fiber

/-- info: 'MonoidProduct.DyadicNode.PaidDescriptorPayload.output_descriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDescriptorPayload.output_descriptor

/-- info: 'MonoidProduct.DyadicNode.PaidDescriptorPayload.supported_locator_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidDescriptorPayload.supported_locator_payload

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.supported_hull_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.supported_hull_local

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.supported_finalWithTable_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.supported_finalWithTable_local

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.suffix_length_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.suffix_length_le

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.supported_intrinsic_finalWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.supported_intrinsic_finalWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.intrinsic_finalTable_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.intrinsic_finalTable_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.intrinsic_finalTable_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.intrinsic_finalTable_correct

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.single_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.single_source

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.single_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.single_mass

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.validate_ne_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFinalValidation.validate_ne_none_iff

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.validate_bad_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFinalValidation.validate_bad_geometry

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.validate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFinalValidation.validate_eq

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.table_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFinalValidation.table_valid

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.supported_validate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFinalValidation.supported_validate

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.intrinsic_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFinalValidation.intrinsic_valid

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFinalValidation.cost_le

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.supported_intrinsic_validate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFinalValidation.supported_intrinsic_validate

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.support_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFinalValidation.support_subset

/-- info: 'MonoidProduct.DyadicNode.PaidFinalValidation.support_span_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFinalValidation.support_span_le

/-- info: 'MonoidProduct.DyadicNode.PaidGatedPrimaryAuxiliary.widthFour_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedPrimaryAuxiliary.widthFour_supported

/-- info: 'MonoidProduct.DyadicNode.PaidGatedPrimaryAuxiliary.expected_profile_on_primary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedPrimaryAuxiliary.expected_profile_on_primary

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryAuxiliary.widthFour_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryAuxiliary.widthFour_supported

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryAuxiliary.expected_profile_on_primary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryAuxiliary.expected_profile_on_primary

/-- info: 'MonoidProduct.Tropical.PaidPrimaryAverage.hostMass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PaidPrimaryAverage.hostMass_eq

/-- info: 'MonoidProduct.Tropical.PaidPrimaryAverage.withinHostLoad_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PaidPrimaryAverage.withinHostLoad_eq

/-- info: 'MonoidProduct.Tropical.PaidPrimaryAverage.physical_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PaidPrimaryAverage.physical_gates

/-- info: 'MonoidProduct.Tropical.PaidPrimaryAverage.central_withinHostLoad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PaidPrimaryAverage.central_withinHostLoad

/-- info: 'MonoidProduct.Tropical.PaidPrimaryAverage.public_withinHostLoad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.PaidPrimaryAverage.public_withinHostLoad

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryAverage.paid_profile_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryAverage.paid_profile_eq

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryAverage.central_paid_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryAverage.central_paid_profile

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.gate_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.gate_lower

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.terminal_not_gate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.terminal_not_gate

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.large_not_gate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.large_not_gate

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.gate_iff_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.gate_iff_small

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.accepted_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.accepted_present

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.skipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.skipped

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.expected_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.expected_profile

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.retained_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.retained_mass

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.quarter_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.quarter_charge

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.charges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.charges_le

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.expected_profile_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.expected_profile_le

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.skipped_samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.skipped_samples

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.sample_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.sample_true

/-- info: 'MonoidProduct.DyadicNode.PaidSmallAuxiliary.widthFour_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSmallAuxiliary.widthFour_supported

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.predecessorLabel_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.predecessorLabel_physical

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.output_right_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.output_right_left

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.output_final_bad_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.output_final_bad_geometry

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.output_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.output_final

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.descriptor_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.descriptor_single

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.final_valid_of_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.final_valid_of_last

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.final_descriptor_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.final_descriptor_correct

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.supported_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.supported_fiber

/-- info: 'MonoidProduct.DyadicNode.PaidAllDescriptorPayload.supported_locator_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidAllDescriptorPayload.supported_locator_payload

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.pivot_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.pivot_central

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.index_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.index_mem

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.index_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.index_lt

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.contains

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.central_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.central_cast

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.cell_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.cell_central

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.pivot_eq_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.pivot_eq_cell

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.primaryCost_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.primaryCost_eq

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.expected_primary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.expected_primary

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.expected_auxiliary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.expected_auxiliary

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.expected_discovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.expected_discovery

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.neighbor_promises' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.neighbor_promises

/-- info: 'MonoidProduct.DyadicNode.PaidCentralDiscovery.widthFour_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidCentralDiscovery.widthFour_supported

/-- info: 'MonoidProduct.DyadicNode.PaidGatedContinuation.cell_cast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedContinuation.cell_cast

/-- info: 'MonoidProduct.DyadicNode.PaidGatedContinuation.sample_eq_observe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedContinuation.sample_eq_observe

/-- info: 'MonoidProduct.DyadicNode.PaidGatedContinuation.observations_disabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedContinuation.observations_disabled

/-- info: 'MonoidProduct.DyadicNode.PaidGatedContinuation.child_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedContinuation.child_bounds

/-- info: 'MonoidProduct.DyadicNode.PaidGatedContinuation.observations_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedContinuation.observations_eq

/-- info: 'MonoidProduct.DyadicNode.PaidGatedContinuation.gate_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedContinuation.gate_small

/-- info: 'MonoidProduct.DyadicNode.PaidGatedContinuation.two_child_saved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidGatedContinuation.two_child_saved

/-- info: 'MonoidProduct.Tropical.ExactHistory.FiniteRange.encode_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.FiniteRange.encode_val

/-- info: 'MonoidProduct.Tropical.ExactHistory.FiniteRange.encode_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.FiniteRange.encode_eq_iff

/-- info: 'MonoidProduct.Tropical.ExactHistory.FiniteRange.fiberEquiv_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.FiniteRange.fiberEquiv_val

/-- info: 'MonoidProduct.Tropical.ExactHistory.FiniteRange.profile_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.FiniteRange.profile_iff

/-- info: 'MonoidProduct.Tropical.ExactHistory.FiniteRange.supportedProfile_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.FiniteRange.supportedProfile_iff

/-- info: 'MonoidProduct.Tropical.ExactHistory.FiniteRange.childBranch_auxiliary_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.FiniteRange.childBranch_auxiliary_independent

/-- info: 'MonoidProduct.Tropical.ExactHistory.FiniteRange.joint_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.FiniteRange.joint_eq_iff

/-- info: 'MonoidProduct.Tropical.ExactHistory.FiniteRange.primaryFiberEquiv_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ExactHistory.FiniteRange.primaryFiberEquiv_read

/-- info: 'MonoidProduct.Tropical.NeighborORPromised.extend_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPromised.extend_cross

/-- info: 'MonoidProduct.Tropical.NeighborORPromised.extend_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPromised.extend_load

/-- info: 'MonoidProduct.Tropical.NeighborORPromised.extend_load_invalid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPromised.extend_load_invalid

/-- info: 'MonoidProduct.Tropical.NeighborORPromised.extend_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPromised.extend_feasible

/-- info: 'MonoidProduct.Tropical.NeighborORPromised.branchFamily_constraint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPromised.branchFamily_constraint

/-- info: 'MonoidProduct.Tropical.NeighborORPromised.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPromised.step

/-- info: 'MonoidProduct.Tropical.NeighborORPromised.family_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPromised.family_exists

/-- info: 'MonoidProduct.Tropical.NeighborORPromised.root_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborORPromised.root_profile

/-- info: 'MonoidProduct.Tropical.NeighborPromisedSeeds.pairedProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPromisedSeeds.pairedProfile

/-- info: 'MonoidProduct.DyadicNode.PaidFullPreparation.primaryCost_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFullPreparation.primaryCost_eq

/-- info: 'MonoidProduct.DyadicNode.PaidFullPreparation.expected_primary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFullPreparation.expected_primary

/-- info: 'MonoidProduct.DyadicNode.PaidFullPreparation.expected_preparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFullPreparation.expected_preparation

/-- info: 'MonoidProduct.DyadicNode.PaidFullPreparation.widthFour_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidFullPreparation.widthFour_supported

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryPayload.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryPayload.append

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryPayload.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryPayload.pair

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryPayload.optional_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryPayload.optional_supported

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryPayload.payloads_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryPayload.payloads_supported

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryPayload.widthFour_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryPayload.widthFour_supported

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryPayload.preparationCost_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryPayload.preparationCost_eq

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryPayload.expected_preparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryPayload.expected_preparation

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryPayload.payloads_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryPayload.payloads_eq

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.retained_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.retained_record

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.terminal_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.terminal_actual

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.branch_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.branch_none_iff

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.branch_negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.branch_negative

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.supported_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.supported_branch

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.shared_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.shared_branch

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.children_smaller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.children_smaller

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.actual_children_smaller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.actual_children_smaller

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.actual_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.actual_positive

/-- info: 'MonoidProduct.DyadicNode.PaidPrimaryTermination.actual_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidPrimaryTermination.actual_erase

/-- info: 'MonoidProduct.DyadicNode.PaidRecursionBudget.coefficient_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRecursionBudget.coefficient_nonneg

/-- info: 'MonoidProduct.DyadicNode.PaidRecursionBudget.preparation_paid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRecursionBudget.preparation_paid

/-- info: 'MonoidProduct.DyadicNode.PaidRecursionBudget.short_cost_le_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRecursionBudget.short_cost_le_budget

/-- info: 'MonoidProduct.DyadicNode.PaidRecursionBudget.budget_le_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRecursionBudget.budget_le_root

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.supported_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.supported_payload

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.supported_prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.supported_prepare

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.prefix_accepted_iff_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.prefix_accepted_iff_unique

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.zero_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.zero_accepted

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.zero_solved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.zero_solved

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.single_solved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.single_solved

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.solved_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.solved_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.unsolved_multiple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.unsolved_multiple

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.unsolved_iff_multiple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.unsolved_iff_multiple

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.retained_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.retained_last

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.supported_prepareWithSolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.supported_prepareWithSolution

/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.clip_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.clip_range

/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.clip_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.clip_eq

/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.observations_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.observations_range

/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.observations_disabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.observations_disabled

/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.weights_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.weights_pos

/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.weights_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.weights_eq

/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.observations_outputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.observations_outputs

/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.lengths_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.lengths_reached

/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.observations_reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.observations_reached

/-- info: 'MonoidProduct.DyadicNode.PaidSharedWeights.weights_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidSharedWeights.weights_reached

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.index_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.index_mem

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.index_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.index_lt

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.contains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.contains

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.mass_le

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.RetainedHost.covers

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.atCell_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.atCell_eq

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.supported_atCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.supported_atCell

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.supported_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.supported_history

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.supported_short_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.supported_short_history

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.history_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.history_covers

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.mem_history_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.mem_history_iff

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.descriptor_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.descriptor_adjacent

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.flag_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.flag_correct

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.terminalBit_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.terminalBit_correct

/-- info: 'MonoidProduct.DyadicNode.PaidShortHost.supported_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortHost.supported_terminal

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.root_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.root_valid

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.empty_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.empty_valid

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.ordered

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.interval_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.interval_spec

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.children_valid_of_labels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.children_valid_of_labels

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.central_children_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.central_children_valid

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.paid_children_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.paid_children_valid

/-- info: 'MonoidProduct.DyadicNode.PaidStatePromises.last_on_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidStatePromises.last_on_valid

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.reject_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.reject_vertex

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.reject_final_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.reject_final_edge

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.matrix_nonfinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.matrix_nonfinal

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.matrix_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.matrix_final

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.nonfinal_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.nonfinal_correct

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.final_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.final_correct

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.matrix_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.matrix_of_valid

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.vertex_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.vertex_correct

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.edge_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.edge_correct

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.terminalBit_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.terminalBit_correct

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.supported_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.supported_terminal

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.shared_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.shared_terminal

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.original_path_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.original_path_erase

/-- info: 'MonoidProduct.DyadicNode.PaidTermination.shared_children_and_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidTermination.shared_children_and_terminal

/-- info: 'MonoidProduct.Tropical.NeighborPromisedSeeds.localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborPromisedSeeds.localData

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.sourceCut_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.sourceCut_le

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.hull_hi_le_sourceCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.hull_hi_le_sourceCut

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.sourceCut_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.sourceCut_step

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.blocks_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.blocks_prefix

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.blocks_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.blocks_whole

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.interval_switching_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.interval_switching_mono

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.block_saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.block_saturated

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.linProd_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.linProd_comp

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.whole_gt_iff_neighbor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.whole_gt_iff_neighbor

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.output_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.output_matrix

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.whole_gt_iff_paid_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.whole_gt_iff_paid_path

/-- info: 'MonoidProduct.DyadicNode.PaidRootThreshold.whole_gt_iff_paid_physicalPath' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRootThreshold.whole_gt_iff_paid_physicalPath

/-- info: 'MonoidProduct.DyadicNode.PaidShortBase.potential_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortBase.potential_of_cuts

/-- info: 'MonoidProduct.DyadicNode.PaidShortBase.target_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortBase.target_empty

/-- info: 'MonoidProduct.DyadicNode.PaidShortBase.profile_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortBase.profile_empty

/-- info: 'MonoidProduct.DyadicNode.PaidShortBase.potential_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortBase.potential_host

/-- info: 'MonoidProduct.DyadicNode.PaidShortBase.terminal_eq_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortBase.terminal_eq_target

/-- info: 'MonoidProduct.DyadicNode.PaidShortBase.family_of_bool_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortBase.family_of_bool_profile

/-- info: 'MonoidProduct.DyadicNode.PaidShortBase.base_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortBase.base_family

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseContinuation.lengths_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseContinuation.lengths_actual

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseContinuation.unit_load_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseContinuation.unit_load_le

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseContinuation.saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseContinuation.saved

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseContinuation.empty_family_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseContinuation.empty_family_load

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseContinuation.profile_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseContinuation.profile_of_cuts

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseContinuation.child_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseContinuation.child_profiles

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseContinuation.continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseContinuation.continuation

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.children_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.children_valid

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.smaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.smaller

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.branch_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.branch_valid

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.host_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.host_state

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.positive

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.erase

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.terminal

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.decomposition

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.history

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.preparation

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseRecursion.exists_localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseRecursion.exists_localData

/-- info: 'MonoidProduct.DyadicNode.PaidRecursiveProfile.potential_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRecursiveProfile.potential_nonneg

/-- info: 'MonoidProduct.DyadicNode.PaidRecursiveProfile.profile_le_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRecursiveProfile.profile_le_root

/-- info: 'MonoidProduct.DyadicNode.PaidRecursiveProfile.state_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRecursiveProfile.state_family

/-- info: 'MonoidProduct.DyadicNode.PaidRecursiveProfile.root_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRecursiveProfile.root_profile

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootComposition.fiber_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootComposition.fiber_eq

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootComposition.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootComposition.positive

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootComposition.label_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootComposition.label_some

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootComposition.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootComposition.last

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootComposition.solved_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootComposition.solved_threshold

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootComposition.solved_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootComposition.solved_profile

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootComposition.target_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootComposition.target_eq

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootComposition.threshold_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootComposition.threshold_profile

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootComposition.threshold_qQueryOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootComposition.threshold_qQueryOn

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.dualConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.dualConstant_nonneg

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.hasDual

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.profile

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.hasDualOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.hasDualOn

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.qQueryOn_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.qQueryOn_upper

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.qQueryOn_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.qQueryOn_zero

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.pure_optLetter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.pure_optLetter

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.linProd_padWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.linProd_padWord

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.threshold_padWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.threshold_padWord

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.hasDual_of_padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.hasDual_of_padded

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.threshold_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.threshold_zero

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.hasDual_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.hasDual_zero

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.dyadic_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.dyadic_envelope

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.sqrt_dyadic_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.sqrt_dyadic_envelope

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.hasDual_all_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.hasDual_all_lengths

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.profile_all_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.profile_all_lengths

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidWidthFourThreshold.dualConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidWidthFourThreshold.dualConstant_nonneg

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidWidthFourThreshold.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidWidthFourThreshold.profile

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidWidthFourThreshold.hasDualOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidWidthFourThreshold.hasDualOn

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidWidthFourThreshold.qQueryOn_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidWidthFourThreshold.qQueryOn_upper

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseRecursion.localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseRecursion.localData

/-- info: 'MonoidProduct.CanonicalFirstTransition.pathValue_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.CanonicalFirstTransition.pathValue_eq_value

/-- info: 'MonoidProduct.CanonicalFirstTransition.positive_endpoint_iff_transition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.CanonicalFirstTransition.positive_endpoint_iff_transition

/-- info: 'MonoidProduct.CanonicalFirstTransition.exists_first_transition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.CanonicalFirstTransition.exists_first_transition

/-- info: 'MonoidProduct.CanonicalFirstTransition.exists_attaining_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.CanonicalFirstTransition.exists_attaining_path

/-- info: 'MonoidProduct.CanonicalFirstTransition.path_le_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.CanonicalFirstTransition.path_le_value

/-- info: 'MonoidProduct.CanonicalFirstTransition.exists_canonical_first_transition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.CanonicalFirstTransition.exists_canonical_first_transition

/-- info: 'MonoidProduct.CanonicalFirstTransition.updateCache_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.CanonicalFirstTransition.updateCache_exact

/-- info: 'MonoidProduct.CanonicalFirstTransition.value_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.CanonicalFirstTransition.value_split

/-- info: 'MonoidProduct.CanonicalFirstTransition.value_scalar_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.CanonicalFirstTransition.value_scalar_proper

/-- info: 'MonoidProduct.CanonicalFirstTransition.updateCache_utri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.CanonicalFirstTransition.updateCache_utri

/-- info: 'MonoidProduct.CanonicalFirstTransition.first_transition_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.CanonicalFirstTransition.first_transition_formula

/-- info: 'MonoidProduct.CanonicalFirstTransition.updateCache_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.CanonicalFirstTransition.updateCache_word

/-- info: 'MonoidProduct.CanonicalFirstTransition.value_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.CanonicalFirstTransition.value_empty

/-- info: 'MonoidProduct.CanonicalFirstTransition.choose_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.CanonicalFirstTransition.choose_half

/-- info: 'MonoidProduct.CanonicalFirstTransition.choose_left_iff_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.CanonicalFirstTransition.choose_left_iff_path

/-- info: 'MonoidProduct.CanonicalFirstTransition.missing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.CanonicalFirstTransition.missing_iff

/-- info: 'MonoidProduct.Tropical.FiniteScalarValidation.exists_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteScalarValidation.exists_cut

/-- info: 'MonoidProduct.Tropical.FiniteScalarValidation.cut_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteScalarValidation.cut_iff

/-- info: 'MonoidProduct.Tropical.FiniteScalarValidation.hasDual_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteScalarValidation.hasDual_eq

/-- info: 'MonoidProduct.Tropical.FiniteScalarValidation.widthFour_validity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteScalarValidation.widthFour_validity

/-- info: 'MonoidProduct.Tropical.FiniteScalarValidation.widthFour_of_preparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteScalarValidation.widthFour_of_preparation

/-- info: 'MonoidProduct.Tropical.FiniteThresholdBottom.lowerFloor_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteThresholdBottom.lowerFloor_lt

/-- info: 'MonoidProduct.Tropical.FiniteThresholdBottom.lowerFloor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteThresholdBottom.lowerFloor_iff

/-- info: 'MonoidProduct.Tropical.FiniteThresholdBottom.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteThresholdBottom.profile

/-- info: 'MonoidProduct.Tropical.FiniteThresholdBottom.widthFour_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteThresholdBottom.widthFour_profile

/-- info: 'MonoidProduct.Tropical.FiniteThresholdBottom.widthFour_hasDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteThresholdBottom.widthFour_hasDual

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.exists_gap_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.exists_gap_scale

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.score_lt_of_value_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.score_lt_of_value_lt

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.score_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.score_lt_iff

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.score_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.score_eq_iff

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.radixTripleCode_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.radixTripleCode_lt

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.radixTripleCode_lt_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.radixTripleCode_lt_iff

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.radixTripleCode_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.radixTripleCode_injective

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.sup_le_of_pairwise_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.sup_le_of_pairwise_order

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.sup_eq_iff_of_pairwise_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.sup_eq_iff_of_pairwise_order

/-- info: 'MonoidProduct.Tropical.LocalQuery.properEntries_eq_of_principals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.properEntries_eq_of_principals

/-- info: 'MonoidProduct.Tropical.LocalQuery.ProductFactor.pair_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ProductFactor.pair_proper

/-- info: 'MonoidProduct.Tropical.LocalQuery.ProductFactor.saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ProductFactor.saturation

/-- info: 'MonoidProduct.Tropical.LocalQuery.productFactor_canonicalWidthThree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.productFactor_canonicalWidthThree

/-- info: 'MonoidProduct.Tropical.LocalQuery.productFactor_pureFour_proper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.productFactor_pureFour_proper

/-- info: 'MonoidProduct.Tropical.LocalQuery.ProductFactor.hasProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ProductFactor.hasProfile

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_pureFour_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_pureFour_proper

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.eraseTop_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.eraseTop_top

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.eraseTop_proper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.eraseTop_proper

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.isUtri_eraseTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.isUtri_eraseTop

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.linProd_eraseTop_proper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.linProd_eraseTop_proper

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.linProd_top_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.linProd_top_le

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.linProd_top_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.linProd_top_eq

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.eraseTop_eq_properEntries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.eraseTop_eq_properEntries

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.eraseTop_eq_of_principals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.eraseTop_eq_of_principals

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.crossing_eq_of_principals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.crossing_eq_of_principals

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.isUtri_equalBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.isUtri_equalBlock

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.equalBlock_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.equalBlock_prefix

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.equalBlock_whole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.equalBlock_whole

/-- info: 'MonoidProduct.Tropical.PureOptimizationSplit.equalBlock_top_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.PureOptimizationSplit.equalBlock_top_eq

/-- info: 'MonoidProduct.Tropical.LocalQuery.productFactor_fullWidthFour' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.productFactor_fullWidthFour

/-- info: 'MonoidProduct.Tropical.LocalQuery.productFactor_pureFive_proper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.productFactor_pureFive_proper

/-- info: 'MonoidProduct.Tropical.LocalQuery.productFactor_canonicalWidthFour' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.productFactor_canonicalWidthFour

/-- info: 'MonoidProduct.Tropical.LocalQuery.productFactor_pureFive_canonicalProper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.productFactor_pureFive_canonicalProper

/-- info: 'MonoidProduct.Tropical.LocalQuery.widthFiveSaturationConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.widthFiveSaturationConstant_nonneg

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_widthFiveSaturation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_widthFiveSaturation

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_widthFiveSaturation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_widthFiveSaturation

/-- info: 'MonoidProduct.Tropical.LocalQuery.supported_widthFive_nodeSaturation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.supported_widthFive_nodeSaturation

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.widthFive_saturation_program_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.widthFive_saturation_program_supported

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.widthFive_clipped_saturation_program_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.widthFive_clipped_saturation_program_supported

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.positionRead_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.positionRead_eq_iff

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.hasDualOn_of_positionRead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.hasDualOn_of_positionRead

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.hasDual_tagged_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.hasDual_tagged_restrict

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.hasDualOn_tripleReadTranscript' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.hasDualOn_tripleReadTranscript

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.tripleReadTranscript_label' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.tripleReadTranscript_label

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.keyedValue_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.keyedValue_le_iff

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.tripleScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.tripleScale_pos

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.tripleScale_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.tripleScale_gap

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.taggedLetter_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.taggedLetter_pure

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.tripleCandidate_tagged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.tripleCandidate_tagged

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.sup_tripleCandidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.sup_tripleCandidate

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_eq_iff

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.hasDual_canonicalTripleDescriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.hasDual_canonicalTripleDescriptor

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalWidthFour_determined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalWidthFour_determined

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalDualConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalDualConstant_nonneg

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.hasDual_canonicalWidthFour' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.hasDual_canonicalWidthFour

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.supported_canonicalWidthFour' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.supported_canonicalWidthFour

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalWidthFour_qQueryOn_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalWidthFour_qQueryOn_upper

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalWidthFour_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalWidthFour_missing

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalWidthFour_top_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalWidthFour_top_spec

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalWidthFour_short' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalWidthFour_short

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.decodeTriple_keyedValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.decodeTriple_keyedValue

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.decodeTriple_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.decodeTriple_bot

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTopTranscript_descriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTopTranscript_descriptor

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.hasDual_canonicalTopTranscript_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.hasDual_canonicalTopTranscript_add

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.topTranscriptConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.topTranscriptConstant_nonneg

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.hasDual_canonicalTopTranscript' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.hasDual_canonicalTopTranscript

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.topRawWeights_of_descriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.topRawWeights_of_descriptor

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.tripleDescriptorValue_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.tripleDescriptorValue_monotone

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.tripleDescriptorValue_keyedValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.tripleDescriptorValue_keyedValue

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.tripleDescriptorValue_eq_bot_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.tripleDescriptorValue_eq_bot_iff

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.tripleDescriptorValue_canonicalTripleDescriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.tripleDescriptorValue_canonicalTripleDescriptor

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_eq_bot_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_eq_bot_iff

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_short' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_short

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_attained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_attained

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_attaining_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_attaining_optimal

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_min_code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_min_code

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_earliest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_earliest

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.tripleCode_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.tripleCode_injective

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_attaining_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_attaining_unique

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_eq_bot_iff_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_eq_bot_iff_top

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_spec

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.mapped_proper_hasDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.mapped_proper_hasDual

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.crossingConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.crossingConstant_nonneg

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.crossing_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.crossing_hasDual

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.exists_crossing_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.exists_crossing_call

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.child_product_top_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.child_product_top_eq

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.entryInv_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.entryInv_one

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.entryInv_letter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.entryInv_letter

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.entryInv_linProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.entryInv_linProd

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.entry_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.entry_mem

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.entryInv_eraseTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.entryInv_eraseTop

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.top_mem_entrySums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.top_mem_entrySums

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.crossing_mem_entrySums' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.crossing_mem_entrySums

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.encodeTop_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.encodeTop_val

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.encodeCross_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.encodeCross_val

/-- info: 'MonoidProduct.Tropical.WidthFourFullProduct.matrix_eq_iff_proper_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourFullProduct.matrix_eq_iff_proper_top

/-- info: 'MonoidProduct.Tropical.WidthFourFullProduct.fullDualConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourFullProduct.fullDualConstant_nonneg

/-- info: 'MonoidProduct.Tropical.WidthFourFullProduct.hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourFullProduct.hasDual

/-- info: 'MonoidProduct.Tropical.WidthFourFullProduct.supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourFullProduct.supported

/-- info: 'MonoidProduct.Tropical.WidthFourFullProduct.qQueryOn_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourFullProduct.qQueryOn_upper

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.thresholdConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.thresholdConstant_nonneg

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.mapped_threshold_hasDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.mapped_threshold_hasDual

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.exists_test_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.exists_test_call

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.nativeCapCoefficient_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.nativeCapCoefficient_nonneg

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.native_cap_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.native_cap_schedule

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalarOptimizerCoefficient_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalarOptimizerCoefficient_nonneg

/-- info: 'MonoidProduct.le_widthFourTripleValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.le_widthFourTripleValue

/-- info: 'MonoidProduct.widthFourTripleValue_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.widthFourTripleValue_le

/-- info: 'MonoidProduct.widthFourTripleValue_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.widthFourTripleValue_succ

/-- info: 'MonoidProduct.linProd_pure_widthFour_two_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.linProd_pure_widthFour_two_eq

/-- info: 'MonoidProduct.linProd_pure_widthFour_top_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.linProd_pure_widthFour_top_eq

/-- info: 'MonoidProduct.widthFourTripleValue_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.widthFourTripleValue_eq_bot_iff

/-- info: 'MonoidProduct.widthFourPerturbedLetter_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.widthFourPerturbedLetter_pure

/-- info: 'MonoidProduct.widthFourPerturbedLetter_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.widthFourPerturbedLetter_eq_bot_iff

/-- info: 'MonoidProduct.widthFourPerturbedLetter_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.widthFourPerturbedLetter_triple

/-- info: 'MonoidProduct.exists_widthFourTripleValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.exists_widthFourTripleValue_eq

/-- info: 'MonoidProduct.mem_widthFourCandidateValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.mem_widthFourCandidateValues

/-- info: 'MonoidProduct.pure_widthFour_top_mem_candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.pure_widthFour_top_mem_candidates

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.powerDualConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.powerDualConstant_nonneg

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.power_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.power_hasDual

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.power_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.power_envelope

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.sqrt_power_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.sqrt_power_envelope

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalarDualConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalarDualConstant_nonneg

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalar_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalar_hasDual

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalar_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalar_profile

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalar_qQueryOn_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalar_qQueryOn_upper

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalarOptimum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalarOptimum_eq

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalarCrossCall_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalarCrossCall_cap

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalarCrossCall_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalarCrossCall_error

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalarTestCall_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalarTestCall_cap

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalarTestCall_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalarTestCall_error

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalarProgram_capped_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalarProgram_capped_success

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalarBudget_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalarBudget_pos

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalarBudget_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalarBudget_ge

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalarBudget_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalarBudget_le

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.power_preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.power_preparation

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.treeTop_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.treeTop_zero

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.tree_product_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.tree_product_children

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.treeTop_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.treeTop_succ

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.treeTop_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.treeTop_root

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.bot_mem_scalarAlphabet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.bot_mem_scalarAlphabet

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.mem_scalarAlphabet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.mem_scalarAlphabet

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.encodedScalar_hasDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.encodedScalar_hasDual

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.exists_scalar_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.exists_scalar_call

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalarCrossCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalarCrossCall

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalarTestCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalarTestCall

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalarProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalarProgram

/-- info: 'MonoidProduct.Tropical.GenericCanonical.keyedValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.keyedValue

/-- info: 'MonoidProduct.Tropical.GenericCanonical.penalizedValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.penalizedValue

/-- info: 'MonoidProduct.Tropical.GenericCanonical.keyedValue_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.keyedValue_le_iff

/-- info: 'MonoidProduct.Tropical.GenericCanonical.publicScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.publicScale

/-- info: 'MonoidProduct.Tropical.GenericCanonical.descriptor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.descriptor

/-- info: 'MonoidProduct.Tropical.GenericCanonical.perturbedMaximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.perturbedMaximum

/-- info: 'MonoidProduct.Tropical.GenericCanonical.descriptor_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.descriptor_eq_iff

/-- info: 'MonoidProduct.Tropical.GenericCanonical.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.decode

/-- info: 'MonoidProduct.Tropical.GenericCanonical.decode_keyedValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.decode_keyedValue

/-- info: 'MonoidProduct.Tropical.GenericCanonical.decode_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.decode_bot

/-- info: 'MonoidProduct.Tropical.GenericCanonical.descriptor_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.descriptor_attained

/-- info: 'MonoidProduct.Tropical.GenericCanonical.positionRead' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.positionRead

/-- info: 'MonoidProduct.Tropical.GenericCanonical.positionRead_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.positionRead_eq_iff

/-- info: 'MonoidProduct.Tropical.GenericCanonical.hasDualOn_of_positionRead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.hasDualOn_of_positionRead

/-- info: 'MonoidProduct.Tropical.GenericCanonical.hasDual_tagged_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.hasDual_tagged_restrict

/-- info: 'MonoidProduct.Tropical.GenericCanonical.hasDualOn_descriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.hasDualOn_descriptor

/-- info: 'MonoidProduct.Tropical.GenericCanonical.readTranscript' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.readTranscript

/-- info: 'MonoidProduct.Tropical.GenericCanonical.hasDualOn_readTranscript' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.hasDualOn_readTranscript

/-- info: 'MonoidProduct.Tropical.GenericCanonical.hasDualOn_readTranscript_of_finite_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.hasDualOn_readTranscript_of_finite_range

/-- info: 'MonoidProduct.Tropical.GenericCanonical.hasDualOn_canonicalTranscript' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonical.hasDualOn_canonicalTranscript

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.candidate

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.canonical

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.scale

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.taggedLetter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.taggedLetter

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.taggedLetter_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.taggedLetter_pure

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.candidate_tagged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.candidate_tagged

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.perturbedMaximum_eq_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.perturbedMaximum_eq_top

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.canonical_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.canonical_eq_iff

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.hasDual_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.hasDual_canonical

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.address

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.transcript

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.hasDual_transcript' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.hasDual_transcript

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.hasDual_transcript_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.hasDual_transcript_empty

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.hasDual_transcript_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.hasDual_transcript_sqrt

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.transcript_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.transcript_records

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.canonical_attaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.canonical_attaining

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.canonical_lex_earliest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.canonical_lex_earliest

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.canonical_eq_bot_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.canonical_eq_bot_iff

/-- info: 'MonoidProduct.Tropical.GenericCanonicalPath.transcript_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericCanonicalPath.transcript_missing

/-- info: 'MonoidProduct.Tropical.GenericScalar.powerDualConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.powerDualConstant

/-- info: 'MonoidProduct.Tropical.GenericScalar.powerDualConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.powerDualConstant_nonneg

/-- info: 'MonoidProduct.Tropical.GenericScalar.power_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.power_hasDual

/-- info: 'MonoidProduct.Tropical.GenericScalar.power_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.power_envelope

/-- info: 'MonoidProduct.Tropical.GenericScalar.sqrt_power_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.sqrt_power_envelope

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarDualConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarDualConstant

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarDualConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarDualConstant_nonneg

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalar_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalar_hasDual

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalar_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalar_profile

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalar_qQueryOn_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalar_qQueryOn_upper

/-- info: 'MonoidProduct.Tropical.GenericScalar.bundledLetter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.bundledLetter

/-- info: 'MonoidProduct.Tropical.GenericScalar.top_mem_entrySums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.top_mem_entrySums

/-- info: 'MonoidProduct.Tropical.GenericScalar.crossing_mem_entrySums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.crossing_mem_entrySums

/-- info: 'MonoidProduct.Tropical.GenericScalar.encodeTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.encodeTop

/-- info: 'MonoidProduct.Tropical.GenericScalar.encodeCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.encodeCross

/-- info: 'MonoidProduct.Tropical.GenericScalar.encodeTop_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.encodeTop_val

/-- info: 'MonoidProduct.Tropical.GenericScalar.encodeCross_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.encodeCross_val

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalar_validity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalar_validity

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalar_of_preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalar_of_preparation

/-- info: 'MonoidProduct.Tropical.GenericScalar.Factors.of_smaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.Factors.of_smaller

/-- info: 'MonoidProduct.Tropical.GenericScalar.tropical_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.tropical_test

/-- info: 'MonoidProduct.Tropical.GenericScalar.crossingValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.crossingValue

/-- info: 'MonoidProduct.Tropical.GenericScalar.mapped_proper_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.mapped_proper_hasDual

/-- info: 'MonoidProduct.Tropical.GenericScalar.crossingConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.crossingConstant

/-- info: 'MonoidProduct.Tropical.GenericScalar.crossingConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.crossingConstant_nonneg

/-- info: 'MonoidProduct.Tropical.GenericScalar.crossing_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.crossing_hasDual

/-- info: 'MonoidProduct.Tropical.GenericScalar.child_product_top_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.child_product_top_eq

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarTop

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarCross

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarLeaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarLeaf

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarOptimum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarOptimum_eq

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarCrossCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarCrossCall

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarCrossCall_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarCrossCall_cap

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarCrossCall_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarCrossCall_error

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarTestCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarTestCall

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarTestCall_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarTestCall_cap

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarTestCall_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarTestCall_error

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarProgram

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarProgram_capped_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarProgram_capped_success

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarBudget

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarBudget_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarBudget_pos

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarBudget_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarBudget_ge

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarBudget_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarBudget_le

/-- info: 'MonoidProduct.Tropical.GenericScalar.power_preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.power_preparation

/-- info: 'MonoidProduct.Tropical.GenericScalar.matrix_eq_of_proper_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.matrix_eq_of_proper_top

/-- info: 'MonoidProduct.Tropical.GenericScalar.fullDualConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.fullDualConstant

/-- info: 'MonoidProduct.Tropical.GenericScalar.fullDualConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.fullDualConstant_nonneg

/-- info: 'MonoidProduct.Tropical.GenericScalar.full_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.full_hasDual

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarDualConstant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarDualConstant_eq

/-- info: 'MonoidProduct.Tropical.GenericScalar.pureFourFactors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.pureFourFactors

/-- info: 'MonoidProduct.Tropical.GenericScalar.pureFour_full_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.pureFour_full_hasDual

/-- info: 'MonoidProduct.Tropical.GenericScalar.thresholdConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.thresholdConstant

/-- info: 'MonoidProduct.Tropical.GenericScalar.thresholdConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.thresholdConstant_nonneg

/-- info: 'MonoidProduct.Tropical.GenericScalar.mapped_threshold_hasDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.mapped_threshold_hasDual

/-- info: 'MonoidProduct.Tropical.GenericScalar.exists_test_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.exists_test_call

/-- info: 'MonoidProduct.Tropical.GenericScalar.nativeCapCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.nativeCapCoefficient

/-- info: 'MonoidProduct.Tropical.GenericScalar.nativeCapCoefficient_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.nativeCapCoefficient_nonneg

/-- info: 'MonoidProduct.Tropical.GenericScalar.native_cap_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.native_cap_schedule

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarOptimizerCoefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarOptimizerCoefficient

/-- info: 'MonoidProduct.Tropical.GenericScalar.scalarOptimizerCoefficient_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.scalarOptimizerCoefficient_nonneg

/-- info: 'MonoidProduct.Tropical.GenericScalar.treeTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.treeTop

/-- info: 'MonoidProduct.Tropical.GenericScalar.treeCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.treeCross

/-- info: 'MonoidProduct.Tropical.GenericScalar.treeTop_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.treeTop_zero

/-- info: 'MonoidProduct.Tropical.GenericScalar.tree_product_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.tree_product_children

/-- info: 'MonoidProduct.Tropical.GenericScalar.treeTop_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.treeTop_succ

/-- info: 'MonoidProduct.Tropical.GenericScalar.treeTop_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.treeTop_root

/-- info: 'MonoidProduct.PureTransitionCodes.weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.weight

/-- info: 'MonoidProduct.PureTransitionCodes.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.value

/-- info: 'MonoidProduct.PureTransitionCodes.weight_le_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.weight_le_value

/-- info: 'MonoidProduct.PureTransitionCodes.value_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.value_le

/-- info: 'MonoidProduct.PureTransitionCodes.value_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.value_eq_bot_iff

/-- info: 'MonoidProduct.PureTransitionCodes.exists_attaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.exists_attaining

/-- info: 'MonoidProduct.PureTransitionCodes.radixCode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.radixCode

/-- info: 'MonoidProduct.PureTransitionCodes.radixCode_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.radixCode_lt

/-- info: 'MonoidProduct.PureTransitionCodes.radixCode_succ_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.radixCode_succ_lt_iff

/-- info: 'MonoidProduct.PureTransitionCodes.radixCode_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.radixCode_injective

/-- info: 'MonoidProduct.PureTransitionCodes.radixCode_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.radixCode_eq_sum

/-- info: 'MonoidProduct.PureTransitionCodes.LexEarlier' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.LexEarlier

/-- info: 'MonoidProduct.PureTransitionCodes.radixCode_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.radixCode_lt_iff

/-- info: 'MonoidProduct.PureTransitionCodes.perturbedLetter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.perturbedLetter

/-- info: 'MonoidProduct.PureTransitionCodes.perturbedLetter_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.perturbedLetter_pure

/-- info: 'MonoidProduct.PureTransitionCodes.perturbedLetter_eq_bot_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.perturbedLetter_eq_bot_iff

/-- info: 'MonoidProduct.PureTransitionCodes.perturbedLetter_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.perturbedLetter_weight

/-- info: 'MonoidProduct.PureTransitionCodes.perturbedLetter_weight_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.perturbedLetter_weight_all

/-- info: 'MonoidProduct.PureTransitionCodes.candidateValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.candidateValues

/-- info: 'MonoidProduct.PureTransitionCodes.weight_mem_candidateValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.weight_mem_candidateValues

/-- info: 'MonoidProduct.PureTransitionCodes.value_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.value_zero

/-- info: 'MonoidProduct.PureTransitionCodes.value_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.value_empty

/-- info: 'MonoidProduct.PureTransitionCodes.value_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.value_succ

/-- info: 'MonoidProduct.tmul_pure_right_successor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.tmul_pure_right_successor

/-- info: 'MonoidProduct.linProd_pure_prefix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.linProd_pure_prefix_eq

/-- info: 'MonoidProduct.linProd_pure_top_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.linProd_pure_top_eq

/-- info: 'MonoidProduct.linProd_pure_top_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.linProd_pure_top_eq_bot_iff

/-- info: 'MonoidProduct.exists_linProd_pure_top_attaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.exists_linProd_pure_top_attaining

/-- info: 'MonoidProduct.Tropical.GenericScalar.canonicalTop_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.canonicalTop_hasDual

/-- info: 'MonoidProduct.Tropical.GenericScalar.matrixTopRecords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.matrixTopRecords

/-- info: 'MonoidProduct.Tropical.GenericScalar.matrixTopRecords_hasDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.matrixTopRecords_hasDual

/-- info: 'MonoidProduct.Tropical.GenericScalar.matrixTopRecords_hasDual_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.matrixTopRecords_hasDual_affine

/-- info: 'MonoidProduct.Tropical.GenericScalar.matrixTopRecords_qQueryOn_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.matrixTopRecords_qQueryOn_upper

/-- info: 'MonoidProduct.Tropical.GenericScalar.affineStepConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.affineStepConstant

/-- info: 'MonoidProduct.Tropical.GenericScalar.affineStepConstant_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.affineStepConstant_pos

/-- info: 'MonoidProduct.Tropical.GenericScalar.fullDualConstant_le_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.fullDualConstant_le_affine

/-- info: 'MonoidProduct.Tropical.GenericScalar.full_hasDual_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.full_hasDual_affine

/-- info: 'MonoidProduct.Tropical.GenericScalar.full_qQueryOn_upper_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.full_qQueryOn_upper_affine

/-- info: 'MonoidProduct.Tropical.GenericScalar.smaller_step_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.smaller_step_hasDual

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.recordJump' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.recordJump

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.recordJump_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.recordJump_mem

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.recordJump_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.recordJump_weight

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.adjacentBoundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.adjacentBoundary

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.adjacentBoundary_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.adjacentBoundary_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.pairBoundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.pairBoundary

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.pairBoundary_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.pairBoundary_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.threeTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.threeTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.threeTable_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.threeTable_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalThreePathReadout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalThreePathReadout

/-- info: 'MonoidProduct.Tropical.CappedProduct.FullTable.Valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.CappedProduct.FullTable.Valid

/-- info: 'MonoidProduct.Tropical.CappedProduct.leading_path_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.CappedProduct.leading_path_mem

/-- info: 'MonoidProduct.Tropical.CappedProduct.trailing_path_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.CappedProduct.trailing_path_mem

/-- info: 'MonoidProduct.Tropical.CappedProduct.principalBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.CappedProduct.principalBoundary

/-- info: 'MonoidProduct.Tropical.CappedProduct.principalTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.CappedProduct.principalTable

/-- info: 'MonoidProduct.Tropical.CappedProduct.principalTable_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.CappedProduct.principalTable_matrix

/-- info: 'MonoidProduct.Tropical.CappedProduct.principalTable_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.CappedProduct.principalTable_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.retainedTile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.retainedTile

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.retainedTile_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.retainedTile_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.tileWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.tileWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_tileWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_tileWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.shorter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.shorter

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.tile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.tile

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.shorter_determines_tile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.shorter_determines_tile

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_tile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_tile

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.packedTile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.packedTile

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_packedTile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_packedTile

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gap

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gap_matrix_readout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gap_matrix_readout

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_gap

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gap_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gap_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hull

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_hull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_hull

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hull_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hull_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_validatedTile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_validatedTile

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.checkedTile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.checkedTile

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_checkedTile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_checkedTile

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalThree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalThree

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalFour' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalFour

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.saturationConstant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.saturationConstant

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.saturationConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.saturationConstant_nonneg

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_nodeSaturation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_nodeSaturation

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.payload

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_payload

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.payload_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.payload_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.minimalTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.minimalTest

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.minimalTest_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.minimalTest_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_minimalTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_minimalTest

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.cut' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.cut

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.Geometry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.Geometry

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.predecessorTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.predecessorTest

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.validate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.validate

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.validate_bad_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.validate_bad_geometry

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.Valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.Valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.validate_ne_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.validate_ne_none_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.validate_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.validate_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.predecessorCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.predecessorCost

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.support

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.cost

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_validate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_validate

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supportSize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supportSize

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.budgeted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.budgeted

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.budgeted_ne_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.budgeted_ne_none_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_budgeted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_budgeted

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.predecessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.predecessor

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.predecessor_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.predecessor_cut

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.predecessorCost_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.predecessorCost_le

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.cost_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.cost_le

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.intrinsic_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.intrinsic_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_validate_ownMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.Validation.supported_validate_ownMass


/-! Exact axiom guards for the complete exponential-width query construction. -/

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_family

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricContextTables.singleOutput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricContextTables.singleOutput

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricContextTables.supported_singleOutput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricContextTables.supported_singleOutput

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricContextTables.singleContext_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricContextTables.singleContext_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricContextTables.supported_discover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricContextTables.supported_discover

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.labels' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.labels

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.labels_descriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.labels_descriptor

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.output

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.output_bad_labels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.output_bad_labels

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.output_bad_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.output_bad_geometry

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.support

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.supported_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.supported_fiber

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.output_descriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.output_descriptor

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.supported_locator_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.supported_locator_payload

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.payload

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.records

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.supported_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.supported_payload

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.validate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.validate

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.Valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.Valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.validate_ne_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.validate_ne_none_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.support

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.cost

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.supported_validate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.supported_validate

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.cost_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.cost_le

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.supported_validate_ownMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.supported_validate_ownMass

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.intrinsic_valid_of_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.intrinsic_valid_of_last

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.intrinsic_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.intrinsic_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.payload_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.payload_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.validate_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.validate_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.single_predecessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadFinal.single_predecessor

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.output

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.matrix_eq_validate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.matrix_eq_validate

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.bad_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.bad_geometry

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.records_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.records_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.accepted_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.accepted_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.supported_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.supported_output

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.checkClaim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.checkClaim

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.checkClaim_eq_true_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.checkClaim_eq_true_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.supported_checkClaim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.supported_checkClaim

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.supported_intrinsic_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.supported_intrinsic_output

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.budgetedOutput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.budgetedOutput

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.budgetedOutput_accepted_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.budgetedOutput_accepted_iff

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.supported_budgetedOutput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.supported_budgetedOutput

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.checkClaim_rejected_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.checkClaim_rejected_matrix

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.Descriptor.output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.Descriptor.output

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.Descriptor.output_bad_labels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.Descriptor.output_bad_labels

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.Descriptor.output_bad_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.Descriptor.output_bad_geometry

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.Descriptor.support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.Descriptor.support

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.Descriptor.supported_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.Descriptor.supported_fiber

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.Descriptor.output_descriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.Descriptor.output_descriptor

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.Descriptor.supported_locator_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayloadRich.Descriptor.supported_locator_payload

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.decodeTile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.decodeTile

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.decodeTile_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.decodeTile_records

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.decode

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.table

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.table_eq_fold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.table_eq_fold

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.table_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.table_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.table_positive_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.table_positive_path

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.retain

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.validateWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.validateWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.supported_validateWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.supported_validateWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.retain_validated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.retain_validated

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.table_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.table_matrix

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.supported_validateWithTable_ownMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.supported_validateWithTable_ownMass

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.accepted_table_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.accepted_table_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.payload_determines_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.payload_determines_records

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.payloadWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.payloadWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.supported_payloadWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricFinalWitnessTables.supported_payloadWithTable

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseContinuation.empty_family_load' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseContinuation.empty_family_load

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseContinuation.profile_of_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseContinuation.profile_of_cuts

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseContinuation.child_profiles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseContinuation.child_profiles

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseContinuation.continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseContinuation.continuation

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseData.primary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseData.primary

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseData.auxiliary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseData.auxiliary

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseData.children_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseData.children_valid

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseData.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseData.branch

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseData.smaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseData.smaller

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseData.branch_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseData.branch_valid

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseData.host_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseData.host_state

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseData.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseData.positive

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseData.erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseData.erase

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseData.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseData.terminal

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseData.decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseData.decomposition

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseData.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseData.history

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseData.preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseData.preparation

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseRecursion.localData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseRecursion.localData

/-- info: 'MonoidProduct.DyadicNode.ParametricNonBaseRecursion.exists_localData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricNonBaseRecursion.exists_localData

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.supported_saturation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistory.supported_saturation

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.discovery_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistory.discovery_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.existing_left_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistory.existing_left_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.existing_right_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistory.existing_right_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.neighborCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistory.neighborCost

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.left_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistory.left_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.right_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistory.right_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.history_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistory.history_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.auxiliary_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistory.auxiliary_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.auxiliary_optional_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistory.auxiliary_optional_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.auxiliary_pair_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistory.auxiliary_pair_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistory.gated_auxiliary_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistory.gated_auxiliary_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks.output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks.output

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks.support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks.support

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks.output_nonfinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks.output_nonfinal

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks.output_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks.output_final

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks.supported_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks.supported_fiber

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks.supported_locator_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullBlocks.supported_locator_payload

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPreparation.auxiliaryCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullPreparation.auxiliaryCost

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPreparation.primaryCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullPreparation.primaryCost

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPreparation.supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullPreparation.supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.optionalOutput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.optionalOutput

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.optionalSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.optionalSupport

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.optional_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.optional_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.history

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.payloads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.payloads

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.payloadSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.payloadSupport

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.validationCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.validationCost

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.payloads_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.payloads_supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.preparationCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.preparationCost

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.supported

/-- info: 'MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.payloads_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPaidHistoryFullPrimary.payloads_eq

/-- info: 'MonoidProduct.DyadicNode.ParametricPreparationBudget.primaryCost_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPreparationBudget.primaryCost_eq

/-- info: 'MonoidProduct.DyadicNode.ParametricPreparationBudget.auxiliaryCost_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPreparationBudget.auxiliaryCost_eq

/-- info: 'MonoidProduct.DyadicNode.ParametricPreparationBudget.preparation_paid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricPreparationBudget.preparation_paid

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursionBudget.primaryCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRecursionBudget.primaryCost

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursionBudget.expected_primary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRecursionBudget.expected_primary

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursionBudget.auxiliaryCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRecursionBudget.auxiliaryCost

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursionBudget.expected_auxiliary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRecursionBudget.expected_auxiliary

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursionBudget.expected_preparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRecursionBudget.expected_preparation

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursionBudget.coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRecursionBudget.coefficient

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursionBudget.coefficient_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRecursionBudget.coefficient_nonneg

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursionBudget.preparation_paid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRecursionBudget.preparation_paid

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursionBudget.short_cost_le_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRecursionBudget.short_cost_le_budget

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursionBudget.budget_le_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRecursionBudget.budget_le_root

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursiveProfile.potential_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRecursiveProfile.potential_nonneg

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursiveProfile.profile_le_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRecursiveProfile.profile_le_root

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursiveProfile.state_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRecursiveProfile.state_family

/-- info: 'MonoidProduct.DyadicNode.ParametricRecursiveProfile.root_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRecursiveProfile.root_profile

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.payload

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.prepare

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.supported_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.supported_payload

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.supported_prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.supported_prepare

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.prefix_accepted_iff_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.prefix_accepted_iff_unique

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.solved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.solved

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.zero_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.zero_accepted

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.zero_solved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.zero_solved

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.single_solved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.single_solved

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.solved_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.solved_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.unsolved_multiple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.unsolved_multiple

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.unsolved_iff_multiple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.unsolved_iff_multiple

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.retained_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.retained_last

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.prepareWithSolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.prepareWithSolution

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.supported_prepareWithSolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.supported_prepareWithSolution

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.threshold

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.fiber_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.fiber_eq

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.positive

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.label_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.label_some

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.last

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.solved_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.solved_threshold

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.solved_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.solved_profile

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.target_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.target_eq

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.threshold_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.threshold_profile

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.threshold_qQueryOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootComposition.threshold_qQueryOn

/-- info: 'MonoidProduct.DyadicNode.ParametricRootThreshold.output_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRootThreshold.output_matrix

/-- info: 'MonoidProduct.DyadicNode.ParametricRootThreshold.whole_gt_iff_paid_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRootThreshold.whole_gt_iff_paid_path

/-- info: 'MonoidProduct.DyadicNode.ParametricRootThreshold.whole_gt_iff_paid_physicalPath' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricRootThreshold.whole_gt_iff_paid_physicalPath

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.target

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.potential

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.profile

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.potential_of_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.potential_of_cuts

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.target_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.target_empty

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.profile_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.profile_empty

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.potential_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.potential_host

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.terminal_eq_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.terminal_eq_target

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.family_of_bool_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.family_of_bool_profile

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.base_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.base_family

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.atCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.atCell

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.history

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.atCell_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.atCell_eq

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.supported_atCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.supported_atCell

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.supported_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.supported_history

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.supported_short_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.supported_short_history

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.history_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.history_covers

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.mem_history_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.mem_history_iff

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.descriptor_adjacent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.descriptor_adjacent

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.flag

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.flag_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.flag_correct

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.terminalBit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.terminalBit

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.terminalBit_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.terminalBit_correct

/-- info: 'MonoidProduct.DyadicNode.ParametricShortHost.supported_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricShortHost.supported_terminal

/-- info: 'MonoidProduct.Tropical.ParametricTermination.vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.ParametricTermination.vertex

/-- info: 'MonoidProduct.Tropical.ParametricTermination.edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.ParametricTermination.edge

/-- info: 'MonoidProduct.Tropical.ParametricTermination.rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.ParametricTermination.rejected

/-- info: 'MonoidProduct.Tropical.ParametricTermination.vertex_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.ParametricTermination.vertex_correct

/-- info: 'MonoidProduct.Tropical.ParametricTermination.edge_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.ParametricTermination.edge_correct

/-- info: 'MonoidProduct.Tropical.ParametricTermination.vertex_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.ParametricTermination.vertex_path

/-- info: 'MonoidProduct.Tropical.ParametricTermination.edge_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.ParametricTermination.edge_paths

/-- info: 'MonoidProduct.Tropical.ParametricTermination.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.ParametricTermination.branch

/-- info: 'MonoidProduct.Tropical.ParametricTermination.branch_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.ParametricTermination.branch_none_iff

/-- info: 'MonoidProduct.Tropical.ParametricTermination.branch_negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.ParametricTermination.branch_negative

/-- info: 'MonoidProduct.Tropical.ParametricTermination.supported_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.ParametricTermination.supported_branch

/-- info: 'MonoidProduct.Tropical.ParametricTermination.physical_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.ParametricTermination.physical_split

/-- info: 'MonoidProduct.Tropical.ParametricTermination.original_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.ParametricTermination.original_split

/-- info: 'MonoidProduct.Tropical.ParametricTermination.original_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.ParametricTermination.original_erase

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationBlocks.matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationBlocks.matrix

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationBlocks.terminalBit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationBlocks.terminalBit

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationBlocks.terminalBit_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationBlocks.terminalBit_correct

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationBlocks.final_valid_of_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationBlocks.final_valid_of_last

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationBlocks.nonfinal_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationBlocks.nonfinal_correct

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationBlocks.final_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationBlocks.final_correct

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationPrimary.retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationPrimary.retained

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationPrimary.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationPrimary.record

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationPrimary.retained_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationPrimary.retained_record

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationPrimary.terminal_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationPrimary.terminal_actual

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationPrimary.branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationPrimary.branch

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationPrimary.branch_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationPrimary.branch_none_iff

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationPrimary.branch_negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationPrimary.branch_negative

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationPrimary.supported_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationPrimary.supported_branch

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationPrimary.shared_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationPrimary.shared_branch

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationPrimary.children_smaller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationPrimary.children_smaller

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationPrimary.actual_children_smaller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationPrimary.actual_children_smaller

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationPrimary.actual_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationPrimary.actual_positive

/-- info: 'MonoidProduct.DyadicNode.ParametricTerminationPrimary.actual_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.ParametricTerminationPrimary.actual_erase

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.dualConstant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.dualConstant

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.dualConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.dualConstant_nonneg

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.hasDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.hasDual

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.profile

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.hasDualOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.hasDualOn

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.qQueryOn_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.qQueryOn_upper

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.qQueryOn_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.qQueryOn_zero

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdDyadic.dualConstant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdDyadic.dualConstant

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdDyadic.dualConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdDyadic.dualConstant_nonneg

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdDyadic.profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdDyadic.profile

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdDyadic.hasDualOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdDyadic.hasDualOn

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdDyadic.qQueryOn_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdDyadic.qQueryOn_upper

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.threshold

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.padWord' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.padWord

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.pure_optLetter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.pure_optLetter

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.linProd_padWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.linProd_padWord

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.threshold_padWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.threshold_padWord

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.hasDual_of_padded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.hasDual_of_padded

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.threshold_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.threshold_zero

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.hasDual_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.hasDual_zero

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.dyadic_envelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.dyadic_envelope

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.sqrt_dyadic_envelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.sqrt_dyadic_envelope

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.hasDual_all_lengths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.hasDual_all_lengths

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.profile_all_lengths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdPadding.profile_all_lengths

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gapTileTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gapTileTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gapTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gapTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gapTable_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gapTable_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.packedTiles_determines_foldTables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.packedTiles_determines_foldTables

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gap_determines_gapTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gap_determines_gapTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gapTable_valid_of_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gapTable_valid_of_accepted

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gapWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gapWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_gapWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_gapWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gapTable_positive_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gapTable_positive_path

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gapTable_positive_path_of_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gapTable_positive_path_of_accepted

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gapTileTable_valid_of_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gapTileTable_valid_of_accepted

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.children_tiles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.children_tiles

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hullTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hullTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hullTable_valid_of_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hullTable_valid_of_accepted

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hullTable_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hullTable_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hull_determines_hullTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hull_determines_hullTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hullWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hullWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_hullWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_hullWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hullTable_positive_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hullTable_positive_path

/-- info: 'MonoidProduct.Tropical.LocalQuery.PureWidth.Uniform.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PureWidth.Uniform.full

/-- info: 'MonoidProduct.Tropical.LocalQuery.PureWidth.Uniform.threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PureWidth.Uniform.threshold

/-- info: 'MonoidProduct.Tropical.LocalQuery.PureWidth.Uniform.factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PureWidth.Uniform.factors

/-- info: 'MonoidProduct.Tropical.LocalQuery.PureWidth.Uniform.successor_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PureWidth.Uniform.successor_bound

/-- info: 'MonoidProduct.Tropical.LocalQuery.PureWidth.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PureWidth.uniform

/-- info: 'MonoidProduct.Tropical.LocalQuery.PureWidth.record_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PureWidth.record_hasDual

/-- info: 'MonoidProduct.Tropical.LocalQuery.PureWidth.full_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PureWidth.full_hasDual

/-- info: 'MonoidProduct.Tropical.LocalQuery.PureWidth.full_qQueryOn_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PureWidth.full_qQueryOn_upper

/-- info: 'MonoidProduct.Tropical.LocalQuery.PureWidth.stepConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PureWidth.stepConstant

/-- info: 'MonoidProduct.Tropical.LocalQuery.PureWidth.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PureWidth.coefficient

/-- info: 'MonoidProduct.Tropical.LocalQuery.PureWidth.coefficient_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PureWidth.coefficient_nonneg

/-- info: 'MonoidProduct.Tropical.LocalQuery.PureWidth.coefficient_add_width_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PureWidth.coefficient_add_width_le

/-- info: 'MonoidProduct.Tropical.LocalQuery.PureWidth.coefficient_le_exponential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PureWidth.coefficient_le_exponential

/-- info: 'MonoidProduct.UtriChain.state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.UtriChain.state

/-- info: 'MonoidProduct.UtriChain.letter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.UtriChain.letter

/-- info: 'MonoidProduct.UtriChain.isPure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.UtriChain.isPure

/-- info: 'MonoidProduct.UtriChain.letter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.UtriChain.letter_le

/-- info: 'MonoidProduct.UtriChain.weight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.UtriChain.weight_le

/-- info: 'MonoidProduct.UtriChain.product_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.UtriChain.product_le

/-- info: 'MonoidProduct.UtriChain.surjective_monotone_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.UtriChain.surjective_monotone_steps

/-- info: 'MonoidProduct.UtriChain.compress_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.UtriChain.compress_path

/-- info: 'MonoidProduct.UtriChain.weight_eq_of_compressed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.UtriChain.weight_eq_of_compressed

/-- info: 'MonoidProduct.UtriChain.path_le_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.UtriChain.path_le_chain

/-- info: 'MonoidProduct.UtriChain.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.UtriChain.entry

/-- info: 'MonoidProduct.UtriChain.product_eq_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.UtriChain.product_eq_sup

/-- info: 'MonoidProduct.UtriChain.determines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.UtriChain.determines

/-- info: 'MonoidProduct.UtriChain.chain_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.UtriChain.chain_count

/-- info: 'MonoidProduct.Tropical.LocalQuery.UtriChainQuery.prefactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.UtriChainQuery.prefactor

/-- info: 'MonoidProduct.Tropical.LocalQuery.UtriChainQuery.exponentialBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.UtriChainQuery.exponentialBase

/-- info: 'MonoidProduct.Tropical.LocalQuery.UtriChainQuery.prefactor_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.UtriChainQuery.prefactor_nonneg

/-- info: 'MonoidProduct.Tropical.LocalQuery.UtriChainQuery.base_ge_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.UtriChainQuery.base_ge_one

/-- info: 'MonoidProduct.Tropical.LocalQuery.UtriChainQuery.exponentialBase_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.UtriChainQuery.exponentialBase_pos

/-- info: 'MonoidProduct.Tropical.LocalQuery.UtriChainQuery.pure_all_widths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.UtriChainQuery.pure_all_widths

/-- info: 'MonoidProduct.Tropical.LocalQuery.UtriChainQuery.full_hasDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.UtriChainQuery.full_hasDual

/-- info: 'MonoidProduct.Tropical.LocalQuery.UtriChainQuery.full_qQueryOn_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.UtriChainQuery.full_qQueryOn_upper

/-- info: 'MonoidProduct.Tropical.LocalQuery.UtriChainQuery.full_qQueryOn_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.UtriChainQuery.full_qQueryOn_zero

/-- info: 'MonoidProduct.Tropical.LocalQuery.UtriChainQuery.of_pure_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.UtriChainQuery.of_pure_bound

/-- info: 'MonoidProduct.Tropical.CappedProduct.principalBoundary_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.CappedProduct.principalBoundary_valid

/-- info: 'MonoidProduct.PureTransitionCodes.boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.boundary

/-- info: 'MonoidProduct.PureTransitionCodes.boundary_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.boundary_mem

/-- info: 'MonoidProduct.PureTransitionCodes.boundary_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.boundary_at

/-- info: 'MonoidProduct.PureTransitionCodes.boundary_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.boundary_after

/-- info: 'MonoidProduct.PureTransitionCodes.boundary_stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.boundary_stay

/-- info: 'MonoidProduct.PureTransitionCodes.boundary_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.boundary_weight

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalRecord

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalRecordConstant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalRecordConstant

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalRecord_hasDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalRecord_hasDual

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalRecordTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalRecordTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalRecordTable_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalRecordTable_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalSuccessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalSuccessor

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalSuccessorReadout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalSuccessorReadout

/-- info: 'MonoidProduct.Tropical.CappedProduct.canonicalBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.CappedProduct.canonicalBoundary

/-- info: 'MonoidProduct.Tropical.CappedProduct.canonicalBoundary_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.CappedProduct.canonicalBoundary_valid

/-- info: 'MonoidProduct.Tropical.CappedProduct.canonicalFullTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.CappedProduct.canonicalFullTable

/-- info: 'MonoidProduct.Tropical.CappedProduct.canonicalFullTable_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.CappedProduct.canonicalFullTable_valid
