# Formalized paper statements

The paper has 72 numbered statements. The table links 72
statements to Lean declarations.

| Paper | Statement | Lean proof |
|---|---|---|
| 1.1 | the tiles `F_m` | `Undec.SingleConstraint.PlatonicExamples.exists_planar_example`, `Undec.SingleConstraint.PlatonicExamples.first_tile_bound_iff`, `Undec.SingleConstraint.PlatonicExamples.tileSix_crossing`, `Undec.SingleConstraint.alternatingTile_vanishes` |
| 2.1 | Novikov, Boone | `Undec.exists_sigma01Complete_wordProblem` |
| 2.2 | homogenisation | `Undec.Quasimorphism.tendsto_homogenize`, `Undec.Quasimorphism.homogenize_homogeneous`, `Undec.Quasimorphism.abs_homogenize_sub_le`, `Undec.Quasimorphism.homogenize_defectBound` |
| 2.3 | homogeneous quasimorphisms | `Undec.Quasimorphism.map_conj`, `Undec.Quasimorphism.Homogeneous.map_eq_zero_of_isOfFinOrder`, `Undec.Quasimorphism.le_prod_of_forall_le`, `Undec.Quasimorphism.abs_prod_le_of_forall_abs_le` |
| 3.1 | pictures | `Undec.Network.pictures_boundary`, `Undec.Code.pictures`, `Undec.Network.ConjugateProduct.ordered` |
| 3.2 | networks are labelled gadgets | `Undec.Code.degreeLabel_pictures`, `Undec.Code.configurationWeight_ne_zero_iff` |
| 3.3 | caps | `Undec.Network.Caps.picture_of_trivial` |
| 3.4 | capping | `Undec.Network.Caps.NumberedPicture.attached_cap_realizes`, `Undec.Code.attachAtConstraintBoundary_legs_at_hub` |
| 4.1 | the switch lemma | `Undec.Palette.SwitchReadings.vanishes`, `Undec.Palette.SwitchReadings.copies_le` |
| 4.2 | tractability | `Undec.Palette.polynomialTime_of_inert_tiles` |
| 4.3 | finite type | `Undec.Palette.finiteType_of_inert` |
| 4.4 | the loop expansion | `Undec.Medial.inverseWireMedialCode_results`, `Undec.Medial.inverseWireQuery_eq_tutteDiagonal` |
| 4.5 | Vertigan | `Undec.Medial.tutteDiagonal_hard` |
| 4.6 | hardness and infinite type | `Undec.Medial.inverseWire_cap_results_of_availableWire` |
| 4.7 | the loop tensor reads trivially | `Undec.Medial.loopTensor_readsTrivially` |
| 5.1 | the syllable count | `Undec.FirstFamily.syllableCount_antisymmetric`, `Undec.FirstFamily.syllableCount_defectBound` |
| 5.2 | the test word | `Undec.FirstFamily.testElement_one`, `Undec.FirstFamily.testElement_count` |
| 5.3 | the count for a letter of order three | `Undec.FirstFamily.orderThreeCount_antisymmetric`, `Undec.FirstFamily.orderThreeCount_defectBound`, `Undec.FirstFamily.orderThreeCount_test` |
| 5.4 | the first family | `Undec.FirstFamily.family_results` |
| 5.5 | undecidability from a family | `Undec.Recognition.undecidability_of_complete_family`, `Certified.undecidability_bipartite`, `Certified.undecidability_holant`, `Certified.undecidability_csp` |
| 6.1 | the alphabets | `Undec.Lettering.holant_generators`, `Undec.Lettering.csp_block_subgroups`, `Certified.alphabets`, `Certified.thresholds` |
| 7.1 | signs and classes | `Undec.HNN.signs_and_classes` |
| 7.2 | the two counts | `Undec.HNN.count_defect_bounds`, `Undec.HNN.pairQuasimorphism_antisymmetric`, `Undec.HNN.windowQuasimorphism_antisymmetric` |
| 7.3 | the test words | `Undec.HNN.test_words` |
| 7.4 | stems | `Undec.Stems.stem_lift_injective`, `Undec.Stems.protected_of_mem_stem_range` |
| 7.5 | pads | `Undec.Pads.pad_lift_injective`, `Undec.Pads.mem_of_right_mem_padLift`, `Undec.Pads.exists_single_pad` |
| 7.6 | the associated subgroups | `Undec.TwoLetters.associatedIso`, `Undec.TwoLetters.separated` |
| 7.7 | the test word on two letters | `Undec.TwoLetters.pair_test_word` |
| 7.8 | the symmetric associated subgroups | `Undec.ThreeInvolutions.associatedIso`, `Undec.ThreeInvolutions.separated` |
| 7.9 | the test words in the symmetric extension | `Undec.ThreeInvolutions.test_words` |
| 7.10 | a perfect base group | `Undec.exists_perfect_base_group` |
| 7.11 | lifts to one coordinate | `Undec.CoordinateLift.exists_word_firstCoordinate`, `Undec.CoordinateLift.coordinateSum_homogeneous`, `Undec.CoordinateLift.coordinateSum_conjugate`, `Undec.CoordinateLift.coordinateSum_defectBound` |
| 7.12 | isolating a coordinate | `Undec.FiniteCoordinate.projectedKernel_normal`, `Undec.FiniteCoordinate.point_mem` |
| 7.13 | three involutions | `Undec.CoordinateLift.solvable_of_three_involutions` |
| 7.14 | sums over coordinates | `Undec.RegularCoordinate.coordinateSubgroup`, `Undec.RegularCoordinate.weightedSum_defectBound`, `Undec.RegularCoordinate.weightedSum_homogeneous`, `Undec.RegularCoordinate.weightedSum_conjugate` |
| 7.15 | a relation of order four | `Undec.DihedralCoordinate.letters_square`, `Undec.DihedralCoordinate.letters_one_mul_two_square`, `Undec.DihedralCoordinate.letters_reflections`, `Undec.DihedralCoordinate.letters_reflections_orderOf`, `Undec.DihedralCoordinate.letters_orderOf`, `Undec.DihedralCoordinate.inl_lamp_mem`, `Undec.DihedralCoordinate.embed`, `Undec.FiveValues.Reflection.innerCount_defectBound`, `Undec.FiveValues.Reflection.innerCount_homogeneous`, `Undec.FiveValues.Reflection.innerCount_invariant`, `Undec.FiveValues.Reflection.inner_letters_orderOf`, `Undec.FiveValues.Reflection.innerWindow_eq_one`, `Undec.FiveValues.Reflection.innerWindow_val`, `Undec.FiveValues.Reflection.innerCount_window` |
| 7.16 | a group with a reflection | `Undec.FiveValues.Reflection.generatedLetter_orderOf`, `Undec.FiveValues.Reflection.generatedMirror_involutive`, `Undec.FiveValues.Reflection.generatedMirror_zero`, `Undec.FiveValues.Reflection.generatedMirror_one`, `Undec.FiveValues.Reflection.exists_generated_tupleWord`, `Undec.FiveValues.Reflection.generatedSubgroup_normal_finiteIndex`, `Undec.FiveValues.Reflection.generated_counts`, `Undec.FiveValues.Reflection.generatedRead_reverse`, `Undec.FiveValues.Reflection.generatedRead_reverse_oddCount` |
| 8.1 | the switch lemma for a subgroup of finite index | `Undec.Palette.SubgroupSwitchReadings.inert` |
| 8.2 | the easy side | `Undec.Palette.SubgroupSwitchReadings.easy` |
| 8.3 | capping a string | `Undec.Network.BipartiteCaps.cap_string_at_hub` |
| 8.4 | hardness on cables | `Undec.Medial.RestrictedCables.cable_cap_results` |
| 8.5 | bipartite planar Holant on two values | `Undec.TwoValues.original_loop_family`, `Undec.bipartite_family_linear_arity` |
| 8.6 | planar Holant on three values | `Undec.ThreeValues.original_loop_family`, `Undec.holant_family_linear_arity` |
| 8.7 | Fourier letters | `Undec.Fourier.ManyBlocks.equality_value_complex_of_block`, `Undec.Fourier.ManyBlocks.equality_value_zero_of_mixed`, `Undec.Fourier.ManyBlocks.lettering_grades`, `Undec.Fourier.ManyBlocks.lettering_tame`, `Undec.Fourier.ManyBlocks.binaryEquality_dual`, `Undec.Fourier.ManyBlocks.restricted_copairing`, `Undec.Fourier.ManyBlocks.dualLetter_conj`, `Undec.Fourier.ManyBlocks.equalityLoop_readsTrivially` |
| 8.8 | planar #CSP on five values | `Undec.FiveValues.Loop.family_results`, `Undec.csp_family_linear_arity` |
| 8.9 | planar #CSP on six values | `Undec.SixValues.family_results` |
| 8.10 | families closed under reflection | `Certified.reflectionFamily_bipartite`, `Certified.reflectionFamily_holant`, `Certified.reflectionFamily_csp`, `Certified.reflectionUndecidability_bipartite`, `Certified.reflectionUndecidability_holant`, `Certified.reflectionUndecidability_csp` |
| 8.11 | reversal | `Undec.ReflectedHNN.presentationEquiv`, `Undec.ReflectedHNN.threeDegree_reverse`, `Undec.ReflectedHNN.threePairCount_reverse` |
| 8.12 | a switch and its mirror image | `Undec.Network.MirrorSwitch.reflection_closed`, `Undec.Network.MirrorSwitch.relatorTile_readsTrivially`, `Undec.Network.MirrorSwitch.switch_and_mirror_readings`, `Undec.Network.MirrorSwitch.easy_of_subgroup_readings`, `Undec.Network.MirrorSwitch.hard` |
| 9.1 | uncrossing | `Undec.SingleConstraint.wiringSpan_eq_noncrossingPartitionSpan`, `Undec.SingleConstraint.wiringSpan_one`, `Undec.SingleConstraint.wiringSpan_mul`, `Undec.SingleConstraint.wiringSpan_horizontal`, `Undec.SingleConstraint.operator_mem_wiringSpan`, `Undec.SingleConstraint.interval_closure_eq_sum_networks`, `Undec.SingleConstraint.auxiliary_uncrossing_eq_sum_gadgets` |
| 9.2 | the crossing identity | `Undec.SingleConstraint.crossingIdentity`, `Undec.SingleConstraint.crossingExpansion_noncrossing` |
| 9.3 | invariants | `Undec.SingleConstraint.homogeneousInvariant_eq_sum_planar_networks` |
| 9.4 | no vanishing tensor on three values | `Undec.SingleConstraint.hasNetwork_of_belowFourValues`, `Undec.SingleConstraint.three_copy_bound_sharp` |
| 9.5 | the twisted crossing | `Undec.SingleConstraint.twistedCrossing_fourier`, `Undec.SingleConstraint.twistedCrossing_planar`, `Undec.SingleConstraint.twistedCrossing_mem_wiringSpan` |
| 9.6 | the signed routing | `Undec.SingleConstraint.twistedRoute_one`, `Undec.SingleConstraint.twistedRoute_mul`, `Undec.SingleConstraint.twistedRoute_block`, `Undec.SingleConstraint.twistedRoute_two`, `Undec.SingleConstraint.twistedRoute_mem_wiringSpan` |
| 9.7 | encircling | `Undec.SingleConstraint.encircled_nonzero`, `Undec.SingleConstraint.encircling_eq_sum_planar_gadgets` |
| 9.8 | signs | `Undec.SingleConstraint.stripPhase`, `Undec.SingleConstraint.trace_pauliBasis_word` |
| 9.9 | values as trace forms | `Undec.SingleConstraint.intervalClosure_eq_traceForm` |
| 9.10 | Procesi | `Undec.TraceInvariants.matrixInvariant_eq_tracePolynomial` |
| 9.11 | invariants are trace forms | `Undec.SingleConstraint.homogeneousInvariant_eq_sum_intervalTraceForms` |
| 9.12 | a nonvanishing invariant | `Undec.SingleConstraint.exists_pauli_homogeneousInvariant`, `Undec.SingleConstraint.exists_balanced_binaryForm`, `Undec.SingleConstraint.exists_nonvanishing_binaryMatchingInvariant`, `Undec.SingleConstraint.exists_pauli_groupedTrace` |
| 9.13 | no vanishing tensor on four values | `Undec.SingleConstraint.hasNetwork_fourValues`, `Undec.SingleConstraint.hasNetwork_of_arity_le_two`, `Undec.SingleConstraint.four_copy_unary_bound_sharp` |
| 9.14 | the transfer | `Undec.Transfer.ver`, `Undec.Transfer.ver_eq_prod_cycles`, `Undec.Transfer.exists_hom_extension_of_virtuallyAbelian`, `Undec.Transfer.exists_hom_of_virtuallyAbelian` |
| 9.15 | charges | `Undec.Palette.HasCharges.inert`, `Undec.Palette.SubgroupSwitchReadings.hasCharges`, `Undec.Presentation.hasCharges_re` |
| 9.16 | closing up | `Undec.Network.ClosingUp.closes_up_iff` |
| 9.17 | virtually abelian groups | `Undec.Transfer.conjugateProduct_iff_isOfFinOrder_abelianization`, `Undec.Transfer.conjugateProduct_of_isOfFinOrder_abelianization` |
| 9.18 | entries and degrees | `Undec.Lettering.tile_degrees_eq_one_of_nonnegative`, `Undec.Lettering.tile_degrees_square_of_real` |
| 9.19 | real switches on at most five values | `Undec.Lettering.exists_conj_inv_real_switch`, `Undec.Lettering.real_switch_not_positive` |
| 9.20 | integer entries on five values | `Undec.IntegerFiveValues.family_results`, `Undec.IntegerFiveValues.cubicQueryCode_value_tutte` |
| 9.21 | a real tensor of rank one and arity `10` | `Undec.SingleConstraint.fiveCycleTensor_example`, `Undec.SingleConstraint.fiveCycleTensor_not_positive`, `Undec.SingleConstraint.fiveCycleCrossingCode_value`, `Undec.SingleConstraint.fiveCycleCrossingCode_not_plane` |
| 9.22 | real tensors of rank one of arity at most nine | `Undec.SingleConstraint.hasNetwork_of_real_rankOne_arity_le_nine` |
| A.1 | the cubic bound | `Undec.SingleConstraint.exists_cubic_binaryInvariant`, `Undec.SingleConstraint.exists_cubic_binaryInvariant_of_pauli_fixed` |
