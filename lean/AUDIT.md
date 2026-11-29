# Kernel axiom audit

Lean reported dependencies for 192 distinct declarations in 79 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 11.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Bresinsky.ActualWeightSpace.actualWeightSpace` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Antitone.forward_strict` | 72 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Antitone.reverse_sideReversal_of_mixed_rows` | 73 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Antitone.reverse_strict` | 73 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Antitone.sideReversal_of_mixed_rows` | 72 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.BaseBettiBounds` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.BettiRecurrence.rowBounds` | 65 | `Quot.sound`, `propext` |
| `Bresinsky.BothSideRows.nonredundant_blocks_card_le_three` | 85 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.BothSideRows.selected_order` | 86 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.BothSideRows.shared_fifths` | 86 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.BothSides.Rules.exchanged` | 87 | `Quot.sound`, `propext` |
| `Bresinsky.BothSides.Rules.reversed` | 87 | `Quot.sound`, `propext` |
| `Bresinsky.BothSides.fourRow_obstruction` | 88 | `Quot.sound`, `propext` |
| `Bresinsky.BothSides.normalized_obstruction` | 87 | `Quot.sound`, `propext` |
| `Bresinsky.BothSides.permutation_obstruction` | 88 | `Quot.sound`, `propext` |
| `Bresinsky.BothSides.phase_lock` | 87 | `Quot.sound`, `propext` |
| `Bresinsky.Cone.divisorFace_iff_box` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Cone.exists_cube_counts` | 58 | `Quot.sound`, `propext` |
| `Bresinsky.Cone.y1_divisorFace_iff` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Cone.y2_divisorFace_iff` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.CrossRules.aRules` | 74, 75, 76, 77 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.CrossRules.backward_sum_lt` | 74 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.CrossRules.forward_sum_lt` | 75 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.CrossRules.orderInputs` | 83 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.CubeCover.residue_boxes` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.DivisorHomology.y1_reducedH1_equiv` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.DivisorHomology.y2_reducedH2_equiv` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.DivisorMultiplicity.b2_lower` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.DivisorMultiplicity.b3_lower` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.DivisorMultiplicity.betti_tail` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.FactorFiber` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Fibers.y1_fiber_iff` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Fibers.y2_fiber_iff` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.FirstBetti.first_eq_presentation` | 3, 39, 90 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.FirstWeight.actualWeightSpaceEquivReducedH0` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.FiveSystem` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.FocusedBetti.cubeInputs` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.FocusedBetti.divergence` | 16, 17, 65 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.FocusedBetti.family` | 14, 16, 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.FocusedBetti.five` | 23, 90 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.GeneralWeightSupport.Admissible` | 34 | `Quot.sound`, `propext` |
| `Bresinsky.GeneralWeightSupport.finite_and_bettiNumber_eq_sum` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.GeneratorGraph.componentEquiv` | 35, 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.GeneratorGraph.face_iff_support` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.GeneratorGraph.graph` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.GluingPresentation.presentationNumber_cons` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.GradedDivisorRanks.actualWeightSpaceEquivDivisor` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.GradedDivisorRanks.y1_finrank` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.GradedDivisorRanks.y2_finrank` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.H8` | 45 | `Quot.sound`, `propext` |
| `Bresinsky.H8_numerical_edim_eight` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.H8_presentationNumber_lower` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.H8_symmetricAt` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.H8_symmetric_frobenius_type` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.IsPresentation` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.IsPseudoFrobenius` | 28 | `propext` |
| `Bresinsky.MixedFour.card_le_four_mul_pow_four` | 84 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.MixedFour.fiveRow_obstruction` | 83 | `Quot.sound`, `propext` |
| `Bresinsky.MixedFour.fourth_le_of_gap` | 84 | `Quot.sound`, `propext` |
| `Bresinsky.MixedFour.oriented_obstruction` | 84 | `Quot.sound`, `propext` |
| `Bresinsky.MixedFour.threeTerm_of_forms` | 84 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.MixedQuadratic.card_degrees_le` | 79 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.MixedQuadratic.exists_decreasing_rows` | 69 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.MixedQuadratic.mixed_union_bound` | 78 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.MixedQuartic.mixed_union_bound_all_partitions` | 82 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.MixedRow.Selected.strict_antichain` | 69 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.MixedRow.exists_selected` | 69 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.MixedRules.aBwd` | 74 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.MixedRules.aFwd` | 75 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.MixedRules.aRevBwd` | 77 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.MixedRules.aRevFwd` | 76 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.MixedSymmetric.mixed_union_bound` | 82 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.MoscarielloType.presentation_le` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.MoscarielloType.type_le` | 19, 25, 81 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Nonredundant` | 66 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.NonredundantQuartic.four_same_color_impossible` | 86 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.NonredundantQuartic.minima_unique` | 86 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.NonredundantQuartic.proposition_M3` | 85 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Opposed` | 66 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Partitions.matching_incidence` | 80 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Partitions.pairs_decompose` | 80 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Partitions.partition_counts` | 66 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Partitions.splits_decompose` | 80 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Partitions.sum_mixed_buckets` | 80 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.RFComparison.fiber_card_le_two` | 81 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.RFGood.good_card_le` | 81 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.RFPatterns.card_legalPatterns` | 25, 81 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.ResidueDecomposition.bounds` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.ResidueDecomposition.complete_residue_system` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.ResidueDecomposition.mem_sumset_of_residue` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.ResidueDecomposition.reflected` | 52 | `Quot.sound`, `propext` |
| `Bresinsky.ResidueDecomposition.unique_length` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.SignedDivisorFace` | 34 | `Quot.sound`, `propext` |
| `Bresinsky.StepBounds.step_p` | 71 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.StepBounds.step_q` | 71 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.StepBounds.step_u` | 71 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.StepBounds.step_v` | 71 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Sumset.gap_reflection_iff` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Sumset.mem_sumset_iff` | 47 | `Quot.sound`, `propext` |
| `Bresinsky.Sumset.not_gap_of_repr` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Sumset.short_sum_reflection_not_gap` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Sumset.sumset_eq_interval_diff` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.Sumset.sumset_inter_gaps` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.SymmetricAt.almostSymmetric` | 17, 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.SymmetricAt.greatest_gap` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.SymmetricAt.pseudoFrobenius_iff` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.SymmetricAt.type_eq_one` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.SymmetricBetti.betti_dual` | 14, 23, 42, 90 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.SymmetricBetti.reflected_weight_ranks` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.TopBettiType.bettiNumber_eq_type_of_cofinite` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.TopTypeBasics.symmetry_iff_type_one` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.TorRanks.actualTorSpace` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.TorRanks.bettiNumber` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.TorRanks.semigroupAlgebraEquivRange` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.TorRanks.semigroupMap_range` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.WeightEuler.betti_euler` | 23, 90 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.atoms` | 26 | `propext` |
| `Bresinsky.base` | 45 | None |
| `Bresinsky.base_identity` | 45 | `propext` |
| `Bresinsky.box_mem` | 55 | `Quot.sound`, `propext` |
| `Bresinsky.bucket22_card_add_bucket23_card` | 67 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.bucket22_eq_nonredDegrees` | 67 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.card_le_five_mul_sq_of_pair_fibers` | 79 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.closure_atoms` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.component_card_sub_one_le_pureIndices_add_bucket` | 68 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.cross_residual_gap` | 70 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.cubeF` | 11, 54 | `propext` |
| `Bresinsky.cubeF_not_mem` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.cube_atoms` | 10, 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.cube_cofinite` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.cube_setGcd` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.degree_box` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.exists_fiveSystem` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.exists_four_pfComplements` | 70 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.exists_pseudoFrobenius_above_gap` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.extendedBetti` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.factorSupport` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.factorSupport_nonempty` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.familyBettiInputs_of_duality_gluing` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.family_atoms` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.family_edim` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.family_numerical_symmetric_edim` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.family_presentationNumber` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.family_presentationNumber_lower` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.family_presentationNumber_step` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.finite_disconnected_degrees` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.finite_pseudoFrobenius` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.five_atoms_presentation_bound` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.focused_corollary_1_4_family` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.focused_theorem_1_1` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.focused_theorem_1_2_base` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.focused_theorem_1_3` | 18, 19, 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.focused_theorem_1_5_presentation` | 22, 89 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.frobeniusNumber_iff_isGreatest_int_gap` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.gen` | 45 | `propext` |
| `Bresinsky.gen_strictMono` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.gen_window` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.gluedTorSuccEquiv` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.gluedTorZeroEquiv` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.glued_betti_adjacent` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.glued_betti_convolution_unconditional` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.gluingFactor_odd` | 57 | `Quot.sound`, `propext` |
| `Bresinsky.gluingFactor_sum_atoms` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.layer` | 45 | `propext` |
| `Bresinsky.mixed_bound_all_partitions` | 78 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.mixed_pfComplement` | 70 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.occupies22_iff_nonredundant` | 66 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.oddGluing_signedSymmetricAt` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.orderFive_obstruction` | 79 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.pfComplement_coefficients` | 70 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.pf_forward_form` | 70 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.pf_reverse_form` | 70 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.presentationFiberGraph` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.presentationNumber` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.presentationNumber_attained` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.presentationNumber_eq_component_sum` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.presentationNumber_eq_disconnected_component_sum` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.presentationNumber_le_quadratic_of_mixed_bounds` | 80 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.presentationNumber_le_sixty_of_bucket_bounds` | 89 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.presentation_card_lower_bound` | 12, 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.pureCharge_card_le` | 68 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.pureCharge_unique` | 68 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.pure_five_accounting` | 67 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.semigroupType` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.semigroupType_pos` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.symmetric_presentation_unbounded` | 9, 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.symmetry_of_paired_residues` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.two_large_components_bucket` | 68 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.witness` | 56 | `propext` |
| `Bresinsky.witness_box_cases` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.witness_disconnected` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `Bresinsky.witness_strictMono` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
