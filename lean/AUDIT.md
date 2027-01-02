# Kernel axiom audit

Lean reported dependencies for 101 distinct declarations in 101 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 8.

Only Lean's three standard axioms are permitted. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MarkedLengthRecovery.Engines.binary_cantor_no_isolated_points` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.binary_cantor_uncountable` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.carleman_exp_rate_amplify` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.carleman_exp_weight_vanish` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.carleman_scale_iteration` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.countable_image_of_isolated_pairs` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.countable_of_countable_union_fin0_images` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.countable_of_isolated_in_secondCountable` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.crossing_kernel_antipodal` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.crossing_kernels_disjoint_of_strictMono` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.crossing_time_unique_of_vec` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.dimH_image_eq_inv_mul_of_biHolder` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.escape_path_unbounded` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.exists_linear_measurements_iff` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.finiteDimensional_matched_subspace_of_essNorm_lt_one` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.finite_fiber_on_compact_of_local_sep` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.finite_inter_compact_of_closed_isolated` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.formal_arc_excludes_lower_bound` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.formal_arc_trunc_tail_bound` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.frozen_symbol_potential_reduction` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.independent_replacement_card` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.iterative_pruning_nonempty` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.lacunary_scale_split` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.local_isolation_of_formal_lower_bound` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.lower_holder_ratio_tendsto_top` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.meeting_powers_no_poly_upper` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.oddcorank_equator_mod_four` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.orthogonalProjection_norm_eq_iff` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.partner_power_optimize` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.power_decay_norm_one_bounded` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.power_decay_strict_sup_lt_one` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.prod_exp_eq_one_of_sum_zero` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.residual_of_countable_open_dense` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.sharpExponent_eq_inv_rat` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.symm_bilinear_eq_zero_of_quad_eq_zero_on_ball` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.unique_isometry_extension_dense` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Engines.weyl_limit_of_bounds` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Intro.thm_1_1_introlocal` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Intro.thm_1_2_introdistance` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Intro.thm_1_3_introcomponents` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Intro.thm_1_4_introonefunction` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Intro.thm_1_5_introcountable` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Intro.thm_1_6_intropartners` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Intro.thm_1_7_introcompact` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Intro.thm_1_8_intropairs` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.Intro.thm_1_9_introstability` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartI.thm_10_1_localcontent` | 76 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartI.thm_11_1_ambientdistances` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartI.thm_12_1_intrinsicescape` | 77 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartI.thm_4_1_twopositive` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartI.thm_5_1_componentbarrier` | 73 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartI.thm_6_1_componentreplacement` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartI.thm_7_1_componentbranches` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartI.thm_8_1_isolatedend` | 74 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartI.thm_9_1_enddimension` | 75 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartII.thm_13_1_localconformal` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartII.thm_14_1_volumedirection` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartII.thm_15_1_shrinkingprobes` | 78 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartII.thm_16_1_continuousprobes` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartII.thm_17_1_differentiableprobes` | 79 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartII.thm_18_1_entireprobes` | 80 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartII.thm_19_1_finiteconstraints` | 81 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartII.thm_20_1_scalarconstraint` | 82 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartII.thm_21_1_scalarlengths` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartII.thm_22_1_lengthseparation` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIII_V.thm_23_1_partnerdensity` | 83 | None |
| `MarkedLengthRecovery.PartIII_V.thm_24_1_partnerpower` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIII_V.thm_25_1_equatortransfer` | 84 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIII_V.thm_26_1_equatoratoms` | 85 | None |
| `MarkedLengthRecovery.PartIII_V.thm_27_1_incidenceplaques` | 86 | None |
| `MarkedLengthRecovery.PartIII_V.thm_28_1_denseincidence` | 87 | None |
| `MarkedLengthRecovery.PartIII_V.thm_29_1_stationaryranks` | 88 | None |
| `MarkedLengthRecovery.PartIII_V.thm_30_1_hypersurfaceflow` | 89 | None |
| `MarkedLengthRecovery.PartIII_V.thm_31_1_equatorexponent` | 90 | None |
| `MarkedLengthRecovery.PartIII_V.thm_32_1_oddcorank` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIII_V.thm_33_1_lineclusters` | 91 | None |
| `MarkedLengthRecovery.PartIII_V.thm_42_1_incidentweyl` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIII_V.thm_43_1_meetingprobability` | 97 | None |
| `MarkedLengthRecovery.PartIII_V.thm_44_1_meetingpowers` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIII_V.thm_45_1_oddcompletion` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIII_V.thm_46_1_kernelflags` | 98 | None |
| `MarkedLengthRecovery.PartIV_VI.thm_34_1_compactcriterion` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIV_VI.thm_35_1_analyticsheets` | 92 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIV_VI.thm_36_1_compactincidence` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIV_VI.thm_37_1_equatorgain` | 93 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIV_VI.thm_38_1_sheetnoncompact` | 94 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIV_VI.thm_39_1_transversenormals` | 95 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIV_VI.thm_40_1_intrinsicnormal` | 96 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIV_VI.thm_41_1_pairdimension` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIV_VI.thm_47_1_quarticaffinity` | 99 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIV_VI.thm_48_1_normalparameter` | 65 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIV_VI.thm_49_1_exactnormal` | 66 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartIV_VI.thm_50_1_normaltwists` | 100 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartVII.thm_51_1_roughdimension` | 101 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartVII.thm_52_1_anchoredstability` | 102 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartVII.thm_53_1_pairradical` | 67 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartVII.thm_54_1_formalpair` | 68 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartVII.thm_55_1_directionalarc` | 69 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartVII.thm_56_1_formalmeasurements` | 70 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartVII.thm_57_1_formalradical` | 71 | `Classical.choice`, `Quot.sound`, `propext` |
| `MarkedLengthRecovery.PartVII.thm_58_1_sharpdiscrepancy` | 72 | `Classical.choice`, `Quot.sound`, `propext` |
