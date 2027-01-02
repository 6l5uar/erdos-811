import Erdos811

/-!
# Comprehensive Axiom Audit for Erdős Problem #811

Verifies via `#print axioms` that EVERY single exported theorem across the entire
`Erdos811` Lean 4.33.1 library depends ONLY on the three standard axioms:
`[propext, Classical.choice, Quot.sound]`
(ZERO `sorryAx`, ZERO `Lean.ofReduceBool` / `native_decide`, ZERO custom axioms!).
-/

-- Core & Forest Theorems
#print axioms Erdos811.BalancedColoring.order_eq
#print axioms Erdos811.BalancedColoring.even_t_of_even_m
#print axioms Erdos811.greedy_forest_extension
#print axioms Erdos811.hasBalancedRainbowProperty_of_isForest
#print axioms Erdos811.theorem_A_triangle_identity
#print axioms Erdos811.hasRainbow_K3

-- Unified Core Existence Theorems (All m >= e(C))
#print axioms Erdos811.hasRainbow_C4_all
#print axioms Erdos811.hasRainbow_K4Minus_all
#print axioms Erdos811.hasRainbow_C5_all
#print axioms Erdos811.hasRainbow_House_all
#print axioms Erdos811.hasRainbow_K23_ge7
#print axioms Erdos811.hasRainbow_K23_all

-- Individual Pure-Kernel Certificate & Orbit Theorems
#print axioms Erdos811.orbits5_complete
#print axioms Erdos811.orbits6_complete
#print axioms Erdos811.orbits7_complete
#print axioms Erdos811.orbits8_complete
#print axioms Erdos811.hasRainbow_K4Minus_m5
#print axioms Erdos811.hasRainbow_C5_m5
#print axioms Erdos811.hasRainbow_C5_m6
#print axioms Erdos811.hasRainbow_C5_m7
#print axioms Erdos811.hasRainbow_House_m6
#print axioms Erdos811.hasRainbow_House_m7
#print axioms Erdos811.hasRainbow_House_m8

-- Exact Finite-Graph Algebraic Bridge
#print axioms Erdos811.exists_canon5
#print axioms Erdos811.mem_of_checkRGSComplete
#print axioms Erdos811.sum_balance_eq_zero
#print axioms Erdos811.sum_rain_psd_nonneg
#print axioms Erdos811.hasRainbow_of_pureLP_cert
#print axioms Erdos811.hasRainbow_of_rainPSD_cert
#print axioms Erdos811.mem_of_checkRGSWitness
#print axioms Erdos811.rainEvalPack_eq
#print axioms Erdos811.hasRainbow_of_pureLP_fast
#print axioms Erdos811.hasRainbow_of_rainPSD_fast

-- Balanced Rainbow Property for Core Graphs & 7 Infinite 2-Core Families
#print axioms Erdos811.hasBalancedRainbowProperty_K3
#print axioms Erdos811.hasBalancedRainbowProperty_C4
#print axioms Erdos811.hasBalancedRainbowProperty_K4Minus
#print axioms Erdos811.hasBalancedRainbowProperty_C5
#print axioms Erdos811.hasBalancedRainbowProperty_House
#print axioms Erdos811.hasBalancedRainbowProperty_K23
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_K3
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_C4
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_K4Minus
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_C5
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_House
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_K23
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_K23_ge7

-- Negative Theorems, Obstructions & Explicit Constructions
#print axioms Erdos811.noRainbow_lexProd_of_twoPercolating
#print axioms Erdos811.not_hasBalancedRainbowProperty_of_base
#print axioms Erdos811.isTwoPercolating_Kaaa
#print axioms Erdos811.cyclic_edge_stabilizer_trivial
#print axioms Erdos811.cyclic_criterion_K11_r3
#print axioms Erdos811.cyclic_criterion_K777_r4
#print axioms Erdos811.cyclic_criterion_K888_r3
#print axioms Erdos811.eulerian_parity_cut_obstruction
#print axioms Erdos811.hasRainbow_Bowtie_lexSquare_of_not_complementFree
#print axioms Erdos811.no_lex_amplification_K23
#print axioms Erdos811.ag23_no_C4
#print axioms Erdos811.f2_3_no_C5
#print axioms Erdos811.f2_3_no_House
#print axioms Erdos811.ag25_no_K23
#print axioms Erdos811.w12_symm_and_balanced
#print axioms Erdos811.w12_rainbow_support_S7
#print axioms Erdos811.w12_complement_free
#print axioms Erdos811.w12_refines_Wcut

-- TwoK3Bowtie & core-lifting theorems
#print axioms Erdos811.hasRainbow_2K3_of_witness
#print axioms Erdos811.hasRainbow_Bowtie_of_witness
#print axioms Erdos811.w6_symm_and_balanced
#print axioms Erdos811.w6_in_classA
#print axioms Erdos811.w6_all_10_palettes
#print axioms Erdos811.w6_mono_counts
#print axioms Erdos811.w6_no_Wcut_refinement
#print axioms Erdos811.f2_3_lexPow_rainbow_xor_zero
#print axioms Erdos811.f2_3_lexPow_no_2K3
#print axioms Erdos811.f2_3_lexPow_no_Bowtie
#print axioms Erdos811.not_hasBalancedRainbowProperty_2K3_bridge
#print axioms Erdos811.not_hasBalancedRainbowProperty_2K3_leaf
#print axioms Erdos811.not_hasBalancedRainbowProperty_2K3_disjK2
#print axioms Erdos811.not_hasBalancedRainbowProperty_Bowtie_centerLeaf
#print axioms Erdos811.not_hasBalancedRainbowProperty_Bowtie_wingLeaf
#print axioms Erdos811.not_hasBalancedRainbowProperty_Bowtie_disjK2
#print axioms Erdos811.not_hasBalancedRainbowProperty_K1P4
#print axioms Erdos811.gallai_exists_disconnected_color
#print axioms Erdos811.exists_rainbow_triangle_of_color
#print axioms Erdos811.erdos_lovasz_tau3_card_le_7
#print axioms Erdos811.hasRainbow_Bowtie_ge8
#print axioms Erdos811.exists_disjoint_rainbow_palettes_ge8
#print axioms Erdos811.hasRainbow_2K3_ge8
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_Bowtie_ge8
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_2K3_ge8

-- Uniform C_k (m >= 2k - 2), sharpened C_7 (m = 11), and C_6 (m >= 9)
#print axioms Erdos811.hasRainbow_graphCycle6_iff
#print axioms Erdos811.hasRainbow_Ck_ge_2k_sub_2
#print axioms Erdos811.hasRainbow_C7_m11
#print axioms Erdos811.hasRainbow_C6_ge9
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_C6_ge9
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_C7_m11
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_Ck_ge_2k_sub_2
#print axioms Erdos811.hasRainbow_Ck_johnson_ball
#print axioms Erdos811.hasRainbow_Ck_ge_2k_sub_3
#print axioms Erdos811.hasRainbow_Ck_ge_2k_sub_4
#print axioms Erdos811.three_set_dist1_contra
#print axioms Erdos811.johnson_star_ball_card_le
#print axioms Erdos811.hasRainbow_Ck_star_ball
#print axioms Erdos811.hasRainbow_Ck_ge_2k_sub_4_ge11
#print axioms Erdos811.hasRainbow_Ck_ge_2k_sub_5
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_Ck_ge_2k_sub_3
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_Ck_ge_2k_sub_4
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_Ck_ge_2k_sub_4_ge11
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_Ck_ge_2k_sub_5

-- v1.5 Formalizations: C_7 (m = 10), K_5 - (P_3 ⊔ K_2) (m = 7 mono lb), K_{2,3} (m = 6)
#print axioms Erdos811.hasRainbow_C7_m10
#print axioms Erdos811.hasBalancedRainbowProperty_of_core_C7_m10
#print axioms Erdos811.k5MinusP4_monoTri_lb
#print axioms Erdos811.k5MinusP4_monoTri_lb_n
#print axioms Erdos811.hasRainbow_K23_m6
#print axioms Erdos811.hasRainbow_K23_m6_n

-- v2.0 General Structural Theory: SlackTheorems (24)
#print axioms Erdos811.Slack.sum_same_eq
#print axioms Erdos811.Slack.sum_card_badNbrs_mul_le
#print axioms Erdos811.Slack.hasRainbow_K4_ge12
#print axioms Erdos811.Slack.hasRainbow_K4_ge13
#print axioms Erdos811.Slack.sum_adj_coll_eq
#print axioms Erdos811.Slack.sum_disj_coll_eq
#print axioms Erdos811.Slack.hasRainbow_2regular_ge_2e_sub_2
#print axioms Erdos811.Slack.hasRainbow_degenerate_linear
#print axioms Erdos811.Slack.hasRainbow_degenerate_linear_no_delta
#print axioms Erdos811.Slack.hasRainbow_of_union_bound
#print axioms Erdos811.Slack.hasRainbow_of_vertex_peeling
#print axioms Erdos811.Slack.sum_nonloop_eq
#print axioms Erdos811.Slack.tutte_berge_weighted_le
#print axioms Erdos811.Slack.rK3_round1_arith
#print axioms Erdos811.Slack.sum_rainbow_cherries_in_set_eq
#print axioms Erdos811.Slack.exists_good_closing_vertex_of_reverse_markov
#print axioms Erdos811.Slack.hasRainbow_2regular_linear_t0
#print axioms Erdos811.Slack.hasRainbow_of_longEarDecomp
#print axioms Erdos811.Slack.rK2q_sparse_C0_contra
#print axioms Erdos811.Slack.mixed_cherry_cascade_unroll
#print axioms Erdos811.Slack.mixed_cherry_cascade_contra
#print axioms Erdos811.Slack.mixed_cherry_cascade_sqrt_log_sufficient
#print axioms Erdos811.Slack.card_fun_color_coll_le
#print axioms Erdos811.Slack.cluster_expansion_lll_arith

-- v2.0 General Structural Theory: SlackEndToEnd (12)
#print axioms Erdos811.EndToEnd.tutte_berge_of_no_large_matching
#print axioms Erdos811.EndToEnd.hasRainbow_K2r_zero_exc
#print axioms Erdos811.EndToEnd.hasRainbow_Book_Br_zero_exc
#print axioms Erdos811.EndToEnd.hasRainbow_rK2q_sparse
#print axioms Erdos811.EndToEnd.finset_asymmetric_lll
#print axioms Erdos811.EndToEnd.finPr_inter_of_disjoint_supp
#print axioms Erdos811.EndToEnd.hasRainbow_of_lll
#print axioms Erdos811.EndToEnd.hasRainbow_clique_lll
#print axioms Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc
#print axioms Erdos811.EndToEnd.fc_hasRainbow_K2r_zero_exc
#print axioms Erdos811.EndToEnd.fc_hasRainbow_Book_Br_zero_exc
#print axioms Erdos811.EndToEnd.fc_hasRainbow_of_lll

-- v2.0 General Structural Theory: CollisionNegative (13)
#print axioms Erdos811.CollisionNegative.dihedral_stabilizer_trivial_of_distinct_dist
#print axioms Erdos811.CollisionNegative.exists_rainbow_free_cyclic_of_bound
#print axioms Erdos811.CollisionNegative.finset_bonferroni_le
#print axioms Erdos811.CollisionNegative.card_block0_le
#print axioms Erdos811.CollisionNegative.card_valid_pair_le
#print axioms Erdos811.CollisionNegative.card_valid_triple_le
#print axioms Erdos811.CollisionNegative.arith_K666_N649
#print axioms Erdos811.CollisionNegative.arith_K10_N271
#print axioms Erdos811.CollisionNegative.card_Idist0_K666_le
#print axioms Erdos811.CollisionNegative.exists_rainbow_free_K666_N649
#print axioms Erdos811.CollisionNegative.not_hasBalancedRainbowProperty_K666
#print axioms Erdos811.CollisionNegative.not_fcHasRainbowProperty_K666
#print axioms Erdos811.CollisionNegative.exists_rainbow_free_K10_N271

-- v2.0 General Structural Theory: TheoryOf811 (16)
#print axioms Erdos811.TheoryOf811.isTwoPercolating_of_dirac
#print axioms Erdos811.TheoryOf811.f2XorColoring
#print axioms Erdos811.TheoryOf811.triangleXorZero_f2XorColoring
#print axioms Erdos811.TheoryOf811.triangleXorZero_lexProd
#print axioms Erdos811.TheoryOf811.xor_all_nonzero_eq_zero
#print axioms Erdos811.TheoryOf811.noRainbow_of_triangleXorZero_triDecomp
#print axioms Erdos811.TheoryOf811.not_hasBalancedRainbowProperty_of_f2_tri_decomp
#print axioms Erdos811.TheoryOf811.isTwoPercolating_graphKabContract
#print axioms Erdos811.TheoryOf811.noRainbow_lexProd_graphKab
#print axioms Erdos811.TheoryOf811.not_hasBalancedRainbowProperty_of_Kab_base
#print axioms Erdos811.TheoryOf811.exists_rainbow_free_cyclic_sub_of_bound
#print axioms Erdos811.TheoryOf811.exists_rainbow_free_cyclic_two_of_bound
#print axioms Erdos811.TheoryOf811.not_hasBalancedRainbowProperty_of_dirac_ge_34
#print axioms Erdos811.TheoryOf811.not_hasBalancedRainbowProperty_Kaa_ge_13
#print axioms Erdos811.TheoryOf811.not_hasBalancedRainbowProperty_K12_12
#print axioms Erdos811.TheoryOf811.not_hasBalancedRainbowProperty_Kaa_ge_12

-- v2.0 General Structural Theory: TheoryOf811Extensions (11)
#print axioms Erdos811.TheoryOf811Ext.eulerian2PercXorZero_f2XorColoring
#print axioms Erdos811.TheoryOf811Ext.eulerian2PercXorZero_lexProd
#print axioms Erdos811.TheoryOf811Ext.noRainbow_of_eulerian2Perc_decomp
#print axioms Erdos811.TheoryOf811Ext.not_hasBalancedRainbowProperty_of_f2_eulerian2perc
#print axioms Erdos811.TheoryOf811Ext.not_hasBalancedRainbowProperty_K5_disj_rK3_plus_2K2
#print axioms Erdos811.TheoryOf811Ext.hasRainbow_Kab_zero_exc
#print axioms Erdos811.TheoryOf811Ext.not_hasBalancedRainbowProperty_K6b
#print axioms Erdos811.TheoryOf811Ext.dirac_boundary_quotient_classification
#print axioms Erdos811.TheoryOf811Ext.not_hasBalancedRainbowProperty_dirac_boundary_nonprism_ge_38
#print axioms Erdos811.TheoryOf811Ext.not_hasBalancedRainbowProperty_prism_ge_53
#print axioms Erdos811.TheoryOf811Ext.not_hasBalancedRainbowProperty_dirac_boundary_ge_106

-- v2.0 General Structural Theory: DegeneracyTransition (11)
#print axioms Erdos811.DegeneracyTransition.exists_fp2_no_K2b
#print axioms Erdos811.DegeneracyTransition.not_hasBalancedRainbowProperty_K2_fp2
#print axioms Erdos811.DegeneracyTransition.not_hasBalancedRainbowProperty_K2_6
#print axioms Erdos811.DegeneracyTransition.not_hasBalancedRainbowProperty_K3_f2d
#print axioms Erdos811.DegeneracyTransition.not_hasBalancedRainbowProperty_K3_5
#print axioms Erdos811.DegeneracyTransition.not_hasBalancedRainbowProperty_K4_f3d
#print axioms Erdos811.DegeneracyTransition.not_hasBalancedRainbowProperty_K4_10
#print axioms Erdos811.DegeneracyTransition.exists_rainbow_free_oneFac_two_of_bound
#print axioms Erdos811.DegeneracyTransition.not_hasBalancedRainbowProperty_K5b_odd
#print axioms Erdos811.DegeneracyTransition.not_hasBalancedRainbowProperty_K11_11
#print axioms Erdos811.DegeneracyTransition.not_hasBalancedRainbowProperty_Kaa_ge_11

-- v2.5 Linear-Degeneracy O(d*e) & End-to-End rK3 (LinearDegeneracy, 18)
#print axioms Erdos811.LinearDegeneracy.sum_same_ne_eq
#print axioms Erdos811.LinearDegeneracy.hasRainbow_of_potential_averaging
#print axioms Erdos811.LinearDegeneracy.hasRainbow_of_potential_quad
#print axioms Erdos811.LinearDegeneracy.hasRainbow_of_potential_disc
#print axioms Erdos811.LinearDegeneracy.hasRainbow_of_degeneracy_linear_O_de
#print axioms Erdos811.LinearDegeneracy.hasRainbow_planar_1649
#print axioms Erdos811.LinearDegeneracy.hasRainbow_4deg_1275
#print axioms Erdos811.LinearDegeneracy.hasRainbow_3deg_9e
#print axioms Erdos811.LinearDegeneracy.hasRainbow_2deg_5237
#print axioms Erdos811.LinearDegeneracy.hasRainbow_clique_3_2_k3
#print axioms Erdos811.LinearDegeneracy.sum_triCount_pair_le
#print axioms Erdos811.LinearDegeneracy.sum_triCount_subset_ge
#print axioms Erdos811.LinearDegeneracy.hasRainbow_rK3_of_heavy_matching
#print axioms Erdos811.LinearDegeneracy.hasRainbow_rK3_linear
#print axioms Erdos811.LinearDegeneracy.fc_hasRainbow_of_degeneracy_linear_O_de
#print axioms Erdos811.LinearDegeneracy.fc_hasRainbow_planar_1649
#print axioms Erdos811.LinearDegeneracy.fc_hasRainbow_clique_3_2_k3
#print axioms Erdos811.LinearDegeneracy.fc_hasRainbow_rK3_linear

-- v2.5 Wave 2: Polygon 1-Factorization Extensions (PolygonExtensions, 12)
#print axioms Erdos811.PolygonExtensions.isTwoPercolating_graphTripartite
#print axioms Erdos811.PolygonExtensions.not_hasBalancedRainbowProperty_K10_N136
#print axioms Erdos811.PolygonExtensions.not_hasBalancedRainbowProperty_K4_7_7
#print axioms Erdos811.PolygonExtensions.not_hasBalancedRainbowProperty_K5_6_7
#print axioms Erdos811.PolygonExtensions.not_hasBalancedRainbowProperty_K7b_odd
#print axioms Erdos811.PolygonExtensions.not_hasBalancedRainbowProperty_K9b_odd
#print axioms Erdos811.PolygonExtensions.not_hasBalancedRainbowProperty_K11b_odd
#print axioms Erdos811.PolygonExtensions.fc_not_hasBalancedRainbowProperty_K4_7_7
#print axioms Erdos811.PolygonExtensions.fc_not_hasBalancedRainbowProperty_K5_6_7
#print axioms Erdos811.PolygonExtensions.fc_not_hasBalancedRainbowProperty_K7b_odd
#print axioms Erdos811.PolygonExtensions.fc_not_hasBalancedRainbowProperty_K9b_odd
#print axioms Erdos811.PolygonExtensions.fc_not_hasBalancedRainbowProperty_K11b_odd

-- v2.5 Wave 2: Bowtie (m=6) Quantitative W_cut(3,3) Stability (BowtieStability, 4)
#print axioms Erdos811.BowtieStability.bowtie_w33_stability_lb
#print axioms Erdos811.BowtieStability.bowtie_w33_stability_3_5000
#print axioms Erdos811.BowtieStability.hasRainbow_Bowtie_of_no_W33
#print axioms Erdos811.BowtieStability.fc_hasRainbow_Bowtie_of_no_W33

-- v2.5 Wave 3b: Bowtie (m=6) rain-Only Lean Theorems (BowtieWave3, 4)
#print axioms Erdos811.BowtieWave3.bowtie_w33_ge_3_20
#print axioms Erdos811.BowtieWave3.fc_bowtie_w33_ge_3_20
#print axioms Erdos811.BowtieWave3.hasRainbow_Bowtie_of_W33_M0
#print axioms Erdos811.BowtieWave3.fc_hasRainbow_Bowtie_of_W33_M0

-- v2.5 Wave 4b: Self-Contained K_{5,b} All-Integers Core (K5bAllIntegers, 27)
#print axioms Erdos811.K5bAllIntegers.choose_mul_ge_div_add_one
#print axioms Erdos811.K5bAllIntegers.choose_10b_5b_lower
#print axioms Erdos811.K5bAllIntegers.choose_15b_5b_lower
#print axioms Erdos811.K5bAllIntegers.telescoping_prod_sum_le
#print axioms Erdos811.K5bAllIntegers.schur_ostrowski_identity
#print axioms Erdos811.K5bAllIntegers.occR_mono_coord
#print axioms Erdos811.K5bAllIntegers.occR_robin_hood_transfer
#print axioms Erdos811.K5bAllIntegers.occR_le_s1NineProfile
#print axioms Erdos811.K5bAllIntegers.occF_antitone
#print axioms Erdos811.K5bAllIntegers.upset_cond_avg_bool
#print axioms Erdos811.K5bAllIntegers.downset_cond_avg_bool
#print axioms Erdos811.K5bAllIntegers.downset_cond_avg_clique_cover
#print axioms Erdos811.K5bAllIntegers.clique_cover_occupancy_pointwise
#print axioms Erdos811.K5bAllIntegers.clique_cover_occupancy_integral_bound
#print axioms Erdos811.K5bAllIntegers.conflictGraph_clique_cover
#print axioms Erdos811.K5bAllIntegers.card_vBad_le_320
#print axioms Erdos811.K5bAllIntegers.conflictGraph_deg_good
#print axioms Erdos811.K5bAllIntegers.cw_entry_pow_le
#print axioms Erdos811.K5bAllIntegers.cw_trace_le
#print axioms Erdos811.K5bAllIntegers.cw_row_sum_le
#print axioms Erdos811.K5bAllIntegers.real_exp_le_expHalfUpperQ
#print axioms Erdos811.K5bAllIntegers.k5b_high_deg_base_r3_check
#print axioms Erdos811.K5bAllIntegers.k5b_high_deg_base_r2_check
#print axioms Erdos811.K5bAllIntegers.exp_riemann_lt_of_checkOccBase
#print axioms Erdos811.K5bAllIntegers.conflictGraph_indepPoly_le
#print axioms Erdos811.K5bAllIntegers.conflictGraph_high_deg_step_r3
#print axioms Erdos811.K5bAllIntegers.conflictGraph_high_deg_step_r2

-- v2.5 Wave 5b: Projective Bipartite & Fractional-Matching Reduction (ProjectiveBipartite, 21)
#print axioms Erdos811.ProjectiveBipartite.exists_arbitrarily_large_no_Kab
#print axioms Erdos811.ProjectiveBipartite.fc_exists_arbitrarily_large_no_Kab
#print axioms Erdos811.ProjectiveBipartite.neg_one_mem_of_even_card
#print axioms Erdos811.ProjectiveBipartite.exists_fqd_mod_H_no_K2b
#print axioms Erdos811.ProjectiveBipartite.exists_subgroup_of_dvd_units
#print axioms Erdos811.ProjectiveBipartite.not_hasBalancedRainbowProperty_K2_of_fqd_mod_H
#print axioms Erdos811.ProjectiveBipartite.not_hasBalancedRainbowProperty_K2_q_add_1
#print axioms Erdos811.ProjectiveBipartite.fc_not_hasBalancedRainbowProperty_K2_q_add_1
#print axioms Erdos811.ProjectiveBipartite.not_hasBalancedRainbowProperty_K2_10
#print axioms Erdos811.ProjectiveBipartite.not_hasBalancedRainbowProperty_K2_14
#print axioms Erdos811.ProjectiveBipartite.not_hasBalancedRainbowProperty_K2_18
#print axioms Erdos811.ProjectiveBipartite.not_hasBalancedRainbowProperty_K2_20
#print axioms Erdos811.ProjectiveBipartite.not_hasBalancedRainbowProperty_K2_21
#print axioms Erdos811.ProjectiveBipartite.fqd_mod_H_linear_slack_K2b
#print axioms Erdos811.ProjectiveBipartite.f2d_no_K3_linear_slack
#print axioms Erdos811.ProjectiveBipartite.f2d_linear_slack_K3b
#print axioms Erdos811.ProjectiveBipartite.f2d_linear_slack_K3_9
#print axioms Erdos811.ProjectiveBipartite.f2d_linear_slack_K3_17
#print axioms Erdos811.ProjectiveBipartite.exists_good_aset_color_hypergraph
#print axioms Erdos811.ProjectiveBipartite.hasRainbow_Kab_of_fracMatching_bound
#print axioms Erdos811.ProjectiveBipartite.hasRainbow_Kab_of_furedi_ratio

-- v2.5 Wave 6a: Polygon CC-Occupancy odd K_{5,b} b>=59 (PolygonCC, 12)
#print axioms Erdos811.PolygonCC.occR_le_balProfile
#print axioms Erdos811.PolygonCC.polyConflictGraph_degree
#print axioms Erdos811.PolygonCC.polyConflictGraph_disjoint_clique_cover
#print axioms Erdos811.PolygonCC.polyConflictGraph_indepPoly_le
#print axioms Erdos811.PolygonCC.small_diffSet_card_4
#print axioms Erdos811.PolygonCC.small_diffSet_card_5
#print axioms Erdos811.PolygonCC.not_hasBalancedRainbowProperty_K5_59
#print axioms Erdos811.PolygonCC.not_hasBalancedRainbowProperty_K5_61
#print axioms Erdos811.PolygonCC.not_hasBalancedRainbowProperty_K5_63
#print axioms Erdos811.PolygonCC.not_hasBalancedRainbowProperty_K5_65
#print axioms Erdos811.PolygonCC.not_hasBalancedRainbowProperty_K5b_odd_ge_59
#print axioms Erdos811.PolygonCC.fc_not_hasBalancedRainbowProperty_K5b_odd_ge_59

-- v2.5 Wave 6b: Maximal-Sidon, Sound Polygon Bonferroni & Tripartite Disproofs (PolygonWave6b, 13)
#print axioms Erdos811.PolygonWave6b.card_diffSet_of_isSidon
#print axioms Erdos811.PolygonWave6b.card_diffSet_ge_of_sidon_subset
#print axioms Erdos811.PolygonWave6b.card_badSidonExt_le
#print axioms Erdos811.PolygonWave6b.card_maxSidon_stratum_le
#print axioms Erdos811.PolygonWave6b.list_bonferroni_le
#print axioms Erdos811.PolygonWave6b.card_poly_pair_bonferroni_le
#print axioms Erdos811.PolygonWave6b.card_poly_triple_bonferroni_le
#print axioms Erdos811.PolygonWave6b.not_hasBalancedRainbowProperty_K5_5_9
#print axioms Erdos811.PolygonWave6b.not_hasBalancedRainbowProperty_K5_7_7
#print axioms Erdos811.PolygonWave6b.not_hasBalancedRainbowProperty_K4_7_9
#print axioms Erdos811.PolygonWave6b.fc_not_hasBalancedRainbowProperty_K5_5_9
#print axioms Erdos811.PolygonWave6b.fc_not_hasBalancedRainbowProperty_K5_7_7
#print axioms Erdos811.PolygonWave6b.fc_not_hasBalancedRainbowProperty_K4_7_9

-- v2.5 Wave 7/8: Restricted-Domain Dawson-Sankoff, Airtight Cascade & Polygon Tripartite (CantelliWave78, 18)
#print axioms Erdos811.CantelliWave78.dawson_sankoff_nat
#print axioms Erdos811.CantelliWave78.card_avoid_restricted_ds
#print axioms Erdos811.CantelliWave78.sum_card_avoid_restricted_ds
#print axioms Erdos811.CantelliWave78.airtight_cascade_unroll
#print axioms Erdos811.CantelliWave78.airtight_cascade_contra
#print axioms Erdos811.CantelliWave78.airtight_cascade_benchmarks
#print axioms Erdos811.CantelliWave78.poly_tri_cert_sound
#print axioms Erdos811.CantelliWave78.not_hasBalancedRainbowProperty_Kabc_of_polyTriCert
#print axioms Erdos811.CantelliWave78.not_hasBalancedRainbowProperty_K5_5_7
#print axioms Erdos811.CantelliWave78.not_hasBalancedRainbowProperty_K3_6_9
#print axioms Erdos811.CantelliWave78.not_hasBalancedRainbowProperty_K4_5_9
#print axioms Erdos811.CantelliWave78.not_hasBalancedRainbowProperty_K5_5_8
#print axioms Erdos811.CantelliWave78.not_hasBalancedRainbowProperty_K3_7_9
#print axioms Erdos811.CantelliWave78.fc_not_hasBalancedRainbowProperty_K5_5_7
#print axioms Erdos811.CantelliWave78.fc_not_hasBalancedRainbowProperty_K3_6_9
#print axioms Erdos811.CantelliWave78.fc_not_hasBalancedRainbowProperty_K4_5_9
#print axioms Erdos811.CantelliWave78.fc_not_hasBalancedRainbowProperty_K5_5_8
#print axioms Erdos811.CantelliWave78.fc_not_hasBalancedRainbowProperty_K3_7_9

-- v2.5 Wave 7/8: Cyclic Restricted-Domain Pair-Out, Prisms & Dirac Boundary (CantelliCyclicWave78, 15)
#print axioms Erdos811.CantelliCyclicWave78.cyc_tri_cert_sound
#print axioms Erdos811.CantelliCyclicWave78.not_hasBalancedRainbowProperty_Kabc_of_cycTriCert
#print axioms Erdos811.CantelliCyclicWave78.not_hasBalancedRainbowProperty_K5_6_8
#print axioms Erdos811.CantelliCyclicWave78.fc_not_hasBalancedRainbowProperty_K5_6_8
#print axioms Erdos811.CantelliCyclicWave78.not_hasBalancedRainbowProperty_K4_7_8
#print axioms Erdos811.CantelliCyclicWave78.fc_not_hasBalancedRainbowProperty_K4_7_8
#print axioms Erdos811.CantelliCyclicWave78.not_hasBalancedRainbowProperty_prism_52
#print axioms Erdos811.CantelliCyclicWave78.not_hasBalancedRainbowProperty_prism_ge_52
#print axioms Erdos811.CantelliCyclicWave78.not_hasBalancedRainbowProperty_prism_47
#print axioms Erdos811.CantelliCyclicWave78.not_hasBalancedRainbowProperty_prism_49
#print axioms Erdos811.CantelliCyclicWave78.not_hasBalancedRainbowProperty_prism_51
#print axioms Erdos811.CantelliCyclicWave78.not_hasBalancedRainbowProperty_dirac_boundary_ge_104
#print axioms Erdos811.CantelliCyclicWave78.fc_not_hasBalancedRainbowProperty_dirac_boundary_ge_104
#print axioms Erdos811.CantelliCyclicWave78.not_hasBalancedRainbowProperty_dirac_boundary_nonprism_ge_35
#print axioms Erdos811.CantelliCyclicWave78.fc_not_hasBalancedRainbowProperty_dirac_boundary_nonprism_ge_35

-- v2.5 Wave 8: Zero-SNF Formal Generic-Degree Stratification odd K_{5,b} b>=43 (PolygonWave8, 12)
#print axioms Erdos811.PolygonWave8.card_sidon_evalVec_zero_le_nz
#print axioms Erdos811.PolygonWave8.card_maxSidon_low_diff_le
#print axioms Erdos811.PolygonWave8.not_hasBalancedRainbowProperty_K5_43
#print axioms Erdos811.PolygonWave8.not_hasBalancedRainbowProperty_K5_45
#print axioms Erdos811.PolygonWave8.not_hasBalancedRainbowProperty_K5_47
#print axioms Erdos811.PolygonWave8.not_hasBalancedRainbowProperty_K5_49
#print axioms Erdos811.PolygonWave8.not_hasBalancedRainbowProperty_K5_51
#print axioms Erdos811.PolygonWave8.not_hasBalancedRainbowProperty_K5_53
#print axioms Erdos811.PolygonWave8.not_hasBalancedRainbowProperty_K5_55
#print axioms Erdos811.PolygonWave8.not_hasBalancedRainbowProperty_K5_57
#print axioms Erdos811.PolygonWave8.not_hasBalancedRainbowProperty_K5b_odd_ge_43
#print axioms Erdos811.PolygonWave8.fc_not_hasBalancedRainbowProperty_K5b_odd_ge_43

-- v2.5 Wave 9/10: Discrete Abel-Summation Non-Uniform Potential Laws (AbelPotential, 14)
#print axioms Erdos811.AbelPotential.abel_dedup_weighted_le
#print axioms Erdos811.AbelPotential.bin_sum_cancel_le
#print axioms Erdos811.AbelPotential.hasRainbow_of_nonuniform_potential
#print axioms Erdos811.AbelPotential.hasRainbow_degeneracy_4d_sub_2
#print axioms Erdos811.AbelPotential.hasRainbow_degeneracy_37321
#print axioms Erdos811.AbelPotential.hasRainbow_of_abelBinCert
#print axioms Erdos811.AbelPotential.hasRainbow_abel_general_27275
#print axioms Erdos811.AbelPotential.hasRainbow_abel_2deg_38052
#print axioms Erdos811.AbelPotential.hasRainbow_abel_3deg_64650
#print axioms Erdos811.AbelPotential.hasRainbow_abel_4deg_91852
#print axioms Erdos811.AbelPotential.hasRainbow_abel_planar_119085
#print axioms Erdos811.AbelPotential.fc_hasRainbow_abel_general_27275
#print axioms Erdos811.AbelPotential.fc_hasRainbow_abel_2deg_38052
#print axioms Erdos811.AbelPotential.fc_hasRainbow_abel_planar_119085

-- v2.5 Wave 9/10: Schroder EGF Majorant, Prisms a>=15 & Dirac Boundary v>=35 (TreeQuotientUniversal, 7)
#print axioms Erdos811.TreeQuotientUniversal.schroderT_values_1_to_8
#print axioms Erdos811.TreeQuotientUniversal.schroderT_egf_majorant
#print axioms Erdos811.TreeQuotientUniversal.not_hasBalancedRainbowProperty_prism_ge_15
#print axioms Erdos811.TreeQuotientUniversal.not_hasBalancedRainbowProperty_prism_15
#print axioms Erdos811.TreeQuotientUniversal.fc_not_hasBalancedRainbowProperty_prism_ge_15
#print axioms Erdos811.TreeQuotientUniversal.not_hasBalancedRainbowProperty_dirac_boundary_ge_35
#print axioms Erdos811.TreeQuotientUniversal.fc_not_hasBalancedRainbowProperty_dirac_boundary_ge_35

-- v2.5 Wave 9/10: Universal Tree-Quotient Density & Majority-Failed Law (TreeQuotientLaw, 9)
#print axioms Erdos811.TreeQuotientLaw.exists_lexPow_noRainbow_of_treeQuotient_bound
#print axioms Erdos811.TreeQuotientLaw.not_hasBalancedRainbowProperty_of_treeQuotient_bound
#print axioms Erdos811.TreeQuotientLaw.not_hasBalancedRainbowProperty_of_edges_ge_v_sq_div_4
#print axioms Erdos811.TreeQuotientLaw.fc_not_hasBalancedRainbowProperty_of_edges_ge_v_sq_div_4
#print axioms Erdos811.TreeQuotientLaw.not_hasBalancedRainbowProperty_of_density_half
#print axioms Erdos811.TreeQuotientLaw.fc_not_hasBalancedRainbowProperty_of_density_half
#print axioms Erdos811.TreeQuotientLaw.not_hasBalancedRainbowProperty_of_majority_edges_ge_59
#print axioms Erdos811.TreeQuotientLaw.fc_not_hasBalancedRainbowProperty_of_majority_edges_ge_59
#print axioms Erdos811.TreeQuotientLaw.card_failed_labeled_graphs_gt_half

-- v2.5 Wave 11: K_4 for ALL m >= 9 (K4Ge9, 6)
#print axioms Erdos811.K4Ge9.hasRainbow_K4_m11
#print axioms Erdos811.K4Ge9.hasRainbow_K4_m10
#print axioms Erdos811.K4Ge9.hasRainbow_K4_m9
#print axioms Erdos811.K4Ge9.hasRainbow_K4_ge9
#print axioms Erdos811.K4Ge9.hasBalancedRainbowProperty_of_core_K4_ge9
#print axioms Erdos811.K4Ge9.fc_hasRainbow_K4_ge9

-- v2.5 Wave 12: K_5 - (P_3 ⊔ K_2) for ALL m >= 8 (K5MinusP4Ge8, 7)
#print axioms Erdos811.K5MinusP4Ge8.hasRainbow_K5MinusP4_m10
#print axioms Erdos811.K5MinusP4Ge8.hasRainbow_K5MinusP4_m9
#print axioms Erdos811.K5MinusP4Ge8.hasRainbow_K5MinusP4_m8
#print axioms Erdos811.K5MinusP4Ge8.hasRainbow_K5MinusP4_ge11
#print axioms Erdos811.K5MinusP4Ge8.hasRainbow_K5MinusP4_ge8
#print axioms Erdos811.K5MinusP4Ge8.hasBalancedRainbowProperty_of_core_K5MinusP4_ge8
#print axioms Erdos811.K5MinusP4Ge8.fc_hasRainbow_K5MinusP4_ge8

-- v2.5 Wave 12b: Book B_3 = K_2 + \overline{K_3} for ALL m >= 8 (BookB3Ge8, 4)
#print axioms Erdos811.BookB3Ge8.hasRainbow_B3_m8
#print axioms Erdos811.BookB3Ge8.hasRainbow_B3_ge8
#print axioms Erdos811.BookB3Ge8.hasBalancedRainbowProperty_of_core_B3_ge8
#print axioms Erdos811.BookB3Ge8.fc_hasRainbow_B3_ge8

-- v2.5 Wave 14: Universal Laws Tier A Promotion & Full Asymptotic Zero-One Law (TreeQuotientLaw + UniversalLawsTierA, 19)
#print axioms Erdos811.TreeQuotientLaw.exists_lexPow_noRainbow_of_treeQuotient_bound_slack
#print axioms Erdos811.TreeQuotientLaw.not_hasBalancedRainbowPropertyAt_of_treeQuotient_bound
#print axioms Erdos811.UniversalLawsTierA.choose_rm_lower_bound
#print axioms Erdos811.UniversalLawsTierA.choose_slack_ratio_le_exp
#print axioms Erdos811.UniversalLawsTierA.universal_slack_treeQuotient_lt
#print axioms Erdos811.UniversalLawsTierA.not_hasBalancedRainbowPropertyAt_universal_slack_lb
#print axioms Erdos811.UniversalLawsTierA.not_hasBalancedRainbowPropertyAt_clique_cube_div_log
#print axioms Erdos811.UniversalLawsTierA.not_hasBalancedRainbowPropertyAt_biclique_cube_div_log
#print axioms Erdos811.UniversalLawsTierA.not_hasBalancedRainbowProperty_of_log_degree_4
#print axioms Erdos811.UniversalLawsTierA.fc_not_hasBalancedRainbowProperty_of_log_degree_4
#print axioms Erdos811.UniversalLawsTierA.not_hasBalancedRainbowProperty_of_density_quarter
#print axioms Erdos811.UniversalLawsTierA.fc_not_hasBalancedRainbowProperty_of_density_quarter
#print axioms Erdos811.UniversalLawsTierA.not_hasBalancedRainbowProperty_of_density_tenth
#print axioms Erdos811.UniversalLawsTierA.fc_not_hasBalancedRainbowProperty_of_density_tenth
#print axioms Erdos811.UniversalLawsTierA.card_surviving_labeled_exp_bound
#print axioms Erdos811.UniversalLawsTierA.tendsto_surviving_labeled_fraction_zero
#print axioms Erdos811.UniversalLawsTierA.tendsto_fc_surviving_labeled_fraction_zero
#print axioms Erdos811.UniversalLawsTierA.card_surviving_unlabeled_exp_bound
#print axioms Erdos811.UniversalLawsTierA.tendsto_surviving_unlabeled_fraction_zero

-- v2.5 Wave 15: Bowtie (m = 6) 1-Vertex Palette-Class Rigidity (BowtieOneVertexRigidity, 9)
#print axioms Erdos811.BowtieOneVertexRigidity.mantel_O_le
#print axioms Erdos811.BowtieOneVertexRigidity.palette_complement_free
#print axioms Erdos811.BowtieOneVertexRigidity.no_vertex_F11
#print axioms Erdos811.BowtieOneVertexRigidity.no_vertex_F08
#print axioms Erdos811.BowtieOneVertexRigidity.no_vertex_F06
#print axioms Erdos811.BowtieOneVertexRigidity.no_vertex_F00_of_M0
#print axioms Erdos811.BowtieOneVertexRigidity.no_vertex_F07_of_M0
#print axioms Erdos811.BowtieOneVertexRigidity.no_vertex_F12_of_M0
#print axioms Erdos811.BowtieOneVertexRigidity.no_vertex_in_6_killed_classes_of_M0

-- v2.5 Wave 16: Zero-Density Barriers & Exact 2-Core Spectrum Equivalence (ZeroDensityBarriers, 12)
#print axioms Erdos811.ZeroDensityBarriers.hasBalancedRainbowProperty_iff_of_same_core
#print axioms Erdos811.ZeroDensityBarriers.hasBalancedRainbowPropertyAt_of_degeneracy_27275
#print axioms Erdos811.ZeroDensityBarriers.z2_sum_univ_eq_zero
#print axioms Erdos811.ZeroDensityBarriers.sum_edges_z2Vec_eq_sum_oddVerts
#print axioms Erdos811.ZeroDensityBarriers.z2Col_deg_eq
#print axioms Erdos811.ZeroDensityBarriers.card_z2Repair_le
#print axioms Erdos811.ZeroDensityBarriers.not_hasPositiveRainbowDensity_of_two_odd
#print axioms Erdos811.ZeroDensityBarriers.not_hasPositiveRainbowDensity_of_four_odd
#print axioms Erdos811.ZeroDensityBarriers.not_hasPositiveRainbowDensity_W4
#print axioms Erdos811.ZeroDensityBarriers.not_hasPositiveRainbowDensity_K5_minus_P3
#print axioms Erdos811.ZeroDensityBarriers.not_hasPositiveRainbowDensity_K33_minus_e
#print axioms Erdos811.ZeroDensityBarriers.not_hasPositiveRainbowDensity_Theta224

-- v2.5 Wave 17: Zero-Repair-Edge Odd-Abelian PolygonBlowup(F_p^d, s) Barriers (PolygonAbelianBarriers, 17)
#print axioms Erdos811.PolygonAbelianBarriers.polyColRaw_deg_eq
#print axioms Erdos811.PolygonAbelianBarriers.sum_univ_fpVec_eq_zero
#print axioms Erdos811.PolygonAbelianBarriers.sum_edges_fpVec_eq_sum_deg_odd
#print axioms Erdos811.PolygonAbelianBarriers.card_disjoint_pairs_in_lineOrbits_le
#print axioms Erdos811.PolygonAbelianBarriers.card_edges_graphK2bPlusE
#print axioms Erdos811.PolygonAbelianBarriers.polygonBlowup_F3d_no_K2bPlusE
#print axioms Erdos811.PolygonAbelianBarriers.not_hasBalancedRainbowProperty_K2bPlusE_F3d
#print axioms Erdos811.PolygonAbelianBarriers.fc_not_hasBalancedRainbowProperty_K2bPlusE_F3d
#print axioms Erdos811.PolygonAbelianBarriers.not_hasBalancedRainbowProperty_K24_plus_e
#print axioms Erdos811.PolygonAbelianBarriers.fc_not_hasBalancedRainbowProperty_K24_plus_e
#print axioms Erdos811.PolygonAbelianBarriers.polygonBlowup_F32_no_G9b
#print axioms Erdos811.PolygonAbelianBarriers.not_hasBalancedRainbowProperty_G9b
#print axioms Erdos811.PolygonAbelianBarriers.fc_not_hasBalancedRainbowProperty_G9b
#print axioms Erdos811.PolygonAbelianBarriers.card_rainbowEmbeddings_K2b_Fpd_le
#print axioms Erdos811.PolygonAbelianBarriers.not_hasPositiveRainbowDensity_of_two_mod_p
#print axioms Erdos811.PolygonAbelianBarriers.not_hasPositiveRainbowDensity_of_four_mod_p
#print axioms Erdos811.PolygonAbelianBarriers.not_hasPositiveRainbowDensity_B4

-- v2.5 Wave 18: Sharp Universal K_{2,r} at m = 3r - 2 & K_{2,4}/e ≅ B_3 (K2rSharp3rMinus2 + Erdos811, 9)
#print axioms Erdos811.K2rSharp3rMinus2.hasRainbow_K2r_3r_minus_2
#print axioms Erdos811.K2rSharp3rMinus2.hasRainbow_K2r_ge_3r_minus_2
#print axioms Erdos811.K2rSharp3rMinus2.hasRainbow_K24_ge10
#print axioms Erdos811.K2rSharp3rMinus2.ag_d3_no_rainbow_K2r_sharp_t2
#print axioms Erdos811.K2rSharp3rMinus2.hasBalancedRainbowProperty_of_core_K2r_ge_3r_minus_2
#print axioms Erdos811.K2rSharp3rMinus2.fc_hasRainbow_K2r_ge_3r_minus_2
#print axioms Erdos811.K2rSharp3rMinus2.fc_hasRainbow_K24_ge10
#print axioms Erdos811.K2rSharp3rMinus2.hasRainbow_K24_contract_of_B3
#print axioms Erdos811.no_lex_base_K24_m8

-- v2.5 Wave 19: Bowtie W_cut(3,3) 1-Vertex 6/9 -> 3/9 Rigidity (BowtieOneVertexRigidity, 4)
#print axioms Erdos811.BowtieOneVertexRigidity.wcut_sum_triCount_pair_eq
#print axioms Erdos811.BowtieOneVertexRigidity.wcut_card_pos_inOut_ge_3
#print axioms Erdos811.BowtieOneVertexRigidity.wcut_M0_sum_O_color_ge
#print axioms Erdos811.BowtieOneVertexRigidity.wcut_M0_card_pos_inOut_ge_6

-- v3.0 Wave 1: Consumption-Subtracted Unused-Color Abel (ConsumptionSubtractedAbel, 17)
#print axioms Erdos811.ConsumptionSubtractedAbel.hasRainbow_consumption_general_189
#print axioms Erdos811.ConsumptionSubtractedAbel.hasRainbow_consumption_2deg_301
#print axioms Erdos811.ConsumptionSubtractedAbel.hasRainbow_consumption_3deg_471
#print axioms Erdos811.ConsumptionSubtractedAbel.hasRainbow_consumption_4deg_646
#print axioms Erdos811.ConsumptionSubtractedAbel.hasRainbow_consumption_planar_821
#print axioms Erdos811.ConsumptionSubtractedAbel.hasRainbow_consumption_general_178
#print axioms Erdos811.ConsumptionSubtractedAbel.hasRainbow_consumption_2deg_3
#print axioms Erdos811.ConsumptionSubtractedAbel.hasRainbow_consumption_2deg_280_t10
#print axioms Erdos811.ConsumptionSubtractedAbel.hasRainbow_consumption_3deg_450
#print axioms Erdos811.ConsumptionSubtractedAbel.hasRainbow_consumption_4deg_625
#print axioms Erdos811.ConsumptionSubtractedAbel.hasRainbow_consumption_planar_8
#print axioms Erdos811.ConsumptionSubtractedAbel.fc_hasRainbow_consumption_general_178
#print axioms Erdos811.ConsumptionSubtractedAbel.fc_hasRainbow_consumption_2deg_3
#print axioms Erdos811.ConsumptionSubtractedAbel.fc_hasRainbow_consumption_2deg_280_t10
#print axioms Erdos811.ConsumptionSubtractedAbel.fc_hasRainbow_consumption_3deg_450
#print axioms Erdos811.ConsumptionSubtractedAbel.fc_hasRainbow_consumption_4deg_625
#print axioms Erdos811.ConsumptionSubtractedAbel.fc_hasRainbow_consumption_planar_8

-- v3.0 Wave 1: Universal Clique Theorem (3/4 k^3 & 71/100 k^3, ALL t >= 1) (CliqueThreeQuarters, 4)
#print axioms Erdos811.CliqueThreeQuarters.hasRainbow_clique_3_4_k3
#print axioms Erdos811.CliqueThreeQuarters.hasRainbow_clique_71_100_k3
#print axioms Erdos811.CliqueThreeQuarters.fc_hasRainbow_clique_3_4_k3
#print axioms Erdos811.CliqueThreeQuarters.fc_hasRainbow_clique_71_100_k3

-- v3.0 Wave 2: Self-Contained Shearer Independence Lower Bound (ShearerIndep, 5)
#print axioms Erdos811.ShearerIndep.shearerF_ode_le_one
#print axioms Erdos811.ShearerIndep.shearerF_tangent_le
#print axioms Erdos811.ShearerIndep.shearer_triangle_free_indepSet_lb
#print axioms Erdos811.ShearerIndep.shearer_linearized_indepSet_lb
#print axioms Erdos811.ShearerIndep.shearer_subsample_indepSet_lb

-- v3.0 Wave 2: Zero-Exception Citation-Free K_{a,b} Two-Parameter Matching Law (KabMatchingLaw, 9)
#print axioms Erdos811.KabMatchingLaw.not_hasBalancedRainbowPropertyAt_of_Kab_base
#print axioms Erdos811.KabMatchingLaw.exists_aut_graphKab
#print axioms Erdos811.KabMatchingLaw.exists_aut_graphKabContract
#print axioms Erdos811.KabMatchingLaw.not_hasBalancedRainbowPropertyAt_Kab_lower_ge250
#print axioms Erdos811.KabMatchingLaw.not_hasBalancedRainbowPropertyAt_Kab_lower_all
#print axioms Erdos811.KabMatchingLaw.hasRainbow_Kab_upper_all
#print axioms Erdos811.KabMatchingLaw.hasBalancedRainbowPropertyAt_Kab_upper_all
#print axioms Erdos811.KabMatchingLaw.fc_hasRainbow_Kab_upper_all
#print axioms Erdos811.KabMatchingLaw.kab_two_parameter_matching_law

-- v3.0 Wave 3: Verstraete-Wilson Locally Sparse 4-Uniform Hypergraph Theorem (VerstraeteWilson4Uniform, 7)
#print axioms Erdos811.VerstraeteWilson4Uniform.caro_tuza_4uniform
#print axioms Erdos811.VerstraeteWilson4Uniform.card_indepSets_le
#print axioms Erdos811.VerstraeteWilson4Uniform.gibbs_entropy_le
#print axioms Erdos811.VerstraeteWilson4Uniform.claim1_Xtot_le
#print axioms Erdos811.VerstraeteWilson4Uniform.claim2_EX_le
#print axioms Erdos811.VerstraeteWilson4Uniform.verstraete_wilson_4uniform
#print axioms Erdos811.VerstraeteWilson4Uniform.verstraete_wilson_4uniform_cube

-- v3.0 Wave 3: Zero-Exception Exact Clique Matching Law Theta(k^3 / ln(k+2)) (CliqueMatchingLaw, 5)
#print axioms Erdos811.CliqueMatchingLaw.not_hasBalancedRainbowPropertyAt_clique_lower_all
#print axioms Erdos811.CliqueMatchingLaw.hasRainbow_clique_cube_div_log
#print axioms Erdos811.CliqueMatchingLaw.hasBalancedRainbowPropertyAt_clique_cube_div_log
#print axioms Erdos811.CliqueMatchingLaw.fc_hasRainbow_clique_cube_div_log
#print axioms Erdos811.CliqueMatchingLaw.clique_exact_matching_law

-- v3.0 Wave 4: Cycle Commuting-Diagonal Spectral Barriers (CycleSpectralBarriers, 6)
#print axioms Erdos811.CycleSpectralBarriers.diagSpectralRatio_m_eq_k_le_twoVal
#print axioms Erdos811.CycleSpectralBarriers.diagSpectralRatio_C8_m8_le
#print axioms Erdos811.CycleSpectralBarriers.diagSpectralRatio_C8_m8_attained
#print axioms Erdos811.CycleSpectralBarriers.exists_diagSpectralRatio_ge_one_m_eq_k
#print axioms Erdos811.CycleSpectralBarriers.exists_diagSpectralRatio_eq_one_m_eq_k_add_1
#print axioms Erdos811.CycleSpectralBarriers.exists_diagSpectralRatio_eq_one_m_eq_k_add_2

-- v3.0 Wave 4: Cyclomatic Potential Law for 2-Degenerate Graphs (CyclomaticDegeneracy, 14)
#print axioms Erdos811.CyclomaticDegeneracy.potB_add_card_eq_edges_add_roots
#print axioms Erdos811.CyclomaticDegeneracy.potB_eq_cyclomatic_of_connected
#print axioms Erdos811.CyclomaticDegeneracy.backDeg_mul_prevEdges_le_twoDeg
#print axioms Erdos811.CyclomaticDegeneracy.backDeg_mul_prevEdges_le_dDeg
#print axioms Erdos811.CyclomaticDegeneracy.hasRainbow_of_twoDeg_cyclomatic
#print axioms Erdos811.CyclomaticDegeneracy.hasRainbow_bicyclic_twoDeg
#print axioms Erdos811.CyclomaticDegeneracy.hasRainbow_tricyclic_twoDeg
#print axioms Erdos811.CyclomaticDegeneracy.hasRainbow_of_twoDeg_cyclomatic_all_t
#print axioms Erdos811.CyclomaticDegeneracy.hasRainbow_twoDeg_t1
#print axioms Erdos811.CyclomaticDegeneracy.hasRainbow_of_dDeg_potB
#print axioms Erdos811.CyclomaticDegeneracy.fc_hasRainbow_of_twoDeg_cyclomatic
#print axioms Erdos811.CyclomaticDegeneracy.fc_hasRainbow_bicyclic_twoDeg
#print axioms Erdos811.CyclomaticDegeneracy.fc_hasRainbow_tricyclic_twoDeg
#print axioms Erdos811.CyclomaticDegeneracy.fc_hasRainbow_of_dDeg_potB

-- v3.0 Wave 4: Universal Slack-+1 Zero-Density Barriers (SlackOneZeroDensityBarriers, 9)
#print axioms Erdos811.SlackOneZeroDensityBarriers.unique_omitted_of_card_sub_one
#print axioms Erdos811.SlackOneZeroDensityBarriers.not_hasPositiveRainbowDensityAt_Z2d_slack1
#print axioms Erdos811.SlackOneZeroDensityBarriers.not_hasPositiveRainbowDensityAt_Fpd_slack1
#print axioms Erdos811.SlackOneZeroDensityBarriers.not_hasPositiveRainbowDensityAt_Domino_m8
#print axioms Erdos811.SlackOneZeroDensityBarriers.not_hasPositiveRainbowDensityAt_K5MinusP4_m8
#print axioms Erdos811.SlackOneZeroDensityBarriers.not_hasPositiveRainbowDensityAt_C5K3Edge_m8
#print axioms Erdos811.SlackOneZeroDensityBarriers.not_hasPositiveRainbowDensityAt_Ehf_m9
#print axioms Erdos811.SlackOneZeroDensityBarriers.not_hasPositiveRainbowDensity_Ehew
#print axioms Erdos811.SlackOneZeroDensityBarriers.not_hasPositiveRainbowDensity_Exf

-- v3.0 Wave 5: General Odd-Order Abelian PolygonBlowup(G, s) Barriers & Book Disproofs (GeneralOddAbelianBarriers, 15)
#print axioms Erdos811.GeneralOddAbelianBarriers.polygonBlowupColoring
#print axioms Erdos811.GeneralOddAbelianBarriers.card_disjoint_add_shift_le
#print axioms Erdos811.GeneralOddAbelianBarriers.polygonBlowup_hits_apex_of_K2b
#print axioms Erdos811.GeneralOddAbelianBarriers.not_hasPositiveRainbowDensityAt_of_K2b_oddAbelian
#print axioms Erdos811.GeneralOddAbelianBarriers.not_hasPositiveRainbowDensity_graphBook_nonSquarefree
#print axioms Erdos811.GeneralOddAbelianBarriers.not_hasPositiveRainbowDensity_B22
#print axioms Erdos811.GeneralOddAbelianBarriers.not_hasPositiveRainbowDensity_B31
#print axioms Erdos811.GeneralOddAbelianBarriers.not_hasPositiveRainbowDensity_B37
#print axioms Erdos811.GeneralOddAbelianBarriers.card_disjoint_four_smul_F7d_le
#print axioms Erdos811.GeneralOddAbelianBarriers.polygonBlowup_F7d_no_graphBook
#print axioms Erdos811.GeneralOddAbelianBarriers.not_hasBalancedRainbowPropertyAt_graphBook_F7d
#print axioms Erdos811.GeneralOddAbelianBarriers.not_hasBalancedRainbowProperty_graphBook_F7d
#print axioms Erdos811.GeneralOddAbelianBarriers.fc_not_hasBalancedRainbowProperty_graphBook_F7d
#print axioms Erdos811.GeneralOddAbelianBarriers.not_hasBalancedRainbowProperty_B24
#print axioms Erdos811.GeneralOddAbelianBarriers.not_hasBalancedRainbowPropertyAt_B23_m49

-- v3.0 Wave 6: Self-Contained Harris/FKG & Weighted Janson Inequality (JansonInequality, 4)
#print axioms Erdos811.Janson.harris_fkg_increasing
#print axioms Erdos811.Janson.harris_fkg_decreasing
#print axioms Erdos811.Janson.janson_ineq_I
#print axioms Erdos811.Janson.janson_ineq_weighted

-- v3.0 Wave 6: Non-Spectral ell-Path Shadow-Janson Law for Rainbow Cycles (CycleJansonLaw, 9)
#print axioms Erdos811.CycleJanson.binMass_mode_ge_inv_succ
#print axioms Erdos811.CycleJanson.codegree_ell_path_le
#print axioms Erdos811.CycleJanson.card_rainbowPathsUV_lb
#print axioms Erdos811.CycleJanson.exists_heavy_pair_rainbow_paths
#print axioms Erdos811.CycleJanson.cycle_janson_master_bound
#print axioms Erdos811.CycleJanson.hasRainbow_Ck_cubeRoot_slack
#print axioms Erdos811.CycleJanson.hasRainbow_Ck_polylog_slack
#print axioms Erdos811.CycleJanson.fc_hasRainbow_Ck_cubeRoot_slack
#print axioms Erdos811.CycleJanson.fc_hasRainbow_Ck_polylog_slack

-- v3.0 Wave 7: K_{2,4} (m=9) Tutte-Berge (3,3,3) Dichotomy & Exact K_{10} Extremal Rigidity (K24m9Rigidity, 9)
#print axioms Erdos811.K24m9Rigidity.tutte_berge_3r_minus_3_dichotomy
#print axioms Erdos811.K24m9Rigidity.hasRainbow_K2r_3r_minus_3_of_no_triplePartition
#print axioms Erdos811.K24m9Rigidity.hasRainbow_K24_m9_of_no_333
#print axioms Erdos811.K24m9Rigidity.fc_hasRainbow_K24_m9_of_no_333
#print axioms Erdos811.K24m9Rigidity.hasRainbow_K23_m6_of_no_33
#print axioms Erdos811.K24m9Rigidity.hasRainbow_K25_m12_of_no_3333
#print axioms Erdos811.K24m9Rigidity.polygon_F32_1_exact_9_bad
#print axioms Erdos811.K24m9Rigidity.hasRainbow_K24_m9_t1
#print axioms Erdos811.K24m9Rigidity.fc_hasRainbow_K24_m9_t1

-- v3.0 Wave 8: Compressed Janson Cycle & 2-Regular Laws (CycleJansonExtensions, 13)
#print axioms Erdos811.CycleJansonExt.janson_ineq_weighted_sharp
#print axioms Erdos811.CycleJansonExt.binMass_mode_ge_chebyshev
#print axioms Erdos811.CycleJansonExt.factorial_sq_le_stirling_elem
#print axioms Erdos811.CycleJansonExt.factorial_le_stirling_elem
#print axioms Erdos811.CycleJansonExt.cycle_janson_master_bound_sharp
#print axioms Erdos811.CycleJansonExt.hasRainbow_Ck_polylog_compressed
#print axioms Erdos811.CycleJansonExt.hasRainbow_Ck_sharp_ell3
#print axioms Erdos811.CycleJansonExt.hasRainbow_tree_extension
#print axioms Erdos811.CycleJansonExt.hasRainbow_unicyclic_zero_slack
#print axioms Erdos811.CycleJansonExt.card_resilient_avoid_le_janson
#print axioms Erdos811.CycleJansonExt.hasRainbow_disjointCycles
#print axioms Erdos811.CycleJansonExt.fc_hasRainbow_Ck_polylog_compressed
#print axioms Erdos811.CycleJansonExt.fc_hasRainbow_disjointCycles

-- v3.0 Wave 8: Complete Multipartite Log-Saving Matching Law (MultipartiteMatchingLaw, 4)
#print axioms Erdos811.MultipartiteMatchingLaw.hasRainbow_joinCliqueIndep_of_cube_and_log
#print axioms Erdos811.MultipartiteMatchingLaw.hasRainbow_multipartite_full_log
#print axioms Erdos811.MultipartiteMatchingLaw.hasRainbow_multipartite_all_cubeRootLog
#print axioms Erdos811.MultipartiteMatchingLaw.fc_hasRainbow_multipartite_all_cubeRootLog

-- v3.0 Wave 9: Slack-+2 Eulerian Zero-Density Barriers & Exact Sharpness of m >= k + 3 (SlackTwoZeroDensityBarriers, 15)
#print axioms Erdos811.SlackTwoZeroDensityBarriers.two_omitted_sum_ne_zero_Z2Vec
#print axioms Erdos811.SlackTwoZeroDensityBarriers.not_hasPositiveRainbowDensityAt_Z2d_slack2_eulerian
#print axioms Erdos811.SlackTwoZeroDensityBarriers.not_hasPositiveRainbowDensityAt_2regular_slack2
#print axioms Erdos811.SlackTwoZeroDensityBarriers.not_hasPositiveRainbowDensityAt_cycle_slack2
#print axioms Erdos811.SlackTwoZeroDensityBarriers.not_hasPositiveRainbowDensityAt_C14_m16
#print axioms Erdos811.SlackTwoZeroDensityBarriers.not_hasPositiveRainbowDensityAt_C6_m8
#print axioms Erdos811.SlackTwoZeroDensityBarriers.not_hasPositiveRainbowDensityAt_2K3_m8
#print axioms Erdos811.SlackTwoZeroDensityBarriers.not_hasPositiveRainbowDensityAt_Bowtie_m8
#print axioms Erdos811.SlackTwoZeroDensityBarriers.bowtie_m8_property_without_positive_density
#print axioms Erdos811.SlackTwoZeroDensityBarriers.twoK3_m8_property_without_positive_density
#print axioms Erdos811.SlackTwoZeroDensityBarriers.not_hasPositiveRainbowDensity_eulerian_plus_two_pendants
#print axioms Erdos811.SlackTwoZeroDensityBarriers.not_hasPositiveRainbowDensity_cycle_plus_two_pendants
#print axioms Erdos811.SlackTwoZeroDensityBarriers.not_hasPositiveRainbowDensity_C6_plus_two_pendants
#print axioms Erdos811.SlackTwoZeroDensityBarriers.bowtie_strict_m0_lt_m0plus
#print axioms Erdos811.SlackTwoZeroDensityBarriers.twoK3_strict_m0_lt_m0plus

-- v3.0 Wave 10: Exact Finite-n Flag6 Balance + Flag5 v3-PSD Core & Domino m=7 (Flag6V3PsdCore, 12)
#print axioms Erdos811.Flag6V3PsdCore.flag6_balance_sum_eq
#print axioms Erdos811.Flag6V3PsdCore.flag6_balance_avg_le
#print axioms Erdos811.Flag6V3PsdCore.v3_flag5_offDiag_add_diag_nonneg
#print axioms Erdos811.Flag6V3PsdCore.v3_sos_combo_avg_ge
#print axioms Erdos811.Flag6V3PsdCore.flag6_v3_psd_rainbow_subset_density
#print axioms Erdos811.Flag6V3PsdCore.flag6_v3_psd_hasRainbow
#print axioms Erdos811.Flag6V3PsdCore.flag6_v3_psd_hasPositiveRainbowDensityAt
#print axioms Erdos811.Flag6V3PsdCore.domino_m7_threshold_pass
#print axioms Erdos811.Flag6V3PsdCore.domino_m7_threshold_sharp_fail
#print axioms Erdos811.Flag6V3PsdCore.domino_m7_of_cert_bound
#print axioms Erdos811.Flag6V3PsdCore.fc_hasRainbow_domino_m7_of_cert
#print axioms Erdos811.Flag6V3PsdCore.domino_strict_nonmonotone_of_m7

-- v3.0 Wave 11: Zero-Exception General Bipartite Log-Saving Degeneracy Law O(de / ln(d+2)) (9)
#print axioms Erdos811.FiniteConcentration.hoeffding_lemma
#print axioms Erdos811.FiniteConcentration.mcdiarmid_lower_tail
#print axioms Erdos811.HaxellTransversal.haxell_independent_transversal
#print axioms Erdos811.LocallySparseNibble.locally_sparse_it_nibble
#print axioms Erdos811.BipartiteSeqEmbed.hasRainbow_of_backDeg_6de
#print axioms Erdos811.BipartiteSeqEmbed.expVal_sum_c4Count_le
#print axioms Erdos811.BipartiteLogDegeneracy.hasRainbow_bipartite_log_degeneracy
#print axioms Erdos811.BipartiteLogDegeneracy.hasBalancedRainbowPropertyAt_bipartite_log_degeneracy
#print axioms Erdos811.BipartiteLogDegeneracy.fc_hasRainbow_bipartite_log_degeneracy

-- v3.0 Wave 12: Constant-Slack Rainbow Cycles m_0(C_k) <= k + 3 & Exact Phase Transition (ConstantSlackCycles, 20)
#print axioms Erdos811.ConstantSlackCycles.avg_moments_le
#print axioms Erdos811.ConstantSlackCycles.avg_F1_le
#print axioms Erdos811.ConstantSlackCycles.avg_F2_le
#print axioms Erdos811.ConstantSlackCycles.avg_F_le_of_subset
#print axioms Erdos811.ConstantSlackCycles.mTr_S_mul_S_ge
#print axioms Erdos811.ConstantSlackCycles.exists_partition_tr_gt_half
#print axioms Erdos811.ConstantSlackCycles.walkProd_eq_openWalks
#print axioms Erdos811.ConstantSlackCycles.mTr_walkProd_eq_closedWalks
#print axioms Erdos811.ConstantSlackCycles.card_nonSimple_closedWalks_le
#print axioms Erdos811.ConstantSlackCycles.S_mat_eq_sum_ordTuples
#print axioms Erdos811.ConstantSlackCycles.card_rainbowEmbeddings_cycle_lb
#print axioms Erdos811.ConstantSlackCycles.prod_ub_lt_quarter_of_ge_4094
#print axioms Erdos811.ConstantSlackCycles.hasPositiveRainbowDensityAt_Ck_add_3_to_3k
#print axioms Erdos811.ConstantSlackCycles.hasRainbow_Ck_ge_add_3
#print axioms Erdos811.ConstantSlackCycles.hasBalancedRainbowPropertyAt_Ck_ge_add_3
#print axioms Erdos811.ConstantSlackCycles.fc_hasRainbow_Ck_ge_add_3
#print axioms Erdos811.ConstantSlackCycles.cycle_exact_positive_density_threshold
#print axioms Erdos811.ConstantSlackCycles.hasPositiveRainbowDensityAt_Ck_ge_3k
#print axioms Erdos811.ConstantSlackCycles.hasPositiveRainbowDensityAt_Ck_ge_add_3
#print axioms Erdos811.ConstantSlackCycles.cycle_exact_positive_density_threshold_all_m

-- v3.0 Wave 12: Regularity-Lemma-Free Universal Packing Law (UniversalPackingLaw, 20)
#print axioms Erdos811.UniversalPackingLaw.hasRainbow_disjointCopies_of_heavy_matching
#print axioms Erdos811.UniversalPackingLaw.exists_colorSubset_no_heavy_of_no_disjointCopies
#print axioms Erdos811.UniversalPackingLaw.card_hom_Kab_regular_ge
#print axioms Erdos811.UniversalPackingLaw.card_hom_evenCycle_regular_ge
#print axioms Erdos811.UniversalPackingLaw.card_labeledCliques_regular_ge
#print axioms Erdos811.UniversalPackingLaw.depMultipartite_density_ge
#print axioms Erdos811.UniversalPackingLaw.hasRainbow_r_bipartite_exact_asymptotic
#print axioms Erdos811.UniversalPackingLaw.hasBalancedRainbowPropertyAt_r_Kab
#print axioms Erdos811.UniversalPackingLaw.bipartite_packing_ratio_limit_one
#print axioms Erdos811.UniversalPackingLaw.hasBalancedRainbowPropertyAt_r_C2k
#print axioms Erdos811.UniversalPackingLaw.hasBalancedRainbowPropertyAt_r_Kk_additive_const
#print axioms Erdos811.UniversalPackingLaw.hasBalancedRainbowPropertyAt_r_K4_18r_add_50
#print axioms Erdos811.UniversalPackingLaw.hasBalancedRainbowPropertyAt_r_K5_40r_add_441
#print axioms Erdos811.UniversalPackingLaw.hasBalancedRainbowPropertyAt_r_general_chromatic
#print axioms Erdos811.UniversalPackingLaw.fc_hasRainbow_r_Kab
#print axioms Erdos811.UniversalPackingLaw.fc_hasRainbow_r_C2k
#print axioms Erdos811.UniversalPackingLaw.fc_hasRainbow_r_Kk_additive_const
#print axioms Erdos811.UniversalPackingLaw.fc_hasRainbow_r_K4_18r_add_50
#print axioms Erdos811.UniversalPackingLaw.fc_hasRainbow_r_K5_40r_add_441
#print axioms Erdos811.UniversalPackingLaw.fc_hasRainbow_r_general_chromatic

-- v3.0 Wave 12: Book Sharp Rigidity at m = 3r - 1 & AG(d, 3) Disproofs at m = 3r - 2 (BookSharpRigidity, 9)
#print axioms Erdos811.BookSharpRigidity.book_3r_minus_1_tutte_dichotomy
#print axioms Erdos811.BookSharpRigidity.hasRainbow_Book_3r_minus_1_t1
#print axioms Erdos811.BookSharpRigidity.fc_hasRainbow_Book_3r_minus_1_t1
#print axioms Erdos811.BookSharpRigidity.book_3r_minus_1_t2_r_mod_10
#print axioms Erdos811.BookSharpRigidity.hasRainbow_Book_3r_minus_1_t2
#print axioms Erdos811.BookSharpRigidity.fc_hasRainbow_Book_3r_minus_1_t2
#print axioms Erdos811.BookSharpRigidity.isTwoPercolating_graphBook
#print axioms Erdos811.BookSharpRigidity.hasRainbow_K2r_of_Book
#print axioms Erdos811.BookSharpRigidity.not_hasBalancedRainbowPropertyAt_Book_3r_minus_2_AGd3

-- v3.0 Wave 13: Repair-Edge Separation on Latin(Z_2^d, k) (RepairEdgeSeparation, 4)
#print axioms Erdos811.RepairEdgeSeparation.latinZ2d_hasRainbow_cycle_sub_two
#print axioms Erdos811.RepairEdgeSeparation.latinZ2d_cycle_zero_density_yet_exists
#print axioms Erdos811.RepairEdgeSeparation.latinZ2d_hasRainbow_domino
#print axioms Erdos811.RepairEdgeSeparation.latinZ2d_domino_m8_zero_density_yet_exists

-- v3.0 Wave 13: 2-for-1 Augmenting Packing Law — r K_4 & r C_k (AugmentingPackingLaw, 10)
#print axioms Erdos811.AugmentingPackingLaw.not_two_disjoint_completions_in_same_block
#print axioms Erdos811.AugmentingPackingLaw.sum_completions_le_of_no_two_heavy
#print axioms Erdos811.AugmentingPackingLaw.card_hom_diamond_regular_ge
#print axioms Erdos811.AugmentingPackingLaw.hasRainbow_r_K4_of_margin
#print axioms Erdos811.AugmentingPackingLaw.hasBalancedRainbowPropertyAt_r_K4_16r
#print axioms Erdos811.AugmentingPackingLaw.fc_hasRainbow_r_K4_16r
#print axioms Erdos811.AugmentingPackingLaw.hasBalancedRainbowPropertyAt_r_K4_asymptotic_15
#print axioms Erdos811.AugmentingPackingLaw.hasRainbow_r_Ck_linear
#print axioms Erdos811.AugmentingPackingLaw.hasBalancedRainbowPropertyAt_r_Ck_linear
#print axioms Erdos811.AugmentingPackingLaw.fc_hasRainbow_r_Ck_linear

-- v3.0 Wave 13: Extended 2-for-1 Augmenting Packing Laws — r K_5, r K_4^-, r B_3 (AugmentingPackingExt, 7)
#print axioms Erdos811.AugmentingPackingExt.card_hom_K5MinusEdge_regular_ge
#print axioms Erdos811.AugmentingPackingExt.hasBalancedRainbowPropertyAt_r_K5_39r
#print axioms Erdos811.AugmentingPackingExt.fc_hasRainbow_r_K5_39r
#print axioms Erdos811.AugmentingPackingExt.hasBalancedRainbowPropertyAt_r_K4Minus_8r
#print axioms Erdos811.AugmentingPackingExt.fc_hasRainbow_r_K4Minus_8r
#print axioms Erdos811.AugmentingPackingExt.hasBalancedRainbowPropertyAt_r_B3_13r
#print axioms Erdos811.AugmentingPackingExt.fc_hasRainbow_r_B3_13r

-- v3.0 Wave 14: Universal Critical-Vertex 2-for-1 Augmenting Packing Law (UniversalAugmentingPacking, 12)
#print axioms Erdos811.UniversalAugmentingPacking.card_hom_deleteEdge_ge
#print axioms Erdos811.UniversalAugmentingPacking.hasRainbow_r_critical_vertex_of_hom_lb
#print axioms Erdos811.UniversalAugmentingPacking.hasBalancedRainbowPropertyAt_r_Kk_augmenting
#print axioms Erdos811.UniversalAugmentingPacking.fc_hasRainbow_r_Kk_augmenting
#print axioms Erdos811.UniversalAugmentingPacking.hasBalancedRainbowPropertyAt_r_K4_13r
#print axioms Erdos811.UniversalAugmentingPacking.fc_hasRainbow_r_K4_13r
#print axioms Erdos811.UniversalAugmentingPacking.hasBalancedRainbowPropertyAt_r_K5_31r
#print axioms Erdos811.UniversalAugmentingPacking.fc_hasRainbow_r_K5_31r
#print axioms Erdos811.UniversalAugmentingPacking.hasBalancedRainbowPropertyAt_r_K6_61r
#print axioms Erdos811.UniversalAugmentingPacking.fc_hasRainbow_r_K6_61r
#print axioms Erdos811.UniversalAugmentingPacking.hasBalancedRainbowPropertyAt_r_critical_chromatic
#print axioms Erdos811.UniversalAugmentingPacking.fc_hasRainbow_r_critical_chromatic

-- v3.0 Wave 14: Universal Constant-Slack Subdivisions (ConstantSlackSubdivisions, 9)
#print axioms Erdos811.ConstantSlackSubdivisions.q_mul_ubF2_lt_eighth
#print axioms Erdos811.ConstantSlackSubdivisions.hasPositiveRainbowDensityAt_subdiv
#print axioms Erdos811.ConstantSlackSubdivisions.hasRainbow_subdiv_constant_slack
#print axioms Erdos811.ConstantSlackSubdivisions.hasBalancedRainbowPropertyAt_subdiv_constant_slack
#print axioms Erdos811.ConstantSlackSubdivisions.fc_hasRainbow_subdiv_constant_slack
#print axioms Erdos811.ConstantSlackSubdivisions.hasBalancedRainbowPropertyAt_theta_add_6
#print axioms Erdos811.ConstantSlackSubdivisions.fc_hasRainbow_theta_add_6
#print axioms Erdos811.ConstantSlackSubdivisions.hasBalancedRainbowPropertyAt_K4Subdiv_add_12
#print axioms Erdos811.ConstantSlackSubdivisions.fc_hasRainbow_K4Subdiv_add_12

-- v3.0 Wave 15: Sharp Rigidity Reinforcement (SharpRigidityReinforcement, 8)
#print axioms Erdos811.SharpRigidityReinforcement.hasRainbow_K24_m9_of_no_333_all_t
#print axioms Erdos811.SharpRigidityReinforcement.exists_triplePartition_of_no_K24_m9
#print axioms Erdos811.SharpRigidityReinforcement.fc_hasRainbow_K24_m9_of_no_333_all_t
#print axioms Erdos811.SharpRigidityReinforcement.exists_pair_monoCount_le_pred
#print axioms Erdos811.SharpRigidityReinforcement.book_3r_minus_1_low_mono_K1_triples
#print axioms Erdos811.SharpRigidityReinforcement.book_3r_minus_1_exists_K1_triples_pair
#print axioms Erdos811.SharpRigidityReinforcement.wcut_sum_triCount_single_inColor_le
#print axioms Erdos811.SharpRigidityReinforcement.wcut_uncond_defect_explosion_no_kill_two_inColors

-- v3.5 Wave 1: Multi-Round Augmenting-Exchange Packing Engine (IteratedAugmentingPacking, 12)
#print axioms Erdos811.IteratedAugmentingPacking.critical_vertex_iterated_packing_limit
#print axioms Erdos811.IteratedAugmentingPacking.fc_hasRainbow_r_critical_vertex_iterated
#print axioms Erdos811.IteratedAugmentingPacking.deg2_bipartitizable_packing_ratio_limit_one
#print axioms Erdos811.IteratedAugmentingPacking.fc_hasRainbow_r_deg2_bipartitizable_limit_one
#print axioms Erdos811.IteratedAugmentingPacking.cycle_packing_ratio_limit_one
#print axioms Erdos811.IteratedAugmentingPacking.fc_hasRainbow_r_Ck_ratio_limit_one
#print axioms Erdos811.IteratedAugmentingPacking.clique_packing_turan_slope_limit
#print axioms Erdos811.IteratedAugmentingPacking.fc_hasRainbow_r_Kk_turan_slope_limit
#print axioms Erdos811.IteratedAugmentingPacking.hasBalancedRainbowPropertyAt_r_K4Minus_5455r
#print axioms Erdos811.IteratedAugmentingPacking.fc_hasRainbow_r_K4Minus_5455r
#print axioms Erdos811.IteratedAugmentingPacking.hasBalancedRainbowPropertyAt_r_B3_875r
#print axioms Erdos811.IteratedAugmentingPacking.fc_hasRainbow_r_B3_875r

-- v3.5 Wave 2: Superlinear K_{2,b}-Deletion Iterated Book Packing (SuperlinearBookPacking, 10)
#print axioms Erdos811.SuperlinearBookPacking.book_superlinear_iterated_packing_master
#print axioms Erdos811.SuperlinearBookPacking.fc_hasRainbow_r_Bb_superlinear_master
#print axioms Erdos811.SuperlinearBookPacking.book_superlinear_log_saving_all_b
#print axioms Erdos811.SuperlinearBookPacking.fc_hasRainbow_r_Bb_log_saving_all_b
#print axioms Erdos811.SuperlinearBookPacking.hasBalancedRainbowPropertyAt_r_K4Minus_limit_16_3
#print axioms Erdos811.SuperlinearBookPacking.fc_hasRainbow_r_K4Minus_limit_16_3
#print axioms Erdos811.SuperlinearBookPacking.hasBalancedRainbowPropertyAt_r_B3_8334r
#print axioms Erdos811.SuperlinearBookPacking.fc_hasRainbow_r_B3_8334r
#print axioms Erdos811.SuperlinearBookPacking.hasBalancedRainbowPropertyAt_r_B4_11843r
#print axioms Erdos811.SuperlinearBookPacking.fc_hasRainbow_r_B4_11843r

-- v3.5 Wave 2: Almost-Bipartite Log-Saving Degeneracy Law (AlmostBipartiteLogDegeneracy, 8)
#print axioms Erdos811.AlmostBipartiteLogDegeneracy.hasRainbow_almostBipartite_core_degeneracy
#print axioms Erdos811.AlmostBipartiteLogDegeneracy.fc_hasRainbow_almostBipartite_core_degeneracy
#print axioms Erdos811.AlmostBipartiteLogDegeneracy.hasRainbow_dDegenerate_almostBipartite_log
#print axioms Erdos811.AlmostBipartiteLogDegeneracy.fc_hasRainbow_dDegenerate_almostBipartite_log
#print axioms Erdos811.AlmostBipartiteLogDegeneracy.hasRainbow_almostBipartite_unconditional_core
#print axioms Erdos811.AlmostBipartiteLogDegeneracy.fc_hasRainbow_almostBipartite_unconditional_core
#print axioms Erdos811.AlmostBipartiteLogDegeneracy.hasRainbow_kPartite_almostBipartite_log
#print axioms Erdos811.AlmostBipartiteLogDegeneracy.fc_hasRainbow_kPartite_almostBipartite_log

-- v3.5 Wave 3: Bowtie (m = 6) W_6 Barrier, 8-Bijection Rigidity & Unconditional L_1-Stability (BowtieW6BarrierAndRigidity, 20)
#print axioms Erdos811.BowtieW6BarrierAndRigidity.w6BlowupColoring
#print axioms Erdos811.BowtieW6BarrierAndRigidity.card_w6Repair_le
#print axioms Erdos811.BowtieW6BarrierAndRigidity.card_rainbowEmbeddings_w6Blowup_Bowtie_le
#print axioms Erdos811.BowtieW6BarrierAndRigidity.card_rainbowEmbeddings_w6Blowup_2K3_le
#print axioms Erdos811.BowtieW6BarrierAndRigidity.not_hasPositiveRainbowDensityAt_Bowtie_m6
#print axioms Erdos811.BowtieW6BarrierAndRigidity.not_hasPositiveRainbowDensity_Bowtie
#print axioms Erdos811.BowtieW6BarrierAndRigidity.not_hasPositiveRainbowDensityAt_2K3_m6
#print axioms Erdos811.BowtieW6BarrierAndRigidity.not_hasPositiveRainbowDensity_2K3
#print axioms Erdos811.BowtieW6BarrierAndRigidity.bowtie_zero_density_m6_m7_m8
#print axioms Erdos811.BowtieW6BarrierAndRigidity.twoK3_zero_density_m6_m7_m8
#print axioms Erdos811.BowtieW6BarrierAndRigidity.w6Blowup_hasRainbow_Bowtie
#print axioms Erdos811.BowtieW6BarrierAndRigidity.w6Blowup_hasRainbow_2K3
#print axioms Erdos811.BowtieW6BarrierAndRigidity.w6Compat_perm_eq_prof8
#print axioms Erdos811.BowtieW6BarrierAndRigidity.prof8_pairwise_incompat
#print axioms Erdos811.BowtieW6BarrierAndRigidity.prof8_ext_cols_V
#print axioms Erdos811.BowtieW6BarrierAndRigidity.prof8_ext_cols_A
#print axioms Erdos811.BowtieW6BarrierAndRigidity.prof8_explosive_template
#print axioms Erdos811.BowtieW6BarrierAndRigidity.bowtie_w6_exists_explosive_edge
#print axioms Erdos811.BowtieW6BarrierAndRigidity.hasRainbow_Bowtie_of_near_W6
#print axioms Erdos811.BowtieW6BarrierAndRigidity.fc_hasRainbow_Bowtie_of_near_W6

-- v3.5 Wave 3: Pure-Kernel Furedi (1981) & Unconditional K_{a,b} Master Theorem (FurediHypergraphMatching, 22)
#print axioms Erdos811.FurediHypergraphMatching.IsFracMatching
#print axioms Erdos811.FurediHypergraphMatching.IsMatching
#print axioms Erdos811.FurediHypergraphMatching.exists_basic_fracMatching
#print axioms Erdos811.FurediHypergraphMatching.furedi_exists_low_neighborhood_edge
#print axioms Erdos811.FurediHypergraphMatching.furedi_uniform_fracMatching_le
#print axioms Erdos811.FurediHypergraphMatching.furedi_multiHypergraph_le
#print axioms Erdos811.FurediHypergraphMatching.fanoLines
#print axioms Erdos811.FurediHypergraphMatching.fano_furedi_sharp
#print axioms Erdos811.FurediHypergraphMatching.hasRainbow_Kab_furedi_unconditional
#print axioms Erdos811.FurediHypergraphMatching.hasRainbow_Kab_furedi_sharp_ge3
#print axioms Erdos811.FurediHypergraphMatching.fc_hasRainbow_Kab_furedi_unconditional
#print axioms Erdos811.FurediHypergraphMatching.fc_hasRainbow_Kab_furedi_sharp_ge3
#print axioms Erdos811.FurediHypergraphMatching.hasRainbow_K2r_3r_minus_1_all_t
#print axioms Erdos811.FurediHypergraphMatching.hasRainbow_K3r_7r_minus_4
#print axioms Erdos811.FurediHypergraphMatching.fc_hasRainbow_K3r_7r_minus_4
#print axioms Erdos811.FurediHypergraphMatching.hasRainbow_K33_ge17
#print axioms Erdos811.FurediHypergraphMatching.hasRainbow_K34_ge24
#print axioms Erdos811.FurediHypergraphMatching.fc_hasRainbow_K34_ge24
#print axioms Erdos811.FurediHypergraphMatching.hasRainbow_K4r_13r_minus_7
#print axioms Erdos811.FurediHypergraphMatching.hasRainbow_K44_ge45
#print axioms Erdos811.FurediHypergraphMatching.hasRainbow_K5r_21r_minus_11
#print axioms Erdos811.FurediHypergraphMatching.hasRainbow_K55_ge94

-- v3.5 Wave 3: Bowtie (m = 6) Wave 3 4-Block Flag Algebra PSD Pure-Kernel Tier A (54 Shards, 8)
#print axioms Erdos811.BowtieM0K4FreeTierA.hasRainbow_Bowtie_of_M0_K4free
#print axioms Erdos811.BowtieM0K4FreeTierA.hasRainbow_K4_of_BowtieFree_M0
#print axioms Erdos811.BowtieM0K4FreeTierA.fc_hasRainbow_Bowtie_of_M0_K4free
#print axioms Erdos811.BowtieW33Ge1425TierA.bowtie_w33_gt_14_25
#print axioms Erdos811.BowtieW33Ge1425TierA.bowtie_w33_ge_14_25
#print axioms Erdos811.BowtieW33Ge1425TierA.fc_bowtie_w33_ge_14_25
#print axioms Erdos811.BowtieK4FreeM1600TierA.bowtie_k4free_monoTri_gt_1_600
#print axioms Erdos811.BowtieK4FreeM1600TierA.fc_bowtie_k4free_monoTri_gt_1_600

-- v3.5 Wave 4: K_{2,4} (m = 9) Polygon(F_3^2) Rigidity, Links C & D, All-Type-T Refutations & L_1-Stability (K24m9PolygonRigidity, 28)
#print axioms Erdos811.K24m9PolygonRigidity.hasRainbow_K24_of_four_cherries
#print axioms Erdos811.K24m9PolygonRigidity.card_rainbowEmbeddings_polygonF32_K24_le
#print axioms Erdos811.K24m9PolygonRigidity.not_hasPositiveRainbowDensityAt_K24_m9
#print axioms Erdos811.K24m9PolygonRigidity.polygonF32_hasRainbow_K24
#print axioms Erdos811.K24m9PolygonRigidity.linkC_symm_333_latin_unique
#print axioms Erdos811.K24m9PolygonRigidity.linkC_all_assoc_ord3
#print axioms Erdos811.K24m9PolygonRigidity.linkD_affine_rigidity_single
#print axioms Erdos811.K24m9PolygonRigidity.linkD_affine_rigidity_multi
#print axioms Erdos811.K24m9PolygonRigidity.linkD_no_plus_one_extension
#print axioms Erdos811.K24m9PolygonRigidity.hasTripleBlockPartition_iff_tripleTwin
#print axioms Erdos811.K24m9PolygonRigidity.tripleTwin_trans
#print axioms Erdos811.K24m9PolygonRigidity.tripleTwin_class_mono
#print axioms Erdos811.K24m9PolygonRigidity.tripleTwin_class_card_le_3t
#print axioms Erdos811.K24m9PolygonRigidity.all_typeT_class_card_lt_3t
#print axioms Erdos811.K24m9PolygonRigidity.not_hasRainbow_K24_of_all_typeT
#print axioms Erdos811.K24m9PolygonRigidity.no_all_typeT_twin_or_zero_mono_all_t
#print axioms Erdos811.K24m9PolygonRigidity.fc_no_all_typeT_twin_or_zero_mono_all_t
#print axioms Erdos811.K24m9PolygonRigidity.f32_four_lines_cover_iff_concurrent
#print axioms Erdos811.K24m9PolygonRigidity.no_vertex_all_F32_line_typeT_all_t
#print axioms Erdos811.K24m9PolygonRigidity.no_all_typeT_F32_lines_all_t
#print axioms Erdos811.K24m9PolygonRigidity.fc_no_all_typeT_F32_lines_all_t
#print axioms Erdos811.K24m9PolygonRigidity.exists_three_cross_coset_parts
#print axioms Erdos811.K24m9PolygonRigidity.exists_four_lambda2_parts
#print axioms Erdos811.K24m9PolygonRigidity.exists_cross_coset_part
#print axioms Erdos811.K24m9PolygonRigidity.hasRainbow_K24_m9_of_near_PolygonF32
#print axioms Erdos811.K24m9PolygonRigidity.fc_hasRainbow_K24_m9_of_near_PolygonF32
#print axioms Erdos811.K24m9PolygonRigidity.non_typeT_mono_eq_pred_K5_K3
#print axioms Erdos811.K24m9PolygonRigidity.t2_color_class_not_all_triangles

-- v3.5 Wave 5: 2-Edge-Deletion Iterated Augmenting-Exchange Clique Packing (MultiEdgeAugmentingPacking, 18)
#print axioms Erdos811.MultiEdgeAugmentingPacking.konig_bipartite_nu_le_one
#print axioms Erdos811.MultiEdgeAugmentingPacking.exists_maximal_disjoint_pairs
#print axioms Erdos811.MultiEdgeAugmentingPacking.card_hom_K4_del2_regular_ge
#print axioms Erdos811.MultiEdgeAugmentingPacking.card_rainCompletions2_K4_le
#print axioms Erdos811.MultiEdgeAugmentingPacking.card_hom_Kk_del2_regular_ge
#print axioms Erdos811.MultiEdgeAugmentingPacking.card_rainCompletions2_Kk_le
#print axioms Erdos811.MultiEdgeAugmentingPacking.two_edge_iterated_packing_K4
#print axioms Erdos811.MultiEdgeAugmentingPacking.two_edge_iterated_packing_Kk
#print axioms Erdos811.MultiEdgeAugmentingPacking.hasBalancedRainbowPropertyAt_r_K4_61_6
#print axioms Erdos811.MultiEdgeAugmentingPacking.fc_hasRainbow_r_K4_61_6
#print axioms Erdos811.MultiEdgeAugmentingPacking.hasBalancedRainbowPropertyAt_r_K5_127_5
#print axioms Erdos811.MultiEdgeAugmentingPacking.fc_hasRainbow_r_K5_127_5
#print axioms Erdos811.MultiEdgeAugmentingPacking.hasBalancedRainbowPropertyAt_r_K6_160_3
#print axioms Erdos811.MultiEdgeAugmentingPacking.fc_hasRainbow_r_K6_160_3
#print axioms Erdos811.MultiEdgeAugmentingPacking.hasBalancedRainbowPropertyAt_r_Kk_uniform_break
#print axioms Erdos811.MultiEdgeAugmentingPacking.fc_hasRainbow_r_Kk_uniform_break
#print axioms Erdos811.MultiEdgeAugmentingPacking.clique_packing_turan_minus_2_limit
#print axioms Erdos811.MultiEdgeAugmentingPacking.fc_hasRainbow_r_Kk_turan_minus_2_limit

-- v3.5 Wave 6: Universal MAD Lower Bound & Non-Overlapping m0 < m0+ Separations (UniversalMadLowerBound, 35)
#print axioms Erdos811.UniversalMadLowerBound.hasRainbow_of_subgraphEmb
#print axioms Erdos811.UniversalMadLowerBound.hasRainbow_of_le
#print axioms Erdos811.UniversalMadLowerBound.hasBalancedRainbowPropertyAt_of_subgraphEmb
#print axioms Erdos811.UniversalMadLowerBound.hasBalancedRainbowPropertyAt_of_le
#print axioms Erdos811.UniversalMadLowerBound.card_edgeFinset_le_of_subgraphEmb
#print axioms Erdos811.UniversalMadLowerBound.card_rainbowEmbeddings_le_of_subgraphEmb
#print axioms Erdos811.UniversalMadLowerBound.hasPositiveRainbowDensityAt_of_subgraphEmb
#print axioms Erdos811.UniversalMadLowerBound.hasPositiveRainbowDensityAt_of_le
#print axioms Erdos811.UniversalMadLowerBound.fc_hasRainbow_of_subgraphEmb
#print axioms Erdos811.UniversalMadLowerBound.not_hasBalancedRainbowPropertyAt_universal_mad_lb
#print axioms Erdos811.UniversalMadLowerBound.not_propAt_of_universal_mad_lb
#print axioms Erdos811.UniversalMadLowerBound.not_hasBalancedRainbowPropertyAt_of_induced_subset_mad
#print axioms Erdos811.UniversalMadLowerBound.not_hasBalancedRainbowProperty_of_dense_subgraph
#print axioms Erdos811.UniversalMadLowerBound.fc_not_hasRainbowProperty_of_dense_subgraph
#print axioms Erdos811.UniversalMadLowerBound.not_hasBalancedRainbowPropertyAt_clique_plus_path
#print axioms Erdos811.UniversalMadLowerBound.fc_not_hasRainbowProperty_clique_plus_path
#print axioms Erdos811.UniversalMadLowerBound.not_hasBalancedRainbowPropertyAt_biclique_plus_path
#print axioms Erdos811.UniversalMadLowerBound.fc_not_hasRainbowProperty_biclique_plus_path
#print axioms Erdos811.UniversalMadLowerBound.not_hasBalancedRainbowPropertyAt_clique_disj_rK3
#print axioms Erdos811.UniversalMadLowerBound.fc_not_hasRainbowProperty_clique_disj_rK3
#print axioms Erdos811.UniversalMadLowerBound.not_hasPositiveRainbowDensityAt_of_contains_Bowtie_m678
#print axioms Erdos811.UniversalMadLowerBound.not_hasPositiveRainbowDensityAt_of_contains_2K3_m678
#print axioms Erdos811.UniversalMadLowerBound.not_hasPositiveRainbowDensityAt_of_contains_Domino_m8
#print axioms Erdos811.UniversalMadLowerBound.not_hasPositiveRainbowDensityAt_of_contains_K24_m9
#print axioms Erdos811.UniversalMadLowerBound.strict_m0_lt_m0plus_of_core_Bowtie
#print axioms Erdos811.UniversalMadLowerBound.strict_m0_lt_m0plus_of_core_2K3
#print axioms Erdos811.UniversalMadLowerBound.strict_zero_slack_of_core_Bowtie_e8
#print axioms Erdos811.UniversalMadLowerBound.strict_zero_slack_of_core_2K3_e8
#print axioms Erdos811.UniversalMadLowerBound.bowtiePlusTwoPendants_strict_zero_slack
#print axioms Erdos811.UniversalMadLowerBound.bowtiePlusP3_strict_zero_slack
#print axioms Erdos811.UniversalMadLowerBound.twoK3PlusTwoPendants_strict_zero_slack
#print axioms Erdos811.UniversalMadLowerBound.bowtie_centerLeaf_strict_m0_lt_m0plus
#print axioms Erdos811.UniversalMadLowerBound.bowtie_wingLeaf_strict_m0_lt_m0plus
#print axioms Erdos811.UniversalMadLowerBound.twoK3_leaf_strict_m0_lt_m0plus
#print axioms Erdos811.UniversalMadLowerBound.bowtiePlusTwoPendantsIsolated_strict_zero_slack

-- v3.5 Wave 6: Complete Book B_r (m = 3r - 1, t = 2) Closure for All r >= 2 (BookSharpRigidityT2Complete, 10)
#print axioms Erdos811.BookSharpRigidityT2Complete.t2_mono_eq_one
#print axioms Erdos811.BookSharpRigidityT2Complete.t2_color_triangle_free
#print axioms Erdos811.BookSharpRigidityT2Complete.t2_Gcol_cc_card_five
#print axioms Erdos811.BookSharpRigidityT2Complete.hasRainbow_Book_3r_minus_1_t2_all_r
#print axioms Erdos811.BookSharpRigidityT2Complete.hasRainbow_Book_3r_minus_1_t1_or_t2
#print axioms Erdos811.BookSharpRigidityT2Complete.hasRainbow_Book_B11_m32_t2
#print axioms Erdos811.BookSharpRigidityT2Complete.hasRainbow_Book_B21_m62_t2
#print axioms Erdos811.BookSharpRigidityT2Complete.hasRainbow_Book_B31_m92_t2
#print axioms Erdos811.BookSharpRigidityT2Complete.fc_hasRainbow_Book_3r_minus_1_t2_all_r
#print axioms Erdos811.BookSharpRigidityT2Complete.fc_hasRainbow_Book_3r_minus_1_t1_or_t2

-- v3.5 Wave 6: Domino (m = 8) Latin(Z_2^3) Unconditional L_1-Stability (DominoM8LatinStability, 4)
#print axioms Erdos811.DominoM8LatinStability.domino_nonAffine_cherry_template
#print axioms Erdos811.DominoM8LatinStability.hasRainbow_Domino_m8_of_near_LatinZ23
#print axioms Erdos811.DominoM8LatinStability.fc_hasRainbow_Domino_m8_of_near_LatinZ23
#print axioms Erdos811.DominoM8LatinStability.domino_m8_barrier_repair_stability_package

-- v3.5 Wave 7: Non-Uniform Constant-Slack Subdivisions, +3s 2-Regular Graphs & 2-Core Positive-Density Peeling (NonUniformSubdivisionsAnd2Regular, 59)
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.mFrob2_projPi_mMul_ds_le
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.sliceOff_add_le
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.sliceOff_mono_step
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.card_permSlice
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.disjoint_permSlice
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.permSlice_avg_eq
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.walkProd_catTuple
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.catTuple_inj_of_disjoint
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.catTuple_mem_union
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.catTuple_pair_inj
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.S_mat_mul_S_mat_eq_sum
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.intTot_add_q
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.intOff_add_le
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.intOff_mono_step
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.intOff_unique_block
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.subdivNonUnifVertex_zero
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.subdivNonUnifVertex_last
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.subdivNonUnifVertex_internal_val
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.subdivNonUnifVertex_internal_inj
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.subdivNonUnifVertex_step_ne
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.graphSubdivNonUnif_edgeFinset_card
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.graphSubdivNonUnif_backDeg_le_two
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.graphSubdivNonUnif_connected_of_base
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.q_mul_ubF2_nonunif_lt_eighth
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.card_rainbowEmbeddings_subdivNonUnif_lb
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.hasPositiveRainbowDensityAt_subdivNonUnif
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.hasRainbow_subdivNonUnif_constant_slack
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.hasBalancedRainbowPropertyAt_subdivNonUnif_constant_slack
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.fc_hasRainbow_subdivNonUnif_constant_slack
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.hasBalancedRainbowPropertyAt_theta_nonunif_add_6
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.fc_hasRainbow_theta_nonunif_add_6
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.hasBalancedRainbowPropertyAt_K4Subdiv_nonunif_add_12
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.fc_hasRainbow_K4Subdiv_nonunif_add_12
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.k5Ep_loopless
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.k5Ep_connected
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.hasBalancedRainbowPropertyAt_K5Subdiv_nonunif_add_20
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.fc_hasRainbow_K5Subdiv_nonunif_add_20
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.cycleOff_unique_block
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.graphDisjointCycles_degree_eq_two
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.graphDisjointCycles_edgeFinset_card
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.graphDisjointCycles_backDeg_le_two
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.s_sq_mul_ubF2_ubF1_lt_quarter
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.card_rainbowEmbeddings_disjointCycles_lb
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.hasPositiveRainbowDensityAt_disjointCycles_add_3s
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.hasRainbow_disjointCycles_add_3s
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.hasBalancedRainbowPropertyAt_disjointCycles_add_3s
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.fc_hasRainbow_disjointCycles_add_3s
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.disjointCycles_positive_density_window
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.hasBalancedRainbowPropertyAt_twoCycles_add_6
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.fc_hasRainbow_twoCycles_add_6
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.twoCycles_equal_positive_density_window
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.hasBalancedRainbowPropertyAt_of_peelsFrom
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.fc_hasRainbow_of_peelsFrom
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.hasPositiveRainbowDensityAt_of_peelsFrom
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.hasBalancedRainbowProperty_of_core_subdivNonUnif
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.fc_hasRainbow_of_core_subdivNonUnif
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.hasBalancedRainbowProperty_of_core_disjointCycles
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.fc_hasRainbow_of_core_disjointCycles
#print axioms Erdos811.NonUniformSubdivisionsAnd2Regular.hasPositiveRainbowDensity_of_core_cycle_ge_3_spare
