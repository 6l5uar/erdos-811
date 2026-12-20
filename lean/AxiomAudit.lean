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
