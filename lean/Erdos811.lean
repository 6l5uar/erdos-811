import Erdos811.Core
import Erdos811.Elementary
import Erdos811.K23Uniform
import Erdos811.FlagBridge
import Erdos811.FastKernel
import Erdos811.Orbits5
import Erdos811.Orbits6
import Erdos811.Orbits7
import Erdos811.Orbits8
import Erdos811.CertK4Minus5
import Erdos811.CertC5m5
import Erdos811.CertC5m67
import Erdos811.CertHouse678
import Erdos811.Negative
import Erdos811.TwoK3Bowtie
import Erdos811.CkUniform
import Erdos811.C6m9Plus
import Erdos811.C7m10
import Erdos811.K5MinusP4Mono
import Erdos811.K23m6
import Erdos811.SlackTheorems
import Erdos811.SlackEndToEnd
import Erdos811.CollisionNegative
import Erdos811.TheoryOf811
import Erdos811.TheoryOf811Extensions
import Erdos811.DegeneracyTransition
import Erdos811.LinearDegeneracy
import Erdos811.PolygonExtensions
import Erdos811.BowtieStability
import Erdos811.BowtieWave3
import Erdos811.BowtieOneVertexRigidity
import Erdos811.K5bAllIntegers
import Erdos811.ProjectiveBipartite
import Erdos811.PolygonCC
import Erdos811.PolygonWave6b
import Erdos811.CantelliWave78
import Erdos811.CantelliCyclicWave78
import Erdos811.PolygonWave8
import Erdos811.AbelPotential
import Erdos811.TreeQuotientUniversal
import Erdos811.TreeQuotientLaw
import Erdos811.UniversalLawsTierA
import Erdos811.K4Ge9
import Erdos811.K5MinusP4Ge8
import Erdos811.BookB3Ge8
import Erdos811.ZeroDensityBarriers
import Erdos811.PolygonAbelianBarriers
import Erdos811.K2rSharp3rMinus2
import Erdos811.ConsumptionSubtractedAbel
import Erdos811.CliqueThreeQuarters
import Erdos811.ShearerIndep
import Erdos811.KabMatchingLaw
import Erdos811.VerstraeteWilson4Uniform
import Erdos811.CliqueMatchingLaw
import Erdos811.CycleSpectralBarriers
import Erdos811.CyclomaticDegeneracy
import Erdos811.SlackOneZeroDensityBarriers
import Erdos811.GeneralOddAbelianBarriers
import Erdos811.JansonInequality
import Erdos811.CycleJansonLaw
import Erdos811.K24m9Rigidity
import Erdos811.CycleJansonExtensions
import Erdos811.MultipartiteMatchingLaw
import Erdos811.SlackTwoZeroDensityBarriers
import Erdos811.Flag6V3PsdCore
import Erdos811.FiniteConcentration
import Erdos811.HaxellTransversal
import Erdos811.NibbleProb
import Erdos811.NibbleMoments
import Erdos811.BipartiteSeqEmbed
import Erdos811.LocallySparseNibble
import Erdos811.BipartiteLogDegeneracy
import Erdos811.ConstantSlackCycles
import Erdos811.UniversalPackingLaw
import Erdos811.BookSharpRigidity
import Erdos811.RepairEdgeSeparation
import Erdos811.AugmentingPackingLaw
import Erdos811.AugmentingPackingExt
import Erdos811.UniversalAugmentingPacking
import Erdos811.ConstantSlackSubdivisions
import Erdos811.SharpRigidityReinforcement
import Erdos811.IteratedAugmentingPacking
import Erdos811.SuperlinearBookPacking
import Erdos811.AlmostBipartiteSeqEmbed
import Erdos811.AlmostBipartiteLogDegeneracy
import Erdos811.BowtieW6BarrierAndRigidity
import Erdos811.FurediHypergraphMatching
import Erdos811.BowtieM0K4FreeTierA
import Erdos811.BowtieW33Ge1425TierA
import Erdos811.BowtieK4FreeM1600TierA
import Erdos811.K24m9PolygonRigidity
import Erdos811.MultiEdgeAugmentingPacking
import Erdos811.UniversalMadLowerBound
import Erdos811.BookSharpRigidityT2Complete
import Erdos811.DominoM8LatinStability
import Erdos811.NonUniformSubdivisionsAnd2Regular

/-!
# Erdős Problem #811 — Master Pure-Kernel Formalization

Unified pure-kernel Lean 4.33.1 theorems (0 `sorry`, 0 `native_decide`, 0 custom `axiom`):

1. **Unified Core Existence Across All Color Counts $m \ge e(C)$**:
   - `hasRainbow_K3` ($m \ge 3, t \ge 1$)
   - `hasRainbow_C4_all` ($m \ge 4, t \ge 1$, $(m, t) \neq (4, 2)$; sharp exception `ag23_no_C4` on $K_9$)
   - `hasRainbow_K4Minus_all` ($m \ge 5, t \ge 1$, **zero exceptions!**)
   - `hasRainbow_C5_all` ($m \ge 5$, with `t0_C5 5 = 375`, `t0_C5 6 = 31`, `t0_C5 7 = 2` [SHARP vs `f2_3_no_C5`], `t0_C5 m = 1` for $m \ge 8$)
   - `hasRainbow_House_all` ($m \ge 6$, with `t0_House 6 = 366`, `t0_House 7 = 2` [SHARP vs `f2_3_no_House`], `t0_House m = 1` for $m \ge 8$)
   - `hasRainbow_K23_all` ($m \ge 6$, with `t0_K23 6 = 1048` via `hasRainbow_K23_m6` / `hasRainbow_K23_m6_n` [$n_0 = 6288$] and `t0_K23 m = 1` for $m \ge 7$ via `hasRainbow_K23_ge7`, **zero exceptions for $m \ge 7$!**)
   - `hasRainbow_Bowtie_ge8` ($m \ge 8, t \ge 1$, **zero exceptions!** via vertex-rainbow out-neighbor Goodman bound)
   - `hasRainbow_2K3_ge8` ($m \ge 8, t \ge t_0^{2K_3}(m)$ with $t_0^{2K_3}(8)=28, 9\mapsto 9, 10\mapsto 7, 11\dots 14\mapsto 6, \ge 15\mapsto 5$)
   - `hasRainbow_C6_ge9` ($m \ge 9, t \ge \mathrm{t0\_C6\_ge9}(m)$ with $9\mapsto 42, 10\mapsto 26, 11\mapsto 22, 12\mapsto 21, 13\dots 17\mapsto 20, m\ge 18\mapsto m+3$)
   - `hasRainbow_C7_m10` ($m = 10, t \ge 1266$ [$n_0 = 12661$] via exact vertex-cover + DPLL refutation)
   - `hasRainbow_C7_m11` ($m = 11, t \ge 77$, sharpened from $m \ge 12$ via 2-set saving)
   - `k5MinusP4_monoTri_lb`, `k5MinusP4_monoTri_lb_n` ($m = 7, t \ge 1418$ [$n_0 = 9924$], $M(G) > 1/2500$ monochromatic triangle lower bound for rainbow-$(K_5 - (P_3 \sqcup K_2))$-free colorings)
   - `hasRainbow_Ck_ge_2k_sub_2` (ALL cycles $C_k, k \ge 6, m \ge 2k - 2, t \ge 2(k - 4)m + (k - 4)(k - 3)/2$)
   - `hasRainbow_Ck_ge_2k_sub_3` (ALL cycles $C_k, k \ge 7, m \ge 2k - 3, t \ge 3(k - 4)m + (k - 4)(k - 3)$ via Johnson $t_*$-packing)
   - `hasRainbow_Ck_ge_2k_sub_4` (ALL cycles $C_k, k \ge 14, m \ge 2k - 4, t \ge 4(k - 4)m + (k - 4)(k - 3)$ via Johnson + Hamming-ball)
   - `hasRainbow_Ck_ge_2k_sub_4_ge11` (ALL cycles $C_k, k \ge 11, m \ge 2k - 4, t \ge 8(k - 4)m + 2(k - 4)(k - 3)$ via Star-Ball packing)
   - `hasRainbow_Ck_ge_2k_sub_5` (ALL cycles $C_k, k \ge 25, m \ge 2k - 5, t \ge 4(k - 4)m + (k - 4)(k - 3)$ via Johnson-Ball)

2. **Exact `HasBalancedRainbowProperty` for Core Graphs and Infinite 2-Core Families**:
   - `hasBalancedRainbowProperty_K3`, `_C4`, `_K4Minus`, `_C5`, `_House`, `_K23`
   - `hasBalancedRainbowProperty_of_isForest` (2-core $\emptyset$)
   - `hasBalancedRainbowProperty_of_core_K3`, `_C4`, `_K4Minus`, `_C5`, `_House`, `_K23`, `_K23_ge7`, `_Bowtie_ge8`, `_2K3_ge8`, `_C6_ge9`, `_C7_m10`, `_C7_m11`, `_Ck_ge_2k_sub_2`, `_Ck_ge_2k_sub_3`, `_Ck_ge_2k_sub_4`, `_Ck_ge_2k_sub_4_ge11`, `_Ck_ge_2k_sub_5`

3. **Negative Theorems, Obstructions, and Explicit Constructions** (re-exported from `Erdos811.Negative`,
   `Erdos811.Elementary`, and `Erdos811.TwoK3Bowtie`):
   - `noRainbow_lexProd_of_twoPercolating`, `not_hasBalancedRainbowProperty_of_base`, `isTwoPercolating_Kaaa`
   - `cyclic_edge_stabilizer_trivial`, `cyclic_criterion_K11_r3`, `cyclic_criterion_K777_r4`, `cyclic_criterion_K888_r3`
   - `eulerian_parity_cut_obstruction`, `hasRainbow_Bowtie_lexSquare_of_not_complementFree`
   - `no_lex_amplification_K23`, `ag23_no_C4`, `f2_3_no_C5`, `f2_3_no_House`, `ag25_no_K23`, `w12_*`, `w6_*`
   - `f2_3_lexPow_no_2K3`, `f2_3_lexPow_no_Bowtie`, and 7 negative core+edge theorems ($2K_3$/$\mathrm{Bowtie}$/$K_1+P_4$)

4. **General Structural Theory (`v2.0`, 6 pure-kernel modules, 87 additional audited theorems)**:
   - `Erdos811.SlackTheorems` (`Erdos811.Slack`): `B_α` pruning, $K_4$ ($m \ge 12$), union bound, vertex peeling, Reverse-Markov Long-Ear (`hasRainbow_2regular_linear_t0`, `hasRainbow_of_longEarDecomp` for $m \ge 2e - 2, t \ge \max(1, 2e-4)$), Sparse-$C_0$ $r K_{2,q}$, mixed-cherry cascade, CE-LLL arithmetic
   - `Erdos811.SlackEndToEnd` (`Erdos811.EndToEnd`): hypothesis-free Tutte–Berge (`SimpleGraph.tutte` + Berge universal vertices) for $K_{2,r}$, $B_r$, $r K_{2,q}$; finite-`Finset` asymmetric LLL (`hasRainbow_of_lll`, `hasRainbow_clique_lll`); Google DeepMind `FormalConjectures` `811.lean` equivalence bridge
   - `Erdos811.CollisionNegative`: odd-$D_N$ free action, Bonferroni pair/triple collision bounds, disproof of $K_{6,6,6}$ ($N=649$), and $K_{10}$ ($N=271$) sharpening
   - `Erdos811.TheoryOf811`: Sharp Dirac 2-percolation ($\delta > v/2$), $\mathbb{F}_2^{2j+1}$ triangle-decomp projective holes, $K_{a,b}$ quotient amplification, universal Dirac $v \ge 34$ disproof, and $K_{a,a}$ ($a \ge 12$) disproof
   - `Erdos811.TheoryOf811Extensions` (`Erdos811.TheoryOf811Ext`): $\mathbb{F}_2^d$ Eulerian 2-percolating $e(C) \in \{2^d-2, 2^d-3\}$ projective holes & $K_5 \sqcup r' K_3$ family, 5-line zero-exception $K_{a,b}$ upper bound, $K_{6,b}$ ($b \ge 80$) disproof, and Dirac boundary $\delta \ge v/2$ quotient classification + $v \ge 38$ (non-prism) / $v \ge 106$ (exception-free, prisms $a \ge 53$) disproof
   - `Erdos811.DegeneracyTransition`: Degeneracy phase transition across $d \in \{2, 3, 4, 5\}$ — $\mathbb{F}_p^2$ $K_{2,(p^2-1)/4}$ ($K_{2,6}$ planar, treewidth 2, $m=12$), $\mathbb{F}_2^{2j}$ $K_{3,5}$ ($m=15$), $\mathbb{F}_3^{2j}$ $K_{4,10}$ ($m=40$), Polygon 1-factorization $K_{5,b}$ (all odd $b \ge 67$), and sharpened $K_{a,a}$ for all $a \ge 11$ ($K_{11,11}$ at $r=3, N=364$)

5. **Post-`v2.0` Breakthroughs (`v2.5-dev`, 30 logical modules / 112 pure-kernel files, 273 additional audited theorems)**:
   - `Erdos811.LinearDegeneracy`: Potential-averaging `Δ`-free linear degeneracy $O(d e)$ (`1000 * m ≥ 3733 * d * e`), planar `d ≤ 5` (`100 * m ≥ 1649 * e`), `d ≤ 4` (`100 * m ≥ 1275 * e`), `d ≤ 3` (`m ≥ 9 * e`), `d ≤ 2` (`1000 * m ≥ 5237 * e`), cliques `K_k` (`2 * m ≥ 3 * k^3`), Weighted-3-Graph subset reduction, end-to-end linear `r K_3` (`m ≥ 4 * r + 8`, `t ≥ 9 * r * m + 18 * r`), and direct `FormalConjectures` `TopEdgeLabeling` bridges
   - `Erdos811.PolygonExtensions`: General tripartite 2-bootstrap percolation (`isTwoPercolating_graphTripartite`), `K_{10}` base order halved (`N = 136`), tripartite disproofs (`K_{4,7,7}`, `K_{5,6,7}`), infinite odd bipartite families (`K_{7,b}` for odd `b ≥ 23`, `K_{9,b}` for odd `b ≥ 15`, `K_{11,b}` for odd `b ≥ 11`), and `FormalConjectures` bridges
   - `Erdos811.BowtieStability`: Quantitative `W_cut(3,3)` stability for `Bowtie` (`m = 6`, all `t ≥ 1`, density `≥ 19/28819 > 3/5000`), zero-exception `hasRainbow_Bowtie_of_no_W33`, and `FormalConjectures` bridge
   - `Erdos811.BowtieWave3`: `rain`-only Wave 3b Bowtie (`m = 6`) theorems — zero-exception `W_cut(3,3) ≥ 3/20` (`t ≥ 1`, 250× stronger than Wave 2), `hasRainbow_Bowtie_of_W33_M0` (`t ≥ 377, n ≥ 2,263`), and `FormalConjectures` bridges
   - `Erdos811.BowtieOneVertexRigidity`: Wave 15 & Wave 19 Bowtie (`m = 6`) zero-exception (`t ≥ 1`) 1-vertex rigidity (13 audited theorems) — pure-kernel 1-vertex Mantel theorem (`mantel_O_le`), complement-free palette lemma (`palette_complement_free`), unconditional eliminations of `F11, F08, F06` (`86/1,024` families), `M = 0` eliminations of `F00, F07, F12` (`F07, F12` via 3-line Mantel), `S_6`-recoloring master theorem `no_vertex_in_6_killed_classes_of_M0` (`6/13` classes = `332/1,024` families), and `W_cut(3,3)` `6/9 → 3/9` rigidity (`wcut_sum_triCount_pair_eq`, `wcut_card_pos_inOut_ge_3`, `wcut_M0_sum_O_color_ge`, `wcut_M0_card_pos_inOut_ge_6`)
   - `Erdos811.K5bAllIntegers`: Self-contained `K_{5,b}` all-integers core (27 audited theorems, zero external citations, zero Stirling) — exact binomial bounds, 5-line Schur-concavity & `s_1 = 9` Robin-Hood profile maximization, Boolean upset/downset & clique-cover occupancy integral bounds (`(1 + λ)^{2|V_bad|} ≤ (1 + λ)^{640}`), `G_A` clique-cover & `|V_bad| ≤ 320`, Collatz–Wielandt transfer-matrix bounds, pure-rational `exp` upper bound, and `decide +kernel` high-degree `r = 3` (`d ∈ [20, 35]`) & `r = 2` (`d ∈ [22, 35]`) conflict-graph steps
   - `Erdos811.ProjectiveBipartite`: Unified projective bipartite theorems (21 audited theorems) — coordinate-free `F_q^D / H` projection-fiber master `K_{2,b}` theorem (positive-density infinite family `K_{2, q+1}` at `m = 2q + 2` for all odd prime powers `q ≡ 1 (mod 4)`, spotlights `K_{2,10}/K_{2,14}/K_{2,18}/K_{2,20}/K_{2,21}`, linear slack lower bounds `m_0(K_{2,b}) ≥ (2q/(q-1))b - O(1)`), `F_2^d` `K_{3, 2^{d-2}+1}` (`m_0 ≥ 4b - 4`, all `d ≥ 4`), unconditional monochromatic-cherry averaging & Füredi `K_{a,b}` reduction (`m ≥ (a² - a + 1)(b - 1) + C(a,2) + 1`, all `t ≥ 1`), and `FormalConjectures` bridges
   - `Erdos811.PolygonCC`: Polygon 1-factorization Clique-Cover Occupancy for odd `K_{5,b}` (`b ≥ 59`, 12 audited theorems, zero SNF, zero external citations) — general Schur-concavity maximizer (`occR_le_balProfile`), `V_bad = ∅` disjoint clique cover & independence polynomial bound (`polyConflictGraph_degree`, `polyConflictGraph_disjoint_clique_cover`, `polyConflictGraph_indepPoly_le`), elementary odd-`M` small difference-set classifications (`small_diffSet_card_4`, `small_diffSet_card_5`), exact `decide +kernel` certificates for `K_{5,59}, K_{5,61}, K_{5,63}, K_{5,65}`, infinite odd theorem `not_hasBalancedRainbowProperty_K5b_odd_ge_59`, and `FormalConjectures` bridge
   - `Erdos811.PolygonWave6b`: Wave 6b Maximal-Sidon-Subset Theorem, sound Polygon Bonferroni, and tripartite disproofs (13 audited theorems) — `card_diffSet_of_isSidon`, `card_diffSet_ge_of_sidon_subset`, `card_badSidonExt_le` (`L_tight(s) = 3 * C(s+1, 3)`), `card_maxSidon_stratum_le`, `list_bonferroni_le`, `card_poly_pair_bonferroni_le` (`P2Poly`), sound 5-set `card_poly_triple_bonferroni_le` (`P3Poly`), complete tripartite disproofs `K_{5,5,9}` (`M=345`), `K_{5,7,7}` (`M=357`), `K_{4,7,9}` (`M=381`), and `FormalConjectures` bridges
   - `Erdos811.CantelliWave78`: Wave 7/8 restricted-domain integer-root Dawson–Sankoff theorem, airtight weighted-3-graph linear-branching cascade repairing `v2.0` Theorem 5.1, and Polygon 1-factorization tripartite disproofs (18 audited theorems) — `dawson_sankoff_nat`, `card_avoid_restricted_ds`, `sum_card_avoid_restricted_ds`, `airtight_cascade_unroll`, `airtight_cascade_contra`, `airtight_cascade_benchmarks`, `poly_tri_cert_sound`, `not_hasBalancedRainbowProperty_Kabc_of_polyTriCert`, `K_{5,5,7}`, `K_{3,6,9}`, `K_{4,5,9}`, `K_{5,5,8}`, `K_{3,7,9}`, and `FormalConjectures` bridges
   - `Erdos811.CantelliCyclicWave78`: Wave 7/8 cyclic restricted-domain pair-out engine, even-`m` tripartite disproofs, prism disproofs, and sharpened universal Dirac-boundary disproofs (15 audited theorems) — `cyc_tri_cert_sound`, `not_hasBalancedRainbowProperty_Kabc_of_cycTriCert`, `K_{5,6,8}` (`m=118, N=709`), `K_{4,7,8}`, prisms `K_{52} □ K_2` (`r=6`), all `a ≥ 52`, Polygon odd `a ∈ {47, 49, 51}`, universal Dirac boundary `v ≥ 104` (zero exceptions, down from `106`), non-prism `v ≥ 35` (down from `38`), and `FormalConjectures` bridges
   - `Erdos811.PolygonWave8`: Wave 8 zero-SNF formal generic-degree stratification for odd `K_{5,b}` (`b ≥ 43`, 12 audited theorems) — `card_sidon_evalVec_zero_le_nz`, `card_maxSidon_low_diff_le`, exact certificates `K_{5,43..57}`, infinite odd theorem `not_hasBalancedRainbowProperty_K5b_odd_ge_43` (strengthening `PolygonCC` `b ≥ 59` and `PolygonWave6b` `b ≥ 47`), and `FormalConjectures` bridge
   - `Erdos811.AbelPotential`: Wave 9/10 discrete Abel-summation non-uniform potential laws (14 audited theorems, zero exceptions `t ≥ 1`, `K = 200` bin certificates) — `abel_dedup_weighted_le`, `bin_sum_cancel_le`, `hasRainbow_of_nonuniform_potential`, `hasRainbow_degeneracy_4d_sub_2`, `hasRainbow_degeneracy_37321`, `hasRainbow_of_abelBinCert`, general `2.7275 * d * e`, `d=2: 3.8052 * e`, `d=3: 6.4650 * e`, `d=4: 9.1852 * e`, planar `d ≤ 5: 11.9085 * e`, and `FormalConjectures` bridges
   - `Erdos811.TreeQuotientUniversal`: Wave 9/10 universal Schröder `A000311` EGF majorant, combined tree-quotient prism disproofs, and self-contained Dirac boundary closure (7 audited theorems) — `schroderT_values_1_to_8`, `schroderT_egf_majorant`, `not_hasBalancedRainbowProperty_prism_ge_15` (`v ≥ 30`, down from `v ≥ 104`), `not_hasBalancedRainbowProperty_prism_15`, `not_hasBalancedRainbowProperty_dirac_boundary_ge_35` (all `δ(H) ≥ v/2, v ≥ 35`, zero exceptions!), and `FormalConjectures` bridges
   - `Erdos811.TreeQuotientLaw`: Wave 9/10 & Wave 14 universal Tree-Quotient amplification without 2-percolation or minimum-degree hypotheses (11 audited theorems) — `exists_lexPow_noRainbow_of_treeQuotient_bound`, `not_hasBalancedRainbowProperty_of_treeQuotient_bound`, `exists_lexPow_noRainbow_of_treeQuotient_bound_slack`, `not_hasBalancedRainbowPropertyAt_of_treeQuotient_bound`, `e ≥ ⌈v²/4⌉` (`v ≥ 57, r = 6`), `ρ = 1/2` (`v ≥ 58, r = 7`), majority edges `e ≥ ⌊C(v,2)/2⌋` (`v ≥ 59, r = 8`), `card_failed_labeled_graphs_gt_half` (`> 50%` labeled graphs fail for all `v ≥ 59`), and `FormalConjectures` bridges
   - `Erdos811.UniversalLawsTierA` (17 audited theorems, 1,700 lines, zero Stirling / zero big `decide`): Wave 14 Tier A promotion of universal slack lower bounds (`choose_rm_lower_bound`, `choose_slack_ratio_le_exp`, `universal_slack_treeQuotient_lt`, `not_hasBalancedRainbowPropertyAt_universal_slack_lb`, `not_hasBalancedRainbowPropertyAt_clique_cube_div_log`, `not_hasBalancedRainbowPropertyAt_biclique_cube_div_log`), gap-free `4v ln v` (`v ≥ 100`, + `fc_*`), sparse densities `ρ = 1/4` (`v ≥ 135`, + `fc_*`) & `ρ = 1/10` (`v ≥ 380`, + `fc_*`), and full labeled, `FormalConjectures`, and unlabeled Asymptotic Zero-One Laws (`card_surviving_labeled_exp_bound`, `tendsto_surviving_labeled_fraction_zero`, `tendsto_fc_surviving_labeled_fraction_zero`, `card_surviving_unlabeled_exp_bound`, `tendsto_surviving_unlabeled_fraction_zero`)
   - `Erdos811.K4Ge9` (`K4Ge9Core`, `K4m11`, `K4m10`, `K4m9`, `K4Ge9`, 6 audited theorems): Pure-kernel 5-value `rain5` certificates for `K_4` across all `m ≥ 9` — zero-exception `m = 11` (`t₀ = 1`, 3 cuts), zero-exception `m = 10` (`t₀ = 1`, 19 cuts), `m = 9` (`t₀ = 487`, 25 cuts), unified `hasRainbow_K4_ge9` (joining `Slack.hasRainbow_K4_ge12`), `hasBalancedRainbowProperty_of_core_K4_ge9` (e.g., `K_4 + pendant`, `K_4 ⊔ K_2`), and `FormalConjectures` bridge `fc_hasRainbow_K4_ge9`
   - `Erdos811.K5MinusP4Ge8` (`K5MinusP4Ge8Core`, `K5MinusP4m10`, `K5MinusP4m9`, `K5MinusP4m8`, `K5MinusP4Ge8`, 7 audited theorems): Pure-kernel 5-value `rain5` certificates + 8-line elementary proof for `K_5 - (P_3 ⊔ K_2)` across ALL `m ≥ 8` — zero-exception `m ≥ 11` (`t₀ = 1`), zero-exception `m = 10` (`t₀ = 1`, 9 cuts), zero-exception `m = 9` (`t₀ = 1`, 8 cuts), `m = 8` (`t₀ = 22`, 17 cuts), unified `hasRainbow_K5MinusP4_ge8`, `hasBalancedRainbowProperty_of_core_K5MinusP4_ge8`, and `FormalConjectures` bridge `fc_hasRainbow_K5MinusP4_ge8`
   - `Erdos811.BookB3Ge8` (`BookB3m8Core`, `BookB3m8TBData`, `BookB3m8CertEvalData`, `BookB3m8CertMatData`, `BookB3m8QTreeData`, `BookB3m8FastShardRGS`, `BookB3m8RgsData_*` [3], `BookB3m8QShard*` [39], `BookB3m8Check*` [33], `BookB3m8`, `BookB3Ge8`; 83 modular RGS-sharded files, 4 audited theorems): Pure-kernel `Flag5(mono, bi, rain) + TB(7v, ν ≤ 2)` proof for Book `B_3 = K_2 + \overline{K_3}` across ALL `m ≥ 8` — `hasRainbow_B3_m8` (`m = 8, t₀ = 406,319`), unified `hasRainbow_B3_ge8` (`t₀ = 1` zero exceptions for `m ≥ 9` via `EndToEnd.hasRainbow_Book_Br_zero_exc`), `hasBalancedRainbowProperty_of_core_B3_ge8`, and `FormalConjectures` bridge `fc_hasRainbow_B3_ge8`
   - `Erdos811.ZeroDensityBarriers` (Wave 16, 12 audited theorems): Exact 2-core spectrum equivalence (`hasBalancedRainbowProperty_iff_of_same_core`), finite failure spectrum (`hasBalancedRainbowPropertyAt_of_degeneracy_27275`), exact balanced `latinZ2dColoring` on `K_{2^d * (2^d * k) + 1}` (`d ≥ 3, k ≥ 1`, `≤ 3 * s * (m - 1)` ordered repair pairs), general `Latin(Z_2^d)` zero-density barrier theorems (`not_hasPositiveRainbowDensity_of_two_odd`, `not_hasPositiveRainbowDensity_of_four_odd`), and concrete `m = 8` corollaries `W_4`, `K_5 - P_3`, `K_{3,3} - e`, and `Θ(2,2,4)`
   - `Erdos811.PolygonAbelianBarriers` (Wave 17, 17 audited theorems): Zero-repair-edge odd-abelian `polygonBlowupColoring` on `K_{p^d * s + 1}` (`∀` odd prime `p`, `d ≥ 1`, `s ≥ 1`), infinite planar/treewidth-2 counterexample family `K_{2, (3^d - 1)/2} + e` (`∀ d ≥ 2, ∀ s ≥ 1`, incl. `K_{2,4} + e` at `m = 9` + `fc_*`), second `m = 9` counterexample `G_{9,b}` (`∀ s ≥ 1` + `fc_*`), and odd-prime-power zero-density barriers (`card_rainbowEmbeddings_K2b_Fpd_le`, `not_hasPositiveRainbowDensity_of_two_mod_p`, `not_hasPositiveRainbowDensity_of_four_mod_p`, `not_hasPositiveRainbowDensity_B4`)
   - `Erdos811.K2rSharp3rMinus2` (Wave 18, 9 audited theorems incl. `Erdos811.no_lex_base_K24_m8`): Sharp universal `K_{2, r}` at `m = 3r - 2` (`∀ r ≥ 2, ∀ t ≥ 3`), concrete `m₀(K_{2, 4}) ≤ 10`, infinite `t = 2` sharpness via `AG(d, 3) = 𝔽_3^d / {±1}` (`r = (3^(d - 1) + 1) / 2, m = 3r - 2`), 2-core extension, `FormalConjectures` bridges, and `K_{2, 4} / e ≅ B_3` corollary (`hasRainbow_K24_contract_of_B3`, `no_lex_base_K24_m8`)

6. **`v3.0-dev` Breakthroughs (Waves 1–15, 31 logical / 36 pure-kernel modules, 265 additional audited theorems)**:
   - `Erdos811.ConsumptionSubtractedAbel` (17 audited: 11 theorems + 6 `fc_*` bridges): Unused-color cherry restriction + 3-line rational convexity identity eliminating double-charging of consumed cherries for **ALL `t ≥ 1`, `k ≤ e`** — general `d ≥ 2`: `1.78 d e`, `d ≤ 2`: `3 e` (and `2.80 e` for `t ≥ 10`), `d ≤ 3`: `4.50 e`, `d ≤ 4`: `6.25 e`, planar `d ≤ 5`: `8 e`
   - `Erdos811.CliqueThreeQuarters` (4 audited: 2 theorems + 2 `fc_*` bridges): Halves `LinearDegeneracy.hasRainbow_clique_3_2_k3` and eliminates `t₀` completely — `hasRainbow_clique_3_4_k3` (`m ≥ ⌈(3/4) k³⌉` for ALL `k ≥ 2`, ALL `t ≥ 1`) and `hasRainbow_clique_71_100_k3` (`m ≥ ⌈(71/100) k³⌉` for ALL `k ≥ 100`, ALL `t ≥ 1`)
   - `Erdos811.ShearerIndep` (5 audited theorems): Self-contained singularity-free Shearer independence-number bound via `shearerF x = log(x+5)/(2(x+5))` (`shearerF_ode_le_one`, `shearerF_tangent_le`, `shearer_triangle_free_indepSet_lb`, `shearer_linearized_indepSet_lb`, `shearer_subsample_indepSet_lb`)
   - `Erdos811.KabMatchingLaw` (9 audited theorems incl. `fc_hasRainbow_Kab_upper_all`): Zero-exception, citation-free (0 Stirling, 0 Füredi) two-parameter matching law `(1/46) a² b / ln(a + 2) ≤ m₀(K_{a,b}) ≤ 22 a² b / ln(a + 2)` for ALL integers `a ≥ 2, b ≥ a` (`1 ≤ m` on the lower bound, ALL `t ≥ 1` on the upper bound, `87/87` canonical RGS triangle patterns kernel-checked by `decide`)
   - `Erdos811.VerstraeteWilson4Uniform` (7 audited theorems): Pure-kernel Lean 4 formalization of the Verstraëte–Wilson (2024/2026) locally sparse 4-uniform hypergraph independence number theorem (`α(H) ≥ (1/18) N (ln d / d)^(1/3)` for all `d ≥ 10⁹`, explicit constants, finite Gibbs-entropy Claim 2, bugfixed `f_s^+`)
   - `Erdos811.CliqueMatchingLaw` (5 audited theorems incl. `fc_hasRainbow_clique_cube_div_log`): First pure-kernel Lean 4 bound breaking `O(k³)` for Erdős #811 — zero-exception, citation-free exact clique matching law `(1/50) k³ / ln(k + 2) ≤ m₀(K_k) ≤ 200,000 k³ / ln(k + 2)` for ALL integers `k ≥ 2` (`1 ≤ m` on the lower bound, ALL `t ≥ 1` on the upper bound, zero `t₀`)
   - `Erdos811.CycleSpectralBarriers` (6 audited theorems): Complete commuting-diagonal spectral barrier classification for cycles `C_k` across `m = k, k + 1, k + 2` — AM–GM/Cauchy–Schwarz two-value reduction, `C₈(8)` exact supremum `567/625 < 1` (unique zero-slack cycle `k ≥ 5` escaping the barrier), and exact `= 1` barriers at `m = k + 1` and `m = k + 2` for all `k = 4r + 2` (`r ≥ 1`)
   - `Erdos811.CyclomaticDegeneracy` (14 audited theorems incl. 4 `fc_*` bridges): Exact cyclomatic potential identity `potB H + k = e(H) + rootCount H` for 2-degenerate graphs (`potB H = c(H)` for connected 1-root orders), sharp `A = d(e - d)`, bicyclic/tricyclic (`K₄`-subdivisions) and general `d`-degenerate bounded-potential laws `m₀(H) ≤ 2e + O(√(c(H) e))`, plus `t ≥ 1` corollaries
   - `Erdos811.SlackOneZeroDensityBarriers` (9 audited theorems): Universal strict positive-slack (`m = e(H) + 1`) omitted-color zero-density barrier theorems over `ℤ₂^d` and `𝔽_p^d`, concrete `e = 7, m = 8` corollaries (`Domino`, `K₅ - P₄`, `C₅ ∪_e K₃`), `e = 8, m = 9` (`Ehf_`), and bonus `e = 9, m = 9` corollaries (`Ehew`, `Exf_`)
   - `Erdos811.GeneralOddAbelianBarriers` (15 audited theorems incl. `fc_not_hasBalancedRainbowProperty_graphBook_F7d`): Exact balanced zero-repair-edge `PolygonBlowup(G, s)` coloring for ANY odd-order finite `AddCommGroup G`, 5-line coset-shift matching lemma, universal `K_{2,b}` and non-squarefree odd `Book B_{(m-1)/2}` zero-density barriers (`B₂₂ [m=45]`, `B₃₁ [m=63]`, `B₃₇ [m=75]`), and direct zero-copy `𝔽_7^d` `Book B_b` disproofs (`∀ d ≥ 2`, incl. `B₂₄ [m=49]` and `B₂₃ [m=49, slack +2]`)
   - `Erdos811.JansonInequality` (4 audited theorems): Self-contained finite product-Bernoulli Harris/FKG (`harris_fkg_increasing`, `harris_fkg_decreasing`), Boppana–Spencer `janson_ineq_I`, and auxiliary-coin weighted `janson_ineq_weighted` (zero `MeasureTheory`)
   - `Erdos811.CycleJansonLaw` (9 audited theorems incl. 2 `fc_*` bridges): Non-spectral `ℓ`-path Shadow–Janson theorem for rainbow cycles (zero spectral theory, zero Stirling, zero external citations) — Cube-Root Slack Law `m₀(C_k) ≤ k + 4 (k ln k)^(1/3)` (`ℓ = 3`) and Polylogarithmic Slack Law `m₀(C_k) ≤ k + O((ln k)³)` (`ℓ = ⌈ln m⌉`, overtaking all spectral bounds)
   - `Erdos811.K24m9Rigidity` (`K24m9DfsCore`, `K24m9DfsPart1`, `K24m9DfsPart2`; 9 audited theorems incl. 2 `fc_*` bridges): Exact Tutte–Berge `(3, 3, ..., 3)` dichotomy at `m = 3r - 3` (`K_{2,4}` at `m = 9`, `K_{2,3}` at `m = 6`, `K_{2,5}` at `m = 12`), exact `K_{10}` (`m = 9, t = 1`) extremal rigidity (`polygon_F32_1_exact_9_bad`: uniquely `9` non-rainbow pairs), zero-exception `hasRainbow_K24_m9_t1` via pure-kernel `S_9 × B_4` symmetry reduction + 14-rep DFS refutation, and `FormalConjectures` bridges
   - `Erdos811.CycleJansonExtensions` (`Erdos811.CycleJansonExt`; 13 audited theorems incl. 2 `fc_*` bridges): Compressed polylog cycle law `m₀(C_k) ≤ k + 12 (ln m)³ / (ln ln m)²` (`m ≥ 1000, 6 ℓ m² ≤ t`), sharpened `ℓ = 3` finite-`k` bound (`hasRainbow_Ck_sharp_ell3`, beating `1.385k` at `C₆₀₀` with `m = 823`), greedy tree attachment and exact unicyclic zero-slack `m₀(H) = e(H)`, ALL 2-regular graphs `C_{k₀} ⊔ ... ⊔ C_{k_{s-1}}` (`hasRainbow_disjointCycles` via resilient heavy color sets + `Equiv.Perm` color-bucketing + Summed-Markov), and `FormalConjectures` bridges
   - `Erdos811.MultipartiteMatchingLaw` (4 audited theorems incl. 1 `fc_*` bridge): Join `K_A ∨ I_B` (`16 A³ ≤ m ∧ 60 A² B ≤ m ln(A + 2)`, all `t ≥ 1`), full `O(de / ln(d+2))` complete multipartite law when `B ≤ A ∨ A ln(A+2) ≤ 3B`, zero-gap unconditional cube-root-log law `(3,200,000 d e)³ ≤ m³ ln(d+2)` for ALL `r ≥ 2`, ALL part sizes, ALL `t ≥ 1`, and `FormalConjectures` bridge
   - `Erdos811.SlackTwoZeroDensityBarriers` (15 audited theorems): Slack-`+2` Eulerian zero-density barriers over `ℤ₂^d`, sharpness of `m ≥ k + 3` for all positive-density cycle proofs (`C_{2^d - 2}` at `m = 2^d`), strict universal `m₀ = 8 < 9 ≤ m₀⁺` separations for `Bowtie` and `2K₃`, and exact 2-pendant sharpness outside Eulerian 2-cores
   - `Erdos811.Flag6V3PsdCore` (12 audited theorems incl. 1 `fc_*` bridge): Exact finite-`n` Flag6 balance identity (`flag6_balance_sum_eq`, `flag6_balance_avg_le`), exact finite-`n` Flag5 `v3`-PSD diagonal inequality (`v3_flag5_offDiag_add_diag_nonneg`, `v3_sos_combo_avg_ge`), master combined positive-density & existence theorems (`flag6_v3_psd_rainbow_subset_density`, `flag6_v3_psd_hasRainbow`, `flag6_v3_psd_hasPositiveRainbowDensityAt`), Domino `m = 7` exact certified threshold (`t₀ = 4,664, n₀ = 32,649`, sharp fail at `t = 4,663`), `FormalConjectures` bridge, and strict non-monotonicity `domino_strict_nonmonotone_of_m7` (`m = 7` pos vs `SlackOneZeroDensityBarriers` `m = 8` zero)
   - `Erdos811.FiniteConcentration` (2 audited theorems): Self-contained finite-product Hoeffding lemma (`hoeffding_lemma`) and McDiarmid lower-tail inequality (`mcdiarmid_lower_tail`, zero `MeasureTheory`)
   - `Erdos811.HaxellTransversal` (1 audited theorem): Pure-kernel Haxell independent transversal theorem (`haxell_independent_transversal`, list size `≥ max 1 (2 * Δ)`)
   - `Erdos811.LocallySparseNibble` (`NibbleProb`, `NibbleMoments`, `LocallySparseNibble`; 1 audited theorem): Pure-kernel locally sparse Rödl/iterated nibble (`locally_sparse_it_nibble`, `C_4`-count concentration, zero `MeasureTheory`, zero `Real.rpow`)
   - `Erdos811.BipartiteSeqEmbed` (2 audited theorems): Greedy backward-degree `6 d e` theorem (`hasRainbow_of_backDeg_6de`, all `t ≥ 1`) and sequential embedding expected `C_4`-count upper bound (`expVal_sum_c4Count_le`)
   - `Erdos811.BipartiteLogDegeneracy` (3 audited theorems incl. 1 `fc_*` bridge): **Zero-exception, citation-free General Bipartite Log-Saving Degeneracy Law** (`hasRainbow_bipartite_log_degeneracy`, `hasBalancedRainbowPropertyAt_bipartite_log_degeneracy`, `fc_hasRainbow_bipartite_log_degeneracy`) — `1500 * d * e ≤ m * ln(d + 2) → HasRainbow c H` for ALL finite bipartite graphs `H = (A ∪ B, E)` without isolated vertices, `Δ(B) ≤ d` (`d ≥ 2`), `e ≥ 1`, and ALL `t ≥ 1` (zero `t₀`, zero `k ≤ e`, zero `Real.rpow`, zero LLL, zero RGS tables)
   - `Erdos811.ConstantSlackCycles` (20 audited theorems incl. 1 `fc_*` bridge): Non-commutative 2nd & 4th hypergeometric trace moments yielding constant-slack rainbow cycles `m₀(C_k) ≤ k + 3` for ALL `k ≥ 4094`, ALL `m ≥ k + 3` (`t ≥ 8 k² m`), elementary cherry-sum positive density for ALL `m ≥ 3k`, and the exact single-integer positive-density phase transition `m₀^+(C_{2^d - 2}) = 2^d + 1` across ALL `m ≥ 2^d + 1` for ALL `d ≥ 12` (`cycle_exact_positive_density_threshold_all_m`, joining `SlackTwoZeroDensityBarriers` and `ConsumptionSubtractedAbel`)
   - `Erdos811.UniversalPackingLaw` (20 audited theorems incl. 6 `fc_*` bridges): Regularity-lemma-free, citation-free universal packing laws — bipartite slope `1` (`lim m₀(rF)/e(rF) = 1` for `r K_{a,b}`, `r C_{2k}`, and general bipartite `r F`), additive-constant clique packing (`r K_k`, `r K_4: 18r + 50`, `r K_5: 40r + 441`), and general `χ`-chromatic `(χ - 1 + o(1)) e r`
   - `Erdos811.BookSharpRigidity` (9 audited theorems incl. 2 `fc_*` bridges): Tutte–Berge dichotomy for Book `B_r` at `m = 3r - 1`, zero-exception `t = 1` (`∀ r ≥ 2`), `t = 2` settling all `r ≢ 1 (mod 10)` via `C_5`-pair involution rigidity, and `AG(d, 3)` negative family at `m = 3r - 2` (`∀ d ≥ 2`, `r = (3^(d-1) + 1)/2`)
   - `Erdos811.RepairEdgeSeparation` (Wave 13, 4 audited theorems): Exact `m₀` vs `m₀⁺` witness separation on `Latin(ℤ₂ᵈ, k)` — explicit 1-repair-edge rainbow `C_{2^d - 2}` (`∀ d ≥ 3, k ≥ 1`, zero positive density yet always exists) and `Domino` at `m = 8` (`∀ k ≥ 1`)
   - `Erdos811.AugmentingPackingLaw` (Wave 13, 10 audited theorems incl. 2 `fc_*` bridges): Elementary 1-color-in-`W` 2-for-1 block-swap principle breaking Turán slopes — `r K₄` (`16r + 800`, asymptotic `15r + O(√r)`, slope `5/2 < 3`, beating Wave 12 `18r + 50`) and universal `r C_k` (`(k + 1) r + k³` for ALL `k ≥ 3`, odd AND even, slope `1 + 1/k < 2`)
   - `Erdos811.AugmentingPackingExt` (Wave 13, 7 audited theorems incl. 3 `fc_*` bridges): Extended 2-for-1 augmenting packing laws — `r K₅` (`39r + 1000`, slope `3.9 < 4`, beating Wave 12 `40r + 441`), `r K₄⁻` (`8r + 100`, slope `1.60 < 2`), and `r B₃` (`13r + 200`, slope `1.857 < 2`)
   - `Erdos811.UniversalAugmentingPacking` (Wave 14, 12 audited theorems incl. 5 `fc_*` bridges): Universal critical-vertex 2-for-1 augmenting packing law (`card_hom_deleteEdge_ge`, `hasRainbow_r_critical_vertex_of_hom_lb`, `hasBalancedRainbowPropertyAt_r_Kk_augmenting`, `hasBalancedRainbowPropertyAt_r_critical_chromatic`) — breaking Turán slope `(k - 1) C(k, 2)` down to `(k - 2) C(k, 2) + 1` for ALL `k ≥ 3` (`r K₄`: `13r + 641`, `r K₅`: `31r + 9559`, `r K₆`: `61r + 97590`) and ALL critical-chromatic graphs (`χ₁ - 1 ≤ b`)
   - `Erdos811.ConstantSlackSubdivisions` (Wave 14, 9 audited theorems incl. 3 `fc_*` bridges): Universal constant-slack uniform subdivisions (`q_mul_ubF2_lt_eighth`, `hasPositiveRainbowDensityAt_subdiv`, `hasRainbow_subdiv_constant_slack`) — `m₀(F(L)) ≤ qL + 2q` for ALL connected loopless multigraphs `F` (`2 ≤ v₀ ≤ q`, `L ≥ 120 q² + 12000`), yielding balanced `Θ_{L,L,L}` (`m₀ ≤ 3L + 6`, `L ≥ 13,080`) and `K₄`-subdivision (`m₀ ≤ 6L + 12`, `L ≥ 16,320`)
   - `Erdos811.SharpRigidityReinforcement` (Wave 15, 8 audited theorems incl. 1 `fc_*` bridge): Zero-exception `K_{2,4}` (`m = 9`) Type-T `(3,3,3)` forcing for ALL `t ≥ 1` (closing `t = 3` [`K_{28}`, `S(2,4,28)`] and `t = 7` [`K_{64}`, `S(2,8,64)`]), universal `Book B_r` (`m = 3r - 1`) `K_1({a₀}) ⊔ (r - 1) K_3` rigidity for every `monoCount ≤ t - 1` pair (`∀ r ≥ 2, ∀ t ≥ 1`), and unconditional `Bowtie` (`m = 6`) `W_cut(3,3)` defect-explosion gap (`2 * ∑ tri_v(a, e, f) ≤ 9 t²` vs total `9 t²`, zero `M = 0` assumption)

7. **`v3.5-dev` Advances (Waves 1–7, 66 pure-kernel files / 15 logical modules, 234 additional audited declarations → 973 total)**:
   - `Erdos811.IteratedAugmentingPacking` (Wave 1, 12 audited theorems incl. 6 `fc_*` bridges): Multi-round augmenting-exchange packing engine with Depth-`L` Unwinding Lemma — master critical-vertex limit (`critical_vertex_iterated_packing_limit`), exact slope-1 non-bipartite packing law for ALL cycles `r C_k` (`k ≥ 3`, odd AND even) and ALL degree-2-bipartitizable graphs, exact Turán-minus-1 slope `(k - 2) C(k, 2)` for ALL cliques `r K_k` (`k ≥ 3`), and superlinear `K_{2, b}`-deletion iterated packing for `r K₄⁻` (`60r ≤ 11m`, slope `5.455r` vs `8r`) and `r B₃` (`35r ≤ 4m`, slope `8.75r` vs `13r`)
   - `Erdos811.SuperlinearBookPacking` (Wave 2, 10 audited theorems incl. 5 `fc_*` bridges): Parametric `(1 - 1/K)` `K_{2,b}`-deletion book packing engine — master exact algebraic criterion, universal all-`b` log saving, `r K_4^-` limiting slope `16/3`, `r B_3` at `25/3 r`, `r B_4` at `225/19 r`
   - `Erdos811.AlmostBipartiteSeqEmbed` & `Erdos811.AlmostBipartiteLogDegeneracy` (Wave 2, 8 audited theorems incl. 4 `fc_*` bridges): Almost-bipartite log-saving degeneracy law (`χ ≥ 3` lift) — core degeneracy, `d`-degenerate & `r`-partite `100 e_A ln(d+2) ≤ e` laws, and unconditional `d_A' ≤ ⌊√(2 e_A)⌋` core law
   - `Erdos811.BowtieW6BarrierAndRigidity` (Wave 3, 20 audited declarations incl. 1 `fc_*` bridge): Exact balanced `W_6` blowup (`K_{6(2k)+1}`), unified `Bowtie`/`2K_3` `m ∈ {6, 7, 8}` zero-density barriers + 1-repair-edge existence, 8-bijection `W_6` rigidity & 48 explosive templates, and unconditional `M = 0`-free `L_1`-stability (`∀ t ≥ 601`, `5000·|defect| ≤ t² ⇒ HasRainbow c graphBowtie`)
   - `Erdos811.FurediHypergraphMatching` (Wave 3, 22 audited declarations incl. 4 `fc_*` bridges): Citation-free pure linear-algebra (`finrank` kernel + strong induction) proof of Füredi (1981) `r`-uniform fractional matching (`furedi_uniform_fracMatching_le`, `furedi_multiHypergraph_le`) + Fano `r = 3` sharpness, discharging `hfuredi` in `ProjectiveBipartite` for unconditional `∀ t ≥ 1` `K_{a,b}` master theorems (with `-1` color sharpening for `a ≥ 3` and spotlights `K_{2,r}`, `K_{3,r}`, `K_{3,3}` [17], `K_{3,4}` [24], `K_{4,r}`, `K_{4,4}` [45], `K_{5,r}`, `K_{5,5}` [94])
   - `Erdos811.BowtieM0K4FreeTierA`, `Erdos811.BowtieW33Ge1425TierA`, `Erdos811.BowtieK4FreeM1600TierA` (Wave 3, 54 sharded modules, 8 audited theorems incl. 3 `fc_*` bridges): Pure-kernel Tier A promotion of Bowtie (`m = 6`) Wave 3 4-block Flag Algebra PSD certificates — `M = 0 ∧ K_4-free` infeasible (`t ≥ 174`), `ρ(W_cut(3,3)) > 14/25 = 0.56` (`t ≥ 5,594`, 3.73× over `BowtieWave3`), and `K_4-free ⇒ M(c)/C(n,3) > 1/600` (`t ≥ 17,224`)
   - `Erdos811.K24m9PolygonRigidity` (Wave 4, 28 audited declarations incl. 3 `fc_*` bridges): `K_{2,4}` (`m = 9`) pure combinatorial/algebraic rigidity (0% Flag Algebra) — `Polygon(𝔽₃², s)` exact zero-density barrier (`≤ 2 (9s + 1)^5`) & constructive apex rainbow `K_{2,4}` (`∀ s ≥ 1`), Link C (`3/3` normalized symmetric `(3,3,3)` `9×9` Latin squares associative/order-3/`𝔽₃²`-isomorphic), Link D (single/multi-valued `𝔽₃²` affine rigidity & no `+1` extension `∀ t ≥ 1`), global all-`Type-T` refutations (`|E₀| < 3t` for unrestricted 280 partitions, twin-or-zero-mono, and single-vertex 4 `𝔽₃²`-line refutation without `monoCount` restriction), unconditional `M=0`-free `L₁`-stability around `Polygon(𝔽₃²)` (`∀ t ≥ 50`, `5000·|defect| ≤ t² ⇒ HasRainbow c (graphK2r 4)`), and Tier 2/3 reinforcement (`non_typeT_mono_eq_pred_K5_K3`, `t2_color_class_not_all_triangles`)
   - `Erdos811.MultiEdgeAugmentingPacking` (Wave 5, 18 audited declarations incl. 5 `fc_*` bridges): 2-edge-deletion iterated augmenting-exchange packing engine breaking Wave 1's Turán-minus-1 slope `(k - 2) C(k, 2)` for ALL cliques `r K_k` (`k ≥ 4`) via `K_{2,2,1,…,1}`, pure-`ℕ` König `ν ≤ 1` maximal-matching augmenting exchange, and exact `hom(K_{k-2}, G_W)` cancellation — `r K₄` (`61r ≤ 6m`, slope `10.167r`), `r K₅` (`127r ≤ 5m`, slope `25.4r`), `r K₆` (`160r ≤ 3m`, slope `53.333r`), uniform all-`k ≥ 4` break `(10k - 23) C(k, 2) r ≤ 10m`, and asymptotic Turán-minus-2 limit `((k - 3) + p/q) C(k, 2) r ≤ m` (`k ≥ max 6 (4 q³ + 6)`)
   - `Erdos811.UniversalMadLowerBound` (Wave 6, 35 audited declarations incl. 5 `fc_*` bridges): Subgraph monotonicity (`HasRainbow`, `HasBalancedRainbowPropertyAt`, `HasPositiveRainbowDensityAt`, `fc_hasRainbow_of_subgraphEmb`), universal MAD slack lower bound (`10 · m · v(H') · ln(2v(H')) ≤ e(H')² ⇒ ¬ HasBalancedRainbowPropertyAt H m`, zero 2-percolation, zero min-degree), tight Regime I ↔ II dense-core examples (`K_k + P_L`, `K_{a,a} + P_L`, `K_k ⊔ r K_3`), and non-overlapping strict `m₀ < m₀⁺` separations via 2-core lifting (`Bowtie`/`2K_3` `m ∈ {6,7,8}`, `Domino` `m = 8`, `K_{2,4}` `m = 9`, 6 concrete graphs, and `Bowtie + 2 pendants ⊔ s·K_1` for all `s : ℕ`)
   - `Erdos811.BookSharpRigidityT2Complete` (Wave 6, 10 audited declarations incl. 2 `fc_*` bridges): Complete unconditional resolution of `Book B_r` at `m = 3r - 1, t = 2` for ALL `r ≥ 2` — eliminating the final open residue class `r ≡ 1 (mod 10)` (`B₁₁/S(2,5,65)`, `B₂₁`, `B₃₁`, …) via `K_5 = C_5(c₀) ⊔ C_5(a₀)` rigidity, overlap-2 elimination, `AG(2,3)` 9-color closure, and the `5 ∣ 18` fiber contradiction (closing `t = 1` and `t = 2` for all `r ≥ 2`)
   - `Erdos811.DominoM8LatinStability` (Wave 6, 4 audited declarations incl. 1 `fc_*` bridge): Zero-`decide` pure-algebraic `ℤ₂³` non-affine cherry template (`domino_nonAffine_cherry_template`), unconditional `L₁`-stability around `Latin(ℤ₂³)` for `Domino` (`m = 8`, `∀ t ≥ 50`, `5000·|defect| ≤ t² ⇒ HasRainbow c graphDomino`), and unified barrier/repair/stability package
   - `Erdos811.NonUniformSubdivisionsAnd2Regular` (Wave 7, 59 audited declarations incl. 9 `fc_*` bridges): Variable-size doubly-stochastic contraction & disjoint-slice averaging lifting constant-slack trace moments across three pillars — (A) universal non-uniform subdivisions `m₀(F(L₀,…,L_{q-1})) ≤ E + 2q` (`q ≥ 2, L_i ≥ 12480, 120qE ≤ L_i²`, positive density on `[E+2q, 3E]`, full `m ≥ E+2q`, unbalanced `Θ` [`+6`], `K₄`-subdiv [`+12`], `K₅`-subdiv [`+20`]); (B) constant-per-component slack `+3s` for all 2-regular graphs `C_{k₀} ⊔ … ⊔ C_{k_{s-1}}` (`m₀ ≤ E + 3s` when `2000s²E² ≤ k_i³`, positive density on `[E+3s, 3E]`, zero-density vs positive-density window against `m = 2^d`, spotlight `s = 2` and `C_{2^{d-1}-1} ⊔ C_{2^{d-1}-1}` for `d ≥ 16`); (C) universal 2-core pendant-tree lifting for both `HasBalancedRainbowPropertyAt` and `HasPositiveRainbowDensityAt` via `PeelsFrom`, plus zero-slack core corollaries and unicyclic `≥ 3` spare edges positive density
-/

namespace Erdos811

open Finset

/-! ### Section 1: Unified Core Theorems for All $m \ge e(C)$ -/

/-- **Unified $C_4$ Theorem**: Every balanced $m$-coloring of $K_{mt+1}$ with $m \ge 4, t \ge 1$
contains a rainbow $C_4$, except possibly $(m, t) = (4, 2)$ (realized by `ag23_coloring` on $K_9$). -/
theorem hasRainbow_C4_all {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 4 ≤ m) (ht : 1 ≤ t) (hnot : ¬ (m = 4 ∧ t = 2)) :
    HasRainbow c graphC4 := by
  by_cases hm5 : 5 ≤ m
  · exact hasRainbow_C4_ge5 c hn hm5 ht
  · have hm4 : m = 4 := by omega
    subst hm4
    exact hasRainbow_C4_m4 c hn ht (fun h2 => hnot ⟨rfl, h2⟩)

/-- **Unified Zero-Exception $K_4^-$ Theorem**: For EVERY $m \ge 5$ and EVERY $t \ge 1$,
every balanced $m$-coloring of $K_{mt+1}$ contains a rainbow $K_4^-$! -/
theorem hasRainbow_K4Minus_all {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 5 ≤ m) (ht : 1 ≤ t) :
    HasRainbow c graphK4Minus := by
  by_cases hm6 : 6 ≤ m
  · exact hasRainbow_K4Minus_ge6 c hn hm6 ht
  · have hm5 : m = 5 := by omega
    subst hm5
    exact hasRainbow_K4Minus_m5 c hn ht

/-- Pure-kernel degree threshold for rainbow $C_5$ across all $m \ge 5$. -/
def t0_C5 (m : ℕ) : ℕ :=
  if m = 5 then 375 else if m = 6 then 31 else if m = 7 then 2 else 1

/-- **Unified $C_5$ Theorem**: For EVERY $m \ge 5$ and every $t \ge \mathrm{t0\_C5}(m)$,
every balanced $m$-coloring of $K_{mt+1}$ contains a rainbow $C_5$! -/
theorem hasRainbow_C5_all {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 5 ≤ m) (ht : t0_C5 m ≤ t) :
    HasRainbow c graphC5 := by
  by_cases hm8 : 8 ≤ m
  · have ht1 : 1 ≤ t := by
      unfold t0_C5 at ht
      have h5 : m ≠ 5 := by omega
      have h6 : m ≠ 6 := by omega
      have h7 : m ≠ 7 := by omega
      simp [h5, h6, h7] at ht
      exact ht
    exact hasRainbow_C5_ge8 c hn hm8 ht1
  · have hm_cases : m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · exact hasRainbow_C5_m5 c hn (by simpa [t0_C5] using ht)
    · exact hasRainbow_C5_m6 c hn (by simpa [t0_C5] using ht)
    · exact hasRainbow_C5_m7 c hn (by simpa [t0_C5] using ht)

/-- Pure-kernel degree threshold for rainbow House across all $m \ge 6$. -/
def t0_House (m : ℕ) : ℕ :=
  if m = 6 then 366 else if m = 7 then 2 else 1

/-- **Unified House Theorem**: For EVERY $m \ge 6$ and every $t \ge \mathrm{t0\_House}(m)$,
every balanced $m$-coloring of $K_{mt+1}$ contains a rainbow House! -/
theorem hasRainbow_House_all {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 6 ≤ m) (ht : t0_House m ≤ t) :
    HasRainbow c graphHouse := by
  by_cases hm9 : 9 ≤ m
  · have ht1 : 1 ≤ t := by
      unfold t0_House at ht
      have h6 : m ≠ 6 := by omega
      have h7 : m ≠ 7 := by omega
      simp [h6, h7] at ht
      exact ht
    exact hasRainbow_House_ge9 c hn hm9 ht1
  · have hm_cases : m = 6 ∨ m = 7 ∨ m = 8 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · exact hasRainbow_House_m6 c hn (by simpa [t0_House] using ht)
    · exact hasRainbow_House_m7 c hn (by simpa [t0_House] using ht)
    · exact hasRainbow_House_m8 c hn (by simpa [t0_House] using ht)

/-- Pure-kernel degree threshold for rainbow $K_{2,3}$ across all $m \ge 6$. -/
def t0_K23 (m : ℕ) : ℕ :=
  if m = 6 then 1048 else 1

/-- **Unified $K_{2,3}$ Theorem**: For EVERY $m \ge 6$ and every $t \ge \mathrm{t0\_K23}(m)$,
every balanced $m$-coloring of $K_{mt+1}$ contains a rainbow $K_{2,3}$! -/
theorem hasRainbow_K23_all {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 6 ≤ m) (ht : t0_K23 m ≤ t) :
    HasRainbow c graphK23 := by
  by_cases hm7 : 7 ≤ m
  · have ht1 : 1 ≤ t := by
      unfold t0_K23 at ht
      have h6 : m ≠ 6 := by omega
      simp [h6] at ht
      exact ht
    exact hasRainbow_K23_ge7 c hn hm7 ht1
  · have hm6 : m = 6 := by omega
    subst hm6
    exact hasRainbow_K23_m6 c hn (by simpa [t0_K23] using ht)

/-! ### Section 2: Balanced Rainbow Property for Core Graphs & 2-Core Lifting -/

/-- Helper: transporting a rainbow copy of `C` to `HasRainbowOn c H S` whenever `H[S]`
embeds into `C` via a bijection `e : Fin r ↪ Fin k` with `univ.image e = S`. -/
lemma hasRainbowOn_of_core_embedding {n m t k r : ℕ}
    (c : BalancedColoring n m t) (hn : 0 < n)
    (H : SimpleGraph (Fin k)) (C : SimpleGraph (Fin r))
    (S : Finset (Fin k)) (e : Fin r ↪ Fin k)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin r, H.Adj (e u) (e v) → C.Adj u v)
    (hC : HasRainbow c C) :
    HasRainbowOn c H S := by
  classical
  rcases hC with ⟨g, hrain⟩
  let f : Fin k → Fin n := fun x =>
    if h : x ∈ S then
      g (Classical.choose (Finset.mem_image.mp (himg.symm ▸ h)))
    else ⟨0, hn⟩
  have hf_e : ∀ u : Fin r, f (e u) = g u := by
    intro u
    have huS : e u ∈ S := himg ▸ Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
    simp only [f, huS, ↓reduceDIte]
    have hspec := Classical.choose_spec (Finset.mem_image.mp (himg.symm ▸ huS))
    rw [e.injective hspec.2]
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp (himg.symm ▸ (Finset.mem_coe.mp hx)) with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp (himg.symm ▸ (Finset.mem_coe.mp hy)) with ⟨v, _, rfl⟩
    rw [hf_e u, hf_e v] at hxy
    rw [g.injective hxy]
  · intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h1 h2 hcol
    rcases Finset.mem_image.mp (himg.symm ▸ hu₁) with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp (himg.symm ▸ hv₁) with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp (himg.symm ▸ hu₂) with ⟨a₂, _, rfl⟩
    rcases Finset.mem_image.mp (himg.symm ▸ hv₂) with ⟨b₂, _, rfl⟩
    rw [hf_e a₁, hf_e b₁, hf_e a₂, hf_e b₂] at hcol
    have hsym := hrain (hadj a₁ b₁ h1) (hadj a₂ b₂ h2) hcol
    rw [Sym2.eq_iff] at hsym ⊢
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- **General 2-Core Lifting Theorem**: Any finite graph `H` that peels down to a core `C`
(where `C` has rainbow copies for `m = e(H)` and `t ≥ t₀`) satisfies `HasBalancedRainbowProperty H`
with explicit threshold `max t₀ (k - 1)`! -/
theorem hasBalancedRainbowProperty_of_peelsFrom_core {k r : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (C : SimpleGraph (Fin r))
    (S : Finset (Fin k)) (e : Fin r ↪ Fin k)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin r, H.Adj (e u) (e v) → C.Adj u v)
    (hpeel : PeelsFrom H S Finset.univ)
    (hm_pos : 0 < H.edgeFinset.card) (t₀ : ℕ)
    (hcore : ∀ t : ℕ, t₀ ≤ t →
      ∀ c : BalancedColoring (H.edgeFinset.card * t + 1) H.edgeFinset.card t, HasRainbow c C) :
    HasBalancedRainbowProperty H := by
  refine ⟨max t₀ (k - 1), fun t ht c => ?_⟩
  have ht₀ : t₀ ≤ t := le_trans (le_max_left _ _) ht
  have htk : k - 1 ≤ t := le_trans (le_max_right _ _) ht
  have hbase : HasRainbowOn c H S :=
    hasRainbowOn_of_core_embedding c (Nat.succ_pos _) H C S e himg hadj (hcore t ht₀ c)
  exact hasRainbow_of_hasRainbowOn_univ
    (greedy_forest_extension c H rfl le_rfl hm_pos htk hpeel hbase)

/-! #### Exact `HasBalancedRainbowProperty` on the 6 Non-Forest Core Graphs -/

private def castBalancedM {m m' t : ℕ} (h : m = m')
    (c : BalancedColoring (m * t + 1) m t) : BalancedColoring (m' * t + 1) m' t :=
  h ▸ c

private lemma hasRainbow_castBalancedM {m m' t k : ℕ} (h : m = m')
    (c : BalancedColoring (m * t + 1) m t) (H : SimpleGraph (Fin k)) :
    HasRainbow (castBalancedM h c) H ↔ HasRainbow c H := by
  subst h; rfl

theorem hasBalancedRainbowProperty_K3 : HasBalancedRainbowProperty graphK3 := by
  refine ⟨1, fun t ht c => ?_⟩
  exact hasRainbow_K3 c rfl (by rw [card_edges_K3]) ht

theorem hasBalancedRainbowProperty_C4 : HasBalancedRainbowProperty graphC4 := by
  refine ⟨3, fun t ht c => ?_⟩
  exact hasRainbow_C4_all c rfl (by rw [card_edges_C4]) (by omega) (by omega)

theorem hasBalancedRainbowProperty_K4Minus : HasBalancedRainbowProperty graphK4Minus := by
  refine ⟨1, fun t ht c => ?_⟩
  exact hasRainbow_K4Minus_all c rfl (by rw [card_edges_K4Minus]) ht

theorem hasBalancedRainbowProperty_C5 : HasBalancedRainbowProperty graphC5 := by
  refine ⟨375, fun t ht c => ?_⟩
  have hc := hasRainbow_C5_m5 (castBalancedM card_edges_C5 c) rfl ht
  exact (hasRainbow_castBalancedM card_edges_C5 c graphC5).mp hc

theorem hasBalancedRainbowProperty_House : HasBalancedRainbowProperty graphHouse := by
  refine ⟨366, fun t ht c => ?_⟩
  have hc := hasRainbow_House_m6 (castBalancedM card_edges_House c) rfl ht
  exact (hasRainbow_castBalancedM card_edges_House c graphHouse).mp hc

theorem hasBalancedRainbowProperty_K23 : HasBalancedRainbowProperty graphK23 := by
  refine ⟨1048, fun t ht c => ?_⟩
  have hc := hasRainbow_K23_m6 (castBalancedM card_edges_K23 c) rfl ht
  exact (hasRainbow_castBalancedM card_edges_K23 c graphK23).mp hc

/-! #### Seven Complete Infinite 2-Core Families (including full $K_{2,3}, m \ge 6$) -/

theorem hasBalancedRainbowProperty_of_core_K3 {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (S : Finset (Fin k)) (e : Fin 3 ↪ Fin k)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin 3, H.Adj (e u) (e v) → graphK3.Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hm : 3 ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H :=
  hasBalancedRainbowProperty_of_peelsFrom_core H graphK3 S e himg hadj hpeel (by omega) 1
    (fun _ ht c => hasRainbow_K3 c rfl hm ht)

theorem hasBalancedRainbowProperty_of_core_C4 {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (S : Finset (Fin k)) (e : Fin 4 ↪ Fin k)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin 4, H.Adj (e u) (e v) → graphC4.Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hm : 4 ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H :=
  hasBalancedRainbowProperty_of_peelsFrom_core H graphC4 S e himg hadj hpeel (by omega) 3
    (fun _ ht c => hasRainbow_C4_all c rfl hm (by omega) (by omega))

theorem hasBalancedRainbowProperty_of_core_K4Minus {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (S : Finset (Fin k)) (e : Fin 4 ↪ Fin k)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin 4, H.Adj (e u) (e v) → graphK4Minus.Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hm : 5 ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H :=
  hasBalancedRainbowProperty_of_peelsFrom_core H graphK4Minus S e himg hadj hpeel (by omega) 1
    (fun _ ht c => hasRainbow_K4Minus_all c rfl hm ht)

theorem hasBalancedRainbowProperty_of_core_C5 {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (S : Finset (Fin k)) (e : Fin 5 ↪ Fin k)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin 5, H.Adj (e u) (e v) → graphC5.Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hm : 5 ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H :=
  hasBalancedRainbowProperty_of_peelsFrom_core H graphC5 S e himg hadj hpeel (by omega)
    (t0_C5 H.edgeFinset.card) (fun _ ht c => hasRainbow_C5_all c rfl hm ht)

theorem hasBalancedRainbowProperty_of_core_House {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (S : Finset (Fin k)) (e : Fin 5 ↪ Fin k)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin 5, H.Adj (e u) (e v) → graphHouse.Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hm : 6 ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H :=
  hasBalancedRainbowProperty_of_peelsFrom_core H graphHouse S e himg hadj hpeel (by omega)
    (t0_House H.edgeFinset.card) (fun _ ht c => hasRainbow_House_all c rfl hm ht)

theorem hasBalancedRainbowProperty_of_core_K23 {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (S : Finset (Fin k)) (e : Fin 5 ↪ Fin k)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin 5, H.Adj (e u) (e v) → graphK23.Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hm : 6 ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H :=
  hasBalancedRainbowProperty_of_peelsFrom_core H graphK23 S e himg hadj hpeel (by omega)
    (t0_K23 H.edgeFinset.card) (fun _ ht c => hasRainbow_K23_all c rfl hm ht)

theorem hasBalancedRainbowProperty_of_core_K23_ge7 {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (S : Finset (Fin k)) (e : Fin 5 ↪ Fin k)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin 5, H.Adj (e u) (e v) → graphK23.Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hm : 7 ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H :=
  hasBalancedRainbowProperty_of_peelsFrom_core H graphK23 S e himg hadj hpeel (by omega) 1
    (fun _ ht c => hasRainbow_K23_ge7 c rfl hm ht)

theorem hasBalancedRainbowProperty_of_core_Bowtie_ge8 {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (S : Finset (Fin k)) (e : Fin 5 ↪ Fin k)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin 5, H.Adj (e u) (e v) → graphBowtie.Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hm : 8 ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H :=
  hasBalancedRainbowProperty_of_peelsFrom_core H graphBowtie S e himg hadj hpeel (by omega) 1
    (fun _ ht c => hasRainbow_Bowtie_ge8 c rfl hm ht)

theorem hasBalancedRainbowProperty_of_core_2K3_ge8 {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (S : Finset (Fin k)) (e : Fin 6 ↪ Fin k)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin 6, H.Adj (e u) (e v) → graph2K3.Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hm : 8 ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H :=
  hasBalancedRainbowProperty_of_peelsFrom_core H graph2K3 S e himg hadj hpeel (by omega)
    (t0_2K3 H.edgeFinset.card)
    (fun _ ht c => hasRainbow_2K3_ge8 c rfl hm ht)

theorem hasBalancedRainbowProperty_of_core_C6_ge9 {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (S : Finset (Fin k)) (e : Fin 6 ↪ Fin k)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin 6, H.Adj (e u) (e v) → graphC6.Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hm : 9 ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H :=
  hasBalancedRainbowProperty_of_peelsFrom_core H graphC6 S e himg hadj hpeel (by omega)
    (t0_C6_ge9 H.edgeFinset.card)
    (fun _ ht c => hasRainbow_C6_ge9 c rfl hm ht)

theorem hasBalancedRainbowProperty_of_core_C7_m11 {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (S : Finset (Fin k)) (e : Fin 7 ↪ Fin k)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin 7, H.Adj (e u) (e v) → graphC7.Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hm : H.edgeFinset.card = 11) :
    HasBalancedRainbowProperty H :=
  hasBalancedRainbowProperty_of_peelsFrom_core H graphC7 S e himg hadj hpeel (by omega) 77
    (fun _ ht c => by
      generalize H.edgeFinset.card = m at hm c
      subst hm
      exact hasRainbow_C7_m11 c rfl ht)

theorem hasBalancedRainbowProperty_of_core_Ck_ge_2k_sub_2 {N k : ℕ}
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (S : Finset (Fin N)) (e : Fin k ↪ Fin N)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin k, H.Adj (e u) (e v) → (graphCycle k).Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hk : 6 ≤ k) (hm : 2 * k - 2 ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H :=
  hasBalancedRainbowProperty_of_peelsFrom_core H (graphCycle k) S e himg hadj hpeel (by omega)
    (2 * (k - 4) * H.edgeFinset.card + (k - 4) * (k - 3) / 2)
    (fun _ ht c => hasRainbow_Ck_ge_2k_sub_2 c rfl hk hm ht)

theorem hasBalancedRainbowProperty_of_core_Ck_ge_2k_sub_3 {N k : ℕ}
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (S : Finset (Fin N)) (e : Fin k ↪ Fin N)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin k, H.Adj (e u) (e v) → (graphCycle k).Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hk : 7 ≤ k) (hm : 2 * k - 3 ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H :=
  hasBalancedRainbowProperty_of_peelsFrom_core H (graphCycle k) S e himg hadj hpeel (by omega)
    (3 * (k - 4) * H.edgeFinset.card + (k - 4) * (k - 3))
    (fun _ ht c => hasRainbow_Ck_ge_2k_sub_3 c rfl hk hm ht)

theorem hasBalancedRainbowProperty_of_core_Ck_ge_2k_sub_4 {N k : ℕ}
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (S : Finset (Fin N)) (e : Fin k ↪ Fin N)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin k, H.Adj (e u) (e v) → (graphCycle k).Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hk : 14 ≤ k) (hm : 2 * k - 4 ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H :=
  hasBalancedRainbowProperty_of_peelsFrom_core H (graphCycle k) S e himg hadj hpeel (by omega)
    (4 * (k - 4) * H.edgeFinset.card + (k - 4) * (k - 3))
    (fun _ ht c => hasRainbow_Ck_ge_2k_sub_4 c rfl hk hm ht)

theorem hasBalancedRainbowProperty_of_core_Ck_ge_2k_sub_4_ge11 {N k : ℕ}
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (S : Finset (Fin N)) (e : Fin k ↪ Fin N)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin k, H.Adj (e u) (e v) → (graphCycle k).Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hk : 11 ≤ k) (hm : 2 * k - 4 ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H :=
  hasBalancedRainbowProperty_of_peelsFrom_core H (graphCycle k) S e himg hadj hpeel (by omega)
    (8 * (k - 4) * H.edgeFinset.card + 2 * (k - 4) * (k - 3))
    (fun _ ht c => hasRainbow_Ck_ge_2k_sub_4_ge11 c rfl hk hm ht)

theorem hasBalancedRainbowProperty_of_core_Ck_ge_2k_sub_5 {N k : ℕ}
    (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (S : Finset (Fin N)) (e : Fin k ↪ Fin N)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin k, H.Adj (e u) (e v) → (graphCycle k).Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hk : 25 ≤ k) (hm : 2 * k - 5 ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H :=
  hasBalancedRainbowProperty_of_peelsFrom_core H (graphCycle k) S e himg hadj hpeel (by omega)
    (4 * (k - 4) * H.edgeFinset.card + (k - 4) * (k - 3))
    (fun _ ht c => hasRainbow_Ck_ge_2k_sub_5 c rfl hk hm ht)

/-- **No Quotient-Lexicographic Base for `K_{2, 4}` at `m = 8`** (Wave 18 corollary):
Combines `K2rSharp3rMinus2.hasRainbow_K24_contract_of_B3` (`K_{2, 4} / e ≅ B_3`) with
`BookB3Ge8.hasRainbow_B3_m8`: for every `t ≥ 406,319`, every balanced `8`-coloring of
`K_{8t + 1}` contains a rainbow `K_{2, 4} / e`, so none is `(K_{2, 4}, K_{2, 4} / e)`-free. -/
theorem no_lex_base_K24_m8 {n t : ℕ} (c : BalancedColoring n 8 t)
    (hn : n = 8 * t + 1) (ht : 406319 ≤ t) :
    HasRainbow c (TheoryOf811.graphKabContract 2 4) :=
  K2rSharp3rMinus2.hasRainbow_K24_contract_of_B3 c (BookB3Ge8.hasRainbow_B3_m8 c hn ht)

end Erdos811
