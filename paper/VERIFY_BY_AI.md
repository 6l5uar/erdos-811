# Erdős Problem #811 — Verification & Audit Ledger (`VERIFY_BY_AI.md`)

This ledger provides an exact, auditable map between every mathematical claim in [`erdos811.tex`](erdos811.tex) (Paper I) / [`erdos811_general_theory.tex`](erdos811_general_theory.tex) (Paper II) / [`erdos811_universal_laws_and_barriers.tex`](erdos811_universal_laws_and_barriers.tex) (Paper III) / [`erdos811_asymptotic_laws_and_phase_transitions.tex`](erdos811_asymptotic_laws_and_phase_transitions.tex) (Paper IV) / [`README.md`](../README.md) and its machine-checked or zero-float computational witness, cleanly separating **Tier A** (pure-kernel Lean 4.33.1) from **Tier B** (zero-float pure-`int`/`fractions.Fraction` & `SymPy` Python verifiers).

---

## 1. Verification Tiers

| Tier | Technology & Trust Base | Strict Rules | Current Audited Scope |
|---|---|---|---|
| **Tier A** | **Lean 4.33.1 + Mathlib v4.33.1** (`lean/`) | `0 sorry`, `0 native_decide`, `0 custom axiom`, `0 warnings` (`lake build --wfail`); `AxiomAudit.lean` verifies `#print axioms` $\subseteq$ `[propext, Classical.choice, Quot.sound]` | **688 `.lean` files** (**686** files under `lean/Erdos811/` + `Erdos811.lean` + `AxiomAudit.lean`; **222,330 LF lines**), **739 audited theorems** (**114** Paper I + **87** Paper II + **273** Paper III / `v2.5.0` + **265** Paper IV / `v3.0.0`, incl. **98** direct `FormalConjectures` `fc_*`/`not_fc*` bridges + 2 structural/limit bridges) |
| **Tier B** | **Pure Python Stdlib** (`int`, `fractions.Fraction`, bitmasks; `SymPy` optional for `v2_0/symbolic/`) | Zero `float` literals or `float()` assertions; independent re-enumeration and identity audits on finite balanced colorings | **22/22 fast + 1/1 heavy PASS** (`23/23` total) in `research/v3_0/run_all_verifiers.py` + **23/23 pure-stdlib PASS** in `research/v2_5/run_all_verifiers.py` + **4/4 stdlib + 7/7 `--include-symbolic` PASS** in `research/v2_0/run_all_verifiers.py` + **15/15 PASS** in `research/v1_5/run_all_verifiers.py` (11 certs) + **18** JSON certs in `research/` |

> **Label Clarification (`K5_minus_P4`):** Throughout `research/`, `research/v1_5/`, and `lean/Erdos811/K5MinusP4*`, the identifier `K5_minus_P4` (and `k5p4_*` / `graphK5MinusP4`) refers to the $5$-vertex $7$-edge graph with edge list `[(0,1),(0,2),(0,3),(1,2),(1,3),(2,4),(3,4)]` and degree sequence `(2,3,3,3,3)`, whose edge-complement in $K_5$ is $P_3 \sqcup K_2$ (`(0,4),(1,4),(2,3)`), i.e. **$K_5 - (P_3 \sqcup K_2)$**. (By contrast, deleting a $4$-vertex path $P_4$ from $K_5$ yields the fan graph $K_5 - P_4 \cong K_1 \vee P_4$ of degree sequence `(2,2,3,3,4)`, which fails the balanced rainbow property via iterated Fano powers in `TwoK3Bowtie.lean`.)

---

## 2. Tier A — Paper I (`v1.5`) & Paper II (`v2.0.0`) Pure-Kernel Lean 4.33.1 Snapshot

> **Snapshot note:** This table records the historical `v2.0.0` inventory (`540` files, `102,614` lines, `201` audited theorems). For the `v2.5.0` additions (`+112` files / `+58,646` lines / `+273` audited theorems, bringing the full library to **`652` files / `161,637` lines / `474` audited theorems**), see **Section 6** below.

Run from `lean/`:
```powershell
lake build --wfail
lake env lean AxiomAudit.lean
```

| File / Sharded Group | Files | Lines | Scope & Key Theorems |
|---|---:|---:|---|
| `Erdos811/Core.lean` | 1 | 823 | `BalancedColoring`, `order_eq`, `even_t_of_even_m`, `HasRainbow`, `PeelsFrom`, `greedy_forest_extension`, `hasBalancedRainbowProperty_of_isForest`, `theorem_A_triangle_identity`, `hasRainbow_K3` ($m \ge 3, t \ge 1$) |
| `Erdos811/Elementary.lean` | 1 | 1,881 | Uniform `hasRainbow_C4_ge5`, `hasRainbow_C4_m4` ($t \ne 2$), `hasRainbow_K4Minus_ge6`, `hasRainbow_C5_ge8`, `hasRainbow_House_ge9`, `no_lex_amplification_K23` |
| `Erdos811/K23Uniform.lean` | 1 | 1,667 | Complete zero-exception proof of `hasRainbow_K23_ge7` ($m \ge 7, t \ge 1$) via Tutte–Berge pair bound, $m \ge 8$, $m=7, t \ge 3$, $K_{15}$, and $K_8$ |
| `Erdos811/FlagBridge.lean` | 1 | 3,315 | Pure-integer ordered-5-tuple bridge: `exists_canon5`, `mem_of_checkRGSComplete`, `sum_balance_eq_zero`, `sum_rain_psd_nonneg`, `hasRainbow_of_pureLP_cert`, `hasRainbow_of_rainPSD_cert` |
| `Erdos811/FastKernel.lean` | 1 | 2,234 | Pure-kernel accelerators: `Pat5Tree`, `mem_of_checkRGSWitness`, Bell-203 trie, `rainEvalPack_eq`, `hasRainbow_of_pureLP_fast`, `hasRainbow_of_rainPSD_fast` |
| `Erdos811/Orbits5.lean` | 1 | 192 | `orbits5_complete` (RGS completeness for $m = 5$) |
| `Erdos811/Orbits6.lean` | 1 | 222 | `orbits6_complete` (RGS completeness for $m = 6$) |
| `Erdos811/Orbits7.lean` | 1 | 231 | `orbits7_complete` (RGS completeness for $m = 7$) |
| `Erdos811/Orbits8.lean` | 1 | 232 | `orbits8_complete` (RGS completeness for $m = 8$) |
| `Erdos811/CertK4Minus5.lean` | 1 | 492 | `hasRainbow_K4Minus_m5` ($m = 5$, all $t \ge 1$, $n_0 = 5$, 15 `rain` cuts) |
| `Erdos811/CertC5m5.lean` | 1 | 514 | `hasRainbow_C5_m5` ($m = 5, t \ge 375$, cert $n_0 = 1{,}875$, 17 `rain` cuts) |
| `Erdos811/CertC5m67.lean` | 1 | 861 | `hasRainbow_C5_m6` ($t \ge 31$, adm. $t \ge 32$, cert $n_0 = 183$) and `hasRainbow_C5_m7` ($t \ge 2$, cert $n_0 = 9$, sharp vs $K_8$) |
| `Erdos811/CertHouse678.lean` | 1 | 1,297 | `hasRainbow_House_m6` ($t \ge 366$, cert $n_0 = 2{,}196$), `hasRainbow_House_m7` ($t \ge 2$, cert $n_0 = 9$, sharp vs $K_8$), `hasRainbow_House_m8` (all $t \ge 1$, cert $n_0 = 5$) |
| `Erdos811/Negative.lean` | 1 | 1,150 | `noRainbow_lexProd_of_twoPercolating`, `not_hasBalancedRainbowProperty_of_base`, `isTwoPercolating_Kaaa`, `cyclic_edge_stabilizer_trivial`, `cyclic_criterion_K11_r3`, `cyclic_criterion_K777_r4`, `cyclic_criterion_K888_r3`, `eulerian_parity_cut_obstruction`, `hasRainbow_Bowtie_lexSquare_of_not_complementFree`, `ag23_no_C4`, `f2_3_no_C5`, `f2_3_no_House`, `ag25_no_K23`, `w12_*` |
| `Erdos811/TwoK3Bowtie.lean` | 1 | 4,090 | `gallai_exists_disconnected_color`, `exists_rainbow_triangle_of_color`, `erdos_lovasz_tau3_card_le_7`, `hasRainbow_Bowtie_ge8` ($m \ge 8, t \ge 1$), `hasRainbow_2K3_ge8` ($m \ge 8, t \ge t_0^{2K_3}(m)$), `f2_3_lexPow_no_2K3`, `f2_3_lexPow_no_Bowtie`, 7 negative $e=7$ theorems ($2K_3$/$\mathrm{Bowtie}$/$K_1 \vee P_4$), `w6_*` |
| `Erdos811/CkUniform.lean` | 1 | 3,037 | `hasRainbow_graphCycle6_iff`, `hasRainbow_Ck_ge_2k_sub_2` ($k \ge 6, m \ge 2k-2$), `hasRainbow_Ck_ge_2k_sub_3` ($k \ge 7, m \ge 2k-3$), `hasRainbow_Ck_ge_2k_sub_4` ($k \ge 14, m \ge 2k-4$), `hasRainbow_Ck_ge_2k_sub_4_ge11` ($k \ge 11, m \ge 2k-4$), `hasRainbow_Ck_ge_2k_sub_5` ($k \ge 25, m \ge 2k-5$), `hasRainbow_C7_m11` ($t \ge 77, n_0 = 848$) |
| `Erdos811/C6m9Plus.lean` | 1 | 740 | `hasRainbow_C6_ge9` ($m \ge 9$, exact `t0_C6_ge9`: $9\mapsto 42, 10\mapsto 26, 11\mapsto 22, 12\mapsto 21, 13..17\mapsto 20, m\ge 18\mapsto m+3$) |
| `Erdos811/C7m10.lean` + `C7m10*.lean` | 251 | 29,252 | `hasRainbow_C7_m10` ($m = 10, t \ge 1{,}266, n_0 = 12{,}661$) and `hasBalancedRainbowProperty_of_core_C7_m10` via 32,768 $K_6$-subgraph covers, 812 canonical `F_0` classes, and sharded pure-kernel DPLL refutation |
| `Erdos811/K5MinusP4Mono.lean` + `K5MinusP4*.lean` | 103 | 12,823 | `k5MinusP4_monoTri_lb` ($m = 7, t \ge 1{,}418$) and `k5MinusP4_monoTri_lb_n` ($n \ge 9{,}924$) proving $n(n-1)(n-2) < 2500 \cdot \mathrm{orderedMonoTri}(c)$, i.e. $M(c)/\binom{n}{3} > 1/2500$ for $K_5 - (P_3 \sqcup K_2)$ |
| `Erdos811/K23m6.lean` + `K23m6*.lean` | 161 | 10,168 | `hasRainbow_K23_m6` ($m = 6, t \ge 1{,}048$) and `hasRainbow_K23_m6_n` ($n \ge 6{,}288$) via Tutte–Berge ($\nu \le 2$ on `Fin 6`), Birkhoff affine form, Putinar SOS3 ($\mu_0 + \varepsilon_{\mathrm{res}} \le 57149/500000$), `H3_dir`, and 5-vertex Flag+TB Farkas contradiction |
| `Erdos811/SlackTheorems.lean` | 1 | 4,975 | `v2.0` (`Erdos811.Slack`, 24 audited): `B_α` pruning, $K_4$ ($m \ge 12$, zero exc.), union bound, vertex peeling, $\Delta$-free linear degeneracy, Reverse-Markov Long-Ear (fixed cycle spec `hasRainbow_2regular_linear_t0` + end-to-end `hasRainbow_of_longEarDecomp`), Sparse-$C_0$ $rK_{2,q}$, repaired base-$4/3$ mixed-cherry cascade, CE-LLL arithmetic |
| `Erdos811/SlackEndToEnd.lean` | 1 | 3,176 | `v2.0` (`Erdos811.EndToEnd`, 12 audited): hypothesis-free `tutte_berge_of_no_large_matching` (`SimpleGraph.tutte` + Berge universal vertices), zero-exc. $K_{2,r}$ ($m \ge 3r-1$) & $B_r$ ($m \ge 3r$), $rK_{2,q}$, finite-`Finset` LLL (`hasRainbow_of_lll`, `hasRainbow_clique_lll`), DeepMind `FormalConjectures` `811.lean` equivalence bridge |
| `Erdos811/CollisionNegative.lean` | 1 | 3,160 | `v2.0` (`Erdos811.CollisionNegative`, 13 audited): odd-$D_N$ free action, Bonferroni pair/triple bounds (`N_2`, `N_3`), disproof of $K_{6,6,6}$ ($N=649, r=3$, `not_hasBalancedRainbowProperty_K666`, `not_fcHasRainbowProperty_K666`), and $K_{10}$ ($N=271$) sharpening |
| `Erdos811/TheoryOf811.lean` | 1 | 4,354 | `v2.0` (`Erdos811.TheoryOf811`, 16 audited): sharp Dirac 2-percolation ($\delta > v/2$), $\mathbb{F}_2^{2j+1}$ triangle-decomp holes, $K_{a,b}$ quotient amplification, universal Dirac $v \ge 34$ disproof, and $K_{a,a}$ ($a \ge 12$) disproof |
| `Erdos811/TheoryOf811Extensions.lean` | 1 | 6,835 | `v2.0` (`Erdos811.TheoryOf811Ext`, 11 audited): $\mathbb{F}_2^d$ Eulerian 2-perc. $e(C) \in \{2^d-2, 2^d-3\}$ holes & $K_5 \sqcup \frac{2^{2j}-13}{3}K_3 \sqcup 2K_2$, 5-line zero-exc. $K_{a,b}$ upper bound, $K_{6,b}$ ($b \ge 80$) disproof, Dirac boundary $\delta \ge v/2$ quotient classification + $v \ge 38$ (non-prism) / $a \ge 53$ (prisms) / $v \ge 106$ (exception-free) |
| `Erdos811/DegeneracyTransition.lean` | 1 | 4,209 | `v2.0` (`Erdos811.DegeneracyTransition`, 11 audited): $d=2$ $\mathbb{F}_p^2$ $K_{2,(p^2-1)/4}$ ($K_{2,6}$ planar, treewidth 2, $m=12$), $d=3$ $\mathbb{F}_2^{2j}$ $K_{3,5}$ ($m=15$), $d=4$ $\mathbb{F}_3^{2j}$ $K_{4,10}$ ($m=40$), Polygon 1-factorization `exists_rainbow_free_oneFac_two_of_bound` & $K_{5,b}$ (all odd $b \ge 67$), and sharpened $K_{a,a}$ ($a \ge 11$, $K_{11,11}$ at $r=3, N=364$) |
| `Erdos811.lean` | 1 | 443 | Master unified exports (Paper I 2-core lifting + Paper II `v2.0` imports) |
| `AxiomAudit.lean` | 1 | 241 | `#print axioms` audit on **201** exported theorems (`[propext, Classical.choice, Quot.sound]`) |
| **Total** | **540** | **102,614** | **540 `.lean` files (538 in `Erdos811/`) — 201 audited theorems (`lake build --wfail`)** |

---

## 3. Tier B — Zero-Float `v1.5` Verification Suite (`15/15 PASS`)

Run from repo root:
```powershell
python research/v1_5/run_all_verifiers.py
```

| # | Script (`research/v1_5/`) | Certificate (`certs/`) | Verified Claim & Exact Audited Constants | Log (`research/v1_5/logs/`) |
|---:|---|---|---|---|
| 1 | `verifiers/verify_k23_m6_exact.py` | `k23_m6_sharpened_cert.json` | **$K_{2,3}$ ($m=6$) POSITIVE (promoted to Tier A: `K23m6.lean`)**: **$t_0 = 1{,}048, n_0 = 6{,}288$** ($n = 6t+1 \ge 6{,}289$); Tutte–Berge $\nu \le 2$ (91 maximal, 4 orbits), `H3_dir` (`1,100` orbits), Birkhoff affine form, Putinar SOS3 ($\mu_0 + \varepsilon_{\mathrm{res}} \le \mu_{\mathrm{cert}} = 57149/500000$), $\Delta = 1574942370739259/1500000000000000 > 0$, $\mathrm{AG}(2,5)$ audit | `verify_k23_m6_sharpened.log` |
| 2 | `verifiers/verify_c6_m8_exact.py` | `c6_m8_rigorous_cert.json` | **$C_6$ ($m=8$) POSITIVE (Tier B)**: sharp even **$t_0 = 6{,}722, n_0 = 53{,}777$**; 15 intersecting 3-graphs on $[7]$, 7 non-Fano $\tau=3$ duals ($t \ge 426$), two `16,640`-row stability matrices ($g_* \in \{0,1\}$), `30/30` order-8 exponent-2 loops $= \mathbb{F}_2^3$ ($0, 360, 48$ defect paths), $K_{17}/K_{33}$ audits | `verify_c6_m8_exact.log` |
| 3 | `verifiers/verify_k3c4_m7_exact.py` | `k3c4_m7_rigorous_cert.json` | **$K_3 \sqcup C_4$ ($m=7$) POSITIVE (Tier B)**: **$t_0 = 1{,}285{,}577{,}868, n_0 = 8{,}999{,}045{,}077$**; 15/15 cycle-type hierarchy, 9 B&B trees (`3,119` nodes, `1,552` Farkas leaves, $t_{\text{tree}} = 2{,}613{,}418$), Orbit A/B/C/D duals (`21,168` Orbit D duals), cyclic $K_{15}$ audit | `verify_k3c4_m7_exact.log` |
| 4 | `verifiers/verify_k5p4_m7_mono_exact.py` | `k5p4_m7_mono_cert.json` | **$K_5 - (P_3 \sqcup K_2)$ (`K5_minus_P4`, $m=7$, promoted to Tier A: `K5MinusP4Mono.lean`)**: **$M(c)/\binom{n}{3} > 1/2500$** for all $n \ge 9{,}924$ (balanced $n = 7t+1 \ge 9{,}927, t \ge 1{,}418$); `1,222` free orbits, exact $LDL^T \ge 0$ on `bi/mono/rain` ($343\times 343$) & `v1` ($196\times 196$), cyclic $K_{15}$ audit | `verify_k5p4_m7_mono_exact.log` |
| 5 | `verifiers/verify_c7_ck_uniform_exact.py` | *(pure math)* | Audits $C_k$ ($m \ge 2k-2, 2k-3, 2k-4$) and sharpened $C_7(11)$ **$t_0 = 77$ ($n_0 = 848$)** (Tier A: `CkUniform.lean`) + cyclic $K_{23}, K_{25}, K_{27}$ audits | `verify_c7_ck_uniform_exact.log` |
| 6 | `verifiers/verify_c7_m10_exact.py` | `c7_m10_rigorous_cert.json` | **$C_7$ ($m=10$) POSITIVE (promoted to Tier A: `C7m10.lean`)**: **$t_0 = 1{,}266, n_0 = 12{,}661$**; one explicit `12`-bit minimal bipartite cover for each of the `32,768` ($2^{15}$) subgraphs of $K_6$, `812` canonical $F_0$ classes, `288,476` zero-search proof tree nodes, Case A/B/C polynomials, cyclic $K_{21}$ audit | `verify_c7_m10_exact.log` |
| 7 | `verifiers/verify_ck_2k4_complete_and_percolor_exact.py` | *(pure math)* | Closes **$C_8(12)$ ($t_0=3{,}242$)**, **$C_9(14)$ ($t_0=6{,}922$)**, **$C_{10}(16)$ ($t_0=749$)**; Per-Color Saving onsets $d=1..10$ and $k=400$ slope $753/400 < 1.883$; $K_{25}, K_{29}, K_{33}$ audits | `verify_ck_2k4_complete_and_percolor_exact.log` |
| 8 | `verifiers/verify_c6_m7_flag6_fano_exact.py` | `c6_m7_flag6_fano_cert.json` | Precursor conditional `Flag6` $C_6(m=7)$ certificates (`K3_Orb14_Fano`, `P3_Orb14_Fano`, `P3_Orb13_K6lift`) + $K_8$ identity audit | `verify_c6_m7_flag6_fano_exact.log` |
| 9 | `verifiers/verify_c6_m7_flag6_all3_exact.py` | `c6_m7_flag6_all3_cert.json` | Precursor remaining 3/6 conditional `Flag6` $C_6(m=7)$ regimes (`P3_Orb11_6666222`, `K3_Orb13_K6lift`, `K3_Orb11_6666222`) + $K_8$ audit | `verify_c6_m7_flag6_all3_exact.log` |
| 10 | `verifiers/verify_c6_m7_unconditional_exact.py` | `c6_m7_unconditional_cert.json` | **UNCONDITIONAL $C_6$ ($m=7$) POSITIVE**: sharp **$t_0 = 19, n_0 = 134$**, asymp $\rho_{C_6} \ge 26/2813 \approx 0.9243\%$; `1,281` $K_5$ orbits, `30,408` compressed rows, **`3,198,993`** deduped (`4,133,046` ub) extensions (`g_min_int = +52`, `0` violators); + **`C_6 + pendant`** & **`C_6 \sqcup K_2`** ($e=7$) | `verify_c6_m7_unconditional_exact.log` |
| 11 | `verifiers/verify_core6_222233a_m7_unconditional_exact.py` | `core6_222233a_m7_unconditional_cert.json` | **UNCONDITIONAL `Core6_222233a` ($m=7$) POSITIVE**: sharp **$t_0 = 20, n_0 = 141$**, asymp $\rho \ge 47/8025 \approx 0.5857\%$; **`5,896,078`** deduped (`7,507,531` ub) extensions (`g_min_int = +282`, `0` violators); $K_8$ & $K_{15}$ audits | `verify_core6_222233a_m7_unconditional_exact.log` |
| 12 | `verifiers/verify_ck_spectral_mobius_exact.py` | *(pure math)* | **Distinct-Block Spectral Möbius**: $m=2k-5$ for ALL $13 \le k \le 24$ ($C_{13}(21)$ $t_0=8{,}303$, $C_{14}(23)$ $t_0=4{,}945$, bridging to `CkUniform.lean` for $k \ge 25$); $m=2k-6$ for ALL $k \ge 15$ ($15 \le k \le 26$ + induction $k \ge 26$; $C_{15}(24)$ $t_0=9{,}878$, $C_{26}(46)$ $t_0=15{,}178$), **$c_* < 1.385$** ($277/200$), 2-regular $2C_8 \dots 2C_{35}$, expander $\lambda_*(k,k) \ge 0.51413 > 1/2$ | `verify_ck_spectral_mobius_exact.log` |
| 13 | `verifiers/verify_ck_sos_exact.py` | `ck_sos_exact_cert.json` | **18 MultiDeg PSD Cycle Theorems** covering $m=2k-5$ ($7 \le k \le 12$), $m=2k-6$ ($7 \le k \le 14$), and sub-$2k-6$ ($m=2k-7$) points $C_8(9)$ ($t_0=1{,}103$) and $C_9(11)$ ($t_0=623$), plus $C_5(6), C_6(9), C_7(8)$ ($t_0=700$), $C_{10}(14)$ ($886$), $C_{11}(16)$ ($1{,}046$), $C_{12}(18)$ ($4{,}923$, adm. even $4{,}924$), $C_{13}(20)$ ($10{,}854$), $C_{14}(22)$ ($18{,}848$); + **Universal Commuting-Diagonal Spectral Barriers** | `verify_ck_sos_exact.log` |
| 14 | `verifiers/verify_c8_m8_exact.py` | `c8_m8_exact_cert.json` | **$C_8$ ($m=8$) Level-5 Pure-Spectral POSITIVE**: `13` irrep blocks ($P^2 = P$), `176` rank-1 terms, **`ratio_0 = 0.9973260 < 1`**, sharp factorized **$t_0 = 17{,}863, n_0 = 142{,}905$** (loose $t_0 = 94{,}951$) | `verify_c8_m8_exact.log` |
| 15 | `builders/phase7_c6_m8_m9_breakthrough.py` | *(pure math)* | $C_6$ ($m \ge 9$) `t0_C6_ge9` check + $m=8$ 7 non-Fano duals + $40,320$ $S_8$ permutation classification ($8$ zero-escape translations) | `phase7_c6_m8_m9.log` |

---

## 4. Base `research/` Exact Suite & Barrier Diagnostics

- **18 Base JSON Certificates (`research/audit_all_certs.py` & `research/audit_classA_reduction_certs.py`):** 14 core 5-vertex certificates (7 starred certificates additionally verified in Lean 4.33.1) + 4 Class A reduction certificates (`orbit1_4v_lp`, `orbit6_4v_lp`, `F9_4v_sdp`, `orbit13_5v_rain1cut`), all audited in zero-NumPy `Fraction` arithmetic.
- **Exhaustive Census & Structural Scripts (`research/`):** `verify_k13_complement_free.py` (`34,345` nodes), `verify_constructions_and_census.py` ($e(G) \le 6$ census), `verify_review_breakthroughs.py` (Convex-Mixture No-Go, cyclic $r$-partitions, finite defect bounds), `verify_2k3_bowtie_breakthroughs.py` ($e(G)=7$ 177-graph Fano census, `W_8^Fano`, `K_13` direct Bowtie-free UNSAT `295,405` nodes, `CORE7` UNSAT `26,208` nodes, `N=12` Class A profiles).
- **Barrier Diagnostics (`research/v1_5/logs/` & `research/v1_5/README.md`):**
  - **Universal Commuting-Diagonal Spectral Barrier (`verify_ck_sos_exact.py`):** $\ge 1$ (blocks pure spectral proofs) at $C_5(5) \ge 16/9$, $C_6(8) \ge 1$, $C_7(7) \ge 81/32$, $C_9(9) \ge 2048/625$, $C_{11}(11) \ge 15625/3888$, $C_{12}(12) \ge 171875/117649$, and all $k \equiv 2 \pmod 4$ at $m = k + 2$ ($= 1$); $< 1$ at $C_8(8)$ ($567/625 = 0.9072$).
  - **Numerical `Flag6` Pure-LP Barrier Diagnostics ($\lambda = 0$ L-BFGS / LSQR, outside Tiers A & B):** Nonzero floating-point residuals (diagnostic evidence, not exact zero-residual rational proofs) across the six remaining $v \le 6$ $m=7$ targets (excluding $C_7$): $K_4$ ($\|Ap\|_2 = 2.18\times 10^{-5}$, `5,701,792` exts), $K_5 - (P_3 \sqcup K_2)$ ($2.91\times 10^{-5}$ for $M \ge 0$, `1,222` free $K_5$, `6,383,962` exts; **$6.70\times 10^{-7}$ even at $M = 0$**, `3,598,723` exts), $K_2 + \overline{K_3}$ ($9.23\times 10^{-5}$, `7,281,406` exts), `Core6_222224` ($2.84\times 10^{-5}$, `6,099,117` exts), `Core6_222233b` Domino ($1.11\times 10^{-5}$, `6,457,636` exts), and `Core6_222233c` $\Theta(2,2,3)$ ($2.80\times 10^{-5}$, `6,223,837` exts).
  - **Class A Abelian/Equivariant & Non-Abelian Cayley Probes:** Exact UNSAT on $\mathbb{Z}_{25}, \mathbb{Z}_5^2, \mathbb{Z}_{37}, \mathbb{Z}_{49}, \mathbb{Z}_7^2$ (`FORB_FA`) and $K_{25}$ (`Z3/Z6/S3 trivial`, `Z6->ord2`), $K_{25}$ LNS `best_bal0_FORB = 473`, and zero rainbow-free Cayley witnesses on $D_{22}, D_{36}, S_3 \times S_3, \mathbb{Z}_{19} \rtimes \mathbb{Z}_3$ across all 11 $e(G)=7$ targets that were open prior to our `Flag6` breakthroughs (`C_6 + pendant`, `C_6 \sqcup K_2`, `Core6_222233a`, and the 8 still-open graphs) (`probe_spectral_and_nonabelian_frontier.log`, `probe_k25_equivariant_bitmask.log`, `probe_classA_k25_k37_equivariant.log`, `probe_k25_w6_w12_lns.log`).

---

## 5. Tier B — `v2.0` General Structural Theory Suite (`research/v2_0/`, 7/7 PASS)

Run from repo root:
```powershell
python research/v2_0/run_all_verifiers.py                    # 4/4 pure-stdlib PASS
python research/v2_0/run_all_verifiers.py --include-symbolic # 7/7 with SymPy PASS
```

| # | Script (`research/v2_0/`) | Deps | Verified Claims & Exact Audited Constants | Log (`research/v2_0/logs/`) |
|---:|---|---|---|---|
| 1 | `verifiers/verify_k666_collision_exact.py` | stdlib | Odd-$D_N$ free-action audit, $N_2/N_3$ brute-force audit ($N \in \{23,25,29,31\}$, 72 Pair + 20 Triple checks), $K_{6,6,6}$ ($N=649, r=3$, ratio $0.9740890005 < 1$), $K_{10}$ ($N=271$, 1-nbr $0.768192$, tri-block $0.452201$) | `verify_k666_collision_exact.log` |
| 2 | `verifiers/verify_theory_of_811_exact.py` | stdlib | $Q(K_{a,b}) = \{\text{single}, K_{a,b}, K_{a,b}/e\}$, $K_{13,13}$ ($0.002129$), $K_{12,12}$ ($0.619523$), zero-gap matching laws $m_0(K_k) = \Theta(k^3/\ln k)$ & $m_0(K_{a,a}) = \Theta(a^3/\ln a)$, Dirac $v \ge 34$ ($0.004249$), $\mathbb{F}_2^{2j+1}$ holes | `verify_theory_of_811_exact.log` |
| 3 | `verifiers/verify_theory_of_811_v2_exact.py` | stdlib | $\mathbb{F}_2^d$ double extension ($e(C) \in \{2^d-2, 2^d-3\}$, $K_5 \sqcup \frac{2^{2j}-13}{3}K_3$), $K_{6,b}$ ($b \ge 80$, $0.830496$), $K_{a,b}$ upper bound, Dirac boundary ($v \ge 38$ non-prism, $a \ge 53$ prism, $v \ge 106$ exception-free), LogDeg ($v \ge 418$), Paley $P_q$ ($q \ge 37$), $K_{2^7}$ ($m=84$) | `verify_theory_of_811_v2_exact.log` |
| 4 | `verifiers/verify_degeneracy_transition_exact.py` | stdlib | $d=2$ $\mathbb{F}_p^2$ ($K_{2,6}$ at $m=12$, Goal 2 bracket $[3b-4, 3b-1]$, zero $\mathbb{F}_q^d/H$ hits at $m \in \{8,10\}$), $d=3$ $\mathbb{F}_2^{2j}$ ($K_{3,5}$ at $m=15$, $K_{5,51}$), $d=4$ $\mathbb{F}_3^{2j}$ ($K_{4,10}$ at $m=40$), $d=5$ Polygon 1-factorization ($K_{5,b}$ odd $b \ge 67$, $K_{5,65}$), $K_{11,11}$ ($r=3, N=364, 0.849778 < 1$) | `verify_degeneracy_transition_exact.log` |
| 5 | `symbolic/verify_b_alpha_theorems.py` | `sympy` | `B_α` general theorems 1–3, $K_4$ ($m \ge 12$ vs $13$), optional `--lp-scan` (`numpy`, `scipy`) | `verify_b_alpha_theorems.log` |
| 6 | `symbolic/verify_6_weapons_exact.py` | `sympy` | Multiplicative vertex-peeling table ($K_4, K_5, K_6, e=7$ cores), `B_α` super-extensions, Long-Ear, $\Delta$-free Theorem 2, Tutte–Berge $K_{2,r}/B_r$, augmenting cascade | `verify_6_weapons_exact.log` |
| 7 | `symbolic/verify_4_breakthroughs_exact.py` | `sympy` | Reverse-Markov Long-Ear ($19{,}404$ cases), Sparse-$C_0$ $rK_{2,q}$ ($400$ pairs), Mixed-Cherry $O_k(\sqrt{r\ln r})$ cascade ($rK_3, k=4..6$), independent-map CE-LLL ($K_5..K_{60}$ & $\Delta=3,4,5$-regular) | `verify_4_breakthroughs_exact.log` |

---

## 6. Tier A — Paper III (`v2.5.0`) Pure-Kernel Lean 4.33.1 Modules

Companion Paper III: [`erdos811_universal_laws_and_barriers.pdf`](erdos811_universal_laws_and_barriers.pdf) ([`.tex`](erdos811_universal_laws_and_barriers.tex), 34 pages, `0` errors, `0` warnings, `0` overfull hboxes, `178/178` Lean IDs cross-checked).

Counts below match `wc -l` and `lean/AxiomAudit.lean` at `v2.5-dev` commit `f9c501b` (the historical Paper I + II snapshot at tag `v2.0.0` was `540` files / `102,614` lines / `201` audited theorems; after adding `v2.5.0` exports to `Erdos811.lean` and `AxiomAudit.lean`, those `540` files total `102,991` lines, so `102,991 + 58,646 = 161,637` lines across `652` files).

| Lean Module / Bundle (`lean/Erdos811/`) | Files | Lines | Audited | Primary Role (`v2.5.0`) |
|---|---:|---:|---:|---|
| `LinearDegeneracy.lean` | 1 | 2,630 | 18 | Uniform $O(de)$ (`3.733de`, planar `16.49e`), $K_k$ ($\lceil \frac{3}{2}k^3\rceil$), end-to-end $rK_3$ ($m \ge 4r+8$) |
| `PolygonExtensions.lean` | 1 | 2,164 | 12 | $K_{10}$ ($N=136$), $K_{4,7,7}$, $K_{5,6,7}$, odd $K_{7,b}$ ($b \ge 23$), $K_{9,b}$ ($b \ge 15$), $K_{11,b}$ ($b \ge 11$) |
| `BowtieStability.lean` | 1 | 2,151 | 4 | Zero-exception $\mathrm{Bowtie}$ ($m=6$) $W_{\mathrm{cut}}(3,3) \ge \frac{19}{28819} > \frac{3}{5000}$ ($t \ge 1$) |
| `BowtieWave3.lean` | 1 | 1,381 | 4 | $\mathrm{Bowtie}$ $W_{\mathrm{cut}}(3,3) \ge 3/20$ ($t \ge 1$) & $W_{\mathrm{cut}}(3,3) \wedge M=0$ infeas ($t \ge 377$) |
| `BowtieOneVertexRigidity.lean` | 1 | 1,013 | 13 | Wave 15+19: `3/13` uncond. / `6/13` `M=0` classes (`332/1,024`) & $W_{33}$ `6/9 -> 3/9` rigidity ($t \ge 1$) |
| `K5bAllIntegers.lean` | 1 | 3,213 | 27 | Self-contained $K_{5,b}$ occupancy/Schur/Collatz–Wielandt & high-deg `r=2,3` core |
| `ProjectiveBipartite.lean` | 1 | 1,889 | 21 | Coordinate-free $\mathbb{F}_q^D/H$ $K_{2,q+1}$ ($q \equiv 1 \pmod 4$), $\mathbb{F}_2^d$ $K_{3,b}$, cond. Füredi $K_{a,b}$ |
| `PolygonCC.lean` | 1 | 2,706 | 12 | Zero-SNF Polygon CC-occupancy odd $K_{5,b}$ ($b \ge 59$) |
| `PolygonWave6b.lean` | 1 | 1,176 | 13 | Maximal-Sidon $L_{\mathrm{tight}}(s) = 3\binom{s+1}{3}$, sound 5-set `P3_poly`, $K_{5,5,9}, K_{5,7,7}, K_{4,7,9}$ |
| `CantelliWave78.lean` | 1 | 2,911 | 18 | Restricted-domain DS, airtight cascade, $K_{5,5,7}, K_{3,6,9}, K_{4,5,9}, K_{5,5,8}, K_{3,7,9}$ |
| `CantelliCyclicWave78.lean` | 1 | 4,570 | 15 | Even-$m$ $K_{5,6,8}, K_{4,7,8}$, prisms $a \ge 52$, Dirac boundary $v \ge 104$ (non-prism $v \ge 35$) |
| `PolygonWave8.lean` | 1 | 3,606 | 12 | Zero-SNF generic-degree stratification odd $K_{5,b}$ ($b \ge 43$) |
| `AbelPotential.lean` | 1 | 1,535 | 14 | Discrete Abel potential (`2.7275de`, `d=2: 3.8052e`, `d=3: 6.4650e`, `d=4: 9.1852e`, planar `11.9085e`) |
| `TreeQuotientUniversal.lean` | 1 | 3,257 | 7 | Schröder `A000311` EGF majorant, prisms $a \ge 15$, unconditional Dirac boundary $v \ge 35$ |
| `TreeQuotientLaw.lean` | 1 | 2,348 | 11 | Universal TQ density ($e \ge \lceil v^2/4\rceil$ [$v \ge 57$], $\rho=1/2$ [$v \ge 58$]) & $>50\%$ failed ($v \ge 59$) |
| `UniversalLawsTierA.lean` | 1 | 1,700 | 17 | Universal slack LB, $4v\ln v$ ($v \ge 100$), $\rho = 1/4$ ($135$), $\rho = 1/10$ ($380$), labeled/FC/unlabeled 0–1 Law |
| `ZeroDensityBarriers.lean` | 1 | 1,162 | 12 | Exact 2-core spectrum equivalence & `Latin(Z_2^d)` zero-density barriers ($W_4, K_5-P_3, K_{3,3}-e, \Theta(2,2,4)$) |
| `PolygonAbelianBarriers.lean` | 1 | 1,720 | 17 | Zero-repair-edge `PolygonBlowup(𝔽_p^d, s)`, $K_{2,(3^d-1)/2}+e$ (incl. $K_{2,4}+e$), $G_{9,b}$, Book $B_4$ |
| `K2rSharp3rMinus2.lean` (+ root) | 1 | 909 | 8+1 | Sharp $K_{2,r}$ ($m=3r-2, t \ge 3$), `AG(d,3)` $t=2$ sharpness, $K_{2,4}/e \cong B_3$ (`no_lex_base_K24_m8`) |
| `K4Ge9.lean` bundle | 5 | 3,401 | 6 | $K_4$ for all $m \ge 9$ ($m \ge 10$: $t_0=1$; $m=9$: $t_0=487$) |
| `K5MinusP4Ge8.lean` bundle | 5 | 2,748 | 7 | $K_5-(P_3 \sqcup K_2)$ for all $m \ge 8$ ($m \ge 9$: $t_0=1$; $m=8$: $t_0=22$) |
| `BookB3Ge8.lean` bundle | 83 | 10,456 | 4 | Book $B_3 = K_2+\overline{K_3}$ for all $m \ge 8$ ($m \ge 9$: $t_0=1$; $m=8$: $t_0=406{,}319$) |
| **`v2.5.0` New Total** | **112** | **58,646** | **273** | **30 logical modules (22 entries incl. root export)** |
| Paper I (`v1.5`) + Paper II (`v2.0.0`) | 540 | 102,991 | 201 | 114 Paper I + 87 Paper II (incl. `Erdos811.lean` / `AxiomAudit.lean`) |
| **Full `Erdos811` Library** | **652** | **161,637** | **474** | **51 direct `FC` bridges, `0 sorry`, `0 native_decide`, standard axioms only** |

---

## 7. Tier B — Paper III (`v2.5.0`) Pure-Stdlib Zero-Float Suite (`research/v2_5/`, `23/23 PASS`)

Run from repo root:
```powershell
python research/v2_5/run_all_verifiers.py                    # 23/23 pure-stdlib PASS
python research/v2_5/run_all_verifiers.py --include-diagnostics # + Stage 2 probes
```

| # | Script (`research/v2_5/verifiers/`) | Verified Claims & Exact Audited Constants | Log (`research/v2_5/logs/`) |
|---:|---|---|---|
| 1 | `verify_c1_c2_exact.py` | Track C1 ($O(de)$, planar `16.49e`, `4`-deg `12.75e`, `3`-deg `9e`, `2`-deg `5.237e`, $K_k$ `3/2 k^3`) & C2 ($rK_3$ `m>=4r+8`, cascade) | `verify_c1_c2_exact.log` |
| 2 | `verify_polygon_extensions_exact.py` | Wave 2: $K_{10}$ ($N=136$), $K_{4,7,7}$, $K_{5,6,7}$, odd $K_{7,b}/K_{9,b}/K_{11,b}$ | `verify_polygon_extensions_exact.log` |
| 3 | `verify_bowtie_nonW33_exact.py` | Wave 2: $\mathrm{Bowtie}$ ($m=6$) non-$W_{33}$ `Flag5+PSD` stability cert (`t0=1`, $\rho \ge 19/28819$) | `verify_bowtie_nonW33_exact.log` |
| 4 | `verify_bowtie_wave3_exact.py` | Wave 3: 4-block $W_{33} \ge 14/25$ (`64` cuts), $W_{33}\wedge M=0$ infeas, $M=0\wedge K_4$-free infeas, $K_4$-free $\Rightarrow M \ge 1/600$ | `verify_bowtie_wave3_exact.log` |
| 5 | `verify_k5b_snf_classify_exact.py` | Wave 4: citation-free exact integer SNF classification of $|D|+|S|\le 22$ 5-sets | `verify_k5b_snf_classify_exact.log` |
| 6 | `verify_k5b_all_integers_exact.py` | Wave 4: 100% zero-float $K_{5,b}$ all-integers disproof ($b \ge 73{,}465$, $K_{5,b}$ & $K_{5,b}/e$) | `verify_k5b_all_integers_exact.log` |
| 7 | `verify_bowtie_wave3_rain_lean_exact.py` | Wave 3b: `rain`-only Lean 4 certs $W_{33} \ge 3/20$ (`t0=1`) & $W_{33}\wedge M=0$ infeas (`t0=377`) | `verify_bowtie_wave3_rain_lean_exact.log` |
| 8 | `verify_fqd_mod_H_k2b_exact.py` | Wave 5: unified $\mathbb{F}_q^D/H$ projection-fiber $K_{2,b}$ (`50` zero-slack $b \le 200$, $K_{2,q+1}$) | `verify_fqd_mod_H_k2b_exact.log` |
| 9 | `verify_wave5_kab_bounds_exact.py` | Wave 5: Füredi $K_{a,b}$ reduction (`9,000` checks) & $\mathbb{F}_2^d$ $K_{3,2^{d-2}+1}$ ($m_0 \ge 4b-4$) | `verify_wave5_kab_bounds_exact.log` |
| 10 | `verify_polygon_cc_k5b_exact.py` | Wave 6a: Polygon CC-occupancy odd $K_{5,b}$ ($b=59..65$, zero SNF) | `verify_polygon_cc_k5b_exact.log` |
| 11 | `verify_wave6b_max_sidon_tripartite_exact.py` | Wave 6b: Maximal-Sidon 3-stratum + `N_2eq` odd $K_{5,b}$ ($b \ge 47$), $K_{7,b}$ ($b \ge 21$); $K_{5,5,9}, K_{5,7,7}, K_{4,7,9}$ | `verify_wave6b_max_sidon_tripartite_exact.log` |
| 12 | `verify_wave7_master_exact.py` | Wave 7 (hardened): $K_{a,b}$ Shearer/$K_{20,b}$ evidence (`87` patterns), airtight $rK_3$ cascade, true-$M$ Polygon DS | `verify_wave7_master_exact.log` |
| 13 | `verify_wave8_master_exact.py` | Wave 8 (hardened): restricted-domain DS tripartite/prisms, Dirac `v>=104`, generic-deg odd $K_{5,43..57}$ | `verify_wave8_master_exact.log` |
| 14 | `verify_wave9_grand_universal_laws_exact.py` | Wave 9 (hardened): uniform-$\alpha$ degeneracy, Schröder `A000311` EGF, prisms $a \ge 15$, Dirac $v \ge 35$, Markov-$K$ | `verify_wave9_grand_universal_laws_exact.log` |
| 15 | `verify_wave10_crowning_universal_laws_exact.py` | Wave 10 (hardened): Abel `K=200` potential, gap-free log-degree, $>50\%$ 0–1 law ($v \ge 59$), `4 ln v` LB (`c0=1/17`), Dirac `35..56` | `verify_wave10_crowning_universal_laws_exact.log` |
| 16 | `verify_k4_m9_m10_m11_exact.py` | Wave 11: $K_4$ for $m \in \{11,10\}$ (`t0=1`) & $m=9$ (`t0=487`) 5-val `rain5` certs | `verify_k4_m9_m10_m11_exact.log` |
| 17 | `verify_k5p4_ge8_exact.py` | Wave 12: $K_5-(P_3\sqcup K_2)$ all $m \ge 8$ (`m>=9`: `t0=1`, `m=8`: `t0=22`) 5-val `rain5` certs | `verify_k5p4_ge8_exact.log` |
| 18 | `verify_b3_m8_exact.py` | Wave 12/12b: Book $B_3$ $m=8$ (`t0=406,319, n0=3,250,553`) exact `TB-PSD+Flag5` cert | `verify_b3_m8_exact.log` |
| 19 | `verify_bowtie_1v_6classes_exact.py` | Wave 15: $\mathrm{Bowtie}$ ($m=6$) 6 all-$t$ 1-vertex palette-class eliminations (`332/1,024` under `M=0`) | `verify_bowtie_1v_6classes_exact.log` |
| 20 | `verify_latin_z2d_zero_density_exact.py` | Wave 16: `Latin(Z_2^d)` balanced colorings & zero-density barriers for `m=8` graphs | `verify_latin_z2d_zero_density_exact.log` |
| 21 | `verify_polygon_abelian_barriers_exact.py` | Wave 17: zero-repair-edge `PolygonBlowup(𝔽_p^d, s)`, $K_{2,(3^d-1)/2}+e$, $G_{9,b}$, Book $B_4$ | `verify_polygon_abelian_barriers_exact.log` |
| 22 | `verify_k2r_3r_minus_2_exact.py` | Wave 18: sharp $K_{2,r}$ at $m=3r-2, t \ge 3$, `AG(d,3)` $t=2$ sharpness, $K_{2,4}$ ($m=10$) & $K_{2,4}/e \cong B_3$ | `verify_k2r_3r_minus_2_exact.log` |
| 23 | `verify_bowtie_wcut_3of9_exact.py` | Wave 19: $\mathrm{Bowtie}$ ($m=6$) $W_{\mathrm{cut}}(3,3)$ 1-vertex `6/9 -> 3/9` rigidity (all $t \ge 1$) | `verify_bowtie_wcut_3of9_exact.log` |

---

## 8. Tier A — Paper IV (`v3.0.0`) Pure-Kernel Lean 4.33.1 Modules

Companion Paper IV: [`erdos811_asymptotic_laws_and_phase_transitions.pdf`](erdos811_asymptotic_laws_and_phase_transitions.pdf) ([`.tex`](erdos811_asymptotic_laws_and_phase_transitions.tex), 26 pages, `0` errors, `0` warnings, `0` overfull hboxes, `202/202` Lean IDs and `18/18` bibliography entries verified).

Counts below match exact LF-delimited (`wc -l`) file line counts and `lean/AxiomAudit.lean` at the `v3.0.0` release head (`Erdos811.lean` and `AxiomAudit.lean` grew by `382` lines from Paper III's `161,637` to `162,019` to register the `v3.0.0` modules, so `162,019 + 60,311 = 222,330` lines across `688` `.lean` files).

| Logical Module (`lean/Erdos811/`) | Files | Lines | Audited | FC | Primary Role (`v3.0.0`, Waves 1–15) |
|---|---:|---:|---:|---:|---|
| `ConsumptionSubtractedAbel.lean` | 1 | 2,404 | 17 | 6 | `1.78de`, `3e`, `2.80e (t>=10)`, `4.50e`, `6.25e`, planar `8e` |
| `CliqueThreeQuarters.lean` | 1 | 1,000 | 4 | 2 | Cliques `ceil((3/4)k^3)` (all `t>=1`), `0.71k^3` (`k>=100`) |
| `ShearerIndep.lean` | 1 | 852 | 5 | 0 | Self-contained singularity-free Shearer bound |
| `KabMatchingLaw.lean` | 1 | 2,566 | 9 | 1 | Zero-exc. `m_0(K_{a,b}) = Theta(a^2 b / ln(a+2))` (`1/46`, `22`) |
| `VerstraeteWilson4Uniform.lean` | 1 | 2,087 | 7 | 0 | First Lean 4 VW 4-uniform (`(1/18) N (ln d / d)^(1/3)`) |
| `CliqueMatchingLaw.lean` | 1 | 1,693 | 5 | 1 | Zero-exc. `m_0(K_k) = Theta(k^3 / ln(k+2))` (`1/50`, `200,000`) |
| `CycleSpectralBarriers.lean` | 1 | 967 | 6 | 0 | `C_8(8)` unique diagonal escape; `m=k+1, k+2` barriers |
| `CyclomaticDegeneracy.lean` | 1 | 392 | 14 | 4 | `B + k = e + r_0`; bi/tricyclic; `2`-deg `2e + O(sqrt(ce))`, `d`-deg `de + 2B + O(sqrt(dBe))` |
| `SlackOneZeroDensityBarriers.lean` | 1 | 534 | 9 | 0 | Slack `+1` `Z_2^d`, `F_p^d` barriers (`Domino`, fan `K_5-P_4 = K_1 v P_4`, `C_5 u_e K_3`) |
| `GeneralOddAbelianBarriers.lean` | 1 | 954 | 15 | 1 | Odd abelian `PolygonBlowup(G,s)`, non-sqfree `B_b`, `F_7^d` |
| `JansonInequality.lean` | 1 | 911 | 4 | 0 | Finite product-Bernoulli Harris/FKG & weighted Janson |
| `CycleJansonLaw.lean` | 1 | 2,810 | 9 | 2 | Non-spectral cube-root & `O((ln k)^3)` cycle laws |
| `K24m9Rigidity.lean` (+ 3 DFS) | 4 | 5,207 | 9 | 2 | `K_{2,4}` (`m=9`): `t=1`, `K_10` 9-bad witness (Tier A; `<=8`-bad extremality Tier B), `(3,3,3)` |
| `CycleJansonExtensions.lean` | 1 | 3,059 | 13 | 2 | `12(ln m)^3/(ln ln m)^2`, `C_600`, unicyclic, all 2-regular |
| `MultipartiteMatchingLaw.lean` | 1 | 3,189 | 4 | 1 | `K_A v I_B`, full log, zero-gap `(3.2e6 de)^3 <= m^3 ln(d+2)` |
| `SlackTwoZeroDensityBarriers.lean` | 1 | 770 | 15 | 0 | Slack `+2` Eulerian barriers; universal `m_0 = 8 < 9 <= m_0^+` (`Bowtie`, `2K_3`) |
| `Flag6V3PsdCore.lean` | 1 | 774 | 12 | 1 | `Flag6 + Flag5-v3-PSD` core; `Domino` `m=7` (`t_0=4,664`) |
| `FiniteConcentration.lean` | 1 | 654 | 2 | 0 | Finite product-space Hoeffding & McDiarmid |
| `HaxellTransversal.lean` | 1 | 828 | 1 | 0 | Haxell independent transversal (`|V_i| >= max(1, 2*Delta)`) |
| `LocallySparseNibble.lean` (+ 2) | 3 | 3,850 | 1 | 0 | Iterated locally sparse nibble (`NibbleProb`, `NibbleMoments`) |
| `BipartiteSeqEmbed.lean` | 1 | 1,655 | 2 | 0 | Greedy `6de` (`t>=1`) & `C_4`-count expectation bound |
| `BipartiteLogDegeneracy.lean` | 1 | 2,847 | 3 | 1 | Zero-exc. bipartite `m_0(H) <= 1500 de / ln(d+2)` (`d_0=2^360`) |
| `ConstantSlackCycles.lean` | 1 | 6,457 | 20 | 1 | `m_0(C_k) <= k+3` (`k>=4094`); exact `m_0^+(C_{2^d-2}) = 2^d+1` (all `m >= 2^d+1`) |
| `UniversalPackingLaw.lean` | 1 | 2,532 | 20 | 6 | Slope-1 bipartite, additive `rK_k`, `chi`-chromatic packing |
| `BookSharpRigidity.lean` | 1 | 1,346 | 9 | 2 | `Book B_r` (`3r-1`) `t=1, t=2 (r!=1 mod 10)`; `AG(d,3)` `3r-2` |
| `RepairEdgeSeparation.lean` | 1 | 411 | 4 | 0 | Constructive 1-repair witness on `Latin(Z_2^d, k)` (`C_{2^d-2}`, `Domino`) |
| `AugmentingPackingLaw.lean` | 1 | 2,746 | 10 | 2 | `rC_k` (`(k+1)r+k^3`), `rK_4` (`16r+800`, asymp `5/2`) |
| `AugmentingPackingExt.lean` | 1 | 2,363 | 7 | 3 | `rK_5` (`39r+1000`), `rK_4^-` (`8r+100`), `rB_3` (`13r+200`) |
| `UniversalAugmentingPacking.lean` | 1 | 1,521 | 12 | 5 | `rK_k` slope `(k-2)C(k,2)+1` (`rK_4: 13r`, `rK_5: 31r`, `rK_6: 61r`) |
| `ConstantSlackSubdivisions.lean` | 1 | 1,729 | 9 | 3 | Subdiv. `qL+2q` (`L>=120q^2+12000`); `Theta_{L,L,L}`, `K_4`-subdiv. |
| `SharpRigidityReinforcement.lean` | 1 | 1,203 | 8 | 1 | `K_{2,4}(9)` all-`t`, `B_r` `K_1+(r-1)K_3`, `Bowtie` `(9/2)t^2` gap |
| **`v3.0.0` New Total** | **36** | **60,311** | **265** | **47** | **31 logical modules (Waves 1–15)** |
| Prior Library (Papers I–III) | 652 | 162,019 | 474 | 51 | Incl. `Erdos811.lean` / `AxiomAudit.lean` |
| **Full `Erdos811` Library** | **688** | **222,330** | **739** | **98** | **+2 structural/limit FC = 100; `0 sorry`, `0 native_decide`** |

---

## 9. Tier B — Paper IV (`v3.0.0`) Pure-Stdlib Zero-Float Suite (`research/v3_0/`, `22/22` fast + `1/1` heavy = `23/23 PASS`)

Run from repo root:
```powershell
python research/v3_0/run_all_verifiers.py                 # 22/22 fast pure-stdlib PASS (~62s)
python research/v3_0/run_all_verifiers.py --include-heavy # + C_9..C_15 exact PSD (~10-30 min)
```

| # | Script (`research/v3_0/verifiers/`) | Verified Claims & Exact Audited Constants | Log (`research/v3_0/logs/`) |
|---:|---|---|---|
| 1 | `verify_consumption_subtracted_abel_exact.py` | Wave 1: `K=200/400` certs (`1.76de`, `2.99e`, `2.78e [t>=10]`, `4.48e`, `6.22e`, `7.96e`) + `5,810` graph & `200` convexity audits | `verify_consumption_subtracted_abel_exact.log` |
| 2 | `verify_unused_color_abel_exact.py` | Wave 1: independent unused-color Abel baseline & `75/75` cherry identity audits | `verify_unused_color_abel_exact.log` |
| 3 | `verify_clique_3_4_k3_exact.py` | Wave 1: universal cliques `m_0(K_k) <= ceil((3/4)k^3)` (all `t>=1`) & `0.71k^3` (`k>=100`) | `verify_clique_3_4_k3_exact.log` |
| 4 | `verify_kab_all_ab_master_exact.py` | Wave 1: zero-exc. `(1/46)a^2b/ln(a+2) <= m_0(K_{a,b}) <= 10 a^2b/ln(a+2)`, `87/87` Type-2 patterns | `verify_kab_all_ab_master_exact.log` |
| 5 | `verify_clique_matching_law_exact.py` | Wave 3: VW 4-uniform constants, `CliqueMatchingLaw` (`1/50`, `200,000`), `loose_C4` & branch Claim 3/4 | `verify_clique_matching_law_exact.log` |
| 6 | `verify_cycle_spectral_barriers_exact.py` | Wave 4: commuting-diagonal spectral barriers for `C_k` at `m=k, k+1, k+2` | `verify_cycle_spectral_barriers_exact.log` |
| 7 | `verify_cyclomatic_degeneracy_exact.py` | Wave 4: exact cyclomatic potential identity & `2e + O(sqrt(ce))` audits | `verify_cyclomatic_degeneracy_exact.log` |
| 8 | `verify_slack1_zero_density_barriers_exact.py` | Wave 4: slack `+1` omitted-color zero-density barriers (`F_2^3`, `F_3^2`) | `verify_slack1_zero_density_barriers_exact.log` |
| 9 | `verify_general_odd_abelian_barriers_exact.py` | Wave 5: odd-order abelian `PolygonBlowup(G,s)` barriers & Book `B_b` disproofs | `verify_general_odd_abelian_barriers_exact.log` |
| 10 | `verify_cycle_janson_exact.py` | Wave 6: non-spectral Shadow–Janson cycles (cube-root & polylog `O((ln k)^3)`) | `verify_cycle_janson_exact.log` |
| 11 | `verify_k24_m9_rigidity_exact.py` | Wave 7: `K_{2,4}` (`m=9`) `(3,3,3)` dichotomy, `14` `B_4`-orbit reps, `K_10` 9-bad extremality | `verify_k24_m9_rigidity_exact.log` |
| 12 | `verify_cycle_janson_v2_exact.py` | Wave 8: compressed polylog Janson, finite `C_500..C_1000`, 2-regular & Theta graphs | `verify_cycle_janson_v2_exact.log` |
| 13 | `verify_multipartite_log_degeneracy_exact.py` | Wave 8: complete multipartite identities, Shearer `D_0`, M2 crossover & barriers | `verify_multipartite_log_degeneracy_exact.log` |
| 14 | `verify_slack2_zero_density_barriers_exact.py` | Wave 9: slack `+2` Eulerian barriers, `Z_2^d` XOR census & `m >= k+3` sharpness | `verify_slack2_zero_density_barriers_exact.log` |
| 15 | `verify_domino_m7_exact.py` | Wave 10: UNCONDITIONAL `Domino` (`m=7`) `Flag6+v3-PSD` (`64` `bi+rain` SOS, `6,457,636` exts, `0` violators, `t_0=4,664`, `4/4` graph audits) | `verify_domino_m7_exact.log` |
| 16 | `verify_bipartite_log_degeneracy_exact.py` | Wave 11: exact `PREC=10^1000` audit of `1500 de/ln(d+2)` (`d_0=2^360`) & `35/35` Haxell audits | `verify_bipartite_log_degeneracy_exact.log` |
| 17 | `verify_constant_slack_k_plus_3_exact.py` | Wave 12: hypergeometric trace moments, Young `q=16` (`k>=4094`), `Theta_{L,L,L}` (`+6`), `K_4`-subdiv. (`+12`) | `verify_constant_slack_k_plus_3_exact.log` |
| 18 | `verify_universal_packing_law_exact.py` | Wave 12: Moon–Moser/Jensen/CS, collision bound, `rK_k`, bipartite slope-1, `chi`-packing | `verify_universal_packing_law_exact.log` |
| 19 | `verify_book_sharp_rigidity_exact.py` | Wave 12: `Book B_r` (`3r-1`) Tutte–Berge (`1,067` checks), `t=1/t=2`, `AG(d,3)` (`3r-2`) | `verify_book_sharp_rigidity_exact.log` |
| 20 | `verify_augmenting_packing_and_repair_exact.py` | Wave 13: 2-for-1 augmenting packings (`rC_k, rK_4, rK_5, rK_4^-, rB_3`) & `Latin(Z_2^d)` 1-repair audits | `verify_augmenting_packing_and_repair_exact.log` |
| 21 | `verify_wave14_universal_unification_exact.py` | Wave 14: subdiv. `q*ubF2<=0.107346`, `rK_3..rK_10`, `rW_5..rW_13`, `8/8` brute-force `hom`, Track 2 diagnosis | `verify_wave14_universal_unification_exact.log` |
| 22 | `verify_wave15_rigidity_reinforcement_exact.py` | Wave 15: `K_{2,4}(9)` `t=3,7` closure, `Book B_r` `K_1+(r-1)K_3`, `Bowtie` `W_cut(3,3)` `(9/2)t^2` gap & `W_6` | `verify_wave15_rigidity_reinforcement_exact.log` |
| 23* | `verify_ck_2k_minus_7_complete_exact.py` *(heavy)* | Waves 4–5: all `8` exact PSD cycle certs (`C_9(10)..C_15(23)`) + `k>=16` Möbius tail closing `m>=2k-7` for ALL `k>=8` | `verify_ck_2k_minus_7_complete_exact.log`, `verify_ck_c15_23_exact.log` |
