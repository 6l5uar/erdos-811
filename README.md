# Erdős Problem #811 — Sharp Thresholds, Exact Finite-Graph Certificates, Structural Obstructions, and Pure-Kernel Lean 4 Formalization

A complete, self-contained mathematical, computational, and machine-checked investigation of **Erdős Problem #811** (Erdős–Tuza, 1993): characterizing which finite graphs $G$ with $m = e(G)$ edges satisfy the **balanced rainbow property** (every balanced $m$-coloring of $K_{mt+1}$ with $t \ge t_0(G)$ contains a rainbow copy of $G$).

> **Verification Status (`v2.5-dev` — Tier A vs. Tier B):**
> - **Tier A — Pure-Kernel Lean 4.33.1 (`lean/`):** **648 `.lean` files** (**646** files under `lean/Erdos811/`—including the 6 `v2.0` modules `SlackTheorems`, `SlackEndToEnd`, `CollisionNegative`, `TheoryOf811`, `TheoryOf811Extensions`, and `DegeneracyTransition`, the 15 `v2.5-dev` Wave 1–10 & Wave 14 modules `LinearDegeneracy` through `TreeQuotientLaw` and **`UniversalLawsTierA`**, the 5 modular Wave 11 `K_4` ($m \ge 9$) files `K4Ge9Core`/`K4m11`/`K4m10`/`K4m9`/`K4Ge9`, the 5 modular Wave 12 `K_5 - (P_3 \sqcup K_2)` ($m \ge 8$) files `K5MinusP4Ge8Core`/`K5MinusP4m10`/`K5MinusP4m9`/`K5MinusP4m8`/`K5MinusP4Ge8`, and the 83 modular RGS-sharded Wave 12b Book $B_3 = K_2 + \overline{K_3}$ ($m \ge 8$) files `BookB3m8Core`..`BookB3m8`/`BookB3Ge8`, plus sharded `C7m10*` [251], `K5MinusP4*` [103], and `K23m6*` [161]—plus `lean/Erdos811.lean` and `lean/AxiomAudit.lean`; **156,752 lines**), `lake build --wfail`, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 0 custom `axiom`. All **423** audited theorems in `AxiomAudit.lean` (**114** from Paper I + **87** from Paper II + **222** from `v2.5-dev`, including **46** `FormalConjectures` `fc_*`/`not_fc*` bridges) depend solely on `[propext, Classical.choice, Quot.sound]`, including **all 65/68 settled $e(G)=6$ graphs**, **all seven complete infinite 2-core families** $\{\emptyset, K_3, C_4, K_4^-, C_5, \mathrm{House}, K_{2,3}\}$, $C_7(10)$, `K5MinusP4Mono`, uniform cycles, the full **`v2.0` General Structural Theory**, and the **`v2.5-dev` Wave 1–14** breakthroughs (**Full Labeled & Unlabeled Asymptotic Zero-One Law** [`tendsto_surviving_{labeled,fc_surviving_labeled,unlabeled}_fraction_zero`], **Universal Slack Lower Bound $m_0(H) \ge \frac{1}{20}\bar{d}(H)e(H)/\ln(2v)$** + **$m_0(K_k) = \Omega(k^3/\ln k)$** + **$m_0(K_{a,a}) = \Omega(a^3/\ln a)$**, **gap-free $e \ge 4v\ln v$ [$v \ge 100$]**, **sparse densities $\rho=1/4$ [$v \ge 135$] & $\rho=1/10$ [$v \ge 380$]**, **Book $B_3 = K_2 + \overline{K_3}$ for ALL $m \ge 8$** [`t₀ = 1` zero exceptions for $m \ge 9$, $t_0 = 406{,}319$ for $m = 8$], **`K_5 - (P_3 \sqcup K_2)` for ALL $m \ge 8$** [$t_0 = 1$ zero exceptions for $m \ge 9$, $t_0 = 22$ for $m = 8$], **`K_4` for ALL $m \ge 9$** [$t_0 = 1$ zero exceptions for $m \ge 10$, $t_0 = 487$ for $m = 9$], Abel-summation non-uniform potential `2.7275 d e` / `d=2: 3.8052 e` / `d=3: 6.4650 e` / `d=4: 9.1852 e` / planar `d ≤ 5: 11.9085 e`, uniform $\Delta$-free `3.733de`, cliques `⌈(3/2) k³⌉`, end-to-end linear $r K_3$ at $m \ge 4r + 8$, airtight weighted-3-graph cascade, Schröder `A000311` EGF majorant, universal Tree-Quotient amplification `e ≥ ⌈v²/4⌉` [`v ≥ 57`] / `ρ=1/2` [`v ≥ 58`] / majority failed labeled graphs [`v ≥ 59`], prisms `a ≥ 15` [`v ≥ 30`], self-contained Dirac boundary `v ≥ 35` [down from `106`], $K_{10}$ at $N=136$, $K_{4,7,7}/K_{5,6,7}/K_{5,5,9}/K_{5,7,7}/K_{4,7,9}/K_{5,5,7}/K_{3,6,9}/K_{4,5,9}/K_{5,5,8}/K_{3,7,9}/K_{5,6,8}/K_{4,7,8}$, odd $K_{5,b}$ [$b \ge 43$ Tier A, zero SNF]/$K_{7,b}$ [$b \ge 23$ Tier A / $b \ge 21$ Tier B]/$K_{9,b}$/$K_{11,b}$, zero-exception Bowtie `W_cut(3,3)` stability $\rho \ge 3/20 = 0.15$ at $t \ge 1$ & `W33 ∧ M=0` infeas at $t \ge 377$, self-contained $K_{5,b}$ high-deg `r=2,3` & occupancy/Schur/SNF core, `K_{2,q+1}` for all odd prime powers $q \equiv 1 \pmod 4$ & `K_{2,10}/K_{2,14}/K_{2,18}/K_{2,20}/K_{2,21}`, $\mathbb{F}_2^d$ $K_{3,2^{d-2}+1}$ ($m_0 \ge 4b-4$), Füredi `K_{a,b}` reduction, and `FormalConjectures` `TopEdgeLabeling` bridges).
> - **Tier B — Zero-Float Exact `int`/`fractions.Fraction` & `SymPy` Python Verifiers:**
>   - `research/v2_5/run_all_verifiers.py`: **18/18 pure-stdlib PASS** (`verify_c1_c2_exact.py`, `verify_polygon_extensions_exact.py`, `verify_bowtie_nonW33_exact.py`, `verify_bowtie_wave3_exact.py`, `verify_bowtie_wave3_rain_lean_exact.py`, `verify_k5b_snf_classify_exact.py`, `verify_k5b_all_integers_exact.py`, `verify_fqd_mod_H_k2b_exact.py`, `verify_wave5_kab_bounds_exact.py`, `verify_polygon_cc_k5b_exact.py`, `verify_wave6b_max_sidon_tripartite_exact.py`, `verify_wave7_master_exact.py`, `verify_wave8_master_exact.py`, `verify_wave9_grand_universal_laws_exact.py`, `verify_wave10_crowning_universal_laws_exact.py`, `verify_k4_m9_m10_m11_exact.py`, `verify_k5p4_ge8_exact.py`, **`verify_b3_m8_exact.py`** [Book $B_3 = K_2 + \overline{K_3}$ at $m = 8$, $t_0 = 406{,}319, n_0 = 3{,}250{,}553$, settling ALL $m \ge 8$ with `hasRainbow_Book_Br_zero_exc`]), plus optional Stage 2 diagnostics (`--include-diagnostics`).
>   - `research/v2_0/run_all_verifiers.py`: **4/4 pure-stdlib PASS** (**7/7 PASS** with `--include-symbolic`), verifying the `v2.0` general theory, degeneracy phase transition (`verify_degeneracy_transition_exact.py`), scaling laws ($m_0(K_k) = \Theta(k^3/\ln k)$, $m_0(K_{a,a}) = \Theta(a^3/\ln a)$), log-degree ($v \ge 418$), Paley $P_q$ ($q \ge 37$), and $K_{2^7}$ ($m=84$).
>   - `research/v1_5/run_all_verifiers.py`: **15/15 PASS** (14 standalone zero-float verifiers under `research/v1_5/verifiers/` + `builders/phase7_c6_m8_m9_breakthrough.py`), independently auditing all 11 rational/integer certificates in `research/v1_5/certs/`.
>   - `research/` base suite: all 18 JSON certificates (14 core + 4 Class A reduction) pass independent zero-NumPy `int`/`Fraction` verification (`audit_all_certs.py`, `audit_classA_reduction_certs.py`), alongside `verify_k13_complement_free.py`, `verify_constructions_and_census.py`, `verify_review_breakthroughs.py`, and `verify_2k3_bowtie_breakthroughs.py`.
> - **Companion Manuscripts (`paper/`):**
>   - **Paper I (`v1.5` classification & certificates):** [`paper/erdos811.pdf`](paper/erdos811.pdf) (preserved untouched; 0 errors, 0 warnings, 0 overfull hboxes).
>   - **Paper II (`v2.0` general structural theory):** [`paper/erdos811_general_theory.pdf`](paper/erdos811_general_theory.pdf) (companion monograph covering the 6 new Lean 4.33.1 modules and `research/v2_0/` suite; 0 errors, 0 warnings, 0 overfull hboxes).
>   - **Audit Ledger:** [`paper/VERIFY_BY_AI.md`](paper/VERIFY_BY_AI.md) records the complete claim-by-claim Tier A / Tier B audit ledger across both papers. Remaining Lean formalization targets are tracked in [`research/v1_5/LEAN_ROADMAP.md`](research/v1_5/LEAN_ROADMAP.md).

---

## Key Results

### 1. Sharp $e(G) \le 5$ Threshold, $e(G) = 6$ Classification (`65/68`), and $e(G) = 7$ Census (`169/177`)
- **Sharp Edge Threshold (Tier A):** All **45/45** non-isolated graphs with $1 \le e(G) \le 5$ satisfy the balanced rainbow property, while $K_4$ ($e(K_4) = 6$) is the exact minimum counterexample (Clemen–Wagner, 2023).
- **$e(G) = 6$ Classification (`65/68` settled — ALL 65 Tier A Lean 4.33.1 verified!):** **64 POSITIVE** (all **64** Tier A, including **$K_{2,3}$ at $m = 6$** in `K23m6.lean` with $t_0 = 1{,}048, n_0 = 6{,}288$, i.e. $n = 6t + 1 \ge 6{,}289$), **1 NEGATIVE ($K_4$)**, and **only 3 OPEN** within this self-contained work — the three 6-edge Eulerian graphs $\{C_6, 2K_3, \mathrm{Bowtie}\}$ at $m = 6$. (Combining contemporaneous Dec 2026 results below for $C_6$ and $2K_3$ narrows the global $e(G)=6$ frontier to $\mathrm{Bowtie}$ at $m=6$.)
- **$e(G) = 7$ Census (`169/177` settled at $m = 7$):** **162 POSITIVE** (**158** Tier A + `C_6 + pendant`, `C_6 \sqcup K_2`, `Core6_222233a` [$t_0 = 20, n_0 = 141$], and `K_3 \sqcup C_4` [$t_0 = 1{,}285{,}577{,}868, n_0 = 8{,}999{,}045{,}077$] in Tier B), **7 NEGATIVE** (Fano powers on $2K_3$/$\mathrm{Bowtie}$/$K_1 \vee P_4$, Tier A), and **only 8 OPEN**: `K_4 + pendant`, `K_4 \sqcup K_2`, $K_5 - (P_3 \sqcup K_2)$ (repo label `K5_minus_P4`; **Tier A** `K5MinusP4Mono.lean` proves $M(c)/\binom{n}{3} > 1/2500$ for $n \ge 9{,}924, t \ge 1{,}418$), $K_2 + \overline{K_3}$, `Core6_222224`, `Core6_222233b` (Domino), `Core6_222233c` ($\Theta(2,2,3)$), and $C_7$.
  - *Label clarification:* Throughout `research/` and `research/v1_5/`, the identifier `K5_minus_P4` (and `k5p4_*` / `K5MinusP4Mono.lean`) denotes the $5$-vertex $7$-edge graph with edges `[(0,1),(0,2),(0,3),(1,2),(1,3),(2,4),(3,4)]` and degree sequence `(2,3,3,3,3)`, whose edge-complement in $K_5$ is $P_3 \sqcup K_2$ (`(0,4),(1,4),(2,3)`), i.e., $K_5 - (P_3 \sqcup K_2)$.

### 2. Seven Complete Infinite 2-Core Families (All Tier A) + $C_6$ ($m \ge 7$) + $C_8$ ($m \ge 8$) + $C_k$ ($m \ge 2k - 6$) + $\{2K_3, \mathrm{Bowtie}\}$ ($m \ge 8$ vs. $m = 7$)
Via the **Greedy Forest-Extension Lemma** (`greedy_forest_extension`), every finite graph $G$ with $m = e(G)$ edges and $v = v(G)$ vertices whose 2-core $C$ satisfies $t \ge \max(t_0(C, m), v - 1)$ inherits the balanced rainbow property:

| 2-Core $C$ | # at $e=6$ | Status at $e=6$ | Uniform Core Threshold $t_0(C, m)$ | Tier & Verification |
|---|---:|---|---|---|
| $\emptyset$ (forests) | 34 | **POSITIVE** | All $m \ge 1$: $t \ge v(G) - 1$ | **Tier A** (`Core.lean`) |
| $K_3$ | 16 | **POSITIVE** | All $m \ge 3$: $t_0 = 1$ | **Tier A** (`Core.lean`) |
| $C_4$ | 7 | **POSITIVE** | $m \ge 5$: $t_0 = 1$; $m = 4$: all adm. $t \ge 4$ ($t \ne 2$; exc. $\mathrm{AG}(2,3)$) | **Tier A** (`Elementary.lean`, `Negative.lean`) |
| $K_4^-$ | 3 | **POSITIVE** | All $m \ge 5$: $t_0 = 1$ (zero exceptions!) | **Tier A** (`CertK4Minus5.lean`, `Elementary.lean`) |
| $C_5$ | 2 | **POSITIVE** | $m=5$: $t_0=36$ (Lean `rain`-only $375$); $m=6$: $t_0=32$ (Lean `31`); $m=7$: $t_0=2$ (sharp vs $K_8$); $m \ge 8$: $t_0=1$ | **Tier A** (`CertC5m5.lean`, `CertC5m67.lean`, `Elementary.lean`) + `audit_all_certs.py` |
| $\mathrm{House}$ | 1 | **POSITIVE** | $m=6$: $t_0=366$; $m=7$: $t_0=2$ (sharp vs $K_8$); $m=8$: $t_0=2$ (all adm.); $m \ge 9$: $t_0=1$ | **Tier A** (`CertHouse678.lean`, `Elementary.lean`) |
| $K_4$ | 1 | **NEGATIVE** | Fails at $m = 6$ (Clemen–Wagner, 2023) | Literature |
| $K_{2,3}$ | 1 | **POSITIVE** | **ALL $m \ge 6$ (Tier A)**: $m \ge 7$: $t_0 = 1$ (ZERO EXCEPTIONS); $m = 6$: $t_0 = 1{,}048, n_0 = 6{,}288$ | **Tier A** (`K23Uniform.lean`, `K23m6.lean`, `Erdos811.lean`) + `verify_k23_m6_exact.py` |
| $2K_3$ | 1 | **OPEN** | **$m \ge 8$: $t_0^{2K_3}(m) \in \{28,9,7,6,5\}$; $m=7$: FAILS in $K_{8^k}$**; $m=6$: comp.-free $t \ge 2$, pert. $t \ge 716$ | **Tier A** (`TwoK3Bowtie.lean`) + `audit_classA_reduction_certs.py` |
| $\mathrm{Bowtie}$ | 1 | **OPEN** | **$m \ge 8$: $t_0 = 1$ (ZERO EXCEPTIONS); $m=7$: FAILS ($K_{8^k}$)**; $m=6$: $K_{13}$ UNSAT | **Tier A** (`TwoK3Bowtie.lean`) + `verify_2k3_bowtie_breakthroughs.py` |
| $C_6$ | 1 | **OPEN** | **Settled ALL $m \ge 7$**: $m=7$ **UNCONDITIONAL** $t_0=19, n_0=134$ ($\rho \ge 26/2813$); $m=8$ sharp even $t_0=6{,}722, n_0=53{,}777$; $m \ge 9$ `t0_C6_ge9(m)`; $m=6$ avoided by $W_{\mathrm{cut}}$ | **Tier A** ($m \ge 9$, `C6m9Plus.lean`) + **Tier B** ($m=7,8$: `verify_c6_m7_unconditional_exact.py`, `verify_c6_m8_exact.py`) |

- **Complete Cycle Resolution ($C_8$ for ALL $m \ge 8$, $C_k$ for $m \ge 2k - 6$ across ALL $k \ge 7$, & $C_7(10)$):**
  - **$C_8(m=8)$ — First $m = k$ Pure-Spectral Proof (Tier B):** `verify_c8_m8_exact.py` (`c8_m8_exact_cert.json`) constructs a **Level-5 pure-spectral certificate** across **13 irrep blocks** and **176 rank-1 integer terms**, achieving exact asymptotic `ratio_0 = 0.9973260 < 1` and sharp finite **$t_0 = 17{,}863$ ($n_0 = 142{,}905$)** via factorized $S_3(P)/S_4(P)$ non-simple bounds (loose $t_0 = 94{,}951$). Combined with $m \ge 9$, **$C_8$ is solved for ALL $m \ge 8$**.
  - **Lean 4.33.1 Uniform Cycles & $C_7(10)$ (Tier A, `CkUniform.lean` & `C7m10.lean`):** $m \ge 2k - 2$ ($k \ge 6$), $m \ge 2k - 3$ ($k \ge 7$), $m \ge 2k - 4$ ($k \ge 11$, sharpened at $k \ge 14$), $m \ge 2k - 5$ ($k \ge 25$), $C_7(11)$ ($t_0 = 77, n_0 = 848$), and **$C_7(m = 10)$** (`hasRainbow_C7_m10` & `hasBalancedRainbowProperty_of_core_C7_m10`, **$t_0 = 1{,}266, n_0 = 12{,}661$**, via one explicit `12`-bit minimal bipartite vertex cover for each of the `32,768` ($2^{15}$) subgraphs of $K_6$, `812` canonical $F_0$ classes, and sharded pure-kernel DPLL refutation matching `verify_c7_m10_exact.py`).
  - **18 MultiDeg PSD Cycle Theorems (Tier B):** `verify_ck_sos_exact.py` (`ck_sos_exact_cert.json`) covers $m = 2k - 5$ ($7 \le k \le 12$), $m = 2k - 6$ ($7 \le k \le 14$), and the sub-$2k-6$ ($m = 2k - 7$) points $C_8(9)$ ($t_0 = 1{,}103, n_0 = 9{,}928$) and $C_9(11)$ ($t_0 = 623, n_0 = 6{,}854$), plus $C_5(6), C_6(9), C_7(8)$ ($t_0 = 700, n_0 = 5{,}601$), and $C_{12}(18)$ ($t_0 = 4{,}923$, adm. even $4{,}924$).
  - **Distinct-Block Spectral Möbius (Tier B):** `verify_ck_spectral_mobius_exact.py` closes $m = 2k - 5$ for all $13 \le k \le 24$ ($C_{13}(21)$ $t_0 = 8{,}303$, $C_{14}(23)$ $t_0 = 4{,}945$, bridging into `CkUniform.lean` for $k \ge 25$) and $m = 2k - 6$ for all $k \ge 15$ ($15 \le k \le 26$ finite $t_0$ + pure-`Fraction` induction for all $k \ge 26$), establishes universal asymptotic slope **$c_* < 1.385$** ($277/200$), settles 2-regular disjoint cycles $2C_8 \dots 2C_{35}$ (plus $2C_{10}, 2C_{15}, C_{10}+C_{20}, 3C_{10}, 2C_{25}$), and proves expander stability ($\lambda_*(k, k) \ge 0.51413 > 1/2$). Also `verify_ck_2k4_complete_and_percolor_exact.py` closes $C_8(12), C_9(14), C_{10}(16)$ and Per-Color Saving ($753/400 < 1.883$).

### 3. Sharp $m = 6, 7$ Structural Theorems & Barrier Diagnostics
- **$K_{2,3}$ at $m = 6$ (Tier A Lean 4.33.1):**
  - **POSITIVE ($t_0 = 1{,}048, n_0 = 6{,}288$, Tier A `K23m6.lean` + `verify_k23_m6_exact.py`):** Formalized in pure-kernel Lean 4.33.1 (`hasRainbow_K23_m6`, `hasRainbow_K23_m6_n`, unified `hasRainbow_K23_all`, `hasBalancedRainbowProperty_K23`, and `hasBalancedRainbowProperty_of_core_K23`), combining exhaustive Tutte–Berge $\nu(H) \le 2$ classification on $[6]$ (91 maximal, 4 orbits), Birkhoff convex-hull affine parameterization $6M = m_0 + N_Q x$, exact Putinar degree-3 SOS3 cuts ($L_e D_e L_e^T > 0$ with $\mu_0 + \varepsilon_{\mathrm{res}} \le \mu_{\mathrm{cert}} = 57149/500000$), `H3_dir` map (`1,100` orbits), and 5-vertex Flag + Tutte–Berge Farkas contradiction ($\Delta > 0$ for all $n \ge 6{,}288$).
  - **Precursor Structural Results:** $M=0$ `rain`-only SDP infeasibility forces $M / \binom{n}{3} \ge \frac{7}{24310} - O(1/n)$ ($M = 0$ impossible for $n \ge 597$, `cert_K23_m6_M0_sdp.json`), while $\mathrm{AG}(2,5)$ on $K_{25}$ avoids $K_{2,3}$ yet no balanced 6-coloring amplifies lexicographically (Tier A `Negative.lean`, `Elementary.lean`).
- **Unconditional `Flag6` Pure-LP Proofs at $m = 7$ (Tier B):**
  - **$C_6(m=7)$:** `verify_c6_m7_unconditional_exact.py` audits `1,281` $K_5$ orbits, `30,408` `Aut(K_5)`-compressed rows, and ALL **`3,198,993`** `Aut(K_5)`-deduped (`4,133,046` unused-color-broken) $C_6$-free $K_6$ extensions with `0` violators ($g_{\min} = +52, \mu = 26/21, \beta_{\max} = 1110/7, c_{\text{bad}} = 929/7$), yielding exact sharp **$t_0 = 19$ ($n_0 = 134$)**, asymp $\rho_{C_6} \ge 26/2813 \approx 0.9243\%$, plus `C_6 + pendant` and `C_6 \sqcup K_2` ($e=7$ corollaries).
  - **`Core6_222233a` ($C_5 + K_3$ edge-shared, $m=7$):** `verify_core6_222233a_m7_unconditional_exact.py` audits ALL **`5,896,078`** `Aut(K_5)`-deduped (`7,507,531` unused-color-broken) extensions with `0` violators ($g_{\min} = +282, \mu = 47/7, \beta_{\max} = 6313/7, c_{\text{bad}} = 7978/7$), yielding sharp **$t_0 = 20$ ($n_0 = 141$)** and asymp $\rho \ge 47/8025 \approx 0.5857\%$.
- **Additional $e = 7$ Results:**
  - **$K_5 - (P_3 \sqcup K_2)$ (`K5_minus_P4`, $m=7$, Tier A `K5MinusP4Mono.lean` + `verify_k5p4_m7_mono_exact.py`):** Pure-kernel Lean 4.33.1 (`k5MinusP4_monoTri_lb`, `k5MinusP4_monoTri_lb_n`) proves **$M(c)/\binom{n}{3} > 1/2500$** for all $n \ge 9{,}924$ (balanced $n = 7t + 1 \ge 9{,}927, t \ge 1{,}418$; 1,222 free orbits, 4 PSD blocks `bi/mono/rain` $343\times 343$, `v1` $196\times 196$).
  - **$K_3 \sqcup C_4$ ($m=7$, Tier B):** `verify_k3c4_m7_exact.py` verifies 9 B&B trees (`3,119` nodes, `1,552` Farkas leaves, $t_{\text{tree}} = 2{,}613{,}418$), Orbit A/C/D duals, and Orbit B Moon–Moser + 7-class parity to **$t_0 = 1{,}285{,}577{,}868$ ($n_0 = 8{,}999{,}045{,}077$)**.
- **Barrier Diagnostics (Tier B):**
  - **Universal Commuting-Diagonal Spectral Barrier (`verify_ck_sos_exact.py`):** Pure spectral proofs are provably blocked ($\ge 1$) at $C_5(5) \ge 16/9$, $C_6(8) \ge 1$, $C_7(7) \ge 81/32$, $C_9(9) \ge 2048/625$, $C_{11}(11) \ge 15625/3888$, $C_{12}(12) \ge 171875/117649$, and all $k \equiv 2 \pmod 4$ at $m = k + 2$ ($= 1$), whereas $C_8(8)$ has diagonal barrier $567/625 = 0.9072 < 1$ (allowing Level-5 spectral resolution).
  - **Numerical `Flag6` Pure-LP Barrier Diagnostics (floating-point, outside Tiers A & B):** On the six remaining $v \le 6$ $m=7$ targets (excluding $C_7$), unregularized ($\lambda=0$) L-BFGS / LSQR yields small nonzero residuals (diagnostic evidence, not exact zero-residual rational proofs): $K_4$ ($\|Ap\|_2 = 2.18\times 10^{-5}$), $K_5 - (P_3 \sqcup K_2)$ ($\|Ap\|_2 = 2.91\times 10^{-5}$ for $M \ge 0$, and **even at $M = 0$** $\|Ap\|_2 = 6.70\times 10^{-7}$ across $3,598,723$ extensions), $K_2 + \overline{K_3}$ ($\|Ap\|_2 = 9.23\times 10^{-5}$), `Core6_222224` ($2.84\times 10^{-5}$), `Core6_222233b` Domino ($1.11\times 10^{-5}$), and `Core6_222233c` $\Theta(2,2,3)$ ($2.80\times 10^{-5}$).
  - **Eulerian $m=6$ Class A & Non-Abelian Cayley $m=7$:** Convex-Mixture No-Go Meta-Theorem (all finite-order Flag Algebra SDPs fail on Class A), checked order-13 complement-free (`34,345` nodes) and direct Bowtie-free (`295,405` nodes) $K_{13}$ UNSAT, `CORE7` UNSAT, $W_6$ graphon (Tier A), Abelian $\mathbb{Z}_{25}, \mathbb{Z}_5^2, \mathbb{Z}_{37}, \mathbb{Z}_{49}, \mathbb{Z}_7^2$ and $K_{25}$ (`Z3/Z6/S3 trivial`, `Z6->ord2`) Class A UNSAT, $K_{25}$ LNS (`best_bal0_FORB = 473`), and non-Abelian Cayley ($D_{22}, D_{36}, S_3\times S_3, \mathbb{Z}_{19}\rtimes \mathbb{Z}_3$) positive probes across all 11 $e(G)=7$ targets that were open prior to our `Flag6` breakthroughs (`C_6 + pendant`, `C_6 \sqcup K_2`, `Core6_222233a`, and the 8 still-open graphs).

### 4. General Non-Clique Negative Theorem (Tier A)
- **2-Bootstrap Percolation Lexicographic Amplification** + **Odd-Order Free-Edge-Action Stabilizer Lemma** + **Random Cyclic $r$-Partition Criterion** (`Negative.lean`):
  - Disproves the balanced rainbow property for complete tripartite graphs $K_{a,a,a}$ for all $a \ge 7$ (uniformly at $r=3$, non-asymptotic proof), all $2$-percolating graphs with $m \ge (1+o(1)) v \ln v$, and extends the single-step random cyclic $r$-partition threshold on cliques from $r=2$ ($K_{12}$) to **$K_{11}$ ($r=3, N=331$)**.

### 5. General Structural Theory (`v2.0-dev` — Companion Paper II: [`paper/erdos811_general_theory.pdf`](paper/erdos811_general_theory.pdf))
- **Positive Slack Theory (Tier A `SlackTheorems.lean`, `SlackEndToEnd.lean`, `TheoryOf811Extensions.lean`):**
  - **6-line Reverse-Markov Long-Ear Theorem:** Every 2-core with a length-$\ge 3$ ear decomposition (all 2-regular graphs, cacti, ladders, Domino, $C_{\ge 4}$-books, $(\ge 3)$-subdivisions) has a rainbow copy whenever $m \ge 2e - 2$ and $t \ge \max(1, 2e - 4)$.
  - **Degeneracy, Peeling, & $K_4$:** $\Delta$-free linear degeneracy bound $m > 2d(e-1) + 32\binom{d}{2}(e-2) = O(d^2 e)$, zero-exception union bound, multiplicative vertex-peeling recurrence, and 10-line Cauchy–Schwarz zero-exception proof of $K_4$ at $m \ge 12$.
  - **Hypothesis-Free Tutte–Berge (`SimpleGraph.tutte`):** Zero-exception $K_{2,r}$ ($m \ge 3r-1$) and $B_r$ ($m \ge 3r$, independently proved by `QingCaiA`), Sparse-$C_0$ $rK_{2,q}$ ($m = 2qr + O(\sqrt{r})$, zero swaps), and 5-line zero-exception $K_{a,b}$ upper bound ($m \ge a^2(b-1)+\binom{a}{2}+1$, all $t \ge 1$).
  - **Mixed-Cherry Cascade & LLL:** Linear-branching cascade for unicyclic $rU_0$ ($m = kr + O_k(\sqrt{r\ln r})$, breaking $r^{2/3}$), self-contained finite-`Finset` asymmetric LLL ($m \ge e(4\Delta - 2)e$), Cluster-Expansion LLL arithmetic ($m > \frac{256}{27}M_B \le 9.48\Delta e$; $4.74k^3$ for $K_k$), and exact equivalence bridge to DeepMind's `FormalConjectures` `811.lean`.
- **Universal Negative Theory & Matching Laws (Tier A `CollisionNegative.lean`, `TheoryOf811.lean`, `TheoryOf811Extensions.lean` + Tier B `research/v2_0/`):**
  - **$K_{6,6,6}$ Disproof & $K_{10}$ Sharpening (Tier A):** Odd-$D_N$ free action + Bonferroni pair/triple bounds disprove $K_{6,6,6}$ ($N=649, r=3$, solving Paper I Open Problem #3) and sharpen single-step cyclic cliques from $K_{11}$ to $K_{10}$ ($N=271$).
  - **First Bipartite Disproofs & Linear Matching Law (Tier A):** Quotient-lexicographic amplification ($Q(K_{a,b}) = \{K_{a,b}, K_{a,b}/e\}$) disproves all **$K_{a,a}$ ($a \ge 11$)** (sharpened from $a \ge 12$ via $K_{11,11}$ polygon 1-factorization) and all bounded-degeneracy **$K_{6,b}$ ($b \ge 80$)**, yielding **$m_0(K_{6,b}) = \Theta(b)$**.
  - **Degeneracy Phase Transition ($d \in \{2,3,4,5\}$, Tier A `DegeneracyTransition.lean`):** $\mathbb{F}_p^2$ determinant-fiber disproof of $K_{2,(p^2-1)/4}$ culminating in planar, series-parallel, treewidth-2 **$K_{2,6}$ ($m=12$)**; $\mathbb{F}_2^{2j}$ coset-packing disproof of **$K_{3,5}$ ($m=15$)**; $\mathbb{F}_3^{2j}$ subspace-packing disproof of **$K_{4,10}$ ($m=40$)**; Polygon 1-factorization disproof of **$K_{5,b}$ (all odd $b \ge 67$)**; and two-sided $d=2$ bracket $m_0(K_{2,b}) \in [3b-4, 3b-1]$ (open: $K_{2,4}, K_{2,5}$).
  - **Universal Dirac & Boundary Disproofs (Tier A):** Sharp Dirac 2-percolation ($\delta > v/2$) disproves every Dirac graph with $v \ge 34$; complete quotient classification at $\delta \ge v/2$ disproves every non-prism with $v \ge 38$, every prism $K_a \square K_2$ with $a \ge 53$, and hence **every graph with $\delta \ge v/2$ and $v \ge 106$** without exception.
  - **$\mathbb{F}_2^d$ Double Projective Holes (Tier A):** For every $d \ge 3$ (even & odd) and $e(C) \in \{2^d-2, 2^d-3\}$, every $m=(2^d-1)$-edge graph containing an Eulerian 2-percolating-decomposable core $C$ fails (including $K_5 \sqcup \frac{2^{2j}-13}{3}K_3 \sqcup 2K_2$ for all $j \ge 2$).
  - **Tier B Scaling Laws (`research/v2_0/`):** Zero-gap balanced matching laws $m_0(K_k) = \Theta(k^3/\ln k)$ (matching AJMP 2003 upper bound) and $m_0(K_{a,a}) = \Theta(a^3/\ln a)$, log-degree disproof ($e(H) \ge 2v\ln v, v \ge 418$), Paley $P_q$ ($q \ge 37$), and $K_{2^7}$ ($m=84$).

### 6. Post-`v2.0` Breakthroughs (`v2.5-dev` — 26 Logical Lean Modules / 108 Pure-Kernel Files)
- **Track C1 — Potential-Averaging Linear Degeneracy $O(de)$ (Tier A `LinearDegeneracy.lean`, 18 new audited theorems):**
  - Elementary pure-`ℕ` induction with fixed future-common-neighbor weight $w(a,b) = \#\{l > \max(a,b) : al, bl \in E(H)\}$ (zero probability, zero LLL) shrinks the $\Delta$-free degeneracy bound from $O(d^2 e)$ (`v2.0`: $16d^2 e$) by a factor of $4.3d\times$, and beats BFPS Cluster-Expansion LLL ($9.4815\Delta e$) by $2.54(\Delta/d)\times$:
    - General $d$-degenerate ($\Delta$-free): $1000m \ge 3733de$ (`hasRainbow_of_degeneracy_linear_O_de`).
    - Planar ($d \le 5$): $100m \ge 1649e$ (`hasRainbow_planar_1649` — **20.0×** better than `v2.0`'s $330e$).
    - $4$-degenerate: $100m \ge 1275e$ (`hasRainbow_4deg_1275`); $3$-degenerate: $m \ge 9e$ (`hasRainbow_3deg_9e`, exact integer bound); $2$-degenerate: $1000m \ge 5237e$ (`hasRainbow_2deg_5237`).
    - Cliques $K_k$ ($k \ge 2$): $2m \ge 3k^3$ (`hasRainbow_clique_3_2_k3` — **3.16×** better than BFPS CE-LLL $4.74k^3$).
- **Track C2 — Weighted-3-Graph Subset Reduction & End-to-End $r K_3$ (Tier A `LinearDegeneracy.lean` + Tier B `research/v2_5/`):**
  - Exact subset identity (`sum_triCount_subset_ge`), pair bound (`sum_triCount_pair_le`), heavy-triple lifting (`hasRainbow_rK3_of_heavy_matching`), and **end-to-end Tier A linear `r K_3`** (`hasRainbow_rK3_linear`: $r \ge 1, m \ge 4r + 8, t \ge 9rm + 18r$, zero axioms / zero `sorry`).
  - Direct `FormalConjectures` `TopEdgeLabeling` bridges (`fc_hasRainbow_of_degeneracy_linear_O_de`, `fc_hasRainbow_planar_1649`, `fc_hasRainbow_clique_3_2_k3`, `fc_hasRainbow_rK3_linear`).
  - Tier B sharpened Weighted-3-Graph Cascade (`verify_c1_c2_exact.py`): saves **$1.30\times$–$1.39\times$** in $m_{\mathrm{free}}$ over `v2.0` Table 4 ($r=50 \to 68$ vs `89`; $r=100 \to 103$ vs `134`; $r=1000 \to 398$ vs `527`; $r=10^9 \to 778{,}258$ vs `1{,}079{,}135`).
- **Wave 2 Front 1 — Polygon 1-Factorization Extensions (Tier A `PolygonExtensions.lean`, 12 new audited theorems + Tier B `verify_polygon_extensions_exact.py`):**
  - Halves the single-step clique threshold from `v2.0` $N=271$ to **$K_{10}$ at $N=136$** (`0.40810196 < 1`, $m=45, r=3$).
  - Disproves complete tripartite **$K_{4,7,7}$ ($N=316$, `0.21211143 < 1`)** and **$K_{5,6,7}$ ($N=322$, `0.17073805 < 1`)**, with general tripartite 2-bootstrap percolation (`isTwoPercolating_graphTripartite`).
  - Disproves three infinite odd bipartite families at $r=3$: **$K_{7,b}$ ($b \ge 23$, `sum=0.09344745 < 1`)**, **$K_{9,b}$ ($b \ge 15$, `sum=0.11094112 < 1`)**, and **$K_{11,b}$ (all odd $b \ge 11$, `sum=0.00146221 < 1` at $b=13$ + `K11_11`)**, plus `FormalConjectures` `TopEdgeLabeling` bridges.
- **Wave 2 Front 2 — Bowtie ($m=6$) Quantitative $W_{\mathrm{cut}}(3,3)$ Stability (Tier A `BowtieStability.lean`, 4 new audited theorems + Tier B `verify_bowtie_nonW33_exact.py`):**
  - Exact pure-integer `Flag5 + PSD` certificate (`research/v2_5/certs/cert_bowtie_nonW33_rain_psd.json`, `135` balance terms, `4` positive `rain` cuts, `1,205` $K_5(6)$ orbits: `619` non-$W_{33}$ with `min_gap = 38`, `438` $W_{33}$ with `u_sup = 57600`) proving **zero-exception ($t \ge 1, n \ge 7$)** quantitative stability: every Bowtie-free balanced 6-coloring of $K_{6t+1}$ has $\rho(W_{\mathrm{cut}}(3,3)) \ge \frac{19}{28819} > \frac{3}{5000} = 0.0006$ (`bowtie_w33_stability_lb`, `bowtie_w33_stability_3_5000`), yielding `hasRainbow_Bowtie_of_no_W33` and `fc_hasRainbow_Bowtie_of_no_W33`.
- **Wave 3 Front 1 — Bowtie ($m=6$) Multi-Block `Flag5 + PSD` Bundle (Tier B `verify_bowtie_wave3_exact.py`, `certs/cert_bowtie_w33_quantitative_and_m0.json`):**
  - 4 exact `int`/`Fraction` certificates across all 4 blocks (`v1/mono/bi/rain`, canonical `gammas_sparse` keys): unconditional **$W_{\mathrm{cut}}(3,3) \ge \frac{14}{25} = 0.56$** (`64` cuts, **933×** stronger than Wave 2's $\frac{3}{5000}$), pure **$W_{\mathrm{cut}}(3,3) \wedge M = 0$ infeasible** (`13` cuts), **Bowtie-free $\wedge M = 0 \wedge K_4$-free infeasible** (`47` cuts), and **Bowtie-free $\wedge K_4$-free $\implies M \ge \frac{1}{600}$** (`80` cuts).
- **Wave 3b — Bowtie ($m=6$) `rain`-Only Lean 4 Strengthening (Tier A `BowtieWave3.lean`, 4 new audited theorems + Tier B `verify_bowtie_wave3_rain_lean_exact.py`):**
  - Reuses `BowtieStability`'s `rainEvalPack6` kernel with zero new block machinery (`certs/cert_bowtie_wave3_rain_lean.json`, 4 positive integer `rain` cuts each): **zero-exception ($t \ge 1$) $\rho(W_{\mathrm{cut}}(3,3)) \ge \frac{3}{20} = 0.15$** (`bowtie_w33_ge_3_20`, **250×** stronger than Wave 2's $\frac{3}{5000}$) and **`W_cut(3,3) ∧ M = 0` infeasibility** (`hasRainbow_Bowtie_of_W33_M0`, $t \ge 377, n \ge 2{,}263$), plus `FormalConjectures` `TopEdgeLabeling` bridges (`fc_bowtie_w33_ge_3_20`, `fc_hasRainbow_Bowtie_of_W33_M0`).
- **Wave 4a — Self-Contained $K_{5,b}$ All-Integers Disproof ($b \ge 73{,}465$, 14/14 = 100%, Tier B `verify_k5b_snf_classify_exact.py` + `verify_k5b_all_integers_exact.py`):**
  - Replaces Wave 3's `verify_k5b_r3_sssz_exact.py` (13/14 + external SSSZ 2019 citation) with a **100% self-contained, zero-float, citation-free** disproof for **ALL integers $b \ge 73{,}465$** (both $K_{5,b}$ and $K_{5,b}/e$, zero Stirling, zero external citations):
    - Pure-integer Smith Normal Form classification of ALL 5-sets with $|D(A)|+|S(A)| \le 22$ in $\mathbb{Z}_N$ ($\gcd(N,70)=1$; Branch A `424` orbits / `1,241` orientations, Branch B `3+3+2`, `3+2+2+2`, `2+2+2+2+2`).
    - Self-contained Clique-Cover Occupancy + 5-line Schur-concavity (`s_1=9` worst profile `(9, bal_4(d-9))`, skipping $V_{\mathrm{bad}}$ so factor is $(1+\lambda)^{2|V_{\mathrm{bad}}|} \le (1+\lambda)^{640}$), transfer-matrix identities, and independent per-orbit `b0_sub` for proper subgroups $p \mid N$.
    - Combined: $r=3$ ($b \not\equiv 3 \pmod 7$): $b \ge \max(23{,}420, 6{,}931, 9{,}340) = 23{,}420$; $r=2$ ($b \not\equiv 1 \pmod 7$): $b \ge \max(73{,}465, 777, 938) = 73{,}465 \implies$ **universal $B_0 = 73{,}465$**.
- **Wave 4b — Self-Contained $K_{5,b}$ All-Integers Core (Tier A `K5bAllIntegers.lean`, 27 new audited theorems, 3,213 lines):**
  - Pure-kernel Lean 4.33.1 formalization of exact binomial lower bounds, 5-line Schur-concavity & `s_1=9` Robin-Hood profile maximization (`occR_le_s1NineProfile`, `occF_antitone`), Boolean upset/downset & clique-cover occupancy integral bounds (`(1+\lambda)^{2|V_{\mathrm{bad}}|} \le (1+\lambda)^{640}`), $G_A$ clique-cover & $|V_{\mathrm{bad}}| \le 320$, Collatz–Wielandt transfer-matrix bounds, pure-rational `exp` upper bound (`real_exp_le_expHalfUpperQ`), and `decide +kernel` high-degree `r=3` ($d \in [20,35]$) & `r=2` ($d \in [22,35]$) conflict-graph steps (`conflictGraph_high_deg_step_r3`, `conflictGraph_high_deg_step_r2`).
- **Wave 5a/5b — Unified Projective Bipartite Theorems & Füredi Reduction (Tier A `ProjectiveBipartite.lean`, 21 new audited theorems, 1,889 lines + Tier B `verify_fqd_mod_H_k2b_exact.py`, `verify_wave5_kab_bounds_exact.py`):**
  - **Coordinate-Free $\mathbb{F}_q^D / H$ Projection-Fiber Master $K_{2,b}$ Theorem:** Exact fiber decomposition $(s; q^M)$ over any finite field of odd order $q$, $D \ge 2$, even-order $H \le \mathbb{F}_q^\times$ ($\nu \le \lfloor s/2\rfloor + M\lfloor q/2\rfloor$, $\nu_c \le \lfloor (s-1)/2\rfloor + M\lfloor q/2\rfloor$). Expands zero-slack $K_{2,b}$ ($b \le 200$) from `7` (`v2.0`) to **`50`** (**`43` new**, `7.1x`), proves the positive-density infinite family **$K_{2, q+1}$** ($m = 2q + 2$) for all odd prime powers $q \equiv 1 \pmod 4$ (`not_hasBalancedRainbowProperty_K2_q_add_1` + `FormalConjectures` bridge), spotlights $K_{2,10}/K_{2,14}/K_{2,18}/K_{2,20}/K_{2,21}$, and yields linear slack lower bounds $m_0(K_{2,b}) \ge \frac{2q}{q-1} b - O(1)$ (`fqd_mod_H_linear_slack_K2b`).
  - **$\mathbb{F}_2^d$ Linear Slack for $K_{3, 2^{d-2}+1}$ (all $d \ge 4$):** $m_0(K_{3, 2^{d-2}+1}) \ge 4b - 4$ (`f2d_linear_slack_K3b`; $K_{3,9} \ge 32, K_{3,17} \ge 64$), with exact coset-packing audit confirming $b_{\max}(K_{3,b}) = b_{\max}(K_{3,b}/e) = 2^{d-2}$ (explicit witnesses for $d = 3, 4, 5$).
  - **Fractional-Matching / Füredi (1981) $K_{a,b}$ Reduction:** Unconditional monochromatic-cherry averaging (`exists_good_aset_color_hypergraph`) + `hasRainbow_Kab_of_fracMatching_bound` & `hasRainbow_Kab_of_furedi_ratio` ($m \ge (a^2 - a + 1)(b - 1) + \binom{a}{2} + 1$ for all $t \ge 1$; `9,000` exact `Fraction` checks recovering $a=2: 3b-1, a=3: 7b-3, a=4: 13b-6, a=5: 21b-10$).
- **Wave 6a — Polygon 1-Factorization CC-Occupancy Odd $K_{5,b}$ ($b \ge 59$, zero SNF, zero external citations; Tier A `PolygonCC.lean`, 12 new audited theorems, 2,706 lines + Tier B `verify_polygon_cc_k5b_exact.py`):**
  - Exploits $V_{\mathrm{bad}} = \emptyset$ and exact disjoint clique covers in Polygon 1-factorization ($r=3, M=3ab$ odd) to strengthen odd $K_{5,b}$ from $b \ge 67$ (`DegeneracyTransition.lean`) to **$b \ge 59$** (`not_hasBalancedRainbowProperty_K5_59..65`, `not_hasBalancedRainbowProperty_K5b_odd_ge_59`, and `FormalConjectures` bridge; Tier B `K_{5,59}` `0.466755`, `K_{5,61}` `0.159419`, `K_{5,63}` `0.054140`, `K_{5,65}` `0.018292`).
- **Wave 6b — Maximal-Sidon-Subset Theorem, Sound Polygon Bonferroni & Tripartite Disproofs (Tier A `PolygonWave6b.lean`, 13 new audited theorems, 1,176 lines + Tier B `verify_wave6b_max_sidon_tripartite_exact.py`):**
  - Formalizes `IsSidon`, `card_diffSet_of_isSidon`, `card_diffSet_ge_of_sidon_subset`, `card_badSidonExt_le` (`L_tight(s) = 3 * C(s+1, 3)`), `card_maxSidon_stratum_le`, `list_bonferroni_le`, `card_poly_pair_bonferroni_le` (`P2Poly`), sound 5-set `card_poly_triple_bonferroni_le` (`P3Poly`, zero fake edges), and complete tripartite disproofs **`K_{5,5,9}` (`M=345`)**, **`K_{5,7,7}` (`M=357`)**, and **`K_{4,7,9}` (`M=381`)** with `FormalConjectures` bridges.
  - Hardened Tier B verifier (3-stratum `s = a - 1` `N_2eq` decomposition covering single Type 3 drops by 4 at `d = a(a-1) - 4`, plus sound 5-set `P3_poly`) pushes odd **$K_{5,b}$ to $b \ge 47$** (`0.679400` at $b=47$) and odd **$K_{7,b}$ to $b \ge 21$** (`0.084730` at $b=21$), and certifies `K_{5,5,9}` (`0.006050`), `K_{5,7,7}` (`0.000569`), `K_{4,7,9}` (`0.000182`).
- **Wave 7/8 — Restricted-Domain Dawson–Sankoff, Airtight Cascade, Prisms, Dirac Boundary (`v ≥ 104`), & Zero-SNF Odd $K_{5,b}$ ($b \ge 43$) (Tier A `CantelliWave78.lean` [18], `CantelliCyclicWave78.lean` [15], `PolygonWave8.lean` [12] + Tier B `verify_wave7_master_exact.py`, `verify_wave8_master_exact.py`):**
  - **Restricted-Domain Dawson–Sankoff & Airtight Weighted-3-Graph Cascade (`CantelliWave78.lean`, 2,911 lines):** Formalizes `dawson_sankoff_nat`, `card_avoid_restricted_ds`, `sum_card_avoid_restricted_ds`, repairs `v2.0` Theorem 5.1 with full `S2_l`/`S3_l` bookkeeping (`airtight_cascade_unroll`, `airtight_cascade_contra`, `airtight_cascade_benchmarks`), and proves hardened Polygon `r=3` complete tripartite disproofs **`K_{5,5,7}`**, **`K_{3,6,9}`**, **`K_{4,5,9}`**, **`K_{5,5,8}`**, and **`K_{3,7,9}`** (with `FormalConjectures` bridges).
  - **Cyclic Restricted-Domain Pair-Out, Prisms & Dirac Boundary (`CantelliCyclicWave78.lean`, 4,570 lines):** Even-`m` tripartite disproofs **`K_{5,6,8}`** (`m=118, N=709`) and **`K_{4,7,8}`**; hardened prism disproofs Cyclic **`K_{52} □ K_2`** (`r=6`), all **`a ≥ 52`**, and Polygon odd **`a ∈ {47, 49, 51}`**; universal Dirac boundary disproofs **`v ≥ 104`** (zero exceptions, down from `106`) and non-prism **`v ≥ 35`** (down from `38`), with `FormalConjectures` bridges.
  - **Zero-SNF Formal Generic-Degree Stratification (`PolygonWave8.lean`, 3,246 lines):** Formalizes `card_sidon_evalVec_zero_le_nz` and `card_maxSidon_low_diff_le`, certifying odd `K_{5,43..57}` and proving **`not_hasBalancedRainbowProperty_K5b_odd_ge_43`** (strengthening odd $K_{5,b}$ from $b \ge 59$ [`PolygonCC`] / $b \ge 47$ [`PolygonWave6b`] to **$b \ge 43$**, with `FormalConjectures` bridge).
  - **Hardened Tier B (`verify_wave7_master_exact.py`, `verify_wave8_master_exact.py`):** Restores true Polygon `M` + place-infinity-last factors (excluding draft targets that fail under the true factor) and universal non-prism `v = 36` induced bounds; verifies all `87` Type-1+Type-2 triangle patterns for $m_0(K_{a,b}) = \Theta(a^2 b / \ln a)$, Tangent-Line Shearer beating Füredi at `a = 1000`, and `K_{20,b}` step-induction (`b ≥ 200`).
- **Wave 9/10 — Abel-Summation Potential, Universal Tree-Quotient Amplification, Zero-One Law, & Complete Dirac Boundary Closure (Tier A `AbelPotential.lean` [14], `TreeQuotientUniversal.lean` [7], `TreeQuotientLaw.lean` [9] + Tier B `verify_wave9_grand_universal_laws_exact.py`, `verify_wave10_crowning_universal_laws_exact.py`):**
  - **Discrete Abel-Summation Non-Uniform Potential (`AbelPotential.lean`, 1,535 lines):** All $t \ge 1$, zero exceptions (`K = 200` bins) — general $d \ge 2$: **$m \ge 2.7275\,de$**, $d=2$: **$3.8052\,e$** (`17.9×` below `v2.0` `68e`), $d=3$: **$6.4650\,e$**, $d=4$: **$9.1852\,e$**, planar $d \le 5$: **$11.9085\,e$** (`54.6×` below `v2.0` `650e`), with `FormalConjectures` bridges. Tier B also confirms recursive clique bounds (`K_50`: `m_{t=1} = 60,708 ≈ 0.486 k³`, `9.2×` below CE-LLL `557,513`).
  - **Universal Tree-Quotient Amplification (`TreeQuotientUniversal.lean`, 3,257 lines; `TreeQuotientLaw.lean`, 1,919 lines):** Removes 2-percolation and minimum-degree hypotheses via OEIS `A000311` Schröder `T(v) ≤ (69/100)(200/77)^v v!` and `C^{∘2}` trie decomposition — disproving **$e \ge \lceil v^2/4 \rceil$** (`v ≥ 57, r = 6`), **$\rho = 1/2$** (`v ≥ 58, r = 7`), majority edges **$e \ge \lfloor \binom{v}{2}/2 \rfloor$** (`v ≥ 59, r = 8`), and proving **`>50%` of all labeled graphs fail for all $v \ge 59$** (`card_failed_labeled_graphs_gt_half`). Combined tree-quotient `(H, H/e_M, (K_{a+1}, K_a))` disproves prisms **$K_a \square K_2$ for all $a \ge 15$ ($v \ge 30$)**, closing the unconditional Dirac boundary **$\delta(H) \ge v/2$ for all $v \ge 35$** (`-71` vertices vs `v2.0` `v ≥ 106`!).
  - **Hardened Tier B (`verify_wave9_grand_universal_laws_exact.py`, `verify_wave10_crowning_universal_laws_exact.py`):** Density `ρ = 1/4` (`v ≥ 135`), `ρ = 1/10` (`v ≥ 380`); hardened gap-free log-degree `4v ln v` (`v ≥ 100`), `3v ln v` (`v ≥ 1,243`), 2-percolating `(7/4)v ln v` (`v ≥ 5,633`), `(3/2)v ln v` (`v ≥ 1,684,165`); KL & $G(v,p)$ Chernoff Zero-One tails; and universal lower bound under the true `4 ln v` slope ($c_0 \in \{1/17, 1/18, 1/20, 1/24\}$; draft targets `1/15, 1/16` excluded).
- **Wave 14 — Universal Laws Tier A Promotion & Full Asymptotic Zero-One Law (`TreeQuotientLaw.lean` [+2], `UniversalLawsTierA.lean` [17], 1,700 lines, ZERO Stirling, ZERO big `decide`, ZERO external citations):**
  - Promotes the headline Wave 10 Universal Laws directly into pure-kernel Lean 4.33.1 (`19` new audited theorems, bringing the total to **423** audited theorems / **46** `FormalConjectures` bridges):
    - **Universal slack lower bound:** `not_hasBalancedRainbowPropertyAt_universal_slack_lb` ($10mv\ln(2v) \le e^2 \implies$ fails at $m$ colors), yielding **`m_0(K_k) = Ω(k^3/\ln k)`** (`not_hasBalancedRainbowPropertyAt_clique_cube_div_log`) and **`m_0(K_{a,a}) = Ω(a^3/\ln a)`** (`not_hasBalancedRainbowPropertyAt_biclique_cube_div_log`).
    - **Gap-free log-degree & sparse densities:** $e \ge 4v\ln v$ ($v \ge 100$, + `fc_*`), $\rho = 1/4$ ($v \ge 135$, + `fc_*`), $\rho = 1/10$ ($v \ge 380$, + `fc_*`).
    - **Full Asymptotic Zero-One Law (Labeled, `FormalConjectures`, & Unlabeled):** `card_surviving_labeled_exp_bound` ($3^{N-N/4}\cdot \mathrm{surv}(v) \le 4^N$, $v \ge 135$), `tendsto_surviving_labeled_fraction_zero`, `tendsto_fc_surviving_labeled_fraction_zero`, `card_surviving_unlabeled_exp_bound`, and `tendsto_surviving_unlabeled_fraction_zero`.
- **Stage 2 Frontier Diagnostics (`research/v2_5/diagnostics/`):**
  - **$\mathrm{Bowtie}$ ($m=6$):** Exhaustive $\mathbb{Z}_{25}$ cyclic scan (`0/10,395`), $K_{25}$ 2-switch SA, and corrected true `(3,3)` balanced color split $W_{\mathrm{cut}}(3,3)$ ($M = 1/36, R = 5/9$; `438/1,057` compatible orbits). Pure non-$W_{33}$ (`619/1,057` orbits) is now **provably excluded unconditionally for all $t \ge 1$** via the exact certificate in `BowtieStability.lean` (above); `probe_bowtie_clarabel_profile.py` confirms `M=0` is Flag5+PSD feasible ($K_4 \approx 0.1324, \text{non-}W_{33} \approx 0.2333$), `bowtie_free_m0_sa.cpp` reaches $K_{13}$ min `bow=272` (`M=3`) and $K_{25}$ min `bow=3,770` (`M=52`), and `probe_bowtie_k4_507_wedderburn.py` (full $507\times 507$ $S_4$-Wedderburn decomposition, `spec_err=1.71e-13`) confirms zero tightening from rainbow-$K_4$-rooted 6v PSD.
  - **Bipartite Frontier (`probe_bipartite_frontier.py`, `probe_positive_kab_and_k4b.py`, `probe_affine_quotient_kab.py`):** Cyclic `r=2` AP-run base `0.93315 < 1` and 2-nbr ideal `0.91970 < 1` isolate the even-$b$ $K_{5,b}$ proof target; $\mathbb{F}_{p^2}^*/H_{p-1}$ coset scan uncovers near-misses avoiding $K_{2,4}$ ($\mathbb{F}_{49}/H_6$), $K_{2,6}$ ($\mathbb{F}_{121}/H_{10}$), and $K_{2,7}$ ($\mathbb{F}_{169}/H_{12}$) while containing $H/e$; `AG(3,4)` fails on $K_{3,7}/e$ (5 L-shapes), and $K_{4,b}$ cyclic `r=2..5` remains above $T_r$.

### Contemporaneous Developments (Sept–Dec 2026)
While our `v1.5`–`v2.5` releases provide the self-contained unrestricted Lean 4.33.1 resolution of $K_{2,3}$ ($m = 6$), the $e(G)=7$ `169/177` census, the $C_8(8)$ and $C_k$ ($m \ge 2k - 6$) spectral theory, the Class A Convex-Mixture No-Go Meta-Theorem, the Companion Paper II General Structural Theory, and the **559-file, 393-theorem** pure-kernel Lean 4.33.1 library, several independent projects posted results on specific subcases of Erdős Problem #811 between September and December 2026:
- **All cliques $K_q$ ($q \ge 4$):** Kenta Kitamura (`KitaKen1/erdos-811-lean`, Sept 2026, pure-kernel Lean 4.27.0) formalized the Axenovich–Clemen all-cliques counterexample conjecture.
- **Class A $2K_3$ structural reduction:** `coleski/erdos811-class-a` (Sept 13, 2026) posted an exact Class A structural reduction package for two disjoint rainbow triangles ($2K_3$) via symmetry orbits and a 5-vertex census.
- **Rainbow $C_6$ ($m = 6$):** Chuang Wang (Nov 2026, Zenodo `10.5281/zenodo.24464890`) gave a DRAT-checked SAT proof at $K_{13}$ and resolved vertex-transitive (including Cayley) balanced $6$-colorings. Samson Fraser (`samsonmaximus/c6-proof`, Dec 8, 2026, Zenodo `10.5281/zenodo.24987537`, Lean 4 with `native_decide` across 14,101,731 LP+SAT cases) and `OurGoldbachProofs`/`@woainiaki13` (`OurGoldbachProofs/erdos-811-rainbow-cycle`, Dec 14, 2026, pure-kernel Lean 4.36.0) independently proved rainbow $C_6$ for all sufficiently large $t$ (non-explicit $t_0$).
- **Rainbow $2K_3$ ($m = 6$):** Cinna Davis & OpenAI Codex (`1337isnot1337/solved-conjectures`, Dec 12, 2026) posted a computer-assisted proof for all $t \ge 104$ ($n \ge 625$) using a zero-expectation, nonnegative $6$-point integer score checked in C++ `Boost.Multiprecision` (not yet Lean-formalized or peer-reviewed), bypassing our Class A Convex-Mixture No-Go Meta-Theorem (cited from our `v1.0.0` deposit) via a finite-base positive-probability event in the infinite lexicographic power.
- **Books & bicliques:** `QingCaiA` (`balanced-rainbow-books`, `balanced-six`, Dec 12–13, 2026, Lean 4.19.0) classified $B_r$ and $K_{2,r}$ along $m = 3s+1$ ($s=(3^k-1)/2$), independently proved $B_r$ ($m \ge 3r, t \ge 1$) and $K_{2,r}$ ($m \ge 3r-2, t \ge 3$), and proved the sharp cutoff $t > 4$ for vertex-transitive $K_{2,3}$ ($m = 6$), explicitly crediting our `v1.5` development branch for the unrestricted $K_{2,3}$ ($m = 6$) resolution at $t \ge 1{,}048$.
- **Quantitative $C_6$ density & leaf extensions:** Fernando Moreno Ruiz (`f3rnandomoreno/erdos-811-rainbow-six-cycles`, Dec 21, 2026) bounded the minimum rainbow $C_6$ count $r(d)$ in balanced 6-colorings of $K_{6d+1}$ by $(9 - \frac{3\sqrt{10}}{2} - o(1))d^5 \le r(d) < 162 d^5$; `xsyg490423/erdos811-rainbow-leaf-extension` (Dec 16, 2026, Lean 4) analyzed leaf extensions around a prescribed rainbow $C_6$ in balanced 12-colorings.
- **Palomar Registry $K_4$ formalization:** `PALOMAR-2026-12-19-000293` (`palomar-registry.org`, Dec 19, 2026) registered a Lean 4 formalization of Clemen–Wagner's $K_4$ disproof on $K_{13^k}$, adapted verbatim from Google DeepMind's `formal-conjectures` definitions.
- **Complete multipartite & tripartite subcases (`PARTIAL`):** Javi Lopez (`Javilop/erdos-811-balanced-rainbow`, Dec 24, 2026; listed `PARTIAL` on `erdosproblemaday.com`) posted prose + finite Python/C/C++ checks (with Lean 4 proofs of two counting lemmas in `formal/Count.lean`, `formal/GraphWords.lean`) showing that among sufficiently large complete multipartite graphs precisely stars satisfy #811 (concrete $K_{5,b}$ for $b \ge 2{,}300$), a density obstruction $v(\log v + 3\log\log v + C)$ via Speyer's Main Theorem ($5$ self-contained), and $K_{3,3,3}/K_{4,4,4}/K_{5,5,5}$ (orders 28, 97, 76).
- **Rainbow packings (`UNVERIFIED`):** Javi Lopez (`Javilop/erdos-811-rainbow-packings`, Dec 24, 2026; listed `UNVERIFIED` on `erdosproblemaday.com`), explicitly citing Open Problem 4 of our Paper II (`paper/erdos811_general_theory.tex`), proposed constant-slack bounds $m_0(rK_3) \le 3r + 36$ and $m_0(rK_{2,q}) \le (2r + 35)q$ for sufficiently large $r$ (prose + finite Lean completion sub-proof).

**Zero-Overlap Positioning of `v2.5`:** Our `v2.5-dev` / `v2.5.0` advances (**423** pure-kernel Lean 4.33.1 audited theorems across **648** `.lean` files / **156,751** lines; **18/18** pure-stdlib zero-float verifiers; **0** `sorry`, **0** `native_decide`, **0** custom axioms) remain strictly independent and complementary to the late-December 2026 subcase papers above:
- **$\Delta$-free linear degeneracy $O(de)$ for all $t \ge 1$ (Tier A):** uniform potential `3.733de`, planar `16.49e`, cliques $\lceil \frac{3}{2} k^3 \rceil$ (`LinearDegeneracy.lean`), sharpened via discrete Abel-summation non-uniform potential (`AbelPotential.lean`) to general `2.7275de`, $d=2$: `3.8052e`, $d=3$: `6.4650e`, $d=4$: `9.1852e`, planar $d \le 5$: `11.9085e`.
- **Universal Tree-Quotient amplification without 2-percolation, min-degree, or external citations (Tier A):** Schröder `A000311` EGF majorant & `C^{∘2}` trie decomposition (`TreeQuotientUniversal.lean`, `TreeQuotientLaw.lean`) disproving $e \ge \lceil v^2/4 \rceil$ ($v \ge 57$), $\rho = 1/2$ ($v \ge 58$), majority edges ($v \ge 59$), and proving strictly **$>50\%$ of all labeled graphs fail for every $v \ge 59$** (`card_failed_labeled_graphs_gt_half`).
- **Prisms & unconditional Dirac boundary closure (Tier A):** combined tree-quotient prisms $K_a \square K_2$ ($a \ge 15, v \ge 30$) and self-contained unconditional $\delta(H) \ge v/2$ for **all $v \ge 35$** (down from $v \ge 106$ in `v2.0` and $v \ge 104$ in Wave 7–8).
- **Projective bipartite families & Füredi reduction (Tier A):** coordinate-free $\mathbb{F}_q^D / H$ projection-fiber $K_{2,q+1}$ infinite family ($q \equiv 1 \pmod 4$; `50` zero-slack $K_{2,b}$ for $b \le 200$), $\mathbb{F}_2^d$ $K_{3,2^{d-2}+1}$ ($m_0 \ge 4b-4$), and Füredi $K_{a,b}$ reduction (`ProjectiveBipartite.lean`).
- **$\mathrm{Bowtie}$ ($m=6$) quantitative stability (Tier A & B):** zero-exception ($t \ge 1$) $\rho(W_{\mathrm{cut}}(3,3)) \ge 3/20 = 0.15$ and `W_cut(3,3) ∧ M = 0` infeasibility ($t \ge 377$) in pure-kernel Lean 4 (`BowtieStability.lean`, `BowtieWave3.lean`); Tier B 4-block `W_cut(3,3) ≥ 14/25 = 0.56` and `Bowtie ∧ M=0 ∧ K4-free` infeasibility.
- **Citation-free, zero-SNF $K_{5,b}$ (Tier A & B):** pure-kernel Lean 4 odd $K_{5,b}$ for $b \ge 43$ (`PolygonWave8.lean` — **$53\times$** smaller than `Javilop`'s `PARTIAL` prose threshold $b \ge 2{,}300$) plus self-contained all-integers $K_{5,b}$ for $b \ge 73{,}465$ (Tier B + 27-theorem `K5bAllIntegers.lean` core).
- **End-to-end linear $rK_3$ & airtight cascade (Tier A):** `hasRainbow_rK3_linear` ($m \ge 4r + 8$, `LinearDegeneracy.lean`) and `airtight_cascade_*` (`CantelliWave78.lean`).
- **Verbatim `FormalConjectures` specification bridge (Tier A):** `hasBalancedRainbowProperty_iff_fc` (`SlackEndToEnd.lean`) plus **46** direct `fc_*` / `not_fc*` bridge theorems (`45` `fc_*` + `not_fcHasRainbowProperty_K666`) audited in `lean/AxiomAudit.lean`.

Together with these contemporaneous results, **$\mathrm{Bowtie}$ at $m = 6$** is now the sole remaining open $6$-edge graph globally (note that non-lexicographic $\mathrm{Bowtie}$-avoidance does not force complement-free triangles, so ruling out Class A does not settle $\mathrm{Bowtie}$ itself).

---

## Repository Structure

```text
erdos-811/
├── LICENSE
├── README.md
├── paper/
│   ├── erdos811.tex              # Paper I: e <= 7 classification & certificates (v1.5, untouched)
│   ├── erdos811.pdf              # Compiled Paper I PDF (0 errors, 0 warnings, 0 overfull hboxes)
│   ├── erdos811_general_theory.tex # Paper II: General Structural Theory (v2.0)
│   ├── erdos811_general_theory.pdf # Compiled Paper II PDF (0 errors, 0 warnings, 0 overfull hboxes)
│   └── VERIFY_BY_AI.md           # Claim-by-claim Tier A / Tier B audit ledger (v1.5 + v2.0)
├── lean/
│   ├── lakefile.toml             # Lean 4.33.1 project config (Mathlib v4.33.1)
│   ├── lean-toolchain            # leanprover/lean4:v4.33.1
│   ├── Erdos811.lean             # Master theorem exports
│   ├── AxiomAudit.lean           # #print axioms audit on 404 exported theorems
│   └── Erdos811/                 # 645 pure-kernel files (149,046 total lines across 647 .lean files)
│       ├── Core.lean             # BalancedColoring, PeelsFrom, greedy forest, Theorem A
│       ├── Elementary.lean       # Uniform C4, K4^-, C5 (m>=8), House (m>=9), K23 non-amp
│       ├── K23Uniform.lean       # Zero-exception proof of K23 for ALL m>=7, t>=1
│       ├── FlagBridge.lean       # Pure-integer finite-graph algebraic bridge (LP + rain-PSD)
│       ├── FastKernel.lean       # Pure-kernel accelerators (Pat5Tree, witness DFS, Bell-203, Vec5)
│       ├── Orbits5.lean..Orbits8.lean  # Pure-kernel RGS completeness for m = 5, 6, 7, 8
│       ├── CertK4Minus5.lean     # K4^- at m=5 (ALL t>=1, n0=5, 15 rain cuts)
│       ├── CertC5m5.lean         # C5 at m=5 (t>=375, n0=1875, 17 rain cuts)
│       ├── CertC5m67.lean        # C5 at m=6 (n0=183) & m=7 (n0=9, SHARP)
│       ├── CertHouse678.lean     # House at m=6 (n0=2196), m=7 (n0=9, SHARP), m=8 (ALL t>=1)
│       ├── Negative.lean         # 2-percolation, cyclic stabilizer, Eulerian, AG(2,3)/F2^3/AG(2,5)/W12
│       ├── TwoK3Bowtie.lean      # Zero-exc Bowtie (m>=8), 2K3 (m>=8), Fano m=7 (7 e=7 graphs), W6, tau=3
│       ├── CkUniform.lean        # Uniform Ck (m>=2k-2..2k-5) & C7 (m=11, t0=77)
│       ├── C6m9Plus.lean         # Uniform C6 for ALL m>=9 (piecewise t0_C6_ge9)
│       ├── C7m10.lean (+ C7m10*.lean, 251 files)           # C7 at m=10 (t0=1,266, n0=12,661)
│       ├── K5MinusP4Mono.lean (+ K5MinusP4*.lean, 103)     # K5-(P3 disj K2) M(c)/C(n,3)>1/2500 (n>=9,924)
│       ├── K23m6.lean (+ K23m6*.lean, 161 files)           # K23 at m=6 (t0=1,048, n0=6,288)
│       ├── SlackTheorems.lean    # v2.0: B_alpha, K4 m>=12, peeling, Rev-Markov Long-Ear, cascade, CE-LLL
│       ├── SlackEndToEnd.lean    # v2.0: Tutte-Berge K_{2,r}/B_r/rK_{2,q}, Finset LLL, FormalConjectures
│       ├── CollisionNegative.lean # v2.0: odd D_N, Bonferroni N2/N3, K_{6,6,6} (N=649), K_{10} (N=271)
│       ├── TheoryOf811.lean      # v2.0: Sharp Dirac, F_2^{2j+1}, K_{a,b} quotients, Dirac>=34, K_{a,a}>=12
│       ├── TheoryOf811Extensions.lean # v2.0: F_2^d double, K_{a,b} UB, K_{6,b}>=80, Dirac bdry>=106
│       ├── DegeneracyTransition.lean  # v2.0: d=2..5 phase transition (K_{2,6}, K_{3,5}, K_{4,10}, K_{5,b}, K_{11,11})
│       ├── LinearDegeneracy.lean      # v2.5: O(d*e) Δ-free, planar 16.49e, K_k 3k^3/2, end-to-end rK3 (m>=4r+8)
│       ├── PolygonExtensions.lean     # v2.5: K_10 (N=136), K_{4,7,7}/K_{5,6,7}, odd K_{7,b}/K_{9,b}/K_{11,b}
│       ├── BowtieStability.lean       # v2.5: Bowtie (m=6) zero-exc W_cut(3,3) stability >= 19/28819 > 3/5000
│       ├── BowtieWave3.lean           # v2.5: Bowtie (m=6) rain-only W_cut(3,3)>=3/20 (t>=1) & W33&M=0 (t>=377)
│       ├── K5bAllIntegers.lean        # v2.5: Self-contained K_{5,b} all-integers core (27 theorems)
│       ├── ProjectiveBipartite.lean   # v2.5: F_q^D/H K_{2,b}, F_2^d K_{3,b}, Furedi K_{a,b} (21 theorems)
│       ├── PolygonCC.lean             # v2.5: Polygon CC-occupancy odd K_{5,b} b>=59 (12 theorems)
│       ├── PolygonWave6b.lean         # v2.5: Maximal-Sidon, sound Bonferroni, tripartite (13 theorems)
│       ├── CantelliWave78.lean        # v2.5: Restricted-domain DS, airtight cascade, tripartite (18 theorems)
│       ├── CantelliCyclicWave78.lean  # v2.5: Cyclic pair-out, prisms a>=52, Dirac bdry v>=104 (15 theorems)
│       ├── PolygonWave8.lean          # v2.5: Zero-SNF generic-degree odd K_{5,b} b>=43 (12 theorems)
│       ├── AbelPotential.lean         # v2.5: Discrete Abel potential 2.7275de..11.9085e (14 theorems)
│       ├── TreeQuotientUniversal.lean # v2.5: Schroder EGF, prisms a>=15, Dirac bdry v>=35 (7 theorems)
│       ├── TreeQuotientLaw.lean       # v2.5: Universal Tree-Quotient density & >50% failed (9 theorems)
│       ├── K4Ge9.lean (+ K4Ge9Core, K4m11, K4m10, K4m9) # v2.5 Wave 11: K_4 for all m>=9 (6 theorems)
│       ├── K5MinusP4Ge8.lean (+ K5MinusP4Ge8Core, K5MinusP4m10, K5MinusP4m9, K5MinusP4m8) # v2.5 Wave 12: K_5-(P_3 disj K_2) for all m>=8 (7 theorems)
│       └── BookB3Ge8.lean (+ BookB3m8*.lean, 83 RGS-sharded files) # v2.5 Wave 12b: Book B_3 = K_2 + \overline{K_3} for all m>=8 (4 theorems)
└── research/
    ├── ROUND2_REPORT.md          # Detailed v1.0.0 mathematical & computational report
    ├── audit_all_certs.py        # Zero-NumPy pure-Python exact Fraction auditor (14 base certs)
    ├── audit_classA_reduction_certs.py  # Zero-float exact Fraction auditor (4 Class A reduction certs)
    ├── verify_k13_complement_free.py    # 4.8s exhaustive K13 UNSAT verifier (all 13 S6-orbits)
    ├── verify_constructions_and_census.py
    ├── verify_review_breakthroughs.py
    ├── verify_2k3_bowtie_breakthroughs.py
    ├── v1_5/                     # v1.5 breakthroughs, 11 JSON certs, 15/15 zero-float checks
    ├── v2_0/                     # v2.0 general-theory suite (4 stdlib + 3 SymPy verifiers, 7/7 PASS)
    │   ├── README.md
    │   ├── run_all_verifiers.py  # Master runner (4/4 stdlib; 7/7 with --include-symbolic)
    │   ├── verifiers/            # 4 pure-stdlib zero-float int/Fraction auditors
    │   ├── symbolic/             # 3 exact SymPy/Fraction verifiers
    │   └── logs/                 # Audited verifier logs
    └── v2_5/                     # v2.5-dev Track C1/C2 & Wave 2–12 verifiers & Stage 2 diagnostics
        ├── README.md
        ├── RELEASE_NOTES_v2.5.0.md       # Draft GitHub release notes for v2.5.0
        ├── EXTERNAL_SUBMISSION_SUMMARY.md # erdosproblemaday.com & Palomar Registry summary
        ├── run_all_verifiers.py  # Master runner (18/18 stdlib; optional --include-diagnostics)
        ├── builders/             # build_bowtie_nonW33_cert, build_bowtie_wave3_certs, build_bowtie_wave3_rain_certs
        ├── certs/                # nonW33, w33_quantitative_and_m0, wave3_rain_lean, k4_m9_m10_m11, k5p4_m8_m9_m10, b3_m8_tb_flag5 JSON certs
        ├── verifiers/            # 18 pure-stdlib zero-float int/Fraction verifiers
        ├── diagnostics/          # Bowtie W_cut(3,3), bipartite probes, non-Abelian Cayley & K_{2,2,2} SA
        └── logs/                 # Audited verifier logs
```

---

## Reproducibility Commands

### 1. Tier A — Pure-Kernel Lean 4.33.1 Build & Axiom Audit
```powershell
cd lean
lake build --wfail
lake env lean AxiomAudit.lean
```

### 2. Tier B — Exact Pure-Python Zero-Float Verification (`v2.5` + `v2.0` 7/7 + `v1.5` 15/15 + Base Suite)
```powershell
python research/v2_5/run_all_verifiers.py                    # 18/18 pure-stdlib PASS
python research/v2_5/run_all_verifiers.py --include-diagnostics # + Stage 2 probes
python research/v2_0/run_all_verifiers.py                    # 4/4 pure-stdlib PASS
python research/v2_0/run_all_verifiers.py --include-symbolic # 7/7 with SymPy PASS
python research/v1_5/run_all_verifiers.py
python research/audit_all_certs.py
python research/audit_classA_reduction_certs.py
python research/verify_k13_complement_free.py
python research/verify_constructions_and_census.py
python research/verify_review_breakthroughs.py
python research/verify_2k3_bowtie_breakthroughs.py
```

### 3. Build PDF Manuscripts
```powershell
cd paper
pdflatex -interaction=nonstopmode erdos811.tex
pdflatex -interaction=nonstopmode erdos811.tex
pdflatex -interaction=nonstopmode erdos811_general_theory.tex
pdflatex -interaction=nonstopmode erdos811_general_theory.tex
```

---

## Acknowledgments & AI-Assistance Disclosure

Portions of the exploratory Flag Algebra computations, spectral SDP rounding, manuscript drafting, and Lean 4 formalization were developed with AI assistance. All mathematical claims have been independently verified under either **Tier A** (pure-kernel Lean 4.33.1 `lean/AxiomAudit.lean` using only `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide`) or **Tier B** (standalone zero-float exact `int`/`fractions.Fraction` Python stdlib auditors in `research/v2_5/`, `research/v2_0/`, `research/v1_5/`, and `research/`, cataloged in [`paper/VERIFY_BY_AI.md`](paper/VERIFY_BY_AI.md)).
