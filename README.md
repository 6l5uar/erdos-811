# Erdős Problem #811 — Sharp Thresholds, Exact Finite-Graph Certificates, Structural Obstructions, and Pure-Kernel Lean 4 Formalization

A complete, self-contained mathematical, computational, and machine-checked investigation of **Erdős Problem #811** (Erdős–Tuza, 1993): characterizing which finite graphs $G$ with $m = e(G)$ edges satisfy the **balanced rainbow property** (every balanced $m$-coloring of $K_{mt+1}$ with $t \ge t_0(G)$ contains a rainbow copy of $G$).

> **Verification Status (`v3.0.0` — Tier A vs. Tier B):**
> - **Tier A — Pure-Kernel Lean 4.33.1 (`lean/`):** **688 `.lean` files** (**686** files under `lean/Erdos811/`—including all Paper I–III modules plus the **36 new `v3.0.0` files / 31 logical modules** from Waves 1–15: `ConsumptionSubtractedAbel`, `CliqueThreeQuarters`, `ShearerIndep`, `KabMatchingLaw`, `VerstraeteWilson4Uniform`, `CliqueMatchingLaw`, `CycleSpectralBarriers`, `CyclomaticDegeneracy`, `SlackOneZeroDensityBarriers`, `GeneralOddAbelianBarriers`, `JansonInequality`, `CycleJansonLaw`, `K24m9Rigidity` [+3 DFS], `CycleJansonExtensions`, `MultipartiteMatchingLaw`, `SlackTwoZeroDensityBarriers`, `Flag6V3PsdCore`, `FiniteConcentration`, `HaxellTransversal`, `LocallySparseNibble` [`NibbleProb`, `NibbleMoments`], `BipartiteSeqEmbed`, `BipartiteLogDegeneracy`, `ConstantSlackCycles`, `UniversalPackingLaw`, `BookSharpRigidity`, `RepairEdgeSeparation`, `AugmentingPackingLaw`, `AugmentingPackingExt`, `UniversalAugmentingPacking`, `ConstantSlackSubdivisions`, and `SharpRigidityReinforcement`—plus `lean/Erdos811.lean` and `lean/AxiomAudit.lean`; **221,703 lines**), `lake build --wfail`, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 0 custom `axiom`. All **734** audited theorems in `AxiomAudit.lean` (**114** Paper I + **87** Paper II + **273** Paper III [`v2.5.0`] + **260** Paper IV [`v3.0.0`], including **98** direct `FormalConjectures` `fc_*`/`not_fc*` bridges [47 new in `v3.0.0`] plus `hasBalancedRainbowProperty_iff_fc` and `tendsto_fc_surviving_labeled_fraction_zero`) depend solely on `[propext, Classical.choice, Quot.sound]`.
> - **Tier B — Zero-Float Exact `int`/`fractions.Fraction` & `SymPy` Python Verifiers:**
>   - `research/v3_0/run_all_verifiers.py`: **22/22 fast pure-stdlib PASS (`~62s`) + 1/1 heavy cycle PSD PASS (`verify_ck_2k_minus_7_complete_exact.py`, 8 exact certs incl. `C_15(23)`) = 23/23 zero-float verifiers** (incl. unconditional **`Domino` at `m = 7`**, `t_0 = 4,664, n_0 = 32,649`, advancing `e(G) = 7` to **`170/177`**).
>   - `research/v2_5/run_all_verifiers.py`: **23/23 pure-stdlib PASS**, plus optional Stage 2 diagnostics (`--include-diagnostics`).
>   - `research/v2_0/run_all_verifiers.py`: **4/4 pure-stdlib PASS** (**7/7 PASS** with `--include-symbolic`).
>   - `research/v1_5/run_all_verifiers.py`: **15/15 PASS**, independently auditing all 11 rational/integer certificates in `research/v1_5/certs/`.
>   - `research/` base suite: all 18 JSON certificates (14 core + 4 Class A reduction) pass independent zero-NumPy `int`/`Fraction` verification.
> - **Companion Manuscripts (`paper/`):**
>   - **Paper I (`v1.5` classification & certificates):** [`paper/erdos811.pdf`](paper/erdos811.pdf) (preserved untouched; 0 errors, 0 warnings, 0 overfull hboxes).
>   - **Paper II (`v2.0` general structural theory):** [`paper/erdos811_general_theory.pdf`](paper/erdos811_general_theory.pdf) (0 errors, 0 warnings, 0 overfull hboxes).
>   - **Paper III (`v2.5.0` universal laws, sharp thresholds & algebraic barriers):** [`paper/erdos811_universal_laws_and_barriers.pdf`](paper/erdos811_universal_laws_and_barriers.pdf) ([`.tex`](paper/erdos811_universal_laws_and_barriers.tex); 34 pages, 0 errors, 0 warnings, 0 overfull hboxes).
>   - **Paper IV (`v3.0.0` asymptotic matching laws, constant-slack phase transitions, zero-density separations & sharp rigidity):** [`paper/erdos811_asymptotic_laws_and_phase_transitions.pdf`](paper/erdos811_asymptotic_laws_and_phase_transitions.pdf) ([`.tex`](paper/erdos811_asymptotic_laws_and_phase_transitions.tex); 25 pages covering all 36 new `.lean` files / 31 logical modules / 260 audited theorems and 23/23 `research/v3_0/` verifiers; 0 errors, 0 warnings, 0 overfull hboxes).
>   - **Audit Ledger:** [`paper/VERIFY_BY_AI.md`](paper/VERIFY_BY_AI.md) records the complete claim-by-claim Tier A / Tier B audit ledger across all four papers.

---

## Key Results

### 1. Sharp $e(G) \le 5$ Threshold, $e(G) = 6$ Classification (`65/68`), and $e(G) = 7$ Census (`170/177`)
- **Sharp Edge Threshold (Tier A):** All **45/45** non-isolated graphs with $1 \le e(G) \le 5$ satisfy the balanced rainbow property, while $K_4$ ($e(K_4) = 6$) is the exact minimum counterexample (Clemen–Wagner, 2023).
- **$e(G) = 6$ Classification (`65/68` settled — ALL 65 Tier A Lean 4.33.1 verified!):** **64 POSITIVE** (all **64** Tier A, including **$K_{2,3}$ at $m = 6$** in `K23m6.lean` with $t_0 = 1{,}048, n_0 = 6{,}288$, i.e. $n = 6t + 1 \ge 6{,}289$), **1 NEGATIVE ($K_4$)**, and **only 3 OPEN** within this self-contained work — the three 6-edge Eulerian graphs $\{C_6, 2K_3, \mathrm{Bowtie}\}$ at $m = 6$. (Combining contemporaneous Dec 2026 results below for $C_6$ and $2K_3$ narrows the global $e(G)=6$ frontier to $\mathrm{Bowtie}$ at $m=6$.)
- **$e(G) = 7$ Census (`170/177` settled at $m = 7$):** **163 POSITIVE** (**158** Tier A + **$\mathrm{Domino}$ (`Core6_222233b`, $t_0 = 4{,}664, n_0 = 32{,}649$)** in **Tier A\*/B** [`Flag6V3PsdCore.lean` + `verify_domino_m7_exact.py`] + `C_6 + pendant`, `C_6 \sqcup K_2`, `Core6_222233a` [$t_0 = 20, n_0 = 141$], and `K_3 \sqcup C_4` [$t_0 = 1{,}285{,}577{,}868, n_0 = 8{,}999{,}045{,}077$] in Tier B), **7 NEGATIVE** (Fano powers on $2K_3$/$\mathrm{Bowtie}$/$K_1 \vee P_4$, Tier A), and **only 7 OPEN**: `K_4 + pendant`, `K_4 \sqcup K_2`, $K_5 - (P_3 \sqcup K_2)$ (repo label `K5_minus_P4`; **Tier A** `K5MinusP4Mono.lean` proves $M(c)/\binom{n}{3} > 1/2500$ for $n \ge 9{,}924, t \ge 1{,}418$), $K_2 + \overline{K_3}$, `Core6_222224`, `Core6_222233c` ($\Theta(2,2,3)$), and $C_7$.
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

### 5. General Structural Theory (`v2.0.0` — Companion Paper II: [`paper/erdos811_general_theory.pdf`](paper/erdos811_general_theory.pdf))
- **Positive Slack Theory (Tier A `SlackTheorems.lean`, `SlackEndToEnd.lean`, `TheoryOf811Extensions.lean`):**
  - **6-line Reverse-Markov Long-Ear Theorem:** Every 2-core with a length-$\ge 3$ ear decomposition (all 2-regular graphs, cacti, ladders, Domino, $C_{\ge 4}$-books, $(\ge 3)$-subdivisions) has a rainbow copy whenever $m \ge 2e - 2$ and $t \ge \max(1, 2e - 4)$.
  - **Degeneracy, Peeling, & $K_4$:** $\Delta$-free linear degeneracy bound $m > 2d(e-1) + 32\binom{d}{2}(e-2) = O(d^2 e)$, zero-exception union bound, multiplicative vertex-peeling recurrence, and 10-line Cauchy–Schwarz zero-exception proof of $K_4$ at $m \ge 12$.
  - **Hypothesis-Free Tutte–Berge (`SimpleGraph.tutte`):** Zero-exception $K_{2,r}$ ($m \ge 3r-1$) and $B_r$ ($m \ge 3r$, independently proved by `QingCaiA`), Sparse-$C_0$ $rK_{2,q}$ ($m = 2qr + O(\sqrt{r})$, zero swaps), and 5-line zero-exception $K_{a,b}$ upper bound ($m \ge a^2(b-1)+\binom{a}{2}+1$, all $t \ge 1$).
  - **Mixed-Cherry Cascade & LLL:** Linear-branching cascade for unicyclic $rU_0$ ($m = kr + O_k(\sqrt{r\ln r})$, breaking $r^{2/3}$), self-contained finite-`Finset` asymmetric LLL ($m \ge e(4\Delta - 2)e$), Cluster-Expansion LLL arithmetic ($m > \frac{256}{27}M_B \le 9.4815\Delta e$; $4.74k^3$ for $K_k$), and exact equivalence bridge to DeepMind's `FormalConjectures` `811.lean`.
- **Universal Negative Theory & Matching Laws (Tier A `CollisionNegative.lean`, `TheoryOf811.lean`, `TheoryOf811Extensions.lean` + Tier B `research/v2_0/`):**
  - **$K_{6,6,6}$ Disproof & $K_{10}$ Sharpening (Tier A):** Odd-$D_N$ free action + Bonferroni pair/triple bounds disprove $K_{6,6,6}$ ($N=649, r=3$, solving Paper I Open Problem #3) and sharpen single-step cyclic cliques from $K_{11}$ to $K_{10}$ ($N=271$).
  - **First Bipartite Disproofs & Linear Matching Law (Tier A):** Quotient-lexicographic amplification ($Q(K_{a,b}) = \{K_{a,b}, K_{a,b}/e\}$) disproves all **$K_{a,a}$ ($a \ge 11$)** (sharpened from $a \ge 12$ via $K_{11,11}$ polygon 1-factorization) and all bounded-degeneracy **$K_{6,b}$ ($b \ge 80$)**, yielding **$m_0(K_{6,b}) = \Theta(b)$**.
  - **Degeneracy Phase Transition ($d \in \{2,3,4,5\}$, Tier A `DegeneracyTransition.lean`):** $\mathbb{F}_p^2$ determinant-fiber disproof of $K_{2,(p^2-1)/4}$ culminating in planar, series-parallel, treewidth-2 **$K_{2,6}$ ($m=12$)**; $\mathbb{F}_2^{2j}$ coset-packing disproof of **$K_{3,5}$ ($m=15$)**; $\mathbb{F}_3^{2j}$ subspace-packing disproof of **$K_{4,10}$ ($m=40$)**; Polygon 1-factorization disproof of **$K_{5,b}$ (all odd $b \ge 67$)**; and two-sided $d=2$ bracket $m_0(K_{2,b}) \in [3b-4, 3b-1]$ (open: $K_{2,4}, K_{2,5}$).
  - **Universal Dirac & Boundary Disproofs (Tier A):** Sharp Dirac 2-percolation ($\delta > v/2$) disproves every Dirac graph with $v \ge 34$; complete quotient classification at $\delta \ge v/2$ disproves every non-prism with $v \ge 38$, every prism $K_a \square K_2$ with $a \ge 53$, and hence **every graph with $\delta \ge v/2$ and $v \ge 106$** without exception.
  - **$\mathbb{F}_2^d$ Double Projective Holes (Tier A):** For every $d \ge 3$ (even & odd) and $e(C) \in \{2^d-2, 2^d-3\}$, every $m=(2^d-1)$-edge graph containing an Eulerian 2-percolating-decomposable core $C$ fails (including $K_5 \sqcup \frac{2^{2j}-13}{3}K_3 \sqcup 2K_2$ for all $j \ge 2$).
  - **Tier B Scaling Laws (`research/v2_0/`):** Zero-gap balanced matching laws $m_0(K_k) = \Theta(k^3/\ln k)$ (matching AJMP 2003 upper bound) and $m_0(K_{a,a}) = \Theta(a^3/\ln a)$, log-degree disproof ($e(H) \ge 2v\ln v, v \ge 418$), Paley $P_q$ ($q \ge 37$), and $K_{2^7}$ ($m=84$).

### 6. Post-`v2.0` Breakthroughs (`v2.5.0` — 30 Logical Lean Modules / 112 Pure-Kernel Files)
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
  - **Hardened Tier B (`verify_wave7_master_exact.py`, `verify_wave8_master_exact.py`):** Restores true Polygon `M` + place-infinity-last factors (excluding draft targets that fail under the true factor) and universal non-prism `v = 36` induced bounds; verifies all `87` Type-1+Type-2 triangle patterns toward $m_0(K_{a,b}) = \Theta(a^2 b / \ln a)$, Tangent-Line Shearer beating Füredi at `a = 1000`, and `K_{20,b}` step-induction (`b ≥ 200`).
- **Wave 9/10 — Abel-Summation Potential, Universal Tree-Quotient Amplification, Zero-One Law, & Complete Dirac Boundary Closure (Tier A `AbelPotential.lean` [14], `TreeQuotientUniversal.lean` [7], `TreeQuotientLaw.lean` [9] + Tier B `verify_wave9_grand_universal_laws_exact.py`, `verify_wave10_crowning_universal_laws_exact.py`):**
  - **Discrete Abel-Summation Non-Uniform Potential (`AbelPotential.lean`, 1,535 lines):** All $t \ge 1$, zero exceptions (`K = 200` bins) — general $d \ge 2$: **$m \ge 2.7275\,de$**, $d=2$: **$3.8052\,e$** (`9.46×` below Paper II's `36e`), $d=3$: **$6.4650\,e$**, $d=4$: **$9.1852\,e$**, planar $d \le 5$: **$11.9085\,e$** (`27.7×` below Paper II's `330e`), with `FormalConjectures` bridges. Tier B also confirms recursive clique bounds (`K_50`: `m_{t=1} = 60,708 ≈ 0.486 k³`, `9.2×` below CE-LLL `557,513`).
  - **Universal Tree-Quotient Amplification (`TreeQuotientUniversal.lean`, 3,257 lines; `TreeQuotientLaw.lean`, 1,919 lines):** Removes 2-percolation and minimum-degree hypotheses via OEIS `A000311` Schröder `T(v) ≤ (69/100)(200/77)^v v!` and `C^{∘2}` trie decomposition — disproving **$e \ge \lceil v^2/4 \rceil$** (`v ≥ 57, r = 6`), **$\rho = 1/2$** (`v ≥ 58, r = 7`), majority edges **$e \ge \lfloor \binom{v}{2}/2 \rfloor$** (`v ≥ 59, r = 8`), and proving **`>50%` of all labeled graphs fail for all $v \ge 59$** (`card_failed_labeled_graphs_gt_half`). Combined tree-quotient `(H, H/e_M, (K_{a+1}, K_a))` disproves prisms **$K_a \square K_2$ for all $a \ge 15$ ($v \ge 30$)**, closing the unconditional Dirac boundary **$\delta(H) \ge v/2$ for all $v \ge 35$** (`-71` vertices vs `v2.0` `v ≥ 106`!).
  - **Hardened Tier B (`verify_wave9_grand_universal_laws_exact.py`, `verify_wave10_crowning_universal_laws_exact.py`):** Density `ρ = 1/4` (`v ≥ 135`), `ρ = 1/10` (`v ≥ 380`); hardened gap-free log-degree `4v ln v` (`v ≥ 100`), `3v ln v` (`v ≥ 1,243`), 2-percolating `(7/4)v ln v` (`v ≥ 5,633`), `(3/2)v ln v` (`v ≥ 1,684,165`); KL & $G(v,p)$ Chernoff Zero-One tails; and universal lower bound under the true `4 ln v` slope ($c_0 \in \{1/17, 1/18, 1/20, 1/24\}$; draft targets `1/15, 1/16` excluded).
- **Wave 11–12b — Finite-Threshold Extensions for $K_4$, $K_5-(P_3\sqcup K_2)$, and Book $B_3$ (Tier A `K4Ge9.lean` [6], `K5MinusP4Ge8.lean` [7], `BookB3Ge8.lean` [4, 83 RGS-sharded files] + Tier B `verify_k4_m9_m10_m11_exact.py`, `verify_k5p4_ge8_exact.py`, `verify_b3_m8_exact.py`):**
  - **$K_4$ for ALL $m \ge 9$:** `hasRainbow_K4_ge9` (`t₀ = 1` zero exceptions for $m \ge 10$, `t₀ = 487` for $m = 9$; + `fc_hasRainbow_K4_ge9`).
  - **$K_5 - (P_3 \sqcup K_2)$ for ALL $m \ge 8$:** `hasRainbow_K5MinusP4_ge8` (`t₀ = 1` zero exceptions for $m \ge 9$, `t₀ = 22` for $m = 8$; + `fc_hasRainbow_K5MinusP4_ge8`).
  - **Book $B_3 = K_2 + \overline{K_3}$ for ALL $m \ge 8$:** `hasRainbow_B3_ge8` (`t₀ = 1` zero exceptions for $m \ge 9$, `t₀ = 406,319, n₀ = 3,250,553` for $m = 8$; + `fc_hasRainbow_B3_ge8`).
- **Wave 14 — Universal Laws Tier A Promotion & Full Asymptotic Zero-One Law (`TreeQuotientLaw.lean` [+2], `UniversalLawsTierA.lean` [17], 1,700 lines, ZERO Stirling, ZERO big `decide`, ZERO external citations):**
  - Promotes the headline Wave 10 Universal Laws directly into pure-kernel Lean 4.33.1 (`19` new audited theorems):
    - **Universal slack lower bound:** `not_hasBalancedRainbowPropertyAt_universal_slack_lb` ($10mv\ln(2v) \le e^2 \implies$ fails at $m$ colors), yielding **`m_0(K_k) = Ω(k^3/\ln k)`** (`not_hasBalancedRainbowPropertyAt_clique_cube_div_log`) and **`m_0(K_{a,a}) = Ω(a^3/\ln a)`** (`not_hasBalancedRainbowPropertyAt_biclique_cube_div_log`).
    - **Gap-free log-degree & sparse densities:** $e \ge 4v\ln v$ ($v \ge 100$, + `fc_*`), $\rho = 1/4$ ($v \ge 135$, + `fc_*`), $\rho = 1/10$ ($v \ge 380$, + `fc_*`).
    - **Full Asymptotic Zero-One Law (Labeled, `FormalConjectures`, & Unlabeled):** `card_surviving_labeled_exp_bound` ($3^{N-N/4}\cdot \mathrm{surv}(v) \le 4^N$, $v \ge 135$), `tendsto_surviving_labeled_fraction_zero`, `tendsto_fc_surviving_labeled_fraction_zero`, `card_surviving_unlabeled_exp_bound`, and `tendsto_surviving_unlabeled_fraction_zero`.
- **Wave 15 & Wave 19 — $\mathrm{Bowtie}$ ($m=6$) 1-Vertex Palette-Class & `W_cut(3,3)` `6/9 → 3/9` Rigidity (Tier A `BowtieOneVertexRigidity.lean` [13], 1,013 lines + Tier B `verify_bowtie_1v_6classes_exact.py`, `verify_bowtie_wcut_3of9_exact.py`):**
  - *Wave 15 (Sections 1–6, `9` audited):* Pure-kernel all-`t` ($t \ge 1$) elimination across the `13` $S_6$-orbits of maximal complement-free `10`-triple palette families (`1,024` total): **unconditional `3/13` classes (`86/1,024` families: `F11`, `F08`, `F06`)** and **`M = 0` `6/13` classes (`332/1,024` families: adds `F00`, `F07`, and `F12` via 3-line Mantel `mantel_O_le`)**, summarized in `no_vertex_in_6_killed_classes_of_M0`.
  - *Wave 19 (Section 7, `+4` audited, all `t ≥ 1`):* On `W_cut(3,3)` (`C_in = {0,1,2}, C_out = {3,4,5}`), proves unconditional `∑_{c∈{0,1,2}} tri_v(c,e,f) = 3t²` (`wcut_sum_triCount_pair_eq`) and **`≤ 6/9` vanished (`≥ 3/9` positive)** `(1-in, 2-out)` color triples (`wcut_card_pos_inOut_ge_3`); under `M = 0` (Mantel), proves `4 ∑_{e<f} O(e,f,a) ≥ 3t²` (`wcut_M0_sum_O_color_ge`) and **`≤ 3/9` vanished (`≥ 6/9` positive)** `(1-in, 2-out)` triples (`wcut_M0_card_pos_inOut_ge_6`).
  - *Wave 19 Stage 2 diagnostics (non-Tier-B):* `GPLT` (2/3-level) stays feasible on `M = 0`; finite Cayley & `17/18` support-graphons are `UNSAT`; `c = 0` Gilbert confirms `TRUE Flag6 ∩ Flag5-PSD` remains feasible (`dist: 0.04719 → 0.00159`, near `K4_5 ≈ 0.124, W33 ≈ 0.772`); first genuine `K_2`-rooted `Flag6-PSD` (`S_2 × S_5` 14 blocks, `W_6` Schur `5.67e-16`) pushes `W33 = 0.7702` with `min6` rebound `-7.47e-04` at `128` cuts (`probe_bowtie_k2_flag6.cpp`, `probe_bowtie_k2_flag6_psd.py`).
- **Wave 16 — `Latin(Z_2^d)` Zero-Density Barriers & Exact 2-Core Spectrum Equivalence (Tier A `ZeroDensityBarriers.lean` [12], 1,162 lines + Tier B `verify_latin_z2d_zero_density_exact.py`):**
  - Proves exact 2-core spectrum equivalence (`hasBalancedRainbowProperty_iff_of_same_core`), finite failure spectrum (`hasBalancedRainbowPropertyAt_of_degeneracy_27275`), exact balanced `latinZ2dColoring` on $K_{2^d(2^d k)+1}$ ($d \ge 3, k \ge 1$, $\le 3s(m-1)$ ordered repair pairs), and general zero-density barrier theorems (`not_hasPositiveRainbowDensity_of_two_odd`, `not_hasPositiveRainbowDensity_of_four_odd`), ruling out positive-density (Flag Algebra `OPT > 0`) proofs for the $m = 8$ graphs **`W_4`** (planar, $K_4$-free, 2-percolating), **`K_5 - P_3`**, **`K_{3,3} - e`**, and **`Θ(2,2,4)`**.
- **Wave 17 — Zero-Repair-Edge Odd-Abelian `PolygonBlowup(𝔽_p^d, s)` Barriers (Tier A `PolygonAbelianBarriers.lean` [17], 1,720 lines + Tier B `verify_polygon_abelian_barriers_exact.py`):**
  - Proves exact balance with **zero repair edges** outside the single apex $\infty$ for `polygonBlowupColoring` on $K_{p^d s + 1}$ ($\forall$ odd prime $p, d \ge 1, s \ge 1$), establishing:
    - Infinite planar/treewidth-2 exact 0-copy disproof family **`K_{2, (3^d - 1)/2} + e`** ($\forall d \ge 2, \forall s \ge 1$, incl. **`K_{2,4} + e`** at $m = 9$; + `fc_*` bridges).
    - Second planar/2-degenerate $m = 9$ exact 0-copy disproof **`G_{9,b}`** ($W_4 - (3,5)$ plus a $K_3$ ear at vertex $4$ on $(0,3)$, $\forall s \ge 1$; + `fc_*` bridge).
    - Universal odd-prime-power zero-density barriers (`card_rainbowEmbeddings_K2b_Fpd_le`, `not_hasPositiveRainbowDensity_of_two_mod_p`, `not_hasPositiveRainbowDensity_of_four_mod_p`) and concrete $m = 9$ **Book `B_4`** zero-density barrier (`not_hasPositiveRainbowDensity_B4`).
- **Wave 18 — Sharp Universal $K_{2,r}$ at $m = 3r - 2$ & $K_{2,4}/e \cong B_3$ (Tier A `K2rSharp3rMinus2.lean` [8] + `Erdos811.no_lex_base_K24_m8` [1], 909 lines + Tier B `verify_k2r_3r_minus_2_exact.py`):**
  - Lowers the hypothesis-free `SimpleGraph.tutte` threshold for ALL $r \ge 2$ from `m ≥ 3r - 1` (`SlackEndToEnd.lean`) to **`m ≥ 3r - 2` (`t ≥ 3`)** (`hasRainbow_K2r_3r_minus_2`, `hasRainbow_K2r_ge_3r_minus_2`, + `hasBalancedRainbowProperty_of_core_K2r_ge_3r_minus_2`, + `fc_hasRainbow_K2r_ge_3r_minus_2`), concretely lowering **$m_0(K_{2,4})$ from `11` to `10`** (`hasRainbow_K24_ge10`, `fc_hasRainbow_K24_ge10`) and narrowing the universal bracket at $r = (3^{d-1}+3)/2$ to $[3r-4, 3r-2]$.
  - Proves **exact sharpness of $t_0 = 3$ for infinitely many $r = (3^{d-1}+1)/2$** ($\forall d \ge 2, m = 3r - 2 = (3^d - 1)/2, t = 2$) via `AG(d,3) = 𝔽_3^d / {±1}` (`ag_d3_no_rainbow_K2r_sharp_t2`).
  - Proves `K_{2,4}/e ≅ B_3` embedding reduction (`hasRainbow_K24_contract_of_B3`, keeping `K2rSharp3rMinus2.lean` decoupled from `BookB3Ge8` for CI `lean-v2`) and master corollary `Erdos811.no_lex_base_K24_m8` (no balanced `8`-coloring at $t \ge 406{,}319$ is `(K_{2,4}, K_{2,4}/e)`-free).
  - *Stage 2 diagnostics (non-Tier-B):* `K_{2,4}` ($m=8$) full 12-block `Flag5 + TB(8v, ν ≤ 3) + H3_dir + Putinar SOS3` remains feasible (`M ∈ [0, 0.100940], R ∈ [0.625, 0.826880]`); 1-core C++20 Edmonds-Blossom Cayley SA on $\mathbb{Z}_N$ for `K_{2,9}..K_{2,4}` yields `0` hits (`best_viol ≥ 28`).
- **Stage 2 Frontier Diagnostics (`research/v2_5/diagnostics/`):**
  - **$\mathrm{Bowtie}$ ($m=6$):** Exhaustive $\mathbb{Z}_{25}$ cyclic scan (`0/10,395`), $K_{25}$ 2-switch SA, and corrected true `(3,3)` balanced color split $W_{\mathrm{cut}}(3,3)$ ($M = 1/36, R = 5/9$; `438/1,057` compatible orbits). Pure non-$W_{33}$ (`619/1,057` orbits) is now **provably excluded unconditionally for all $t \ge 1$** via the exact certificate in `BowtieStability.lean` (above); `probe_bowtie_clarabel_profile.py` confirms `M=0` is Flag5+PSD feasible ($K_4 \approx 0.1324, \text{non-}W_{33} \approx 0.2333$), `bowtie_free_m0_sa.cpp` reaches $K_{13}$ min `bow=272` (`M=3`) and $K_{25}$ min `bow=3,770` (`M=52`), and `probe_bowtie_k4_507_wedderburn.py` (full $507\times 507$ $S_4$-Wedderburn decomposition, `spec_err=1.71e-13`) confirms zero tightening from rainbow-$K_4$-rooted 6v PSD.
  - **Bipartite Frontier (`probe_bipartite_frontier.py`, `probe_positive_kab_and_k4b.py`, `probe_affine_quotient_kab.py`):** Cyclic `r=2` AP-run base `0.93315 < 1` and 2-nbr ideal `0.91970 < 1` isolate the even-$b$ $K_{5,b}$ proof target; $\mathbb{F}_{p^2}^*/H_{p-1}$ coset scan uncovers near-misses avoiding $K_{2,4}$ ($\mathbb{F}_{49}/H_6$), $K_{2,6}$ ($\mathbb{F}_{121}/H_{10}$), and $K_{2,7}$ ($\mathbb{F}_{169}/H_{12}$) while containing $H/e$; `AG(3,4)` fails on $K_{3,7}/e$ (5 L-shapes), and $K_{4,b}$ cyclic `r=2..5` remains above $T_r$.

### 7. Asymptotic Matching Laws, Constant-Slack Phase Transitions, `Domino` ($m=7$) & Sharp Rigidity (`v3.0.0` — Companion Paper IV: [`paper/erdos811_asymptotic_laws_and_phase_transitions.pdf`](paper/erdos811_asymptotic_laws_and_phase_transitions.pdf))

Waves 1–15 add **36 `.lean` files (31 logical modules, 59,689 lines, 260 audited theorems, 47 direct `fc_*` bridges)** bringing the full pure-kernel Lean 4.33.1 library to **688 files, 221,703 lines, and 734 audited theorems (98 direct `fc_*`/`not_fc*` bridges + 2 structural/limit bridges)**, paired with **22/22 fast + 1/1 heavy (`23/23` total)** zero-float pure-stdlib Python verifiers in [`research/v3_0/`](research/v3_0/README.md):

- **Consumption-Subtracted Abel Potentials & Cliques (`ConsumptionSubtractedAbel`, `CliqueThreeQuarters`, `CyclomaticDegeneracy`):** Zero-exception ($\forall t \ge 1, k \le e$) bounds dropping general $d \ge 2$ to **`1.78de`**, $d \le 2$ to exact **`3e`** (**`2.80e`** for $t \ge 10$), $d \le 3$ to **`4.50e`**, $d \le 4$ to **`6.25e`**, and planar $d \le 5$ to exact **`8e`** (**`41.3×`** below Paper II's `330e`); cliques halved to $\lceil \frac{3}{4} k^3 \rceil$ (all $k \ge 2, t \ge 1$) and $0.71 k^3$ ($k \ge 100$); exact cyclomatic potential $B + k = e + r_0$ ($2e + O(\sqrt{ce})$).
- **Exact Two-Parameter Matching Laws (`ShearerIndep`, `KabMatchingLaw`, `VerstraeteWilson4Uniform`, `CliqueMatchingLaw`, `MultipartiteMatchingLaw`):** Citation-free, Stirling-free, zero-exception $\frac{1}{46} a^2 b/\ln(a+2) \le m_0(K_{a,b}) \le 22 a^2 b/\ln(a+2)$ (all $2 \le a \le b$; Tier B `C_up = 10`) and $\frac{1}{50} k^3/\ln(k+2) \le m_0(K_k) \le 200{,}000 k^3/\ln(k+2)$ (all $k \ge 2, t \ge 1$, via the first Lean 4 formalization of the Verstraëte–Wilson 4-uniform theorem); zero-gap complete multipartite $(3{,}200{,}000\,de)^3 \le m^3 \ln(d+2)$.
- **General Bipartite Log-Saving Degeneracy (`BipartiteLogDegeneracy` + 6 files):** Zero-exception, citation-free $m_0(H) \le 1500\,de/\ln(d+2)$ for all isolated-free bipartite graphs with $\Delta(B) \le d$ ($d \ge 2$, all $t \ge 1$; crossover $d_0 = 2^{360}$ via greedy $6de$, iterated locally sparse nibble, finite McDiarmid, and Haxell independent transversals).
- **Cycle Spectral Barriers, $m \ge 2k - 7$ Closure & Non-Spectral Shadow–Janson (`CycleSpectralBarriers`, `JansonInequality`, `CycleJansonLaw`, `CycleJansonExtensions`, `verify_ck_2k_minus_7_complete_exact.py`):** $C_8(8)$ proved unique zero-slack diagonal escape ($k \ge 5$); Tier B closes **`m ≥ 2k - 7` for ALL `k ≥ 8`** (8 exact PSD certs incl. $C_{15}(23)$ + $k \ge 16$ Möbius tail); Shadow–Janson gives $m_0(C_k) \le k + 12(\ln m)^3/(\ln\ln m)^2$, unicyclic zero-slack, and all 2-regular graphs.
- **Constant-Slack Cycles & Subdivisions (`ConstantSlackCycles`, `ConstantSlackSubdivisions`):** Hypergeometric trace moments prove $m_0(C_k) \le k + 3$ ($\forall k \ge 4{,}094, t \ge 8k^2 m$), yielding the **exact single-integer positive-density jump** between $m = 2^d$ (zero density) and $m \in [2^d + 1, 3(2^d - 2)]$ (positive density, with `HasRainbow` for all $m \ge 2^d + 1$, $\forall d \ge 12$), plus constant-slack subdivisions ($120q^2 + 12{,}000 \le L$, loopless connected base; $\Theta_{L,L,L}$ at $3L + 6$ and $K_4$-subdivision at $6L + 12$).
- **Universal & 2-for-1 Augmenting Packings (`UniversalPackingLaw`, `AugmentingPackingLaw`, `AugmentingPackingExt`, `UniversalAugmentingPacking`):** Bipartite slope `1` ($\lim_{r\to\infty} m_0(rF)/e(rF) = 1$), $\chi$-chromatic packing, universal $rC_k$ (`(k+1)r + k^3`), $rK_4^-$ (`8r + 100`), $rB_3$ (`13r + 200`), and universal $rK_k$ slope $(k-2)\binom{k}{2}+1$ ($rK_4$: `13r+641`, $rK_5$: `31r+9,559`, $rK_6$: `61r+97,590`).
- **Barriers, `m_0 < m_0^+` Separation & Unconditional `Domino` ($m=7$) (`SlackOne/TwoZeroDensityBarriers`, `GeneralOddAbelianBarriers`, `RepairEdgeSeparation`, `Flag6V3PsdCore` + `verify_domino_m7_exact.py`):** Slack `+1/+2` (incl. fan $K_5 - P_4 \cong K_1 \vee P_4$ at $m=8$, distinct from $K_5 - (P_3 \sqcup K_2)$) & odd-abelian `PolygonBlowup(G,s)` barriers (all non-squarefree odd $B_b$ and $\mathbb{F}_7^d$); constructive 1-repair $m_0 < m_0^+$ separation on $C_{2^d-2}$ and $\mathrm{Domino}$ ($m=8$); **unconditional $\mathrm{Domino}$ ($m=7$, Tier A\*/B: $t_0 = 4{,}664, n_0 = 32{,}649$, `6,457,636` deduped exts, `0` violators, advancing $e(G)=7$ to `170/177`)** and second strict non-monotonicity of positive rainbow density in $m$.
- **Sharp Rigidity on Open Finite Frontiers (`K24m9Rigidity` [+3 DFS], `BookSharpRigidity`, `SharpRigidityReinforcement`):** $K_{2,4}$ ($m=9$) $t=1$ resolution, $K_{10}$ 9-bad extremality, and **all-$t \ge 1$ Type-T $(3,3,3)$ forcing**; Book $B_r$ ($m=3r-1$) $t=1$, $t=2$ ($r \not\equiv 1 \pmod{10}$), universal $K_1 \sqcup (r-1)K_3$ pair rigidity, and $\mathrm{AG}(d,3)$ disproofs at $m=3r-2$; $\mathrm{Bowtie}$ ($m=6$) unconditional $W_{\mathrm{cut}}(3,3)$ defect-explosion gap $(9/2)t^2$.

### Contemporaneous Developments (Sept–Dec 2026)
While our `v1.5`–`v2.5` releases provide the self-contained unrestricted Lean 4.33.1 resolution of $K_{2,3}$ ($m = 6$), the $e(G)=7$ `169/177` census, the $C_8(8)$ and $C_k$ ($m \ge 2k - 6$) spectral theory, the Class A Convex-Mixture No-Go Meta-Theorem, the Companion Paper II General Structural Theory, and the **652-file, 474-theorem** pure-kernel Lean 4.33.1 library, several independent projects posted results on specific subcases of Erdős Problem #811 between September and December 2026 (with **8 of 9** submissions on `erdosproblemaday.com/problem/811` explicitly citing `6l5uar/erdos-811`):
- **All cliques $K_q$ ($q \ge 4$):** Kenta Kitamura (`KitaKen1/erdos-811-lean`, Sept 2026, pure-kernel Lean 4.27.0) formalized the Axenovich–Clemen all-cliques counterexample conjecture.
- **Class A $2K_3$ structural reduction:** `coleski/erdos811-class-a` (Sept 13, 2026) posted an exact Class A structural reduction package for two disjoint rainbow triangles ($2K_3$) via symmetry orbits and a 5-vertex census.
- **Rainbow $C_6$ ($m = 6$):** Chuang Wang (Nov 2026, Zenodo `10.5281/zenodo.24464890`) gave a DRAT-checked SAT proof at $K_{13}$ and resolved vertex-transitive (including Cayley) balanced $6$-colorings. Samson Fraser (`samsonmaximus/c6-proof`, Dec 8, 2026, Zenodo `10.5281/zenodo.24987537`, Lean 4 with `native_decide` across 14,101,731 LP+SAT cases) and `OurGoldbachProofs`/`@woainiaki13` (`OurGoldbachProofs/erdos-811-rainbow-cycle`, Dec 14, 2026, pure-kernel Lean 4.36.0) independently proved rainbow $C_6$ for all sufficiently large $t$ (non-explicit $t_0$).
- **Rainbow $2K_3$ ($m = 6$):** Cinna Davis & OpenAI Codex (`1337isnot1337/solved-conjectures`, Dec 12, 2026) posted a computer-assisted proof for all $t \ge 104$ ($n \ge 625$) using a zero-expectation, nonnegative $6$-point integer score checked in C++ `Boost.Multiprecision` (not yet Lean-formalized or peer-reviewed), bypassing our Class A Convex-Mixture No-Go Meta-Theorem (cited from our `v1.0.0` deposit) via a finite-base positive-probability event in the infinite lexicographic power.
- **Books & bicliques:** `QingCaiA` (`balanced-rainbow-books`, `balanced-six`, Dec 12–13, 2026, Lean 4.19.0) classified $B_r$ and $K_{2,r}$ along $m = 3s+1$ ($s=(3^k-1)/2$), independently proved $B_r$ ($m \ge 3r, t \ge 1$) and $K_{2,r}$ ($m \ge 3r-2, t \ge 3$), and proved the sharp cutoff $t > 4$ for vertex-transitive $K_{2,3}$ ($m = 6$), explicitly crediting our `v1.5` development branch for the unrestricted $K_{2,3}$ ($m = 6$) resolution at $t \ge 1{,}048$.
- **Quantitative $C_6$ density & leaf extensions:** Fernando Moreno Ruiz (`f3rnandomoreno/erdos-811-rainbow-six-cycles`, Dec 21, 2026; citing our `v1.5.0` survey) bounded the minimum rainbow $C_6$ count $r(d)$ in balanced 6-colorings of $K_{6d+1}$ by $(9 - \frac{3\sqrt{10}}{2} - o(1))d^5 \le r(d) < 162 d^5$; `xsyg490423/erdos811-rainbow-leaf-extension` (Dec 16, 2026, Lean 4) analyzed leaf extensions around a prescribed rainbow $C_6$ in balanced 12-colorings.
- **Palomar Registry $K_4$ formalization:** `PALOMAR-2026-12-19-000293` (`palomar-registry.org`, Dec 19, 2026) registered a Lean 4 formalization of Clemen–Wagner's $K_4$ disproof on $K_{13^k}$, adapted verbatim from Google DeepMind's `formal-conjectures` definitions.
- **Complete multipartite & tripartite subcases (`PARTIAL`):** Javi Lopez (`Javilop/erdos-811-balanced-rainbow`, Dec 24, 2026; listed `PARTIAL` on `erdosproblemaday.com/submission/v7aby8`) posted prose + finite Python/C/C++ checks (with Lean 4 proofs of two counting lemmas in `formal/Count.lean`, `formal/GraphWords.lean`) showing that among sufficiently large complete multipartite graphs precisely stars satisfy #811 (concrete $K_{5,b}$ for $b \ge 2{,}300$), a density obstruction $v(\log v + 3\log\log v + C)$ via Speyer's Main Theorem ($5$ self-contained), and $K_{3,3,3}/K_{4,4,4}/K_{5,5,5}$ (orders 28, 97, 76).
- **Biclique classification & octahedron $K_{2,2,2}$ (`PARTIAL`):** Javi Lopez (`Javilop/erdos-811-bicliques` + 2 supplements, Dec 24, 2026; updated Dec 27 with `REVIEW-nqjvyt.md` on `erdosproblemaday.com/submission/nqjvyt`, explicitly building on our two papers at `ded387a`) formalized a Lean disproof of the octahedron $K_{2,2,2}$ ($n \ge 1{,}705, n \equiv 1 \pmod{24}$, completing $K_{a,a,a}$), plus biclique exclusions ($K_{2,5}, K_{3,3}, K_{4,4}, K_{2,9}$ in Supplement 1 [Lean] and $K_{4,5}$ in Supplement 2 [$n \ge 1{,}601, n \equiv 1 \pmod{40}$]) leaving only $K_{2,4}$ and $K_{3,4}$ open among $K_{a,b}$.
- **Long-ear & sparse graphs with 3 spare edges (`VERIFIED`):** Daniel Seijo (`palmentropyc/erdos-811`, Dec 27, 2026, `k8bzij`; `palmentropyc/erdos-811-b`, Dec 27–28, 2026, `6ft9bi`, both citing our Paper II Long-Ear bound $m \ge 2e(C) - 2$) proved positive results for graphs with cyclomatic number $r \ge 1$, $m \ge 2000(3r-2)^5$, and $\ge 3$ edges outside the 2-core ($t \ge 8m^3$), and for $m \ge 2^{16}$ long-ear 2-cores with $O(m/\log m)$ cycles and $3$–$4$ (or $2\lceil\log_2 m\rceil$) spare edges.
- **Rainbow packings (`VERIFIED`):** Javi Lopez (`Javilop/erdos-811-rainbow-packings`, Dec 24–25, 2026; upgraded from `UNVERIFIED` to **`VERIFIED`** on `erdosproblemaday.com/submission/zchxfg`, explicitly citing Open Problem 4 of our Paper II and `LinearDegeneracy.lean` at `95493cf`) proved constant-slack bounds $m_0(rK_3) \le 3r + 36$ and $m_0(rK_{2,q}) \le (2r + 35)q$ for sufficiently large $r$ with Lean proofs.
- **Long cycles with constant slack (`VERIFIED`):** `ToskElCalcetin/erdos-lean` (Dec 26, 2026; **`VERIFIED`** on `erdosproblemaday.com/submission/e4886h`, pure Lean rebuilt & verified, citing our Paper I `v1.5.0` Zenodo `25455766` $1.385k$ bound & question) proved that $m \ge k + 3$ suffices for a rainbow $C_k$ whenever $k \ge 1{,}200$ and $t \ge m^2 k^2$.
- **Sharp $K_{2,3}$ ($m=6$) cutoff (`PARTIAL`):** `friedman-max/math` (Dec 26, 2026; `PARTIAL` on `erdosproblemaday.com/submission/h3bawf`, citing our `v1.5.0` pure-kernel $t \ge 1{,}048$ proof) lowered the $K_{2,3}$ ($m=6$) threshold to $t \ge 6$, with finite cases relying on `native_decide` (`Lean.ofReduceBool`).
- **Ongoing Bowtie ($m=6$) & $K_{2,3}$ tracking (`1337isnot1337/solved-conjectures`, Dec 27–28, 2026):** Issue [`#1827`](https://github.com/1337isnot1337/solved-conjectures/issues/1827) ($K_{2,3}, m=6$) recorded our `v1.5.0` pure-kernel proof as the prior resolution (with bot source-blob verification); issue [`#1809`](https://github.com/1337isnot1337/solved-conjectures/issues/1809) ($\mathrm{Bowtie}, m=6$, citing our `v1.0.0`, `ded387a`, and `7415007` cut/12-part/6-part obstructions) remains open (`claim-released`, no Dec 28 commits) with Dec 27 partial stability notes (`FOUR.md`, `TOTAL.md`, `SIX.md`, `GROUPS.md`, and `DISJOINT.md` showing $\ge c d^6$ vertex-disjoint complementary-palette triangle pairs).

**Zero-Overlap Positioning of `v2.5.0`:** Our `v2.5.0` advances (**474** pure-kernel Lean 4.33.1 audited theorems across **652** `.lean` files / **161,637** lines; **23/23** pure-stdlib zero-float verifiers; **0** `sorry`, **0** `native_decide`, **0** custom axioms) remain strictly independent and complementary to the late-December 2026 subcase papers above:
- **$\Delta$-free linear degeneracy $O(de)$ (Tier A):** uniform potential `3.733de`, planar `16.49e`, cliques $\lceil \frac{3}{2} k^3 \rceil$ (`LinearDegeneracy.lean`, $t \ge 2(m - A)(k - 2) + 1$), sharpened via discrete Abel-summation non-uniform potential (`AbelPotential.lean`, all $t \ge 1$ when $k \le e$) to general `2.7275de`, $d=2$: `3.8052e`, $d=3$: `6.4650e`, $d=4$: `9.1852e`, planar $d \le 5$: `11.9085e`.
- **Universal Tree-Quotient amplification, slack lower bound & full Zero-One Law (Tier A):** Schröder `A000311` EGF majorant & `C^{∘2}` trie decomposition (`TreeQuotientUniversal.lean`, `TreeQuotientLaw.lean`, `UniversalLawsTierA.lean`) disproving $e \ge \lceil v^2/4 \rceil$ ($v \ge 57$), $\rho = 1/2$ ($v \ge 58$), majority edges ($v \ge 59$), $e \ge 4v\ln v$ ($v \ge 100$), $\rho = 1/4$ ($v \ge 135$), $\rho = 1/10$ ($v \ge 380$), establishing $m_0(H) \ge \frac{1}{20}\bar{d}(H)e(H)/\ln(2v)$ (and $\Omega(k^3/\ln k)$, $\Omega(a^3/\ln a)$), and proving the full labeled, `FormalConjectures`, and unlabeled Asymptotic Zero-One Laws (`tendsto_surviving_*_fraction_zero`).
- **Finite-threshold extensions for $K_4$, $K_5-(P_3\sqcup K_2)$, and Book $B_3$ (Tier A):** `K4Ge9.lean` ($m \ge 9$), `K5MinusP4Ge8.lean` ($m \ge 8$), and 83-file RGS-sharded `BookB3Ge8.lean` ($m \ge 8$, $t_0 = 406{,}319$).
- **Prisms & unconditional Dirac boundary closure (Tier A):** combined tree-quotient prisms $K_a \square K_2$ ($a \ge 15, v \ge 30$) and self-contained unconditional $\delta(H) \ge v/2$ for **all $v \ge 35$** (down from $v \ge 106$ in `v2.0` and $v \ge 104$ in Wave 7–8).
- **Projective bipartite families & Füredi reduction (Tier A):** coordinate-free $\mathbb{F}_q^D / H$ projection-fiber $K_{2,q+1}$ infinite family ($q \equiv 1 \pmod 4$; `50` zero-slack $K_{2,b}$ for $b \le 200$), $\mathbb{F}_2^d$ $K_{3,2^{d-2}+1}$ ($m_0 \ge 4b-4$), and Füredi $K_{a,b}$ reduction (`ProjectiveBipartite.lean`).
- **$\mathrm{Bowtie}$ ($m=6$) quantitative stability & 1-vertex rigidity (Tier A & B):** zero-exception ($t \ge 1$) $\rho(W_{\mathrm{cut}}(3,3)) \ge 3/20 = 0.15$, `W_cut(3,3) ∧ M = 0` infeasibility ($t \ge 377$), and 1-vertex palette-class eliminations (`3/13` = `86/1,024` unconditional, `6/13` = `332/1,024` under `M = 0`, all `t ≥ 1`) in pure-kernel Lean 4 (`BowtieStability.lean`, `BowtieWave3.lean`, `BowtieOneVertexRigidity.lean`); Tier B 4-block `W_cut(3,3) ≥ 14/25 = 0.56` and `Bowtie ∧ M=0 ∧ K4-free` infeasibility.
- **Citation-free, zero-SNF $K_{5,b}$ (Tier A & B):** pure-kernel Lean 4 odd $K_{5,b}$ for $b \ge 43$ (`PolygonWave8.lean` — **$53\times$** smaller than `Javilop`'s `PARTIAL` prose threshold $b \ge 2{,}300$) plus self-contained all-integers $K_{5,b}$ for $b \ge 73{,}465$ (Tier B + 27-theorem `K5bAllIntegers.lean` core).
- **End-to-end linear $rK_3$ & airtight cascade (Tier A):** `hasRainbow_rK3_linear` ($m \ge 4r + 8$, `LinearDegeneracy.lean`) and `airtight_cascade_*` (`CantelliWave78.lean`).
- **Verbatim `FormalConjectures` specification bridge (Tier A):** `hasBalancedRainbowProperty_iff_fc` (`SlackEndToEnd.lean`) plus `tendsto_fc_surviving_labeled_fraction_zero` and **51** direct `fc_*` / `not_fc*` bridge theorems audited in `lean/AxiomAudit.lean`.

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
│   ├── erdos811_universal_laws_and_barriers.tex # Paper III: Universal Laws & Barriers (v2.5.0)
│   ├── erdos811_universal_laws_and_barriers.pdf # Compiled Paper III PDF (34 pages, 0 errors/warnings/overfulls)
│   ├── erdos811_asymptotic_laws_and_phase_transitions.tex # Paper IV: Asymptotic Laws & Phase Transitions (v3.0.0)
│   ├── erdos811_asymptotic_laws_and_phase_transitions.pdf # Compiled Paper IV PDF (25 pages, 0 errors/warnings/overfulls)
│   └── VERIFY_BY_AI.md           # Claim-by-claim Tier A / Tier B audit ledger (Papers I–IV)
├── lean/
│   ├── lakefile.toml             # Lean 4.33.1 project config (Mathlib v4.33.1)
│   ├── lean-toolchain            # leanprover/lean4:v4.33.1
│   ├── Erdos811.lean             # Master theorem exports
│   ├── AxiomAudit.lean           # #print axioms audit on 474 exported theorems
│   └── Erdos811/                 # 650 pure-kernel files (161,637 total lines across 652 .lean files)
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
│       ├── TreeQuotientLaw.lean       # v2.5: Universal Tree-Quotient density & >50% failed (11 theorems)
│       ├── UniversalLawsTierA.lean    # v2.5 Wave 14: Slack LB, 4v ln v, rho=1/4,1/10, Zero-One Law (17 theorems)
│       ├── BowtieOneVertexRigidity.lean # v2.5 Wave 15 & 19: Bowtie (m=6) 1v palette & W_cut(3,3) 6/9->3/9 rigidity (13 theorems)
│       ├── ZeroDensityBarriers.lean  # v2.5 Wave 16: Latin(Z_2^d) zero-density barriers & 2-core equiv (12 theorems)
│       ├── PolygonAbelianBarriers.lean # v2.5 Wave 17: Zero-repair-edge F_p^d barriers, K_{2,(3^d-1)/2}+e, G_{9,b}, B_4 (17 theorems)
│       ├── K2rSharp3rMinus2.lean      # v2.5 Wave 18: Sharp K_{2,r} m=3r-2 (t>=3), AG(d,3) t=2 sharpness, K_{2,4}/e ≅ B_3 (8+1 theorems)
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
    ├── v2_5/                     # v2.5.0 Track C1/C2 & Wave 2–19 verifiers & Stage 2 diagnostics
    │   ├── README.md
    │   ├── RELEASE_NOTES_v2.5.0.md       # GitHub release notes for v2.5.0
    │   ├── EXTERNAL_SUBMISSION_SUMMARY.md # erdosproblemaday.com & Palomar Registry summary
    │   ├── run_all_verifiers.py  # Master runner (23/23 stdlib; optional --include-diagnostics)
    │   ├── builders/             # build_bowtie_nonW33_cert, build_bowtie_wave3_certs, build_bowtie_wave3_rain_certs
    │   ├── certs/                # nonW33, w33_quantitative_and_m0, wave3_rain_lean, k4_m9_m10_m11, k5p4_m8_m9_m10, b3_m8_tb_flag5 JSON certs
    │   ├── verifiers/            # 23 pure-stdlib zero-float int/Fraction verifiers
    │   ├── diagnostics/          # Bowtie W_cut(3,3), bipartite probes, non-Abelian Cayley & K_{2,2,2} SA
    │   └── logs/                 # Audited verifier logs
    └── v3_0/                     # v3.0.0 Waves 1–15 zero-float verifiers & exact certs
        ├── README.md
        ├── run_all_verifiers.py  # Master runner (22/22 fast; +1 heavy via --include-heavy)
        ├── certs/                # ck_v3_all_exact_certs.json (8 certs), domino_m7_exact_cert.json
        ├── verifiers/            # 23 pure-stdlib zero-float int/Fraction verifiers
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

### 2. Tier B — Exact Pure-Python Zero-Float Verification (`v3.0` 23/23 + `v2.5` 23/23 + `v2.0` 7/7 + `v1.5` 15/15 + Base Suite)
```powershell
python research/v3_0/run_all_verifiers.py                    # 22/22 fast pure-stdlib PASS (~62s)
python research/v3_0/run_all_verifiers.py --include-heavy    # + C_9..C_15 exact PSD
python research/v2_5/run_all_verifiers.py                    # 23/23 pure-stdlib PASS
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
pdflatex -interaction=nonstopmode erdos811_universal_laws_and_barriers.tex
pdflatex -interaction=nonstopmode erdos811_universal_laws_and_barriers.tex
pdflatex -interaction=nonstopmode erdos811_asymptotic_laws_and_phase_transitions.tex
pdflatex -interaction=nonstopmode erdos811_asymptotic_laws_and_phase_transitions.tex
```

---

## Acknowledgments & AI-Assistance Disclosure

Portions of the exploratory Flag Algebra computations, spectral SDP rounding, manuscript drafting, and Lean 4 formalization were developed with AI assistance. All mathematical claims have been independently verified under either **Tier A** (pure-kernel Lean 4.33.1 `lean/AxiomAudit.lean` using only `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide`) or **Tier B** (standalone zero-float exact `int`/`fractions.Fraction` Python stdlib auditors in `research/v2_5/`, `research/v2_0/`, `research/v1_5/`, and `research/`, cataloged in [`paper/VERIFY_BY_AI.md`](paper/VERIFY_BY_AI.md)).
