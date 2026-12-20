# Erdős Problem #811 — Sharp Thresholds, Exact Finite-Graph Certificates, Structural Obstructions, and Pure-Kernel Lean 4 Formalization

A complete, self-contained mathematical, computational, and machine-checked investigation of **Erdős Problem #811** (Erdős–Tuza, 1993): characterizing which finite graphs $G$ with $m = e(G)$ edges satisfy the **balanced rainbow property** (every balanced $m$-coloring of $K_{mt+1}$ with $t \ge t_0(G)$ contains a rainbow copy of $G$).

> **Verification Status (`v1.5` — Tier A vs. Tier B):**
> - **Tier A — Pure-Kernel Lean 4.33.1 (`lean/`):** **534 `.lean` files** (**532** files under `lean/Erdos811/`—17 core modules plus sharded `C7m10*` [251], `K5MinusP4*` [103], and `K23m6*` [161]—plus `lean/Erdos811.lean` and `lean/AxiomAudit.lean`; **75,792 lines**), `lake build --wfail` (`3,558` jobs), 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 0 custom `axiom`. All **114** audited theorems in `AxiomAudit.lean` depend solely on `[propext, Classical.choice, Quot.sound]`, including **all 65/68 settled $e(G)=6$ graphs** and **all seven complete infinite 2-core families** $\{\emptyset, K_3, C_4, K_4^-, C_5, \mathrm{House}, K_{2,3}\}$ (with $K_{2,3}$ at $m = 6$ in `K23m6.lean` + unified `hasRainbow_K23_all` / `hasBalancedRainbowProperty_of_core_K23`), $C_7(10)$ ($t_0 = 1{,}266, n_0 = 12{,}661$ in `C7m10.lean`), $K_5 - (P_3 \sqcup K_2)$ monochromatic-triangle forcing ($M(c)/\binom{n}{3} > 1/2500$ for $n \ge 9{,}924, t \ge 1{,}418$ in `K5MinusP4Mono.lean`), uniform $C_6$ for all $m \ge 9$ (`C6m9Plus.lean`), uniform $C_k$ for $m \ge 2k - 2 \dots 2k - 5$ and $C_7(11)$ ($t_0 = 77$, `CkUniform.lean`), $\mathrm{Bowtie}$/$2K_3$ ($m \ge 8$ positive, $m=7$ Fano disproofs), 7 starred core certificates, percolation/cyclic bases, and $\mathrm{AG}(2,3)/\mathbb{F}_2^3/\mathrm{AG}(2,5)/W_{12}/W_6$.
> - **Tier B — Zero-Float Exact `int`/`fractions.Fraction` Python Stdlib Verifiers (`research/v1_5/` & `research/`):**
>   - `research/v1_5/run_all_verifiers.py`: **15/15 PASS** (14 standalone zero-float verifiers under `research/v1_5/verifiers/` + `builders/phase7_c6_m8_m9_breakthrough.py`), independently auditing all 11 rational/integer certificates in `research/v1_5/certs/` (covering the remaining Tier B breakthroughs: unconditional $C_6(m=7)$, $C_6(m=8)$, unconditional `Core6_222233a` at $m=7$, $K_3 \sqcup C_4$ at $m=7$, Level-5 pure-spectral $C_8(m=8)$, 18 MultiDeg PSD + Distinct-Block Spectral Möbius $C_k$ for $m \ge 2k-6$ with slope $< 1.385$, and barrier diagnostics, plus independent cross-checks of Tier A modules).
>   - `research/` base suite: all 18 JSON certificates (14 core + 4 Class A reduction) pass independent zero-NumPy `int`/`Fraction` verification (`audit_all_certs.py`, `audit_classA_reduction_certs.py`), alongside `verify_k13_complement_free.py`, `verify_constructions_and_census.py`, `verify_review_breakthroughs.py`, and `verify_2k3_bowtie_breakthroughs.py`.
> - **Manuscript & Audit (`paper/`):** [`paper/erdos811.pdf`](paper/erdos811.pdf) compiles cleanly with `pdflatex` (0 errors, 0 warnings, 0 undefined references, 0 overfull hboxes), and [`paper/VERIFY_BY_AI.md`](paper/VERIFY_BY_AI.md) records the complete claim-by-claim Tier A / Tier B audit ledger. Remaining Lean formalization targets (`C6m8.lean`, `K3DisjC4m7.lean`, and post-roadmap spectral/`Flag6` targets) are specified in [`research/v1_5/LEAN_ROADMAP.md`](research/v1_5/LEAN_ROADMAP.md).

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

### Contemporaneous Developments (Sept–Dec 2026)
While our `v1.5` release provides the self-contained unrestricted Lean 4.33.1 resolution of $K_{2,3}$ ($m = 6$), the $e(G)=7$ `169/177` census, the $C_8(8)$ and $C_k$ ($m \ge 2k - 6$) spectral theory, the Class A Convex-Mixture No-Go Meta-Theorem, and the 534-file pure-kernel Lean 4 library, several independent projects posted results on specific subcases of Erdős Problem #811 between September and December 2026:
- **All cliques $K_q$ ($q \ge 4$):** Kenta Kitamura (`KitaKen1/erdos-811-lean`, Sept 2026, pure-kernel Lean 4.27.0) formalized the Axenovich–Clemen all-cliques counterexample conjecture.
- **Rainbow $C_6$ ($m = 6$):** Chuang Wang (Nov 2026, Zenodo `10.5281/zenodo.24464890`) gave a DRAT-checked SAT proof at $K_{13}$ and resolved vertex-transitive (including Cayley) balanced $6$-colorings. Samson Fraser (`samsonmaximus/c6-proof`, Dec 8, 2026, Zenodo `10.5281/zenodo.24987537`, Lean 4 with `native_decide` across 14,101,731 LP+SAT cases) and `OurGoldbachProofs`/`@woainiaki13` (`OurGoldbachProofs/erdos-811-rainbow-cycle`, Dec 14, 2026, pure-kernel Lean 4.36.0) independently proved rainbow $C_6$ for all sufficiently large $t$ (non-explicit $t_0$).
- **Rainbow $2K_3$ ($m = 6$):** Cinna Davis & OpenAI Codex (`1337isnot1337/solved-conjectures`, Dec 12, 2026) posted a computer-assisted proof for all $t \ge 104$ ($n \ge 625$) using a zero-expectation, nonnegative $6$-point integer score checked in C++ `Boost.Multiprecision` (not yet Lean-formalized or peer-reviewed), bypassing our Class A Convex-Mixture No-Go Meta-Theorem (cited from our `v1.0.0` deposit) via a finite-base positive-probability event in the infinite lexicographic power.
- **Books & bicliques:** `QingCaiA` (`balanced-rainbow-books`, `balanced-six`, Dec 12, 2026, Lean 4.19.0) classified $B_r$ and $K_{2,r}$ along $m = 3s+1$ ($s=(3^k-1)/2$) and proved the sharp cutoff $t > 4$ for vertex-transitive $K_{2,3}$ ($m = 6$), explicitly crediting our `v1.5` development branch for the unrestricted $K_{2,3}$ ($m = 6$) resolution at $t \ge 1{,}048$.

Together with these contemporaneous results, **$\mathrm{Bowtie}$ at $m = 6$** is now the sole remaining open $6$-edge graph globally (note that non-lexicographic $\mathrm{Bowtie}$-avoidance does not force complement-free triangles, so ruling out Class A does not settle $\mathrm{Bowtie}$ itself).

---

## Repository Structure

```text
erdos-811/
├── LICENSE
├── README.md
├── paper/
│   ├── erdos811.tex              # Journal-grade LaTeX manuscript (updated for v1.5)
│   ├── erdos811.pdf              # Compiled PDF (0 errors, 0 undefined references)
│   └── VERIFY_BY_AI.md           # Claim-by-claim Tier A / Tier B audit ledger
├── lean/
│   ├── lakefile.toml             # Lean 4.33.1 project config (Mathlib v4.33.1)
│   ├── lean-toolchain            # leanprover/lean4:v4.33.1
│   ├── Erdos811.lean             # Master theorem exports (429 lines)
│   ├── AxiomAudit.lean           # #print axioms audit on 114 exported theorems (142 lines)
│   └── Erdos811/                 # 532 pure-kernel files (75,792 total lines across 534 .lean files)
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
│       └── K23m6.lean (+ K23m6*.lean, 161 files)           # K23 at m=6 (t0=1,048, n0=6,288)
└── research/
    ├── ROUND2_REPORT.md          # Detailed v1.0.0 mathematical & computational report
    ├── audit_all_certs.py        # Zero-NumPy pure-Python exact Fraction auditor (14 base certs)
    ├── audit_classA_reduction_certs.py  # Zero-float exact Fraction auditor (4 Class A reduction certs)
    ├── verify_k13_complement_free.py    # 4.8s exhaustive K13 UNSAT verifier (all 13 S6-orbits)
    ├── verify_constructions_and_census.py
    ├── verify_review_breakthroughs.py
    ├── verify_2k3_bowtie_breakthroughs.py
    └── v1_5/                     # Post-v1.0.0 breakthroughs, 11 JSON certs, 15/15 zero-float checks
        ├── README.md             # v1.5 status table & Tier 3-4 frontier
        ├── LEAN_ROADMAP.md       # Lean 4.33.1 formalization blueprint
        ├── run_all_verifiers.py  # Master zero-float runner (15/15 PASS)
        ├── certs/                # 11 audited rational/integer certificates
        ├── verifiers/            # 14 standalone zero-float Fraction/int auditors
        ├── builders/             # Certificate generators + phase7_c6_m8_m9_breakthrough.py
        ├── probes/               # Barrier diagnostics & Tier 3-4 starting scripts
        └── logs/                 # Fresh verifier & probe logs
```

---

## Reproducibility Commands

### 1. Tier A — Pure-Kernel Lean 4.33.1 Build & Axiom Audit
```powershell
cd lean
lake build --wfail
lake env lean AxiomAudit.lean
```

### 2. Tier B — Exact Pure-Python Zero-Float Verification (`v1.5` 15/15 + Base Suite)
```powershell
python research/v1_5/run_all_verifiers.py
python research/audit_all_certs.py
python research/audit_classA_reduction_certs.py
python research/verify_k13_complement_free.py
python research/verify_constructions_and_census.py
python research/verify_review_breakthroughs.py
python research/verify_2k3_bowtie_breakthroughs.py
```

### 3. Build PDF Manuscript
```powershell
cd paper
pdflatex -interaction=nonstopmode erdos811.tex
pdflatex -interaction=nonstopmode erdos811.tex
```

---

## Acknowledgments & AI-Assistance Disclosure

Portions of the exploratory Flag Algebra computations, spectral SDP rounding, manuscript drafting, and Lean 4 formalization were developed with AI assistance. All mathematical claims have been independently verified under either **Tier A** (pure-kernel Lean 4.33.1 `lean/AxiomAudit.lean` using only `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide`) or **Tier B** (standalone zero-float exact `int`/`fractions.Fraction` Python stdlib auditors in `research/v1_5/` and `research/`, cataloged in [`paper/VERIFY_BY_AI.md`](paper/VERIFY_BY_AI.md)).
