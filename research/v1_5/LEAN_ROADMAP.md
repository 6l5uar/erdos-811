# `v1.5` Pure-Kernel Lean 4.33.1 Formalization Roadmap

This blueprint tracks the **Tier A** (pure-kernel Lean 4.33.1) formalization of the `v1.5` **Tier B** (zero-float `int`/`fractions.Fraction` Python stdlib, `15/15 PASS` in `research/v1_5/run_all_verifiers.py`) breakthroughs under the strict project standard: **0 `sorry`, 0 `native_decide`, 0 custom `axiom`** (`lean/AxiomAudit.lean` allowing only `[propext, Classical.choice, Quot.sound]`).

Currently, `lean/` comprises **19 `.lean` files** (**17** modules under `lean/Erdos811/` plus `lean/Erdos811.lean` and `lean/AxiomAudit.lean`; **23,498 lines**), with **105 `#print axioms` audited theorems** in `lean/AxiomAudit.lean`.

---

## 1. Completed & In-Progress Formalizations (Steps 1–5)

### Step 1 — `CkUniform.lean` + `C6m9Plus.lean` (**COMPLETED & VERIFIED in Lean 4.33.1 — Tier A**)
- **Lean Modules:** `lean/Erdos811/CkUniform.lean` (`3,037` lines), `lean/Erdos811/C6m9Plus.lean` (`740` lines); 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` via `AxiomAudit.lean`.
- **Python References:** `verifiers/verify_c7_ck_uniform_exact.py`, `builders/phase9_c7_and_ck_uniform.py`, `builders/phase7_c6_m8_m9_breakthrough.py` (Part A).
- **Formalized Theorems:**
  1. `hasRainbow_Ck_ge_2k_sub_2`: ALL $k \ge 6$, $m \ge 2k - 2$, $t \ge 2(k-4)m + (k-4)(k-3)/2$.
  2. `hasRainbow_Ck_johnson_ball`, `hasRainbow_Ck_ge_2k_sub_3` ($k \ge 7, m \ge 2k - 3, t \ge 3(k-4)m + (k-4)(k-3)$), `hasRainbow_Ck_ge_2k_sub_4` ($k \ge 14, m \ge 2k - 4, t \ge 4(k-4)m + (k-4)(k-3)$), `hasRainbow_Ck_ge_2k_sub_4_ge11` ($k \ge 11, m \ge 2k - 4, t \ge 8(k-4)m + 2(k-4)(k-3)$ via Star-Ball packing `johnson_star_ball_card_le` + `three_set_dist1_contra`), and `hasRainbow_Ck_ge_2k_sub_5` ($k \ge 25, m \ge 2k - 5, t \ge 4(k-4)m + (k-4)(k-3)$) via Johnson $t_*$-packing + Hamming/Star-ball overlap.
  3. `hasRainbow_C7_m11`: sharpened $C_7$ at $m = 11$ for all $t \ge 77$ ($n_0 = 848$) via 2-set overlap saving.
  4. `hasRainbow_C6_ge9`: rainbow $C_6$ for all $m \ge 9$ with exact piecewise `t0_C6_ge9` ($9\mapsto 42, 10\mapsto 26, 11\mapsto 22, 12\mapsto 21, 13\dots 17\mapsto 20, m \ge 18\mapsto m+3$).
  5. `hasRainbow_graphCycle6_iff` and core-lifting theorems `hasBalancedRainbowProperty_of_core_C6_ge9`, `_C7_m11`, `_Ck_ge_2k_sub_2`, `_Ck_ge_2k_sub_3`, `_Ck_ge_2k_sub_4`, `_Ck_ge_2k_sub_4_ge11`, `_Ck_ge_2k_sub_5` exported in `lean/Erdos811.lean`.

---

### Step 1B — `C7m10.lean` ($C_7$ at $m = 10$: Tier B Verified, $t_0 = 1{,}266$, $n_0 = 12{,}661$ — **IN PROGRESS**)
- **Python Reference:** `verifiers/verify_c7_m10_exact.py`, `builders/phase10_c7_m10_cert_build.py`
- **Certificate:** `certs/c7_m10_rigorous_cert.json` (`2,820,586` bytes, one explicit 12-bit minimal bipartite vertex cover `(A_mask << 6) | B_mask` for each of the `32,768` ($2^{15}$) subgraphs of $K_6$, `812` canonical inclusion-maximal `F_0` classes, `288,476` zero-search refutation tree nodes).
- **Lean Reuse:**
  - `CkUniform.lean` (`rainbow_path_count_lb`, `overlap_paths_le`, `subcube_S_bounds`, `subcube_bad_cards`, `hasRainbow_graphCycle_of_disjoint_paths`).
- **New Lean Gaps:**
  1. Universal-color 4-path bound (`288 t^3` for $\tau \le 1$, eliminating Case A for $t \ge 154$).
  2. Explicit vertex-cover edge bound $|S_c| \le (|A_c| + |B_c|) t^2$ matching `vc_covers_12bit` against `subcube_S_bounds` (proving `vc_sum >= 18` for any heavy 4-set at $t \ge 11$).
  3. Kernel bitmask verification of the 32,768 subgraph covers + canonical class coverage + sharded/compact refutation tree replay (`11,155` compact DPLL nodes or sharded `288,476` explicit zero-search tree) yielding $|F| \le 20$ and `hasRainbow_C7_m10` for all $t \ge 1{,}266$.
- **Risk / Effort:** Low–Medium (sharding the tree / using compact DPLL kernel checker keeps memory flat).

---

### Step 2 — `K5MinusP4Mono.lean` ($K_5 - (P_3 \sqcup K_2)$ at $m = 7$: Tier B Verified, $M(G) > 1/2500$ for $n \ge 9{,}924, t \ge 1{,}418$ — **IN PROGRESS**)
- **Graph Label Clarification:** The repository identifier `K5_minus_P4` (and `k5p4_*` / `K5MinusP4Mono.lean`) denotes the $5$-vertex $7$-edge graph with edges `[(0,1),(0,2),(0,3),(1,2),(1,3),(2,4),(3,4)]` and degree sequence `(2,3,3,3,3)`, whose edge-complement in $K_5$ is $P_3 \sqcup K_2$ (`(0,4),(1,4),(2,3)`), i.e., $K_5 - (P_3 \sqcup K_2)$.
- **Python Reference:** `verifiers/verify_k5p4_m7_mono_exact.py`, `builders/phase8_k5p4_m7_mono_cert.py`
- **Certificate:** `certs/k5p4_m7_mono_cert.json` (`407,034` bytes, exact integer `v_int` + rational `lam` across 4 blocks `bi/mono/rain` $343 \times 343$ and `v1` $196 \times 196$, `1,222` free orbits).
- **Lean Reuse:**
  - `FlagBridge.lean` (`A_bal`, `B_bal`, exact $LDL^T \ge 0$ kernel bridge),
  - `Orbits7.lean` (`m=7` RGS canonization),
  - `FastKernel.lean` (5-vertex pattern lookup + vectorized rain checks).
- **New Lean Gaps:**
  - Extend `FlagBridge.lean` PSD block evaluator cleanly to $m=7$ (`bi`, `mono`, `rain` dimension $343$, `v1` dimension $196$), keeping sparse `(v_int, lam)` evaluation rather than materializing dense $343 \times 343$ rational matrices in kernel reduction.
- **Risk / Effort:** Low–Medium. Shares the exact `FlagBridge` pattern of `CertC5m5.lean` / `CertHouse678.lean`.

---

### Step 3 — `K23m6.lean` ($K_{2,3}$ at $m = 6$: Tier B POSITIVE, $t_0 = 1{,}048$, $n_0 = 6{,}288$ — **IN PROGRESS**)
- **Python Reference:** `verifiers/verify_k23_m6_exact.py`, `builders/phase6_k23_sharpen.py`
- **Certificate:** `certs/k23_m6_sharpened_cert.json` (`201,267` bytes, `1,100` $K_{2,3}$-free orbits, 4 Tutte–Berge maximal masks, Putinar degree-3 SOS3 cuts).
- **Lean Reuse:**
  - `Orbits6.lean`, `FlagBridge.lean`, `K23Uniform.lean` (`K_{2,3}` predicate + `greedy_forest_extension`),
  - `Negative.lean` (`AG(2, 5)` finite sanity check optional for `AxiomAudit`).
- **New Lean Modules Needed:**
  1. Exhaustive Tutte–Berge theorem on $[6]$ ($\nu(H) \le 2 \implies H$ embeds into one of 4 canonical maximal masks `Orbits 0..3`, checked by kernel bitmask `decide` over $2^{15}$ or orbit-reduced).
  2. Birkhoff convex-hull affine parameterization $6M = m_0 + N_Q x$ with exact box bounds $|x_j| \le B_j$.
  3. Sound degree-3 Putinar SOS3 polynomial certificate (`L_e D_e L_e^T > 0` + remainder box bound `eps_res` so `mu_0 + eps_res <= mu_cert`) and `H3_dir` finite-graph triangle map.
- **Risk / Effort:** Medium. Careful decomposition keeps kernel reduction under memory limits (~201 KB cert).

---

### Step 4 — `C6m8.lean` ($C_6$ at $m = 8$: Tier B POSITIVE, sharp even $t_0 = 6{,}722$, $n_0 = 53{,}777$)
- **Python Reference:** `verifiers/verify_c6_m8_exact.py`, `builders/phase8_c6_m8_cert_build.py`
- **Certificate:** `certs/c6_m8_rigorous_cert.json` (`144,039` bytes).
- **Lean Reuse:**
  - `TwoK3Bowtie.lean` ($\tau = 3$ 3-graph classification), `Negative.lean` (`F_2^3` coloring definitions).
- **New Lean Modules Needed:**
  1. 15 intersecting 3-graphs on $[7]$ + exact `Fraction` dual checks for the 7 non-Fano $\tau = 3$ orbits (`t >= 426`).
  2. Two exact stability matrices ($g_* \in \{0, 1\}$, `16,640` dual rows, `2,080` entries $S_{i,j} \ge 0$ + `Err_max`).
  3. Order-8 exponent-2 loop classification (`30/30` isomorphic to $\mathbb{F}_2^3$) + defect path counts (`0`, `360`, `48`) + threshold arithmetic to $t_0 = 6{,}722$.
- **Risk / Effort:** Medium. Compact certificate (`144 KB`); main engineering work is splitting the 16,640-row stability check into batched `Array`/`Vector` kernel lemmas.

---

### Step 5 — `K3DisjC4m7.lean` ($K_3 \sqcup C_4$ at $m = 7$: Tier B POSITIVE, $t_0 = 1{,}285{,}577{,}868$, $n_0 = 8{,}999{,}045{,}077$)
- **Python Reference:** `verifiers/verify_k3c4_m7_exact.py`, `builders/phase8_k3c4_m7_cert_build.py`
- **Certificate:** `certs/k3c4_m7_rigorous_cert.json` (`5,252,184` bytes, `3,119` B&B nodes across 9 subcases, `1,552` Farkas leaves, Orbit `A/C/D` LP duals, `21,168` Orbit D triangle duals).
- **Important Pre-Formalization Optimization:**
  1. **Tighten Orbit B threshold:** Currently $t_B = 1{,}285{,}577{,}868$ dominates $t_{\text{tree}} = 2{,}613{,}418$. A sharper Moon–Moser / cluster overlap bound on $G_1$ will bring $t_B \le t_{\text{tree}}$ (trivializing Step 5 arithmetic and tightening $n_0$ by $\sim 490\times$).
  2. **Symmetry-reduce & chunk the certificate:** `k3c4_m7_rigorous_cert.json` is `5.25 MB`. Before generating `.lean` files via an extension of `research/generate_lean_certs.py`, symmetry-reduce Orbit D's `21,168` triangle duals (modulo `(e1, e2)` equivalence and $S_7$-stabilizer) and shard the 9 B&B trees (`1b..4Db`) into separate memory-safe Lean modules (as CI does for `CertHouse678.lean`).
- **Risk / Effort:** High engineering effort for B&B certificate checking and Orbit B formalization.

---

## 2. Post-Roadmap Tier B Breakthroughs (Steps 6–9 — Future Tier A Targets)

These four breakthroughs are already **100% verified under Tier B** (`research/v1_5/run_all_verifiers.py`, `15/15 PASS`), and are queued for future Tier A Lean 4.33.1 formalization after Steps 1B–5:

### Step 6 — `C6m7.lean` ($C_6$ at $m = 7$: Tier B UNCONDITIONAL POSITIVE, sharp $t_0 = 19$, $n_0 = 134$, asymp $\rho \ge 26/2813$)
- **Python Reference:** `verifiers/verify_c6_m7_unconditional_exact.py`, `builders/phase14_c6_m7_unconditional_cert.py`
- **Certificate:** `certs/c6_m7_unconditional_cert.json` (`73,035` bytes, `1,281` $K_5$ orbits mod $S_5 \times S_7$, `30,408` `Aut(K_5)`-compressed rows, `3,198,993` `Aut(K_5)`-deduped $C_6$-free $K_6$ extensions, `g_min_int = +52`).
- **Corollaries:** Immediately yields `C_6 + pendant` ($t_0 = 19$) and `C_6 \sqcup K_2` ($t_0 = 19$).
- **Risk / Effort:** Medium–High (pure-kernel enumeration of `3,198,993` deduped $K_6$ extensions requires bitmask pruning proved equivalent to `¬ HasRainbow c graphC6` + sharded `decide +kernel` replay).

### Step 7 — `Core6_222233a_m7.lean` (`Core6_222233a` at $m = 7$: Tier B UNCONDITIONAL POSITIVE, sharp $t_0 = 20$, $n_0 = 141$, asymp $\rho \ge 47/8025$)
- **Python Reference:** `verifiers/verify_core6_222233a_m7_unconditional_exact.py`
- **Certificate:** `certs/core6_222233a_m7_unconditional_cert.json` (`123,013` bytes, `30,408` compressed rows, `5,896,078` `Aut(K_5)`-deduped extensions, `g_min_int = +282`).
- **Risk / Effort:** Medium–High (shares the `Flag6` pure-LP kernel infrastructure of Step 6).

### Step 8 — `C8m8.lean` ($C_8$ at $m = 8$: Tier B Level-5 Pure-Spectral, `ratio_0 = 0.9973260 < 1`, sharp $t_0 = 17{,}863$, $n_0 = 142{,}905$)
- **Python Reference:** `verifiers/verify_c8_m8_exact.py`
- **Certificate:** `certs/c8_m8_exact_cert.json` (`122,221` bytes, `13` irrep blocks across $S_4, S_3, S_2$, `176` rank-1 integer terms, `D_den = 10^{22}`, factorized $S_3(P)/S_4(P)$ non-simple walk bound).
- **Risk / Effort:** High (requires formalizing finite-graph spectral trace operators $Q_c$, group-algebra idempotents $P^2 = P$, Möbius inclusion–exclusion over 4,140 partitions of $[8]$, and non-simple walk error bounds in Lean 4).

### Step 9 — `CkSpectralAndSOS.lean` ($C_k$ for $m \ge 2k - 6$, 2-Regular, Expanders, & Spectral Barriers)
- **Python References:** `verifiers/verify_ck_spectral_mobius_exact.py`, `verifiers/verify_ck_sos_exact.py`, `verifiers/verify_ck_2k4_complete_and_percolor_exact.py`
- **Certificate:** `certs/ck_sos_exact_cert.json` (`1,827,286` bytes, 18 rank-1 MultiDeg PSD cycle theorems closing $m \ge 2k-6$ for $7 \le k \le 14$ plus $C_7(8)$ and $C_9(11)$), alongside Distinct-Block Spectral Möbius ($m \ge 2k-6$ for $k \ge 15$, slope $c_* < 1.385$, 2-regular $2C_8 \dots 2C_{35}$, expander $\lambda_*(k,k) \ge 0.51413$), Per-Color Saving ($C_8(12), C_9(14), C_{10}(16)$), and the Universal Commuting-Diagonal Spectral Barrier.
- **Risk / Effort:** High (shares Step 8 spectral matrix/trace infrastructure).
