# `v1.5-dev` Pure-Kernel Lean 4.33.1 Formalization Roadmap

This blueprint specifies how to lift the four `v1.5-dev` zero-float Python theorems and the elementary $C_6$ ($m \ge 9$) proof into `lean/Erdos811/` under the strict project standard: **0 `sorry`, 0 `native_decide`, 0 custom `axiom`** (`AxiomAudit.lean` allowing only `[propext, Classical.choice, Quot.sound]`).

---

## 1. Recommended Formalization Order (Easiest to Hardest)

### Step 1 — `CkUniform.lean` + `C6m9Plus.lean` (**COMPLETED & VERIFIED in Lean 4.33.1**)
- **Lean Modules:** `lean/Erdos811/CkUniform.lean`, `lean/Erdos811/C6m9Plus.lean` (0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` via `AxiomAudit.lean`, full `lake build`: 1,344 jobs).
- **Python References:** `verifiers/verify_c7_ck_uniform_exact.py`, `builders/phase9_c7_and_ck_uniform.py`, `builders/phase7_c6_m8_m9_breakthrough.py` (Part A).
- **Formalized Theorems:**
  1. `hasRainbow_Ck_ge_2k_sub_2`: ALL $k \ge 6$, $m \ge 2k - 2$, $t \ge 2(k-4)m + (k-4)(k-3)/2$.
  2. `hasRainbow_Ck_johnson_ball`, `hasRainbow_Ck_ge_2k_sub_3` ($k \ge 7, m \ge 2k - 3, t \ge 3(k-4)m + (k-4)(k-3)$), `hasRainbow_Ck_ge_2k_sub_4` ($k \ge 14, m \ge 2k - 4$), `hasRainbow_Ck_ge_2k_sub_4_ge11` ($k \ge 11, m \ge 2k - 4, t \ge 8(k-4)m + 2(k-4)(k-3)$ via Star-Ball packing `johnson_star_ball_card_le` + `three_set_dist1_contra`), and `hasRainbow_Ck_ge_2k_sub_5` ($k \ge 25, m \ge 2k - 5, t \ge 4(k-4)m + (k-4)(k-3)$) via Johnson $t_*$-packing + Hamming/Star-ball overlap.
  3. `hasRainbow_C7_m11`: sharpened $C_7$ at $m = 11$ for all $t \ge 77$ ($n_0 = 848$) via 2-set overlap saving.
  4. `hasRainbow_C6_ge9`: rainbow $C_6$ for all $m \ge 9$ with exact piecewise `t0_C6_ge9` ($m=9:42, 10:26, 11:22, 12:21, 13..17:20, m \ge 18: m+3$).
  5. `hasRainbow_graphCycle6_iff` and core-lifting theorems `hasBalancedRainbowProperty_of_core_C6_ge9`, `_C7_m11`, `_Ck_ge_2k_sub_2`, `_Ck_ge_2k_sub_3`, `_Ck_ge_2k_sub_4`, `_Ck_ge_2k_sub_4_ge11`, `_Ck_ge_2k_sub_5` exported in `lean/Erdos811.lean`.

---

### Step 1B — `C7m10.lean` ($C_7$ at $m = 10$: POSITIVE, $t_0 = 1{,}266$, $n_0 = 12{,}661$)
- **Python Reference:** `verifiers/verify_c7_m10_exact.py`, `builders/phase10_c7_m10_cert_build.py`
- **Certificate:** `certs/c7_m10_rigorous_cert.json` (`2,754.5 KB`, `32,768` 12-bit minimal bipartite vertex covers `(A_mask << 6) | B_mask`, `812` canonical inclusion-maximal `F_0` classes, `288,476` zero-search refutation tree nodes).
- **Lean Reuse:**
  - `CkUniform.lean` (`rainbow_path_count_lb`, `overlap_paths_le`, `subcube_S_bounds`, `subcube_bad_cards`, `hasRainbow_graphCycle_of_disjoint_paths`).
- **New Lean Gaps:**
  1. Universal-color 4-path bound (`288 t^3` for $\tau \le 1$, eliminating Case A for $t \ge 154$).
  2. Explicit vertex-cover edge bound $|S_c| \le (|A_c| + |B_c|) t^2$ matching `vc_covers_12bit` against `subcube_S_bounds` (proving `vc_sum >= 18` for any heavy 4-set at $t \ge 11$).
  3. Kernel bitmask verification of the 32,768 covers + canonical class coverage + sharded/compact refutation tree replay (`11,155` compact DPLL nodes or sharded `288,476` explicit zero-search tree) yielding $|F| \le 20$ and `hasRainbow_C7_m10` for all $t \ge 1{,}266$.
- **Risk / Effort:** Low–Medium (sharding the tree / using compact DPLL kernel checker keeps memory flat).

---

### Step 2 — `K5MinusP4Mono.lean` ($m = 7$: $M(G) > 1/2500$ for $n \ge 9{,}924$)
- **Python Reference:** `verifiers/verify_k5p4_m7_mono_exact.py`, `builders/phase8_k5p4_m7_mono_cert.py`
- **Certificate:** `certs/k5p4_m7_mono_cert.json` (`407 KB`, exact integer `v_int` + rational `lam` across 4 blocks `bi/mono/rain` $343 \times 343$ and `v1` $196 \times 196$, `1,222` free orbits).
- **Lean Reuse:**
  - `FlagBridge.lean` (`A_bal`, `B_bal`, exact $LDL^T \ge 0$ kernel bridge),
  - `Orbits7.lean` (`m=7` RGS canonization),
  - `FastKernel.lean` (5-vertex pattern lookup + vectorized rain checks).
- **New Lean Gaps:**
  - Extend `FlagBridge.lean` PSD block evaluator cleanly to $m=7$ (`bi`, `mono`, `rain` dimension $343$, `v1` dimension $196$), keeping sparse `(v_int, lam)` evaluation rather than materializing dense $343 \times 343$ rational matrices in kernel reduction.
- **Risk / Effort:** Low–Medium. Already shares the exact `FlagBridge` pattern of `CertC5m5.lean` / `CertHouse678.lean`.

---

### Step 3 — `K23m6.lean` ($K_{2,3}$ at $m = 6$: POSITIVE, $t_0 = 1{,}048$, $n_0 = 6{,}288$)
- **Python Reference:** `verifiers/verify_k23_m6_exact.py`, `builders/phase6_k23_sharpen.py`
- **Certificate:** `certs/k23_m6_sharpened_cert.json` (`201 KB`, `1,100` $K_{2,3}$-free orbits, 4 Tutte–Berge maximal masks, Putinar degree-3 SOS3 cuts).
- **Lean Reuse:**
  - `Orbits6.lean`, `FlagBridge.lean`, `K23Uniform.lean` (`K_{2,3}` predicate + `greedy_forest_extension`),
  - `Negative.lean` (`AG(2, 5)` finite sanity check optional for `AxiomAudit`).
- **New Lean Modules Needed:**
  1. Exhaustive Tutte–Berge theorem on $[6]$ ($\nu(H) \le 2 \implies H$ embeds into one of 4 canonical maximal masks `Orbits 0..3`, checked by kernel bitmask `decide` over $2^{15}$ or orbit-reduced).
  2. Birkhoff convex-hull affine parameterization $6M = m_0 + N_Q x$ with exact box bounds $|x_j| \le B_j$.
  3. Sound degree-3 Putinar SOS3 polynomial certificate (`L_e D_e L_e^T > 0` + remainder box bound `eps_res` so `mu_0 + eps_res <= mu_cert`) and `H3_dir` finite-graph triangle map.
- **Risk / Effort:** Medium. Careful decomposition keeps kernel reduction under memory limits (~200 KB cert).

---

### Step 4 — `C6m8.lean` ($C_6$ at $m = 8$: POSITIVE, sharp even $t_0 = 6{,}722$, $n_0 = 53{,}777$)
- **Python Reference:** `verifiers/verify_c6_m8_exact.py`, `builders/phase8_c6_m8_cert_build.py`
- **Certificate:** `certs/c6_m8_rigorous_cert.json` (`144 KB`).
- **Lean Reuse:**
  - `TwoK3Bowtie.lean` ($\tau = 3$ 3-graph classification), `Negative.lean` (`F_2^3` coloring definitions).
- **New Lean Modules Needed:**
  1. 15 intersecting 3-graphs on $[7]$ + exact `Fraction` dual checks for the 7 non-Fano $\tau = 3$ orbits (`t >= 426`).
  2. Two exact stability matrices ($g_* \in \{0, 1\}$, `16,640` dual rows, `2,080` entries $S_{i,j} \ge 0$ + `Err_max`).
  3. Order-8 exponent-2 loop classification (`30/30` isomorphic to $\mathbb{F}_2^3$) + defect path counts (`0`, `360`, `48`) + threshold arithmetic to $t_0 = 6{,}722$.
- **Risk / Effort:** Medium. Compact certificate (`144 KB`); main engineering work is splitting the 16,640-row stability check into batched `Array`/`Vector` kernel lemmas.

---

### Step 5 — `K3DisjC4m7.lean` ($K_3 \sqcup C_4$ at $m = 7$: POSITIVE, $t_0 = 1{,}285{,}577{,}868$, $n_0 = 8{,}999{,}045{,}077$)
- **Python Reference:** `verifiers/verify_k3c4_m7_exact.py`, `builders/phase8_k3c4_m7_cert_build.py`
- **Certificate:** `certs/k3c4_m7_rigorous_cert.json` (`5.25 MB`, `3,119` B&B nodes across 9 subcases, `1,552` Farkas leaves, Orbit `A/C/D` LP duals, `21,168` Orbit D triangle duals).
- **Important Pre-Formalization Optimization:**
  1. **Tighten Orbit B threshold:** Currently $t_B = 1{,}285{,}577{,}868$ dominates $t_{\text{tree}} = 2{,}613{,}418$. A sharper Moon–Moser / cluster overlap bound on $G_1$ will bring $t_B \le t_{\text{tree}}$ (trivializing Step 5 arithmetic and tightening $n_0$ by $\sim 490\times$).
  2. **Symmetry-reduce & chunk the certificate:** `k3c4_m7_rigorous_cert.json` is `5.25 MB`. Before generating `.lean` files via an extension of `research/generate_lean_certs.py`, symmetry-reduce Orbit D's `21,168` triangle duals (modulo `(e1, e2)` equivalence and $S_7$-stabilizer) and shard the 9 B&B trees (`1b..4Db`) into separate memory-safe Lean modules (as CI does for `CertHouse678.lean`).
- **Risk / Effort:** High engineering effort for B&B certificate checking and Orbit B formalization; keep for last after Steps 1–4 land cleanly.
