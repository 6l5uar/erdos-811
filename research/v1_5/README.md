# Erdős Problem #811 — `v1.5-dev` Breakthroughs, Certificates & Tier 3–4 Roadmap

This directory collects the **post-`v1.0.0`** zero-float proofs, barrier diagnostics, reproducible certificate builders, and open-case probes on the `v1.5-dev` branch. All `v1.0.0` artifacts (`lean/`, `paper/`, `bundles/`, and base `research/`) remain untouched on `main` pending Lean 4 formalization of the `v1.5` certificates (see [`LEAN_ROADMAP.md`](./LEAN_ROADMAP.md)).

---

## 1. Status Comparison (`v1.0.0` vs. `v1.5-dev`)

| Metric / Case | `v1.0.0` (`main`) | `v1.5-dev` (Current Verified State) | Exact Audited Bound | Verification |
|---|---|---|---|---|
| **$e(G) = 6$ Census** (`68` graphs) | `64/68` settled (`63+`, `1-`, `4` open) | **`65/68` settled (`64+`, `1-`, `3` open)** | Only Eulerian $\{C_6, 2K_3, \mathrm{Bowtie}\}$ remain open at $m=6$ | `verify_k23_m6_exact.py` |
| **$K_{2,3}$ at $m = 6$** | Open (`M = 0` SDP infeasible only) | **POSITIVE (Solved)** | $t_0 = 1{,}048$, **$n_0 = 6{,}288$** (`M_err1`, `C_tb`, SOS3) | `k23_m6_sharpened_cert.json` (19.31s) |
| **$C_6$ Uniformity** | Settled for $m \ge 10$ ($t_0 = 3$) | **Settled for ALL $m \ge 8$ (**$m \ge 9$ Lean-verified**)** | $m \ge 9$: `t0_C6_ge9(m)` ($9\!\mapsto\!42, 10\!\mapsto\!26, 11\!\mapsto\!22, 12\!\mapsto\!21, 13\dots 17\!\mapsto\!20, m \ge 18\!\mapsto\!m+3$, `C6m9Plus.lean`); **$m = 8$**: sharp even **$t_0 = 6{,}722$ ($n_0 = 53{,}777$)** | `C6m9Plus.lean`, `c6_m8_rigorous_cert.json` |
| **$C_7$ & Uniform $C_k$ ($k \ge 6$)** | Only $C_4, C_5$ uniform across $m$ | **ALL $C_k$ ($k \ge 6, m \ge 2k - 2$; $k \ge 7, m \ge 2k - 3$; $k \ge 11, m \ge 2k - 4$; $k \ge 25, m \ge 2k - 5$, **Lean-verified**); **$C_7$ SOLVED for ALL $m \ge 10$** | **$C_7$ ($m = 10$): POSITIVE ($t_0 = 1{,}266, n_0 = 12{,}661$)**, `c7_m10_rigorous_cert.json` (`2,754.5 KB`, `812` classes, `288,476` tree nodes, `32,768` covers); $C_7$ ($m = 11$): $t_0 = 77$ ($n_0 = 848$); Johnson/Star-Ball: $m \ge 2k - 3$ ($k \ge 7$), $m \ge 2k - 4$ ($k \ge 11$, `hasRainbow_Ck_ge_2k_sub_4_ge11`), $m \ge 2k - 5$ ($k \ge 25$, `hasRainbow_Ck_ge_2k_sub_5`), sub-$2k$ slope $\le 1.909$ | `CkUniform.lean`, `verify_c7_m10_exact.py` (`5.33s`), `verify_c7_ck_uniform_exact.py` |
| **$e(G) = 7$ Census** (`177` graphs, $m = 7$) | `165/177` settled (`158+`, `7-`, `12` open) | **`166/177` settled (`159+`, `7-`, `11` open)** | $2$ containing $K_4$ + $9$ $K_4$-free non-Fano graphs (across $8$ cores) remain open | `exp4_bonus_e7_and_negatives.py` |
| **$K_3 \sqcup C_4$ at $m = 7$** | Open ($K_8$ SA min $= 0$) | **POSITIVE (Solved)** | $t_{\text{tree}} = 2{,}613{,}418$, Orbit B parity gives **$t_0 = 1{,}285{,}577{,}868$ ($n_0 = 8{,}999{,}045{,}077$)** | `k3c4_m7_rigorous_cert.json` (9.37s) |
| **$K_5 - P_4$ at $m = 7$** | Open ($v=5, e=7$) | **Partial Structural Theorem** | **$M(G) > 1/2500$** for all $n \ge 9{,}924$ (balanced $n = 7t+1 \ge 9{,}927$, $t \ge 1{,}418$) | `k5p4_m7_mono_cert.json` |

---

## 2. Honest Barrier Diagnostics (Where `Flag5` + 3-Witness TB Stops)

| Target ($m$) | Obstruction Tested | Outcome | Concrete Diagnostic Data |
|---|---|---|---|
| **$K_2 + \overline{K_3}$ ($m = 7$)** | `Flag5(7) + v2 sym + 3-witness Tutte–Berge hull` (`3,470` points, 4 maximal masks) | **FEASIBLE** (barrier) | Config 1 (`v1,mono,bi,rain`): `worst_eig = -3.93e-17`; Config 2 (`+v2`): `worst_eig = -5.64e-17`, `M = 0.01817`, `B = 0.37406`, `R = 0.60777` (`logs/phase8_k2i3_m7_joint.log`) |
| **$K_5 - P_4$ ($m = 7$)** | Unconstrained `Flag5(7)`, `M = 0`, and full asymmetric Birkhoff (`probe_k5p4_full_birkhoff.py`) | **Asymmetric Birkhoff Collapses Gap to `0`** | `M = 0` (`796` orbits) is `INFEASIBLE`; base `Flag5(7)` is `FEASIBLE` (`M = 0.01854`). Symmetric/diagonal restriction (`phase8_k5p4_probe.py`) gave apparent `gap = 7.403e-2`, **but** full unconstrained asymmetric Birkhoff (`15` cycle types + `150` asymmetric perm mixtures + `150` Sinkhorn matrices over `558` `(h2_u2, K4^-)` points) collapses gap to `-0.000000e+00` (`logs/probe_k5p4_full_birkhoff.log`) |
| **$K_4$ ($m = 7$)** | Negative hunt ($\mathbb{Z}_{15}$, cyclotomic $\mathbb{F}_p$, random cyclic, SA) + `Flag5(7)` SDP on `1,162` $K_4$-free orbits (`probe_k4_m7_attack.py`) | **Both Negative Hunt & `Flag5(7)` Stalemate** | Negative: $\mathbb{Z}_{15}$ (`210` $K_4$), $\mathbb{F}_p$ ($p \in \{29,43,71,113,127,197,211\}$), `700` random cyclic trials (`0` hits), SA min `38` ($K_{15}$) / `177` ($K_{22}$). Positive: base `Flag5(7)` (`worst_eig=-4.08e-17`) and `M = 0` (`worst_eig=-1.19e-08`) are both `FEASIBLE` (`logs/probe_k4_m7_attack.log`) |
| **$C_6$ ($m = 7$)** | `tau = 3` 3-graphs + $S_7$ exhaustive Birkhoff + continuous Sinkhorn + $K_{64}$ blowup + `highs-ipm` entrywise copositivity + PSD+NN cutting planes + Primal DNN ADMM (`probe_c6_m7_3vertex_coupling.py`, `probe_c6_m7_stability_and_fano.py`, `probe_c6_m7_zero_escape_geometry.py`, `probe_c6_m7_ipm_stability.py`, `probe_c6_m7_psd_cutting_plane.py`, `probe_c6_m7_primal_dnn_admm.py`) | **Entrywise & Full `DNN*` (`S = P + N`) No-Go Proved** | Every zero-escape matrix stayed concentrated near `Z_i`: `Orb 7` (`6.0002/7`), `Orb 8` (`6.4541/7`), `Orb 14` (`6.0000/7`); algebraic Fano complement lemma yielded `479,232` (`K_{64}`) & `13,122,000` (`K_{120}`) rainbow $C_6$s. `highs-ipm` returned `max c_0 = 0.000000` across all 6 entrywise `S >= 0` configs (`alpha_LP* = 4.00..7.00`). Stage 10A Primal DNN (`X >=_PSD 0, X >= 0`) ADMM decisively proved `alpha_DNN* = 3.60..6.00` (`Orb 8: 3.604`, `Orb 7: 4.574`, `Orb 14 I7: 4.169`; `Orb 14 p14_alt` converged `< 1e-10` to `6.000000` & `4.000000`): quadratic `sym4_m7` `DNN*` (`S = P + N`) still admits rank-$k$ zero-escape mixtures, proving 3-vertex Flag6 is needed (`logs/probe_c6_m7_primal_dnn_admm.log`) |
| **$C_7$ ($m = 10, 9, 7$) & $C_8$ ($m = 12$)** | Dual Minimal-König-Subgraph exhaustion (`2^{15}` 6-vertex graphs, 6/8-tuple antichains) + inclusion-maximal dominance pruning + incremental bitmask DPLL (`probe_c7_m10_fast_bitmask_proof.py`) + zero-float proof-tree verifier (`verify_c7_m10_exact.py`) | **`C_7 (m = 10)` COMPLETELY SOLVED (`t_0 = 1,266`); `m = 9` Witness Only** | At **$m=10$** (`|F| >= 21`, `need = 18`): `tau = 1` proved IMPOSSIBLE (`0.21s`), and ALL **`812/812` canonical maximal `tau >= 2` classes** proved `INFEASIBLE` in `4.08s` (`11,155` nodes, max class `#811` in `0.302s`), exported as zero-search `288,476`-node proof trees in `certs/c7_m10_rigorous_cert.json` (`2,754.5 KB`) and independently verified in `5.33s` (`t_0 = 1,266, n_0 = 12,661`, `logs/verify_c7_m10_exact.log`). At $m=9$, a genuine `min_vc=10/10` size-`14` family exists |
| **`Core6_222224` ($m = 7$)** | Single-vertex Birkhoff (`probe_core6_222224_vertex_birkhoff.py`) + global `M_e = M_e^T` compressed MILP (`probe_core6_222224_deep_attack.py`, `probe_core6_222224_compressed_sym.py`) | **`A_9` Killed by `M_e = M_e^T`; `|A|=28` Symmetric Incumbent** | `A_9` gives `max_mono = 0.0`, `rain = 28.0 < 30.0`, `max asym = 0.50`, and is **`INFEASIBLE`** under `M_e = M_e^T`. Lossless compression (`5,040 -> 2,461` classes) yielded incumbent `|A| = 28` (`degs=(12^7)`, `(mono,bi,rain)=(0, 21, 28)`), while `rain >= 30` timed out; finite `K_8, K_{15}, K_{29}` searches stayed `>= 672, 9048, 686256` (`logs/probe_core6_222224_compressed_sym.log`) |
| **`Core6_222233a/b/c`, `Domino` ($m = 7$)** | $K_8$ $F_2^3$ copy scan + coupled-pair MILP (`probe_e7_remaining_xray.py`, `probe_coupled_tensors_c7_cores.py`) | **Single-Pair Barriers** | `0` $K_8$ $F_2^3$ injective copies on `Core6_222233a/b/c`; all 13 Domino complementary-$P_3$ orbits feasible; `Core6_222233c` coupled MILP (`1,581` classes) hits `tr(M)=0, rT=42` (`logs/probe_coupled_tensors_c7_cores.log`) |
| **$\{2K_3, \mathrm{Bowtie}\}$ ($m = 6$, Class A)** | Exhaustive $\mathbb{Z}_{25}$ & $\mathbb{Z}_5^2$ abelian search + Kempe SA (`probe_k25_classA_sa_and_alg.py`) + $K_{25}$ 1,800-var MILP | **Abelian Impossibility on $K_{25}$ + Convex No-Go** | $\mathrm{Aut}(F_A) \cong S_3$ mixture satisfies every finite Flag SDP; all `10,395` $\mathbb{Z}_{25}$ (`min 2/10 FORB_FA`) and `10,395` $\mathbb{Z}_5 \times \mathbb{Z}_5$ (`min 4/10`) partitions fail Class A; `115k+` Kempe SA moves on $K_{25}$ stayed `>= 183` (`K_{13} >= 20`, `logs/probe_k25_classA_sa_and_alg.log`) |

---

## 3. Tier 3 & Tier 4 Attack Roadmap (Next Sprint)

Ordered by mathematical tractability:

1. **Tier 3A — $K_5 - P_4$ ($m = 7$):** Move beyond unconstrained pair Birkhoff (whose apparent gap collapsed under full asymmetric mixtures in `probes/probe_k5p4_full_birkhoff.py`) to 6-vertex Flag / coupled neighborhood-degree inequalities enforcing $M(G) = 0$ or tighter monochromatic density bounds.
2. **Tier 3B — Four 6/7-Vertex Cores at $m = 7$:**
   - `Core6_222224`: `A_9` (`rain = 28`) is now killed under global $M_e = M_e^T$ (`probes/probe_core6_222224_deep_attack.py`), while symmetric incumbent `|A| = 28` still stops at `(mono, bi, rain) = (0, 21, 28)` (`probes/probe_core6_222224_compressed_sym.py`). Decide feasibility of `rain >= 30` under $M_e = M_e^T$ or add multi-vertex coupling.
   - `C7_m7` (`v=7, e=7`, cycle of length 7), `Core6_222233a`, `Core6_222233b`, `Core6_222233c`: Single-pair coupled tensors hit barriers (`logs/probe_coupled_tensors_c7_cores.log`); push multi-pair / hypergraph Turán-style counting (note $C_7$ is now solved for all $m \ge 10$ [$m \ge 11$ Lean-verified; $m = 10$ zero-float proof-tree verified in `verify_c7_m10_exact.py`], and general $C_k$ is Lean-verified for $m \ge 2k - 3$ [$k \ge 7$], $m \ge 2k - 4$ [$k \ge 11$], and $m \ge 2k - 5$ [$k \ge 25$]).
3. **Tier 3C — $K_2 + \overline{K_3}$ ($m = 7$):** Move beyond `Flag5(7) + 3wTB` (proved insufficient in `probes/phase8_k2i3_m7_joint.py`) to a 6-vertex Flag Algebra relaxation or global degree/neighborhood cut forcing monochromatic $K_2$-joins or large bicliques.
4. **Tier 4 — Deep Open Cases:**
   - **$C_6$ at $m = 7$:** Quadratic `sym4_m7` `DNN*` (`S = P + N`) was ruled out by Stage 10A Primal DNN ADMM (`logs/probe_c6_m7_primal_dnn_admm.log`); resolve `Orb 7`, `Orb 8`, `Orb 14` via 3-vertex Flag6 (`6`-vertex flags or vertex-level rank-1 coupling).
   - **$K_4$ extensions at $m = 7$:** The 2 open $e=7$ graphs containing $K_4$ (`idx=18` with `K_4+pendant` and `idx=63` with `K_4 \sqcup K_2`).
   - **Eulerian $m = 6$ ($C_6, 2K_3, \mathrm{Bowtie}$):** Non-Abelian finite $K_{25}/K_{31}$ Class A resolution (exact SAT / symmetry-broken solver, given exhaustive $\mathbb{Z}_{25}$ and $\mathbb{Z}_5^2$ impossibility in `probes/probe_k25_classA_sa_and_alg.py`) and asymptotic non-Flag obstruction.

---

## 4. Directory Layout & Reproducibility

```text
research/v1_5/
├── README.md                  # This status & roadmap file
├── LEAN_ROADMAP.md            # Pure-kernel Lean 4.33.1 formalization blueprint
├── run_all_verifiers.py       # Master pure-Fraction/int verification runner (7 checks)
├── certs/                     # 5 audited rational/integer certificates
├── verifiers/                 # 6 standalone zero-float Fraction/int auditors + dependency check
├── builders/                  # Certificate generators & dependency closure
├── probes/                    # Barrier diagnostics & Tier 3-4 starting scripts
└── logs/                      # Fresh verifier logs & sanitized reference logs
```

Run all `v1.5-dev` zero-float verifiers + Lean 4.33.1 pure-kernel build/audit from repo root:

```powershell
python research/v1_5/run_all_verifiers.py
cd lean; lake build; lake env lean AxiomAudit.lean
```

Or invoke any verifier individually:

```powershell
python research/v1_5/verifiers/verify_k23_m6_exact.py
python research/v1_5/verifiers/verify_c6_m8_exact.py
python research/v1_5/verifiers/verify_k3c4_m7_exact.py
python research/v1_5/verifiers/verify_k5p4_m7_mono_exact.py
python research/v1_5/verifiers/verify_c7_ck_uniform_exact.py
python research/v1_5/verifiers/verify_c7_m10_exact.py
python research/v1_5/builders/phase7_c6_m8_m9_breakthrough.py
```
