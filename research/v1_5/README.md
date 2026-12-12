# Erdős Problem #811 — `v1.5-dev` Breakthroughs, Certificates & Tier 3–4 Roadmap

This directory collects the **post-`v1.0.0`** zero-float proofs, barrier diagnostics, reproducible certificate builders, and open-case probes on the `v1.5-dev` branch. All `v1.0.0` artifacts (`lean/`, `paper/`, `bundles/`, and base `research/`) remain untouched on `main` pending Lean 4 formalization of the `v1.5` certificates (see [`LEAN_ROADMAP.md`](./LEAN_ROADMAP.md)).

---

## 1. Status Comparison (`v1.0.0` vs. `v1.5-dev`)

| Metric / Case | `v1.0.0` (`main`) | `v1.5-dev` (Current Verified State) | Exact Audited Bound | Verification |
|---|---|---|---|---|
| **$e(G) = 6$ Census** (`68` graphs) | `64/68` settled (`63+`, `1-`, `4` open) | **`65/68` settled (`64+`, `1-`, `3` open)** | Only Eulerian $\{C_6, 2K_3, \mathrm{Bowtie}\}$ remain open at $m=6$ | `verify_k23_m6_exact.py` |
| **$K_{2,3}$ at $m = 6$** | Open (`M = 0` SDP infeasible only) | **POSITIVE (Solved)** | $t_0 = 1{,}048$, **$n_0 = 6{,}288$** (`M_err1`, `C_tb`, SOS3) | `k23_m6_sharpened_cert.json` (19.31s) |
| **$C_6$ Uniformity** | Settled for $m \ge 10$ ($t_0 = 3$) | **Settled for ALL $m \ge 8$ (**$m \ge 9$ Lean-verified**)** | $m \ge 9$: `t0_C6_ge9(m)` ($9\!\mapsto\!42, 10\!\mapsto\!26, 11\!\mapsto\!22, 12\!\mapsto\!21, 13\dots 17\!\mapsto\!20, m \ge 18\!\mapsto\!m+3$, `C6m9Plus.lean`); **$m = 8$**: sharp even **$t_0 = 6{,}722$ ($n_0 = 53{,}777$)** | `C6m9Plus.lean`, `c6_m8_rigorous_cert.json` |
| **$C_7$ & Uniform $C_k$ ($k \ge 6$)** | Only $C_4, C_5$ uniform across $m$ | **ALL $C_k$ ($k \ge 6, m \ge 2k - 2$) + $C_7$ at $m=11$ (**Lean-verified**)** | $C_k$ ($k \ge 6, m \ge 2k-2$): $t \ge 2(k-4)m + \lfloor(k-4)(k-3)/2\rfloor$; **$C_7$ ($m = 11$)**: $t_0 = 77$ ($n_0 = 848$) | `CkUniform.lean`, `verify_c7_ck_uniform_exact.py` (`0.01s`) |
| **$e(G) = 7$ Census** (`177` graphs, $m = 7$) | `165/177` settled (`158+`, `7-`, `12` open) | **`166/177` settled (`159+`, `7-`, `11` open)** | $2$ containing $K_4$ + $9$ $K_4$-free non-Fano graphs (across $8$ cores) remain open | `exp4_bonus_e7_and_negatives.py` |
| **$K_3 \sqcup C_4$ at $m = 7$** | Open ($K_8$ SA min $= 0$) | **POSITIVE (Solved)** | $t_{\text{tree}} = 2{,}613{,}418$, Orbit B parity gives **$t_0 = 1{,}285{,}577{,}868$ ($n_0 = 8{,}999{,}045{,}077$)** | `k3c4_m7_rigorous_cert.json` (9.37s) |
| **$K_5 - P_4$ at $m = 7$** | Open ($v=5, e=7$) | **Partial Structural Theorem** | **$M(G) > 1/2500$** for all $n \ge 9{,}924$ (balanced $n = 7t+1 \ge 9{,}927$, $t \ge 1{,}418$) | `k5p4_m7_mono_cert.json` |

---

## 2. Honest Barrier Diagnostics (Where `Flag5` + 3-Witness TB Stops)

| Target ($m$) | Obstruction Tested | Outcome | Concrete Diagnostic Data |
|---|---|---|---|
| **$K_2 + \overline{K_3}$ ($m = 7$)** | `Flag5(7) + v2 sym + 3-witness Tutte–Berge hull` (`3,470` points, 4 maximal masks) | **FEASIBLE** (barrier) | Config 1 (`v1,mono,bi,rain`): `worst_eig = -3.93e-17`; Config 2 (`+v2`): `worst_eig = -5.64e-17`, `M = 0.01817`, `B = 0.37406`, `R = 0.60777` (`logs/phase8_k2i3_m7_joint.log`) |
| **$K_5 - P_4$ ($m = 7$)** | Unconstrained `Flag5(7)`, `M = 0`, and full asymmetric Birkhoff (`probe_k5p4_full_birkhoff.py`) | **Asymmetric Birkhoff Collapses Gap to `0`** | `M = 0` (`796` orbits) is `INFEASIBLE`; base `Flag5(7)` is `FEASIBLE` (`M = 0.01854`). Symmetric/diagonal restriction (`phase8_k5p4_probe.py`) gave apparent `gap = 7.403e-2`, **but** full unconstrained asymmetric Birkhoff (`15` cycle types + `150` asymmetric perm mixtures + `150` Sinkhorn matrices over `558` `(h2_u2, K4^-)` points) collapses gap to `-0.000000e+00` (`logs/probe_k5p4_full_birkhoff.log`) |
| **$C_6$ & $C_7$ ($m = 7$)** | `tau = 3` intersecting 3-graphs + coupled $P_4$/trace probes (`probe_e7_remaining_xray.py`, `probe_coupled_tensors_c7_cores.py`) | **3 Surviving $C_6$ Orbits / $C_7$ Barrier** | $C_6$ ($m=7$): `12/15` maximal intersecting 3-graphs eliminated across $\tau \in \{1,2,3\}$; only `3` $\tau=3$ orbits (`Orb 7/8/14` in `probe_e7_remaining_xray.log`) survive; $k=7,8$ PGD hits `min_C6_trace = 7.137e-3`. $C_7$ ($m=7$): `2,688` $K_8$ $F_2^3$ copies, `min rain_4 = 84`, coupled MILP `rain_4 >= 186 > 120` (`logs/probe_coupled_tensors_c7_cores.log`) |
| **`Core6_222224` ($m = 7$)** | Single-vertex directed Birkhoff (`probe_core6_222224_vertex_birkhoff.py`) | **Root LP & `|A|=9` Incumbent Feasible** | `(7,)` cycle perms (`720`) eliminated; `3,465/5,040` directed perms survive; `|A|=0` infeasible; sym-broken MILP timed out (`29.81s`) with integer incumbent `|A|=9` giving single-vertex `(mono, bi, rain) = (0, 21, 28)` (`< 30` global avg, `logs/probe_core6_222224.log`) |
| **`Core6_222233a/b/c`, `Domino` ($m = 7$)** | $K_8$ $F_2^3$ copy scan + coupled-pair MILP (`probe_e7_remaining_xray.py`, `probe_coupled_tensors_c7_cores.py`) | **Single-Pair Barriers** | `0` $K_8$ $F_2^3$ injective copies on `Core6_222233a/b/c`; all 13 Domino complementary-$P_3$ orbits feasible; `Core6_222233c` coupled MILP (`1,581` classes) hits `tr(M)=0, rT=42` (`logs/probe_coupled_tensors_c7_cores.log`) |
| **$\{2K_3, \mathrm{Bowtie}\}$ ($m = 6$, Class A)** | Finite Flag orders + $K_{25}$ 36-cell / 1,800-var MILP | **Convex-Mixture No-Go** | $\mathrm{Aut}(F_A) \cong S_3$ mixture satisfies every finite Flag SDP; $K_{25}$ 36-cell marginals feasible (`feas=True`), full MILP timed out at 60s (`logs/phase6_k25_classA.log`) |

---

## 3. Tier 3 & Tier 4 Attack Roadmap (Next Sprint)

Ordered by mathematical tractability:

1. **Tier 3A — $K_5 - P_4$ ($m = 7$):** Move beyond unconstrained pair Birkhoff (whose apparent gap collapsed under full asymmetric mixtures in `probes/probe_k5p4_full_birkhoff.py`) to 6-vertex Flag / coupled neighborhood-degree inequalities enforcing $M(G) = 0$ or tighter monochromatic density bounds.
2. **Tier 3B — Four 6/7-Vertex Cores at $m = 7$:**
   - `Core6_222224`: Test adding a global/vertex rainbow lower bound (`rain >= 30` vs the feasible `|A|=9` incumbent at `rain = 28` in `probes/probe_core6_222224_vertex_birkhoff.py`) plus multi-vertex coupling.
   - `C7_m7` (`v=7, e=7`, cycle of length 7), `Core6_222233a`, `Core6_222233b`, `Core6_222233c`: Single-pair coupled tensors hit barriers (`logs/probe_coupled_tensors_c7_cores.log`); push multi-pair / hypergraph Turán-style counting modeled on `CkUniform.lean` (note $C_7$ is already solved for $m \ge 11$ in `CkUniform.lean`!).
3. **Tier 3C — $K_2 + \overline{K_3}$ ($m = 7$):** Move beyond `Flag5(7) + 3wTB` (proved insufficient in `probes/phase8_k2i3_m7_joint.py`) to a 6-vertex Flag Algebra relaxation or global degree/neighborhood cut forcing monochromatic $K_2$-joins or large bicliques.
4. **Tier 4 — Deep Open Cases:**
   - **$C_6$ at $m = 7$:** Eliminate the 3 remaining `tau=3` intersecting orbits (`Orb11_6666222`, `Orb13_K6lift`, `Orb14_Fano`).
   - **$K_4$ extensions at $m = 7$:** The 2 open $e=7$ graphs containing $K_4$ (`idx=18` with `K_4+pendant` and `idx=63` with `K_4 \sqcup K_2`).
   - **Eulerian $m = 6$ ($C_6, 2K_3, \mathrm{Bowtie}$):** Finite $K_{25}/K_{31}$ Class A resolution (exact MILP / SAT / symmetry-broken solver) and asymptotic Class A non-Flag obstruction.

---

## 4. Directory Layout & Reproducibility

```text
research/v1_5/
├── README.md                  # This status & roadmap file
├── LEAN_ROADMAP.md            # Pure-kernel Lean 4.33.1 formalization blueprint
├── run_all_verifiers.py       # Master pure-Fraction/int verification runner (6 checks)
├── certs/                     # 4 audited rational/integer certificates (~6.0 MB)
├── verifiers/                 # 5 standalone zero-float Fraction/int auditors + dependency check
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
python research/v1_5/builders/phase7_c6_m8_m9_breakthrough.py
```
