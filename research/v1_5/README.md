# Erdős Problem #811 — `v1.5-dev` Breakthroughs, Certificates & Tier 3–4 Roadmap

This directory collects the **post-`v1.0.0`** zero-float proofs, barrier diagnostics, reproducible certificate builders, and open-case probes on the `v1.5-dev` branch. All `v1.0.0` artifacts (`lean/`, `paper/`, `bundles/`, and base `research/`) remain untouched on `main` pending Lean 4 formalization of the `v1.5` certificates (see [`LEAN_ROADMAP.md`](./LEAN_ROADMAP.md)).

---

## 1. Status Comparison (`v1.0.0` vs. `v1.5-dev`)

| Metric / Case | `v1.0.0` (`main`) | `v1.5-dev` (Current Verified State) | Exact Audited Bound | Verification |
|---|---|---|---|---|
| **$e(G) = 6$ Census** (`68` graphs) | `64/68` settled (`63+`, `1-`, `4` open) | **`65/68` settled (`64+`, `1-`, `3` open)** | Only Eulerian $\{C_6, 2K_3, \mathrm{Bowtie}\}$ remain open at $m=6$ | `verify_k23_m6_exact.py` |
| **$K_{2,3}$ at $m = 6$** | Open (`M = 0` SDP infeasible only) | **POSITIVE (Solved)** | $t_0 = 1{,}048$, **$n_0 = 6{,}288$** (`M_err1`, `C_tb`, SOS3) | `k23_m6_sharpened_cert.json` (19.31s) |
| **$C_6$ Uniformity** | Settled for $m \ge 10$ ($t_0 = 3$) | **Settled for ALL $m \ge 8$ (**$m \ge 9$ Lean-verified**)** | $m \ge 9$: `t0_C6_ge9(m)` ($9\!\mapsto\!42, 10\!\mapsto\!26, 11\!\mapsto\!22, 12\!\mapsto\!21, 13\dots 17\!\mapsto\!20, m \ge 18\!\mapsto\!m+3$, `C6m9Plus.lean`); **$m = 8$**: sharp even **$t_0 = 6{,}722$ ($n_0 = 53{,}777$)** | `C6m9Plus.lean`, `c6_m8_rigorous_cert.json` |
| **$C_7$ & Uniform $C_k$ ($k \ge 6$)** | Only $C_4, C_5$ uniform across $m$ | **ALL $C_k$ ($k \ge 6$)** SOLVED for **ALL $m \ge 2k - 4$** + **Distinct-Block Spectral Möbius** ($m \ge 2k - 5$ for **$k \ge 13$**, slope **$< 1.385$**); Lean-verified: $m \ge 2k - 2$ ($k \ge 6$), $m \ge 2k - 3$ ($k \ge 7$), $m \ge 2k - 4$ ($k \ge 11$), $m \ge 2k - 5$ ($k \ge 25$) | **$C_6$ ($m \ge 8$)**, **$C_7$ ($m \ge 10$)** ($t_0=1{,}266$), **$C_8$ ($m = 12$)**: $t_0=3{,}242$, **$C_9$ ($m = 14$)**: $t_0=6{,}922$, **$C_{10}$ ($m = 16$)**: $t_0=749$; **Spectral Möbius**: $m=2k-5$ from **$k \ge 13$** ($C_{13}(21)$ $t_0=8{,}303$, $C_{14}(23)$ $t_0=4{,}945$), $d=3$ ($k \ge 15$), $d=4$ ($k \ge 16$), $d=5$ ($k \ge 18$), $d=8$ ($k \ge 23$), $C_{30}(45)$ $t_0=266{,}308$, $m_{\min}(400)=560$ (`1.400k`), universal asymptotic slope **$c_* < 1.385$**, 2-regular graphs (`2C_8`..`2C_35`), & expander stability ($\lambda_*(k,k) \ge 0.5141 > 1/2$) | `CkUniform.lean`, `verify_c7_m10_exact.py`, `verify_ck_2k4_complete_and_percolor_exact.py`, `verify_ck_spectral_mobius_exact.py`, `verify_c7_ck_uniform_exact.py` |
| **$C_6$ at $m = 7$ (Fano / $P_3$ Stability)** | Open (`c_2` on $K_{64}$; quadratic `DNN*` fails) | **Flag6 Pure-LP Theorems (Zero-Float Verified)** | **`K3_Orb14_Fano`**: balanced 7-colorings w/ Fano rainbow triangles force rainbow $C_6$ for **ALL $t \ge 2$ ($n \ge 15$)** (`t=1` $K_8$ tight, $B_{\max}=3$; asympt. $C_6$ density $\ge 10.48\%$ and stable up to $\delta_0 \approx 0.00575$ non-Fano triangles); **`P3_Orb14_Fano` & `P3_Orb13_K6lift`**: $\ge 5.24\%$ / $4.83\%$ non-$F$ rainbow $P_3$ 4-sets forced for ALL $t \ge 1$ ($n \ge 8$) | `verify_c6_m7_flag6_fano_exact.py`, `c6_m7_flag6_fano_cert.json` |
| **$e(G) = 7$ Census** (`177` graphs, $m = 7$) | `165/177` settled (`158+`, `7-`, `12` open) | **`166/177` settled (`159+`, `7-`, `11` open)** | $2$ containing $K_4$ + $9$ $K_4$-free non-Fano graphs (across $8$ cores) remain open | `exp4_bonus_e7_and_negatives.py` |
| **$K_3 \sqcup C_4$ at $m = 7$** | Open ($K_8$ SA min $= 0$) | **POSITIVE (Solved)** | $t_{\text{tree}} = 2{,}613{,}418$, Orbit B parity gives **$t_0 = 1{,}285{,}577{,}868$ ($n_0 = 8{,}999{,}045{,}077$)** | `k3c4_m7_rigorous_cert.json` (9.37s) |
| **$K_5 - P_4$ at $m = 7$** | Open ($v=5, e=7$) | **Partial Structural Theorem** | **$M(G) > 1/2500$** for all $n \ge 9{,}924$ (balanced $n = 7t+1 \ge 9{,}927$, $t \ge 1{,}418$) | `k5p4_m7_mono_cert.json` |

---

## 2. Honest Barrier Diagnostics (Where `Flag5` + 3-Witness TB Stops)

| Target ($m$) | Obstruction Tested | Outcome | Concrete Diagnostic Data |
|---|---|---|---|
| **$K_2 + \overline{K_3}$ ($m = 7$)** | `Flag5(7) + v2 sym + 3wTB` (`M>=0` & `M=0`), high-$k$ PGD (`k=8..12`), & `Mono-TB3` FW separation | **FEASIBLE Even at `M = 0`; Uniform PGD; `Mono-TB3` Gap Closed** | Config 1 (`v1,mono,bi,rain`): `worst_eig = -3.93e-17`; Config 2 (`+v2`): `-5.64e-17`, `M = 0.01817`. `M = 0` Frank-Wolfe (`3,878` pts): `worst_eig = -4.99e-09`. High-$k$ PGD (`k=8..12`): `ratio = 0.99999..1.00004`. Sampled `Mono-TB3` gap (`0.8068`) collapsed to `0.00564` over 19 FW rounds (`FW_max > target`; `logs/probe_k2i3_k5p4_tb3_and_pgd.log`, `logs/probe_k2i3_tb3_fw_check.log`) |
| **$K_5 - P_4$ ($m = 7$)** | Unconstrained `Flag5(7)`, `+v2 sym`, `M = 0`, asymmetric Birkhoff, & high-$k$ PGD (`k=8..12`) | **`+v2` Feasible (`-2.15e-17`); Birkhoff Gap `0`; Uniform PGD** | `M = 0` (`796` orbits) is `INFEASIBLE`; base `Flag5(7)` (`M = 0.01854`, high-rank `112..325`) and `+v2` (`49x49`) remain `FEASIBLE`. Asymmetric Birkhoff collapses gap to `-0.000000e+00`. High-$k$ PGD (`k=8..12`): `ratio = 1.00010..1.00034` (`logs/probe_k2i3_k5p4_tb3_and_pgd.log`) |
| **$K_4$ ($m = 7$)** | Negative hunt + high-$k$ balanced 7-graphon PGD ($k \le 16$) + `Flag5(7)` X-Ray (`M >= 0` & `M = 0`) | **Uniform Graphon Stability & Diffuse Flag5 Stalemate** | Negative: $\mathbb{Z}_{15}$, $\mathbb{F}_p$, `700` random cyclic (`0` hits), SA min `38` ($K_{15}$) / `177` ($K_{22}$); PGD ($k=8..16$) stays $\ge 0.99255$ of uniform (`0.99997..1.00010` for $k \ge 14$). Positive: `Flag5(7)` (`-4.08e-17`, `M=0.01745`) & `M=0` (`-2.55e-17`, `rank=70..305`) are both diffuse `FEASIBLE` (`logs/probe_k4_c6_m7_graphon_and_xray.log`) |
| **$C_6$ ($m = 7$)** | Quadratic `DNN*` + high-$k$ PGD + **6-Vertex `Flag6` Pure-LP** (`Orb14_Fano`, `Orb13_K6lift`, `Orb11_6666222`) | **Fano ($K_3$ & $P_3$) & $P_3$-`Orb13` Refuted at `Flag6`; Full $C_6$ Open** | Quadratic `DNN*` (`alpha = 3.60..6.00`) & PGD (`k=12..16`, `1.00000` of uniform) fail; at **6 vertices (`Flag6`)**, pure balance LP already refutes `K3_Orb14_Fano` (`5,895` $C_6$-free / `5,935`, `t_0=2`, `n_0=15`, `delta_0=0.00575`, zero-float verified), `P3_Orb14_Fano` (`4,300` orbs, `mu=5.230`), and `P3_Orb13_K6lift` (`4,455` orbs, `mu=4.998`), while `Orb11_6666222` (`P3`/`K3`: `60,000` orbit cap) and `K3_Orb13_K6lift` (`120s` timeout at `23,715` orbs) hit enumeration limits (`logs/probe_flag6_c6_m7_orb7_orb8.log`, `verify_c6_m7_flag6_fano_exact.py`) |
| **$C_8 \dots C_{400}$ & 2-Regular / Expanders** | Combinatorial Per-Color Saving + **Distinct-Block Spectral Möbius** ($\sum_{\pi \in \Pi_k^{\ge 2}} c(\pi) \tilde{F}(\pi)$) + Balanced-Cut SOS | **Asymptotic Slope $c_* < 1.385$; $m = 2k-5$ from $k \ge 13$; 2-Regular & Expander Theorems** | Zero-float verified (`20.51s`): finite identities `0`-residual on $K_8, K_{13}, K_{15}$; $m=2k-5$ for $k=13..18$ (`t_0 = 8,303..5,573`), $C_{30}(45)$ (`t_0=266,308`), $m_{\min}(400)=560$, universal `c < 277/200` (`1.8276%` margin), `C_4(m>=6)` & `C_6(m>=10)` Balanced-Cut SOS, 2-regular (`2C_8..2C_35`), and open-cycle expander bounds (`C_6(6) <= 0.425`, `C_7(7) <= 0.430`, `C_{12}(19) <= 0.989`, asympt. `m=k` at $\lambda \le 1/2$; `verify_ck_spectral_mobius_exact.py`) |
| **`Core6_222224` ($m = 7$)** | Vertex Birkhoff + $M_e=M_e^T$ oracle + 1,412-hypergraph soft-slack SA (`probe_core6_222224_fast_decide.py`, `_part2.py`) | **`M_e=M_e^T` Average vs Pointwise Audit; Only `Fano-comp` Feasible** | Audit: `M_e(u)[a,b]=M_a(u)[e,b]` holds pointwise, while `M_e=M_e^T` holds on global vertex average (not pointwise). Across `1,412` hypergraphs (`Fano-comp` + SA), ONLY `Fano-comp` (`|A|=28, rain=28.0 < 30`) was feasible (min non-feas slack `2.80`) |
| **`Core6_222233a/b/c`, `Domino` ($m = 7$)** | $K_8$ $F_2^3$ copy scan + coupled-pair MILP (`probe_e7_remaining_xray.py`, `probe_coupled_tensors_c7_cores.py`) | **Single-Pair Barriers** | `0` $K_8$ $F_2^3$ injective copies on `Core6_222233a/b/c`; all 13 Domino complementary-$P_3$ orbits feasible; `Core6_222233c` coupled MILP (`1,581` classes) hits `tr(M)=0, rT=42` (`logs/probe_coupled_tensors_c7_cores.log`) |
| **Non-Abelian Cayley & Frobenius ($m = 7$)** | Balanced Cayley 7-colorings on $D_{22}$ (`150` trials), $D_{36}$ (`150`), $S_3 \times S_3$ (`150`), $\mathbb{Z}_{19} \rtimes \mathbb{Z}_3$ (`40`) across all 11 open $e(G)=7$ targets | **All Positive (`>= 504` $K_4$, `>= 1,536` $K_2+\overline{K_3}$, `>= 1,656` $K_5-P_4$, `>= 1` on $C_6, C_7, \mathrm{Core}_6$)** | Zero rainbow-free Cayley witnesses across all four non-Abelian groups; small $\|Q_c\|_{\text{op}}$ in generic Cayley colorings aligns with the Spectral Expander Theorem (`logs/probe_spectral_and_nonabelian_frontier.log`) |
| **$\{2K_3, \mathrm{Bowtie}\}$ ($m = 6$, Class A)** | Exhaustive $\mathbb{Z}_{25}, \mathbb{Z}_5^2, \mathbb{Z}_{37}, \mathbb{Z}_{49}, \mathbb{Z}_7^2$ (`FORB_FA`) + $K_{25}/K_{37}$ group-equivariant MILP/bitmask MRV + $K_{25}$ LNS | **Abelian/Cyclic ($\le 49$) & Trivial-Stabilizer Equivariant UNSAT** | Exact UNSAT: all $\mathbb{Z}_{25}, \mathbb{Z}_5^2$, $\mathbb{Z}_{37}$ (`FORB_FA` `0.29s`, `CORE7` `4.24s`), $\mathbb{Z}_{49}$ (`FORB_FA` `4.59s`), **$\mathbb{Z}_7^2$ ($K_{49}$)** (`FORB_FA` `4.09s`, `274k` nodes), and $K_{25}$ `Z3/Z6/S3 trivial` & `Z6->ord2` (`0.004s`); $K_{25}$ LNS gives `best_bal0_FORB = 473` (`logs/probe_k25_equivariant_bitmask.log`, `logs/probe_spectral_and_nonabelian_frontier.log`) |

---

## 3. Tier 3 & Tier 4 Attack Roadmap (Next Sprint)

Ordered by mathematical tractability:

1. **Tier 3A — $K_5 - P_4$ ($m = 7$):** Move beyond unconstrained pair Birkhoff (whose apparent gap collapsed under full asymmetric mixtures in `probes/probe_k5p4_full_birkhoff.py`) to 6-vertex Flag / coupled neighborhood-degree inequalities enforcing $M(G) = 0$ or tighter monochromatic density bounds.
2. **Tier 3B — Four 6/7-Vertex Cores at $m = 7$:**
   - `Core6_222224`: `A_9` (`rain = 28`) is now killed under global $M_e = M_e^T$ (`probes/probe_core6_222224_deep_attack.py`), while symmetric incumbent `|A| = 28` still stops at `(mono, bi, rain) = (0, 21, 28)` (`probes/probe_core6_222224_compressed_sym.py`). Decide feasibility of `rain >= 30` under $M_e = M_e^T$ or add multi-vertex coupling.
   - `C7_m7` (`v=7, e=7`, cycle of length 7), `Core6_222233a`, `Core6_222233b`, `Core6_222233c`: Single-pair coupled tensors hit barriers (`logs/probe_coupled_tensors_c7_cores.log`); meanwhile **Distinct-Block Spectral Möbius** (`verify_ck_spectral_mobius_exact.py`) closes **$m \ge 2k - 5$ down to $k \ge 13$**, reaches **$c_* < 1.385$** asymptotically, solves 2-regular graphs (`2C_8..2C_35`), and proves open-cycle expander stability (`C_{11}(17)` `1.539`, `C_{12}(19)` 1-cut SOS `1.096`, `logs/probe_spectral_and_nonabelian_frontier.log`).
3. **Tier 3C — $K_2 + \overline{K_3}$ ($m = 7$):** Move beyond `Flag5(7) + 3wTB` (proved insufficient in `probes/phase8_k2i3_m7_joint.py`) to a 6-vertex Flag Algebra relaxation or global degree/neighborhood cut forcing monochromatic $K_2$-joins or large bicliques.
4. **Tier 4 — Deep Open Cases:**
   - **$C_6$ at $m = 7$:** Quadratic `sym4_m7` `DNN*` failed (`logs/probe_c6_m7_primal_dnn_admm.log`); `Flag6` Pure-LP already eliminates global Fano (`K3_Orb14_Fano`: $t_0 = 2, n_0 = 15$, $\delta_0 \approx 0.00575$) as well as `P3_Orb14_Fano` and `P3_Orb13_K6lift` (`verify_c6_m7_flag6_fano_exact.py`). Extend `Flag6` or multi-pair $P_3$ coupling to `Orb11_6666222` and mixed/unrestricted $P_3$ pair-3graph regimes.
   - **$K_4$ extensions at $m = 7$:** The 2 open $e=7$ graphs containing $K_4$ (`idx=18` with `K_4+pendant` and `idx=63` with `K_4 \sqcup K_2`).
   - **Eulerian $m = 6$ ($C_6, 2K_3, \mathrm{Bowtie}$):** Beyond Abelian $\mathbb{Z}_{25}, \mathbb{Z}_5^2, \mathbb{Z}_{37}, \mathbb{Z}_{49}, \mathbb{Z}_7^2$ (`FORB_FA`) UNSAT, resolve unconstrained/faithful-equivariant $K_{25}/K_{37}$ Class A or establish non-Flag asymptotic obstructions.

---

## 4. Directory Layout & Reproducibility

```text
research/v1_5/
├── README.md                  # This status & roadmap file
├── LEAN_ROADMAP.md            # Pure-kernel Lean 4.33.1 formalization blueprint
├── run_all_verifiers.py       # Master pure-Fraction/int verification runner (10 checks)
├── certs/                     # 6 audited rational/integer certificates
├── verifiers/                 # 9 standalone zero-float Fraction/int auditors + dependency check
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
python research/v1_5/verifiers/verify_ck_2k4_complete_and_percolor_exact.py
python research/v1_5/verifiers/verify_c6_m7_flag6_fano_exact.py
python research/v1_5/verifiers/verify_ck_spectral_mobius_exact.py
python research/v1_5/builders/phase7_c6_m8_m9_breakthrough.py
```
