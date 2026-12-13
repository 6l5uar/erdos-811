# Erdős Problem #811 — `v1.5-dev` Breakthroughs, Certificates & Tier 3–4 Roadmap

This directory collects the **post-`v1.0.0`** zero-float proofs, barrier diagnostics, reproducible certificate builders, and open-case probes on the `v1.5-dev` branch. All `v1.0.0` artifacts (`lean/`, `paper/`, `bundles/`, and base `research/`) remain untouched on `main` pending Lean 4 formalization of the `v1.5` certificates (see [`LEAN_ROADMAP.md`](./LEAN_ROADMAP.md)).

---

## 1. Status Comparison (`v1.0.0` vs. `v1.5-dev`)

| Metric / Case | `v1.0.0` (`main`) | `v1.5-dev` (Current Verified State) | Exact Audited Bound | Verification |
|---|---|---|---|---|
| **$e(G) = 6$ Census** (`68` graphs) | `64/68` settled (`63+`, `1-`, `4` open) | **`65/68` settled (`64+`, `1-`, `3` open)** | Only Eulerian $\{C_6, 2K_3, \mathrm{Bowtie}\}$ remain open at $m=6$ | `verify_k23_m6_exact.py` |
| **$K_{2,3}$ at $m = 6$** | Open (`M = 0` SDP infeasible only) | **POSITIVE (Solved)** | $t_0 = 1{,}048$, **$n_0 = 6{,}288$** (`M_err1`, `C_tb`, SOS3) | `k23_m6_sharpened_cert.json` (19.31s) |
| **$C_6$ Uniformity** | Settled for $m \ge 10$ ($t_0 = 3$) | **Settled for ALL $m \ge 7$ (**$m=7$ UNCONDITIONAL, $m \ge 9$ Lean-verified**)** | **$m = 7$ (UNCONDITIONAL `Flag6` Pure-LP)**: exact sharp **$t_0 = 19$ ($n_0 = 134$)**, asymp $\rho_{C_6} \ge 26/2813 \approx 0.9243\%$; **$m = 8$**: sharp even **$t_0 = 6{,}722$ ($n_0 = 53{,}777$)**; $m \ge 9$: `t0_C6_ge9(m)` ($9\!\mapsto\!42, 10\!\mapsto\!26, 11\!\mapsto\!22, 12\!\mapsto\!21, 13\dots 17\!\mapsto\!20, m \ge 18\!\mapsto\!m+3$, `C6m9Plus.lean`). Only $m = 6$ (Eulerian Class A) remains open | `verify_c6_m7_unconditional_exact.py`, `c6_m7_unconditional_cert.json`, `c6_m8_rigorous_cert.json`, `C6m9Plus.lean` |
| **$C_7$, $C_8$ & Uniform $C_k$ ($k \ge 6$)** | Only $C_4, C_5$ uniform across $m$ | **ALL $C_k$ ($k \ge 7$) COMPLETELY CLOSED for $m \ge 2k - 6$** + **$C_8$ COMPLETELY SOLVED for ALL $m \ge 8$ ($C_8(8)$: FIRST $m=k$ spectral proof!)** + **$C_7(8), C_9(11)$ ($2k-7$!)** + **Distinct-Block Spectral Möbius** (slope **$< 1.385$**) + **Universal Diagonal Spectral Barrier**; Lean-verified: $m \ge 2k - 2$ ($k \ge 6$), $m \ge 2k - 3$ ($k \ge 7$), $m \ge 2k - 4$ ($k \ge 11$), $m \ge 2k - 5$ ($k \ge 25$) | **Level-5 Pure-Spectral $C_8(m=8)$ (`verify_c8_m8_exact.py`, `13` irrep blocks, `176` rank-1 terms)**: exact asymptotic **`ratio_0 = 0.9973260 < 1`**, sharp **`t_0 = 17,863` ($n_0 = 142{,}905$)** via factorized $S_3(P)/S_4(P)$ non-simple bound (loose `t_0 = 94,951`); **Spectral Möbius + MultiDeg PSD (`verify_ck_sos_exact.py`, 18 exact certs)**: $C_5(6)$ ($t_0=477$), $C_6(9)$ ($t_0=437$), $C_7(9)$ ($t_0=289$), **$C_7(8)$** ($t_0=700, n_0=5{,}601$), $C_8(11)$ ($t_0=865$), **$C_8(10)$** ($t_0=391$), **$C_8(9)$** ($t_0=1{,}103, n_0=9{,}928$), $C_9(13)$ ($t_0=781$), **$C_9(12)$** ($t_0=1{,}877$), **$C_9(11)$** ($2k-7$!, $t_0=623, n_0=6{,}854$), $C_{10}(15)$ ($t_0=3{,}482$), **$C_{10}(14)$** ($t_0=886, n_0=12{,}405$), $C_{11}(17)$ ($t_0=3{,}682$), **$C_{11}(16)$** ($t_0=1{,}046, n_0=16{,}737$), $C_{12}(19)$ ($t_0=3{,}264$), **$C_{12}(18)$** ($t_0=4{,}923, n_0=88{,}615$), **$C_{13}(20)$** ($t_0=10{,}854, n_0=217{,}081$), **$C_{14}(22)$** ($t_0=18{,}848, n_0=414{,}657$); **Distinct-Block Spectral Möbius**: $m=2k-6$ for ALL $k \ge 15$ (exact finite $t_0$ for $15 \le k \le 26$ with $C_{15}(24)$ $t_0=9{,}878$, $C_{26}(46)$ $t_0=15{,}178$, + pure-`Fraction` induction for ALL $k \ge 26$; $C_{16}(25)$ $t_0=155{,}039$), $C_{30}(45)$ $t_0=266{,}308$, universal asymptotic slope **$c_* < 1.385$**, 2-regular graphs (`2C_8..2C_35`), & expander stability ($\lambda_*(k,k) \ge 0.5141 > 1/2$) | `CkUniform.lean`, `verify_c8_m8_exact.py`, `c8_m8_exact_cert.json`, `verify_c7_m10_exact.py`, `verify_ck_2k4_complete_and_percolor_exact.py`, `verify_ck_spectral_mobius_exact.py`, `verify_ck_sos_exact.py`, `verify_c7_ck_uniform_exact.py` |
| **$C_6$ at $m = 7$ (Unconditional `Flag6` Proof)** | Open (`c_2` on $K_{64}$; quadratic `DNN*` fails) | **POSITIVE — UNCONDITIONALLY SOLVED (Zero-Float Pure-LP Verified)** | **Unrestricted `Flag6` mod $S_5 \times S_7$** (`1,281` $K_5$ orbits, `30,408` `Aut(K_5)`-compressed rows, ALL **`3,198,993`** `Aut(K_5)`-deduped / `4,133,046` unused-color-broken $C_6$-free $K_6$ extensions with `0` violators): $g_{\min} = +52$ ($\mu = 26/21$), $\beta_{\max} = 1110/7$, $c_{\text{bad}} = 929/7$, **exact sharp $t_0 = 19$ ($n_0 = 134$)** (strictly fails at $t = 18$), $\rho(19) \ge 8/120959$, asymptotic rainbow-$C_6$ density **$\ge 26/2813 \approx 0.9243\%$**; supersedes all 6/6 single-3-graph `Flag6` regimes (`verify_c6_m7_flag6_fano_exact.py`, `verify_c6_m7_flag6_all3_exact.py`) | `verify_c6_m7_unconditional_exact.py`, `c6_m7_unconditional_cert.json` (27.3s) |
| **$e(G) = 7$ Census** (`177` graphs, $m = 7$) | `165/177` settled (`158+`, `7-`, `12` open) | **`168/177` settled (`161+`, `7-`, ONLY `9` open)** | **`C_6 + pendant`** ($t_0=19 > 5$) & **`C_6 \sqcup K_2`** ($n_0 t_0 / 2 = 1{,}273 > 114 = 6t_0$) NOW SOLVED for ALL $t \ge 19$ ($n \ge 134$)! Only $2$ graphs containing $K_4$ + $7$ $K_4$-free non-Fano 7-edge cores remain open | `verify_c6_m7_unconditional_exact.py`, `exp4_bonus_e7_and_negatives.py` |
| **$K_3 \sqcup C_4$ at $m = 7$** | Open ($K_8$ SA min $= 0$) | **POSITIVE (Solved)** | $t_{\text{tree}} = 2{,}613{,}418$, Orbit B parity gives **$t_0 = 1{,}285{,}577{,}868$ ($n_0 = 8{,}999{,}045{,}077$)** | `k3c4_m7_rigorous_cert.json` (9.37s) |
| **$K_5 - P_4$ at $m = 7$** | Open ($v=5, e=7$) | **Partial Structural Theorem** | **$M(G) > 1/2500$** for all $n \ge 9{,}924$ (balanced $n = 7t+1 \ge 9{,}927$, $t \ge 1{,}418$) | `k5p4_m7_mono_cert.json` |

---

## 2. Honest Barrier Diagnostics (Where `Flag5` + 3-Witness TB Stops)

| Target ($m$) | Obstruction Tested | Outcome | Concrete Diagnostic Data |
|---|---|---|---|
| **$K_2 + \overline{K_3}$ ($m = 7$)** | `Flag5(7) + v2 sym + 3wTB` (`M>=0` & `M=0`), high-$k$ PGD (`k=8..12`), & `Mono-TB3` FW separation | **FEASIBLE Even at `M = 0`; Uniform PGD; `Mono-TB3` Gap Closed** | Config 1 (`v1,mono,bi,rain`): `worst_eig = -3.93e-17`; Config 2 (`+v2`): `-5.64e-17`, `M = 0.01817`. `M = 0` Frank-Wolfe (`3,878` pts): `worst_eig = -4.99e-09`. High-$k$ PGD (`k=8..12`): `ratio = 0.99999..1.00004`. Sampled `Mono-TB3` gap (`0.8068`) collapsed to `0.00564` over 19 FW rounds (`FW_max > target`; `logs/probe_k2i3_k5p4_tb3_and_pgd.log`, `logs/probe_k2i3_tb3_fw_check.log`) |
| **$K_5 - P_4$ ($m = 7$)** | Unconstrained `Flag5(7)`, `+v2 sym`, `M = 0`, asymmetric Birkhoff, & high-$k$ PGD (`k=8..12`) | **`+v2` Feasible (`-2.15e-17`); Birkhoff Gap `0`; Uniform PGD** | `M = 0` (`796` orbits) is `INFEASIBLE`; base `Flag5(7)` (`M = 0.01854`, high-rank `112..325`) and `+v2` (`49x49`) remain `FEASIBLE`. Asymmetric Birkhoff collapses gap to `-0.000000e+00`. High-$k$ PGD (`k=8..12`): `ratio = 1.00010..1.00034` (`logs/probe_k2i3_k5p4_tb3_and_pgd.log`) |
| **$K_4$ ($m = 7$)** | Negative hunt + high-$k$ balanced 7-graphon PGD ($k \le 16$) + `Flag5(7)` X-Ray (`M >= 0` & `M = 0`) | **Uniform Graphon Stability & Diffuse Flag5 Stalemate** | Negative: $\mathbb{Z}_{15}$, $\mathbb{F}_p$, `700` random cyclic (`0` hits), SA min `38` ($K_{15}$) / `177` ($K_{22}$); PGD ($k=8..16$) stays $\ge 0.99255$ of uniform (`0.99997..1.00010` for $k \ge 14$). Positive: `Flag5(7)` (`-4.08e-17`, `M=0.01745`) & `M=0` (`-2.55e-17`, `rank=70..305`) are both diffuse `FEASIBLE` (`logs/probe_k4_c6_m7_graphon_and_xray.log`) |
| **$C_6$ ($m = 7$)** | Quadratic `DNN*` + high-$k$ PGD + **Unrestricted 6-Vertex `Flag6` Pure-LP** mod $S_5 \times S_7$ | **UNCONDITIONALLY SOLVED AT `Flag6` (Zero-Float Verified)** | Quadratic `DNN*` (`alpha = 3.60..6.00`) & PGD (`k=12..16`, `1.00000` of uniform) failed, but at **6 vertices (`Flag6`)**, a single unrestricted `Aut(K_5)`-compressed integer pure-LP Farkas dual (`30,408` rows, entries in `[-38, 50]`, `nnz=25,923`) refutes ALL **`3,198,993`** `Aut(K_5)`-deduped (`4,133,046` unused-color-broken) $C_6$-free $K_6$ extensions unconditionally (`g_min_int=+52`, `0` violators, $\mu=26/21$, $\beta_{\max}=1110/7$, $c_{\text{bad}}=929/7$, sharp **$t_0=19, n_0=134$**, asymp $\rho_{C_6}\ge 26/2813 \approx 0.9243\%$; exact finite-graph balance audited on $K_8$ `32/7` & Cyclic $K_{15}$ `-24512/7007` in `verify_c6_m7_unconditional_exact.py`), also settling `C_6 + pendant` and `C_6 \sqcup K_2`! |
| **$C_5 \dots C_{400}$ & 2-Regular / Expanders** | Combinatorial Per-Color Saving + **Distinct-Block Spectral Möbius** + **Zero-Sum MultiDeg PSD (`M_+, M_-, M_+-`)** + **Commuting-Diagonal Spectral Barrier** | **ALL $k \ge 7$ Closed for $m \ge 2k-6$; $C_8$ Solved for ALL $m \ge 8$ (`C_8(8)` Level-5 $< 1$!); $C_7(8), C_9(11)$ ($2k-7$!); Slope $c_* < 1.385$** | Zero-float verified: `verify_c8_m8_exact.py` (`8.97s`, **`13` Level-5 irrep blocks**, `176` rank-1 terms, exact **`ratio_0 = 0.9973260 < 1`**, sharp **`t_0 = 17,863` ($n_0 = 142{,}905$)** via factorized $S_3(P)/S_4(P)$ non-simple bound) proves **$C_8(8)$ — the FIRST $m = k$ pure-spectral proof**!; `verify_ck_spectral_mobius_exact.py` closes $m=2k-6$ for ALL $k \ge 15$ (exact finite $t_0$ for $15 \le k \le 26$ + pure-`Fraction` induction for ALL $k \ge 26$; $C_{15}(24)$ $t_0=9{,}878$, $C_{16}(25)$ $t_0=155{,}039$), slope $c_* < 277/200$, 2-regular (`2C_8..2C_35`), & open-cycle expanders; `verify_ck_sos_exact.py` (**18 exact rank-1 PSD certs**, Pock–Chambolle PDHG + exact rationalization) closes $m=2k-6$ for ALL $k=7..14$ including **$C_{10}(14)$** ($t_0=886$), **$C_{11}(16)$** ($t_0=1{,}046$), **$C_{12}(18)$** ($t_0=4{,}923$), **$C_{13}(20)$** ($t_0=10{,}854$), **$C_{14}(22)$** ($t_0=18{,}848$), plus **$C_7(8)$** ($t_0=700$), **$C_8(9)$** ($t_0=1{,}103$), and **$C_9(11)$** ($2k-7$!, $t_0=623$). **Universal Commuting-Diagonal Spectral Barrier**: pure spectral proofs are provably blocked ($\ge 1$) at $C_5(5)\ge 16/9$, $C_6(8)\ge 1$, $C_7(7)\ge 81/32$, $C_9(9)\ge 2048/625$, $C_{11}(11)\ge 15625/3888$, $C_{12}(12)\ge 171875/117649$, and **ALL $k \equiv 2 \pmod 4$ at $m = k + 2$** ($= 1$); at **$C_8(8)$ ($m=k$)** the commuting-diagonal barrier is $567/625 = 0.9072 < 1$ (NOT blocking), and Level-5 breaks the `~1.006` Level-4 wall! |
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
   - `C7_m7` (`v=7, e=7`, cycle of length 7), `Core6_222233a`, `Core6_222233b`, `Core6_222233c`: Single-pair coupled tensors hit barriers (`logs/probe_coupled_tensors_c7_cores.log`), and the **Universal Commuting-Diagonal Spectral Barrier** (`verify_ck_sos_exact.py`) proves pure spectral methods are blocked at $C_7(7) \ge 81/32$ (requiring non-spectral / combinatorial graph constraints); meanwhile **Spectral Möbius + MultiDeg PSD** now closes **$m \ge 2k - 6$ for ALL $k \ge 7$**, **ALL $m \ge 8$ for $C_8$** (`verify_c8_m8_exact.py`: `C_8(8)` Level-5 `t_0 = 17,863`), plus $C_7(8), C_9(11)$ ($2k-7$!), and reaches **$c_* < 1.385$** asymptotically.
3. **Tier 3C — $K_2 + \overline{K_3}$ ($m = 7$):** Move beyond `Flag5(7) + 3wTB` (proved insufficient in `probes/phase8_k2i3_m7_joint.py`) to a 6-vertex Flag Algebra relaxation (now proven feasible at scale by our unconditional `Flag6` $C_6(m=7)$ breakthrough!) or global degree/neighborhood cut forcing monochromatic $K_2$-joins or large bicliques.
4. **Tier 4 — Deep Open Cases:**
   - **$m = 2k - 7$ & Unblocked $m = k$ Cycles:** Extend our Level-5 pure-spectral (`B4-L4(1d) + B3-L5`) breakthrough on `C_8(8)` and Pock–Chambolle MultiDeg PSD on `C_9(11)` to `C_{10}(13)`, `C_{11}(15)`, `C_{12}(17)`, `C_{10}(12)`, `C_{11}(15)`.
   - **$K_4$ extensions at $m = 7$:** The 2 open $e=7$ graphs containing $K_4$ (`idx=18` with `K_4+pendant` and `idx=63` with `K_4 \sqcup K_2`).
   - **Eulerian $m = 6$ ($C_6, 2K_3, \mathrm{Bowtie}$):** Beyond Abelian $\mathbb{Z}_{25}, \mathbb{Z}_5^2, \mathbb{Z}_{37}, \mathbb{Z}_{49}, \mathbb{Z}_7^2$ (`FORB_FA`) UNSAT, resolve unconstrained/faithful-equivariant $K_{25}/K_{37}$ Class A or establish non-Flag asymptotic obstructions.

---

## 4. Directory Layout & Reproducibility

```text
research/v1_5/
├── README.md                  # This status & roadmap file
├── LEAN_ROADMAP.md            # Pure-kernel Lean 4.33.1 formalization blueprint
├── run_all_verifiers.py       # Master pure-Fraction/int verification runner (14 checks)
├── certs/                     # 10 audited rational/integer certificates
├── verifiers/                 # 13 standalone zero-float Fraction/int auditors + dependency check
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
python research/v1_5/verifiers/verify_c6_m7_flag6_all3_exact.py
python research/v1_5/verifiers/verify_c6_m7_unconditional_exact.py
python research/v1_5/verifiers/verify_ck_spectral_mobius_exact.py
python research/v1_5/verifiers/verify_ck_sos_exact.py
python research/v1_5/verifiers/verify_c8_m8_exact.py
python research/v1_5/builders/phase7_c6_m8_m9_breakthrough.py
```
