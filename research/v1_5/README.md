# Erdős Problem #811 — `v1.5-dev` Breakthroughs, Certificates & Tier 3–4 Roadmap

This directory collects the **post-`v1.0.0`** zero-float proofs, barrier diagnostics, reproducible certificate builders, and open-case probes on the `v1.5-dev` branch. On `v1.5-dev`, the selected Tier A Lean 4.33.1 formalizations (`CkUniform.lean`, `C6m9Plus.lean`, `C7m10.lean`, `K5MinusP4Mono.lean`, and `K23m6.lean`: **534** `.lean` files, **75,792** lines, **114** audited theorems in `AxiomAudit.lean`) and updated manuscript (`paper/erdos811.tex`, `paper/erdos811.pdf`, `paper/VERIFY_BY_AI.md`) are integrated; `main` remains untouched at `v1.0.0` (see [`LEAN_ROADMAP.md`](./LEAN_ROADMAP.md)).

---

## 1. Status Comparison (`v1.0.0` vs. `v1.5-dev`)

| Metric / Case | `v1.0.0` (`main`) | `v1.5-dev` (Current Verified State) | Exact Audited Bound | Verification |
|---|---|---|---|---|
| **$e(G) = 6$ Census** (`68` graphs) | `64/68` settled (`63+`, `1-`, `4` open) | **`65/68` settled (`64+`, `1-`, `3` open) — ALL 65 Tier A Lean-verified** | Only Eulerian $\{C_6, 2K_3, \mathrm{Bowtie}\}$ remain open at $m=6$ | `K23m6.lean` (Tier A), `verify_k23_m6_exact.py` |
| **$K_{2,3}$ at $m = 6$** | Open (`M = 0` SDP infeasible only) | **POSITIVE (Solved — Tier A Lean-verified)** | $t_0 = 1{,}048$, **$n_0 = 6{,}288$** (`M_err1`, `C_tb`, SOS3); `hasRainbow_K23_all` closes ALL $m \ge 6$ | `K23m6.lean`, `Erdos811.lean` (Tier A), `k23_m6_sharpened_cert.json` (19.31s) |
| **$C_6$ Uniformity** | Settled for $m \ge 10$ ($t_0 = 3$) | **Settled for ALL $m \ge 7$ (**$m=7$ UNCONDITIONAL, $m \ge 9$ Lean-verified**)** | **$m = 7$ (UNCONDITIONAL `Flag6` Pure-LP)**: exact sharp **$t_0 = 19$ ($n_0 = 134$)**, asymp $\rho_{C_6} \ge 26/2813 \approx 0.9243\%$; **$m = 8$**: sharp even **$t_0 = 6{,}722$ ($n_0 = 53{,}777$)**; $m \ge 9$: `t0_C6_ge9(m)` ($9\!\mapsto\!42, 10\!\mapsto\!26, 11\!\mapsto\!22, 12\!\mapsto\!21, 13\dots 17\!\mapsto\!20, m \ge 18\!\mapsto\!m+3$, `C6m9Plus.lean`). Only $m = 6$ (Eulerian Class A) remains open | `verify_c6_m7_unconditional_exact.py`, `c6_m7_unconditional_cert.json`, `c6_m8_rigorous_cert.json`, `C6m9Plus.lean` |
| **$C_7$, $C_8$ & Uniform $C_k$ ($k \ge 6$)** | Only $C_4, C_5$ uniform across $m$ | **ALL $C_k$ ($k \ge 7$) COMPLETELY CLOSED for $m \ge 2k - 6$** + **$C_8$ COMPLETELY SOLVED for ALL $m \ge 8$ ($C_8(8)$: FIRST $m=k$ spectral proof!)** + **$C_7(8), C_9(11)$ ($2k-7$!)** + **Distinct-Block Spectral Möbius** (slope **$< 1.385$**) + **Universal Diagonal Spectral Barrier**; Lean-verified: $m \ge 2k - 2$ ($k \ge 6$), $m \ge 2k - 3$ ($k \ge 7$), $m \ge 2k - 4$ ($k \ge 11$), $m \ge 2k - 5$ ($k \ge 25$) | **Level-5 Pure-Spectral $C_8(m=8)$ (`verify_c8_m8_exact.py`, `13` irrep blocks, `176` rank-1 terms)**: exact asymptotic **`ratio_0 = 0.9973260 < 1`**, sharp **`t_0 = 17,863` ($n_0 = 142{,}905$)** via factorized $S_3(P)/S_4(P)$ non-simple bound (loose `t_0 = 94,951`); **Spectral Möbius + MultiDeg PSD (`verify_ck_sos_exact.py`, 18 exact certs)**: $C_5(6)$ ($t_0=477$), $C_6(9)$ ($t_0=437$), $C_7(9)$ ($t_0=289$), **$C_7(8)$** ($t_0=700, n_0=5{,}601$), $C_8(11)$ ($t_0=865$), **$C_8(10)$** ($t_0=391$), **$C_8(9)$** ($t_0=1{,}103, n_0=9{,}928$), $C_9(13)$ ($t_0=781$), **$C_9(12)$** ($t_0=1{,}877$), **$C_9(11)$** ($2k-7$!, $t_0=623, n_0=6{,}854$), $C_{10}(15)$ ($t_0=3{,}482$), **$C_{10}(14)$** ($t_0=886, n_0=12{,}405$), $C_{11}(17)$ ($t_0=3{,}682$), **$C_{11}(16)$** ($t_0=1{,}046, n_0=16{,}737$), $C_{12}(19)$ ($t_0=3{,}264$), **$C_{12}(18)$** ($t_0=4{,}923, n_0=88{,}615$), **$C_{13}(20)$** ($t_0=10{,}854, n_0=217{,}081$), **$C_{14}(22)$** ($t_0=18{,}848, n_0=414{,}657$); **Distinct-Block Spectral Möbius**: $m=2k-6$ for ALL $k \ge 15$ (exact finite $t_0$ for $15 \le k \le 26$ with $C_{15}(24)$ $t_0=9{,}878$, $C_{26}(46)$ $t_0=15{,}178$, + pure-`Fraction` induction for ALL $k \ge 26$; plus $m=2k-5$ for ALL $13 \le k \le 24$, e.g. $C_{13}(21)$ $t_0=8{,}303$, $C_{14}(23)$ $t_0=4{,}945$, bridging to `CkUniform.lean` for $k \ge 25$; $C_{16}(25)$ $t_0=155{,}039$), $C_{30}(45)$ $t_0=266{,}308$, universal asymptotic slope **$c_* < 1.385$**, 2-regular graphs (`2C_8..2C_35`), & expander stability ($\lambda_*(k,k) \ge 0.5141 > 1/2$) | `CkUniform.lean`, `C7m10.lean` (Tier A), `verify_c8_m8_exact.py`, `c8_m8_exact_cert.json`, `verify_c7_m10_exact.py`, `verify_ck_2k4_complete_and_percolor_exact.py`, `verify_ck_spectral_mobius_exact.py`, `verify_ck_sos_exact.py`, `verify_c7_ck_uniform_exact.py` |
| **$C_6$ at $m = 7$ (Unconditional `Flag6` Proof)** | Open (`c_2` on $K_{64}$; quadratic `DNN*` fails) | **POSITIVE — UNCONDITIONALLY SOLVED (Zero-Float Pure-LP Verified)** | **Unrestricted `Flag6` mod $S_5 \times S_7$** (`1,281` $K_5$ orbits, `30,408` `Aut(K_5)`-compressed rows, ALL **`3,198,993`** `Aut(K_5)`-deduped / `4,133,046` unused-color-broken $C_6$-free $K_6$ extensions with `0` violators): $g_{\min} = +52$ ($\mu = 26/21$), $\beta_{\max} = 1110/7$, $c_{\text{bad}} = 929/7$, **exact sharp $t_0 = 19$ ($n_0 = 134$)** (strictly fails at $t = 18$), $\rho(19) \ge 8/120959$, asymptotic rainbow-$C_6$ density **$\ge 26/2813 \approx 0.9243\%$**; supersedes all 6/6 single-3-graph `Flag6` regimes (`verify_c6_m7_flag6_fano_exact.py`, `verify_c6_m7_flag6_all3_exact.py`) | `verify_c6_m7_unconditional_exact.py`, `c6_m7_unconditional_cert.json` (27.3s) |
| **$e(G) = 7$ Census** (`177` graphs, $m = 7$) | `165/177` settled (`158+`, `7-`, `12` open) | **`169/177` settled (`162+`, `7-`, ONLY `8` open)** | **`C_6 + pendant`** ($t_0=19 > 5$), **`C_6 \sqcup K_2`** ($n_0 t_0 / 2 = 1{,}273 > 114$), & **`Core6_222233a`** ($C_5 + K_3$ sharing an edge, **UNCONDITIONAL `Flag6` Pure-LP**: `5,896,078` dedup exts, `g_min=+282`, sharp **$t_0 = 20, n_0 = 141$**, asymp $\rho \ge 47/8025 \approx 0.5857\%$) NOW SOLVED! Only `K_4+pendant`, `K_4 \sqcup K_2`, `K_5-(P_3\sqcup K_2)`, `K_2+\overline{K_3}`, `Core6_222224`, `Core6_222233b`, `Core6_222233c`, & `C_7` remain open | `verify_c6_m7_unconditional_exact.py`, `verify_core6_222233a_m7_unconditional_exact.py`, `core6_222233a_m7_unconditional_cert.json`, `exp4_bonus_e7_and_negatives.py` |
| **$K_3 \sqcup C_4$ at $m = 7$** | Open ($K_8$ SA min $= 0$) | **POSITIVE (Solved)** | $t_{\text{tree}} = 2{,}613{,}418$, Orbit B parity gives **$t_0 = 1{,}285{,}577{,}868$ ($n_0 = 8{,}999{,}045{,}077$)** | `k3c4_m7_rigorous_cert.json` (9.37s) |
| **$K_5 - P_4$ ($K_5 - (P_3 \sqcup K_2)$) at $m = 7$** | Open ($v=5, e=7$) | **Partial Structural Theorem (Tier A Lean-verified)** | **$M(c)/\binom{n}{3} > 1/2500$** for all $n \ge 9{,}924$ (balanced $n = 7t+1 \ge 9{,}927$, $t \ge 1{,}418$) | `K5MinusP4Mono.lean` (Tier A), `k5p4_m7_mono_cert.json` |

---

## 2. Honest Barrier Diagnostics (Where `Flag5` + 3-Witness TB Stops)

| Target ($m$) | Obstruction Tested | Outcome | Concrete Diagnostic Data |
|---|---|---|---|
| **$K_2 + \overline{K_3}$ ($m = 7$)** | `Flag5(7) + v2 sym + 3wTB` (`M>=0` & `M=0`), high-$k$ PGD, `Mono-TB3`, & **Unrestricted `Flag6` Pure-LP** (`1,246` free $K_5$, `7,281,406` exts) | **Small numerical residual at `Flag6` Pure-LP (`\|\|Ap\|\|_2 = 9.23e-5`, diag.)** | `Flag5`: `-5.64e-17`, `M = 0.01817`; `M = 0` FW: `-4.99e-09`; `Flag6` unregularized ($\lambda=0$) L-BFGS: `\|\|Ap\|\|_2 = 9.23e-5`, `\|\|Ap\|\|_\infty = 1.39e-5` (`supp = 6,719,070`, floating-point diagnostic — not a zero-float feasibility proof); PGD (`k=8..12`): `ratio ~ 1.000` (`logs/probe_k2i3_k5p4_tb3_and_pgd.log`) |
| **$K_5 - P_4$ ($K_5-(P_3\sqcup K_2)$, $m = 7$)** | Unconstrained `Flag5(7)`, `+v2 sym`, `M = 0`, asymmetric Birkhoff, PGD, & **Unrestricted `Flag6` Pure-LP** (`M>=0`: `6,383,962` exts; `M=0`: `3,598,723` exts) | **Small numerical residual at `Flag6` Pure-LP Even at `M = 0` (`\|\|Ap\|\|_2 = 6.70e-7`, diag.)** | `Flag5+v2` FEASIBLE (`-2.15e-17`, `M = 0` `Flag5` infeasible); at **6 vertices (`Flag6`)**, LSQR pushes `K_5-(P_3\sqcup K_2)` (`M>=0`, `1,222` free $K_5$) to `\|\|Ap\|\|_2 = 2.91e-5` (`\|\|Ap\|\|_\infty = 5.73e-6`) and **`M = 0` (`796` orbits, `20,139` rows)** down to **`\|\|Ap\|\|_2 = 6.70e-7` (`\|\|Ap\|\|_\infty = 1.68e-7`, `supp = 2,684,524`)** — strong numerical diagnostic evidence that `Flag6` Pure-LP alone stalls |
| **$K_4$ ($m = 7$)** | Negative hunt + PGD (`k <= 16`) + `Flag5(7)` + **Unrestricted `Flag6` Pure-LP** (`1,162` free $K_5$, `27,166` rows, `5,701,792` exts) | **Small numerical residual at `Flag6` Pure-LP (`\|\|Ap\|\|_2 = 2.18e-5`, diag.)** | Negative: $\mathbb{Z}_{15}$, $\mathbb{F}_p$, `700` cyclic (`0` hits); PGD (`k=8..16`): $\ge 0.99255$; `Flag6` $\lambda=0$ + LSQR: **`\|\|Ap\|\|_2 = 2.18e-5`**, `\|\|Ap\|\|_\infty = 2.03e-6` (`supp = 5,196,556`, floating-point diagnostic) |
| **$C_6$ ($m = 7$)** | Quadratic `DNN*` + high-$k$ PGD + **Unrestricted 6-Vertex `Flag6` Pure-LP** mod $S_5 \times S_7$ | **UNCONDITIONALLY SOLVED AT `Flag6` (Zero-Float Verified)** | Quadratic `DNN*` (`alpha = 3.60..6.00`) & PGD (`k=12..16`, `1.00000` of uniform) failed, but at **6 vertices (`Flag6`)**, a single unrestricted `Aut(K_5)`-compressed integer pure-LP Farkas dual (`30,408` rows, entries in `[-38, 50]`, `nnz=25,923`) refutes ALL **`3,198,993`** `Aut(K_5)`-deduped (`4,133,046` unused-color-broken) $C_6$-free $K_6$ extensions unconditionally (`g_min_int=+52`, `0` violators, $\mu=26/21$, $\beta_{\max}=1110/7$, $c_{\text{bad}}=929/7$, sharp **$t_0=19, n_0=134$**, asymp $\rho_{C_6}\ge 26/2813 \approx 0.9243\%$; exact finite-graph balance audited on $K_8$ `32/7` & Cyclic $K_{15}$ `-24512/7007` in `verify_c6_m7_unconditional_exact.py`), also settling `C_6 + pendant` and `C_6 \sqcup K_2`! |
| **$C_5 \dots C_{400}$ & 2-Regular / Expanders** | Combinatorial Per-Color Saving + **Distinct-Block Spectral Möbius** + **Zero-Sum MultiDeg PSD (`M_+, M_-, M_+-`)** + **Commuting-Diagonal Spectral Barrier** | **ALL $k \ge 7$ Closed for $m \ge 2k-6$; $C_8$ Solved for ALL $m \ge 8$ (`C_8(8)` Level-5 $< 1$!); $C_7(8), C_9(11)$ ($2k-7$!); Slope $c_* < 1.385$** | Zero-float verified: `verify_c8_m8_exact.py` (`8.97s`, **`13` Level-5 irrep blocks**, `176` rank-1 terms, exact **`ratio_0 = 0.9973260 < 1`**, sharp **`t_0 = 17,863` ($n_0 = 142{,}905$)** via factorized $S_3(P)/S_4(P)$ non-simple bound) proves **$C_8(8)$ — the FIRST $m = k$ pure-spectral proof**!; `verify_ck_spectral_mobius_exact.py` closes $m=2k-6$ for ALL $k \ge 15$ (exact finite $t_0$ for $15 \le k \le 26$ + pure-`Fraction` induction for ALL $k \ge 26$; $C_{15}(24)$ $t_0=9{,}878$, $C_{16}(25)$ $t_0=155{,}039$), slope $c_* < 277/200$, 2-regular (`2C_8..2C_35`), & open-cycle expanders; `verify_ck_sos_exact.py` (**18 exact rank-1 PSD certs**, Pock–Chambolle PDHG + exact rationalization) closes $m=2k-6$ for ALL $k=7..14$ including **$C_{10}(14)$** ($t_0=886$), **$C_{11}(16)$** ($t_0=1{,}046$), **$C_{12}(18)$** ($t_0=4{,}923$), **$C_{13}(20)$** ($t_0=10{,}854$), **$C_{14}(22)$** ($t_0=18{,}848$), plus **$C_7(8)$** ($t_0=700$), **$C_8(9)$** ($t_0=1{,}103$), and **$C_9(11)$** ($2k-7$!, $t_0=623$). **Universal Commuting-Diagonal Spectral Barrier**: pure spectral proofs are provably blocked ($\ge 1$) at $C_5(5)\ge 16/9$, $C_6(8)\ge 1$, $C_7(7)\ge 81/32$, $C_9(9)\ge 2048/625$, $C_{11}(11)\ge 15625/3888$, $C_{12}(12)\ge 171875/117649$, and **ALL $k \equiv 2 \pmod 4$ at $m = k + 2$** ($= 1$); at **$C_8(8)$ ($m=k$)** the commuting-diagonal barrier is $567/625 = 0.9072 < 1$ (NOT blocking), and Level-5 breaks the `~1.006` Level-4 wall! |
| **`Core6_222233a` ($C_5+K_3$ edge-shared, $m = 7$)** | **Unrestricted 6-Vertex `Flag6` Pure-LP** mod $S_5 \times S_7$ (`1,281` $K_5$, `30,408` rows, `5,896,078` dedup exts) | **UNCONDITIONALLY SOLVED AT `Flag6` (Zero-Float Verified)** | Integer Farkas dual (`D=500`, `nnz=28,250`, `[-500, 338]`) proves `g_min_int = +282` (`0 / 5,896,078` violators, $\mu=47/7$, $\beta_{\max}=6313/7$, $c_{\text{bad}}=7978/7$, sharp **$t_0=20, n_0=141$**, $\rho(20)\ge 79/1091400$, asymp $\rho \ge 47/8025 \approx 0.5857\%$; audited on $K_8$ `128/7` & Cyclic $K_{15}$ `-1984/143` + full `u_cols=1..7` brute-force in `verify_core6_222233a_m7_unconditional_exact.py`)! |
| **`Core6_222224`, `Core6_222233b` (Domino), `Core6_222233c` ($\Theta(2,2,3)$) ($m = 7$)** | Vertex Birkhoff / `Fano-comp` + coupled-pair MILP + **Unrestricted `Flag6` Pure-LP ($\lambda = 0$ + LSQR)** | **Small numerical residuals at `Flag6` Pure-LP (`\|\|Ap\|\|_2 = 1.11e-5..2.84e-5`, diag.)** | Sweep of all 6-vertex $e=7$ cores at `Flag6` Pure-LP (`1,281` $K_5$, `30,408` rows): `Core6_222233b` Domino (`6,457,636` exts, $\lambda=0$ WS `hinge=0.01157, new_out=0`, LSQR `\|\|Ap\|\|_2 = 1.11e-5`, `\|\|Ap\|\|_\infty = 2.28e-6`), `Core6_222233c` (`6,223,837` exts, LSQR `2.80e-5`), `Core6_222224` (`6,099,117` exts, LSQR `2.84e-5`) — floating-point diagnostic evidence (not exact rational feasibility proofs) |
| **Non-Abelian Cayley & Frobenius ($m = 7$)** | Balanced Cayley 7-colorings on $D_{22}$ (`150` trials), $D_{36}$ (`150`), $S_3 \times S_3$ (`150`), $\mathbb{Z}_{19} \rtimes \mathbb{Z}_3$ (`40`) across all 11 previously open $e(G)=7$ targets | **All Positive (`>= 504` $K_4$, `>= 1,536` $K_2+\overline{K_3}$, `>= 1,656` $K_5-P_4$, `>= 1` on $C_6, C_7, \mathrm{Core}_6$)** | Zero rainbow-free Cayley witnesses across all four non-Abelian groups; small $\|Q_c\|_{\text{op}}$ in generic Cayley colorings aligns with the Spectral Expander Theorem (`logs/probe_spectral_and_nonabelian_frontier.log`) |
| **$\{2K_3, \mathrm{Bowtie}\}$ ($m = 6$, Class A)** | Exhaustive $\mathbb{Z}_{25}, \mathbb{Z}_5^2, \mathbb{Z}_{37}, \mathbb{Z}_{49}, \mathbb{Z}_7^2$ (`FORB_FA`) + $K_{25}/K_{37}$ group-equivariant MILP/bitmask MRV + $K_{25}$ LNS | **Abelian/Cyclic ($\le 49$) & Trivial-Stabilizer Equivariant UNSAT** | Exact UNSAT: all $\mathbb{Z}_{25}, \mathbb{Z}_5^2$, $\mathbb{Z}_{37}$ (`FORB_FA` `0.29s`, `CORE7` `4.24s`), $\mathbb{Z}_{49}$ (`FORB_FA` `4.59s`), **$\mathbb{Z}_7^2$ ($K_{49}$)** (`FORB_FA` `4.09s`, `274k` nodes), and $K_{25}$ `Z3/Z6/S3 trivial` & `Z6->ord2` (`0.004s`); $K_{25}$ LNS gives `best_bal0_FORB = 473` (`logs/probe_k25_equivariant_bitmask.log`, `logs/probe_spectral_and_nonabelian_frontier.log`) |

---

## 3. Tier 3 & Tier 4 Attack Roadmap (Next Sprint)

Ordered by mathematical tractability:

1. **Tier 3A — $K_5 - (P_3 \sqcup K_2)$ & $K_2 + \overline{K_3}$ ($m = 7$):** Unrestricted `Flag6` Pure-LP shows small floating-point residuals on both (`\|\|Ap\|\|_2 = 6.70e-7` even at `M = 0` for $K_5-(P_3\sqcup K_2)$, and `9.23e-5` for $K_2+\overline{K_3}$; numerical diagnostic); future breakthroughs require **6-vertex `Flag6 + PSD`** (SOS cuts) or global degree/neighborhood arguments.
2. **Tier 3B — Three Remaining 6-Vertex Cores & $C_7$ at $m = 7$:**
   - **`Core6_222233a`** is now **UNCONDITIONALLY SOLVED** (`Flag6` Pure-LP, $t_0 = 20, n_0 = 141$, `verify_core6_222233a_m7_unconditional_exact.py`).
   - `Core6_222224`, `Core6_222233b` (Domino), `Core6_222233c` ($\Theta(2,2,3)$): ALL 3 show small floating-point residuals under unrestricted `Flag6` Pure-LP (`\|\|Ap\|\|_2 \le 2.84e-5`, diagnostic), indicating `Flag6 + PSD` or structural multi-vertex coupling.
   - `C7_m7` (`v=7, e=7`): the **Universal Commuting-Diagonal Spectral Barrier** (`verify_ck_sos_exact.py`) proves pure spectral methods are blocked at $C_7(7) \ge 81/32$ (requiring non-spectral / combinatorial graph constraints); meanwhile **Spectral Möbius + MultiDeg PSD** now closes **$m \ge 2k - 6$ for ALL $k \ge 7$**, **ALL $m \ge 8$ for $C_8$** (`verify_c8_m8_exact.py`: `C_8(8)` Level-5 `t_0 = 17,863`), plus $C_8(9), C_9(11)$ ($2k-7$), and reaches **$c_* < 1.385$** asymptotically.
3. **Tier 4 — Deep Open Cases:**
   - **$m = 2k - 7$ & Higher Unblocked $m = k$ Cycles:** Extend our Level-5 pure-spectral (`B4-L4(1d) + B3-L5`) breakthrough on `C_8(8)` and Pock–Chambolle MultiDeg PSD on `C_9(11)` to `C_{10}(13)`, `C_{11}(15)`, and `C_{12}(17)` (noting `C_{10}(12)` is blocked at `= 1` by the commuting-diagonal barrier).
   - **$K_4$ extensions at $m = 7$:** The 2 open $e=7$ graphs containing $K_4$ (`K_4+pendant` and `K_4 \sqcup K_2`); `Flag6` Pure-LP on `K_4` shows a small floating-point residual (`\|\|Ap\|\|_2 = 2.18e-5`, diagnostic).
   - **Eulerian $m = 6$ ($C_6, 2K_3, \mathrm{Bowtie}$):** Beyond Abelian $\mathbb{Z}_{25}, \mathbb{Z}_5^2, \mathbb{Z}_{37}, \mathbb{Z}_{49}, \mathbb{Z}_7^2$ (`FORB_FA`) UNSAT, resolve unconstrained/faithful-equivariant $K_{25}/K_{37}$ Class A or establish non-Flag asymptotic obstructions.

---

## 4. Directory Layout & Reproducibility

```text
research/v1_5/
├── README.md                  # This status & roadmap file
├── LEAN_ROADMAP.md            # Pure-kernel Lean 4.33.1 formalization blueprint
├── run_all_verifiers.py       # Master pure-Fraction/int verification runner (15 checks)
├── certs/                     # 11 audited rational/integer certificates
├── verifiers/                 # 14 standalone zero-float Fraction/int auditors + dependency check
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
python research/v1_5/verifiers/verify_core6_222233a_m7_unconditional_exact.py
python research/v1_5/verifiers/verify_ck_spectral_mobius_exact.py
python research/v1_5/verifiers/verify_ck_sos_exact.py
python research/v1_5/verifiers/verify_c8_m8_exact.py
python research/v1_5/builders/phase7_c6_m8_m9_breakthrough.py
```
