# `research/v2_5/` — Post-`v2.0` Breakthroughs (`v2.5-dev`)

Zero-float exact verification suite and Stage 2 frontier diagnostics accompanying the eleven pure-kernel Lean 4.33.1 modules [`lean/Erdos811/LinearDegeneracy.lean`](../../lean/Erdos811/LinearDegeneracy.lean), [`lean/Erdos811/PolygonExtensions.lean`](../../lean/Erdos811/PolygonExtensions.lean), [`lean/Erdos811/BowtieStability.lean`](../../lean/Erdos811/BowtieStability.lean), [`lean/Erdos811/BowtieWave3.lean`](../../lean/Erdos811/BowtieWave3.lean), [`lean/Erdos811/K5bAllIntegers.lean`](../../lean/Erdos811/K5bAllIntegers.lean) (27 audited theorems for Wave 4b), [`lean/Erdos811/ProjectiveBipartite.lean`](../../lean/Erdos811/ProjectiveBipartite.lean) (21 audited theorems for Wave 5b), [`lean/Erdos811/PolygonCC.lean`](../../lean/Erdos811/PolygonCC.lean) (12 audited theorems for Wave 6a), [`lean/Erdos811/PolygonWave6b.lean`](../../lean/Erdos811/PolygonWave6b.lean) (13 audited theorems for Wave 6b), [`lean/Erdos811/CantelliWave78.lean`](../../lean/Erdos811/CantelliWave78.lean) (18 audited theorems for Wave 7/8), [`lean/Erdos811/CantelliCyclicWave78.lean`](../../lean/Erdos811/CantelliCyclicWave78.lean) (15 audited theorems for Wave 7/8), and [`lean/Erdos811/PolygonWave8.lean`](../../lean/Erdos811/PolygonWave8.lean) (12 audited theorems for Wave 8).

## Quick Start

```bash
# Pure-stdlib zero-float verification (0 third-party dependencies, CI default)
python research/v2_5/run_all_verifiers.py

# Include Stage 2 diagnostic probes (requires numpy, scipy, python-sat)
python research/v2_5/run_all_verifiers.py --include-diagnostics --write-logs
```

## Directory Layout

- `verifiers/verify_c1_c2_exact.py` — Pure `int`/`fractions.Fraction` verifier for:
  - **Track C1 (Potential-Averaging Degeneracy $O(d e)$, $\Delta$-free):**
    - General $d$-degenerate: $m \ge 3.733\, d e$ (`hasRainbow_of_degeneracy_linear_O_de`) — **$4.3d\times$** better than `v2.0` ($16d^2 e$), **$2.54(\Delta/d)\times$** better than BFPS CE-LLL ($9.4815\Delta e$).
    - Planar ($d \le 5$): $m \ge 16.49\, e$ (`hasRainbow_planar_1649`) — **$20.0\times$** better than `v2.0` ($330e$).
    - $4$-degenerate: $m \ge 12.75\, e$ (`hasRainbow_4deg_1275`).
    - $3$-degenerate: $m \ge 9\, e$ (`hasRainbow_3deg_9e`, exact integer bound).
    - $2$-degenerate: $m \ge 5.237\, e$ (`hasRainbow_2deg_5237`).
    - Cliques $K_k$: $m \le \lceil \frac{3}{2} k^3 \rceil$ (`hasRainbow_clique_3_2_k3`) — **$3.16\times$** better than BFPS CE-LLL ($4.74k^3$).
  - **Track C2 (Weighted-3-Graph Subset Reduction & End-to-End $r K_3$):**
    - Exact subset identity & heavy-triple lifting (`sum_triCount_pair_le`, `sum_triCount_subset_ge`, `hasRainbow_rK3_of_heavy_matching`).
    - End-to-end Tier A linear $r K_3$ (`hasRainbow_rK3_linear`): $m \ge 4r + 8, t \ge 9rm + 18r$ (zero axioms, zero `sorry`).
    - Direct `FormalConjectures` `TopEdgeLabeling` bridges (`fc_hasRainbow_*`).
    - Tier B Round-1 ($m \ge 4r, r \ge 9$) and sharpened Weighted-3-Graph Cascade ($1.30\times$–$1.39\times$ smaller $m_{\mathrm{free}}$ than `v2.0` Table 4).
- `verifiers/verify_polygon_extensions_exact.py` — Pure `int`/`fractions.Fraction` verifier for **Wave 2 Front 1** ([`lean/Erdos811/PolygonExtensions.lean`](../../lean/Erdos811/PolygonExtensions.lean), 12 audited theorems):
  - $K_{10}$ ($m=45, r=3, M=135, N=136$): exact ratio `0.40810196 < 1` (**2× smaller** than `v2.0` $N=271$).
  - Complete tripartite $K_{4,7,7}$ ($N=316$, `0.21211143 < 1`) and $K_{5,6,7}$ ($N=322$, `0.17073805 < 1`), plus exhaustive 2-bootstrap percolation verification on $K_{2,2,2}, K_{2,3,3}, K_{3,3,4}$.
  - Infinite odd bipartite families ($r=3$, exact base + $b \to b+2$ induction): $K_{7,23+2k}$ (`sum = 0.09344745 < 1`), $K_{9,15+2k}$ (`sum = 0.11094112 < 1`), and $K_{11,13+2k}$ (`sum = 0.00146221 < 1`; plus $K_{11,11}$ dispatched to `DegeneracyTransition.not_hasBalancedRainbowProperty_K11_11`), with `FormalConjectures` bridges.
- `builders/build_bowtie_nonW33_cert.py` — Reproducible certificate builder generating `certs/cert_bowtie_nonW33_rain_psd.json` (4 positive integer `rain` cuts, 135 balance terms).
- `certs/cert_bowtie_nonW33_rain_psd.json` — Exact integer `Flag5 + PSD` certificate proving quantitative $W_{\mathrm{cut}}(3,3)$ stability for $\mathrm{Bowtie}$ ($m=6$).
- `verifiers/verify_bowtie_nonW33_exact.py` — Pure `int`/`fractions.Fraction` verifier for **Wave 2 Front 2** ([`lean/Erdos811/BowtieStability.lean`](../../lean/Erdos811/BowtieStability.lean), 4 audited theorems):
  - Enumerates all `1,205` $K_5(6)$ orbits (`1,057` Bowtie-free: `619` non-$W_{33}$, `438` $W_{33}$).
  - Audits all `135` balance terms and `4` positive `rain` cuts (`weights=[92, 55, 36, 110]`, all len `216`, `max|v|=2`).
  - Zero-exception ($t \ge 1, n \ge 7$): `min_gap = 38`, `n0 = 5 (t0 = 1)`, `l_inf = 38`, `u_sup = 57600`, proving $\rho \ge \frac{19}{28819} > \frac{3}{5000} = 0.0006$ (`bowtie_w33_stability_lb`, `bowtie_w33_stability_3_5000`, `hasRainbow_Bowtie_of_no_W33`, `fc_hasRainbow_Bowtie_of_no_W33`).
- `builders/build_bowtie_wave3_certs.py` — Self-contained exporter/builder generating `certs/cert_bowtie_w33_quantitative_and_m0.json` (canonical rooted-4+color balance keys, 4 theorems).
- `certs/cert_bowtie_w33_quantitative_and_m0.json` — Exact integer/rational `Flag5 + PSD` bundle (~0.2 MB) for **Wave 3 Front 1**:
  - `Bowtie_W33_ge_14_25`: unconditional $W_{\mathrm{cut}}(3,3) \ge \frac{14}{25} = 0.56$ (`non-W33 <= 11/25`) across all `1,057` Bowtie-free orbits (`64` PSD cuts, `134` balance keys).
  - `W33_and_M0_infeas`: pure $W_{\mathrm{cut}}(3,3)$ with $M = 0$ infeasible (`13` PSD cuts).
  - `Bowtie_M0_K4free_infeas`: Bowtie-free with $M = 0$ and $K_4$-free infeasible (`47` PSD cuts).
  - `Bowtie_K4free_M_ge_1_600`: Bowtie-free and $K_4$-free $\implies M \ge \frac{1}{600}$ (`80` PSD cuts).
- `verifiers/verify_bowtie_wave3_exact.py` — Pure-stdlib zero-float verifier for **Wave 3 Front 1** (builds pure-Python `v1`/`mono`/`bi`/`rain` tables, checks all 4 theorems with exact `Fraction` Farkas inequalities).
- `verifiers/verify_k5b_snf_classify_exact.py` — Pure-stdlib zero-float citation-free exact integer Smith Normal Form (SNF) classification of ALL 5-sets with $|D(A)| + |S(A)| \le 22$ in $\mathbb{Z}_N$ ($\gcd(N, 70) = 1$, no Freiman/Vosper citation):
  - Branch A ($|D(A)| \le 10$): all `424` $S_5$-non-isomorphic $\le 5$-class edge partitions of $K_5$ (`1,241` orientations, exact `U @ M @ V = S` verification).
  - Branch B ($|S(A)| \le 10$): cases `3+3+2`, `3+2+2+2`, `2+2+2+2+2`.
  - Asserts `RANK_LE_2 = 0`, exact 4 torsion-free 1D families `{(0,1,2,3,4), (0,1,2,3,5), (0,1,2,4,5), (0,2,3,4,6)}`, 2 `H_3`-union `RANK3_TORS` keys (`d_red = (1,1,3,0)`), and `RANK4_TORS` prime factors `= [3, 11]`.
- `verifiers/verify_k5b_all_integers_exact.py` — Pure-stdlib zero-float (0 float literals, 0 `float()` calls, pure-integer power iteration) master verifier replacing Wave 3's `verify_k5b_r3_sssz_exact.py` (13/14 + external SSSZ) with a **100% self-contained disproof for ALL integers $b \ge 73{,}465$** (both $K_{5,b}$ and $K_{5,b}/e$, $2|V_{\mathrm{bad}}| \le 640$, zero Stirling, zero external citations):
  - Exact `Fraction` audit of 5-line Schur-concavity telescoping & Schur-Ostrowski identities (`775` checks, `216` Robin-Hood transfers) and exact $|C_b(x)| = 9, |V_{\mathrm{bad}}| \le 320$ on $\mathbb{Z}_{31}, \mathbb{Z}_{41}, \mathbb{Z}_{49}, \mathbb{Z}_{61}$.
  - Transfer-matrix identities $\operatorname{Tr}(T(x)^p) = I(G_{p,A}^{\mathrm{pair}}, x)$ and $(T(x)^L \mathbf{1})_0 = I(P_L, x)$.
  - High-degree Clique-Cover Occupancy ($s_1 = 9$, $(9, \mathrm{bal}_4(d-9))$, skipping $V_{\mathrm{bad}}$ so factor is $(1+\lambda)^{2|V_{\mathrm{bad}}|} \le (1+\lambda)^{640}$): $r=3, d=20..35 \implies b_0^{\mathrm{hi}} = 23{,}420$; $r=2, d=22..35 \implies b_0^{\mathrm{hi}} = 73{,}465$.
  - Low-degree non-subgroup orbits (`5-AP` at $r=3$: $b_0 = 6{,}931$; 4 $\{0..6\}$ + 2 $H_3$-union orbits at $r=2$: $b_0 = 777$).
  - Proper subgroups $p \mid N$ with independent per-orbit `b0_sub`: $r=3$ ($p \in \{11, 13\}$ + $p \ge 17$, $b_0^{\mathrm{sub}} = 9{,}340$); $r=2$ ($p \in \{9, 11, 13\}$ + $p \ge 17 / 15$, $b_0^{\mathrm{sub}} = 938$).
  - Combined: $r=3$ covers all $b \not\equiv 3 \pmod 7$ ($b \ge 23{,}420$), $r=2$ covers all $b \not\equiv 1 \pmod 7$ ($b \ge 73{,}465$) $\implies$ **14/14 = 100% of all $b \ge 73{,}465$**.
- `builders/build_bowtie_wave3_rain_certs.py` — Single-threaded builder generating `certs/cert_bowtie_wave3_rain_lean.json` (two exact 4-cut `rain`-only integer certificates matching Lean `BowtieStability` scaling `6*balA20Fast - rainEvalPack6.1`).
- `certs/cert_bowtie_wave3_rain_lean.json` — Exact 4-cut `rain`-only integer certificate bundle for **Wave 3b Lean 4** ([`lean/Erdos811/BowtieWave3.lean`](../../lean/Erdos811/BowtieWave3.lean), 4 audited theorems).
- `verifiers/verify_bowtie_wave3_rain_lean_exact.py` — Pure-stdlib zero-float verifier for **Wave 3b**:
  - `Bowtie_W33_ge_3_20`: all `1,057` Bowtie-free orbits, `135` balance terms, `4` positive `rain` cuts (`S=208170, t0=1, min_gap=11466, min(3*gap-e4pos)=34398`), proving $\rho(W_{\mathrm{cut}}(3,3)) \ge \frac{3}{20} = 0.15$ for all $t \ge 1$ (**250× stronger** than Wave 2's $\frac{3}{5000}$).
  - `W33_and_M0_infeas`: all `258` $W_{\mathrm{cut}}(3,3) \wedge M = 0$ orbits, `98` balance terms, `4` positive `rain` cuts (`t0=377, n_at_t0=2263, min_gap=3720`), proving `hasRainbow_Bowtie_of_W33_M0` (with `FormalConjectures` bridges).
- `verifiers/verify_fqd_mod_H_k2b_exact.py` — Pure-stdlib zero-float verifier for **Wave 5a/5b** ([`lean/Erdos811/ProjectiveBipartite.lean`](../../lean/Erdos811/ProjectiveBipartite.lean)):
  - Unified coordinate-free $\mathbb{F}_q^D / H$ projection-fiber theorem (exact fibers $(s; q^M)$, $\nu \le \lfloor s/2\rfloor + M\lfloor q/2\rfloor$, $\nu_c \le \lfloor (s-1)/2\rfloor + M\lfloor q/2\rfloor$).
  - Audits 25 field configurations across $D \in \{2, 3, 4\}$, expands zero-slack $K_{2,b}$ ($b \le 200$) from `7` (`v2.0`) to **`50`** (**`43` brand new**, `7.1x`), verifies the $s=2, D=2$ infinite family $K_{2,q+1}$ ($m=2q+2$, all odd prime powers $q \equiv 1 \pmod 4, q < 100$), and checks linear slack lower bounds $m_0(K_{2,b}) \ge \frac{2q}{q-1} b - O(1)$.
- `verifiers/verify_wave5_kab_bounds_exact.py` — Pure-stdlib zero-float verifier for **Wave 5a/5b** $K_{a,b}$ bounds:
  - Füredi (1981) Theorem 1 reduction (`9,000` exact `Fraction` checks across $a=2..10, b=1..50, t=1..20$): $m \ge (a^2 - a + 1)(b - 1) + \binom{a}{2} + 1$ ($a=3: 7b-3$, $a=4: 13b-6$, $a=5: 21b-10$, zero exceptions $t \ge 1$).
  - $\mathbb{F}_2^d$ linear slack lower bound for $K_{3, 2^{d-2}+1}$ (`d = 3, 4, 5, 6`, explicit rainbow $K_{3, 2^{d-2}}$ witnesses for `d = 3, 4, 5` confirming $b_{\max}(K_{3,b}) = b_{\max}(K_{3,b}/e) = 2^{d-2}$): $m_0(K_{3, 2^{d-2}+1}) \ge 4b - 4$ ($K_{3,5} \ge 16, K_{3,9} \ge 32, K_{3,17} \ge 64$).
- `verifiers/verify_polygon_cc_k5b_exact.py` — Pure-stdlib zero-float verifier for **Wave 6a** ([`lean/Erdos811/PolygonCC.lean`](../../lean/Erdos811/PolygonCC.lean), 12 audited theorems, zero SNF, zero external citations):
  - Polygon 1-factorization ($r=3, M=3ab$ odd, $N=M+1$, $V_{\mathrm{bad}} = \emptyset$): Clique-Cover Occupancy integral (`L(t) = Σ s_i/(1+s_i t)`, exact `Fraction` Left Riemann sum, `12/12` $G_A$ exact $I(G_A, \lambda)$ audits, `188/188` Schur-concavity audits, full Kneser stabilizer split incl. $\infty \in A, B$).
  - Certifies both $H = K_{a,b}$ and $H^* = K_{a,b}/e$: odd **$K_{5,b}$ strengthened $b \ge 67 \to b \ge 59$** (`K_{5,59}` `0.466755`, `K_{5,61}` `0.159419`, `K_{5,63}` `0.054140`, `K_{5,65}` `0.018292`), plus cross-checks `K_{7,23}` (`0.097955`), `K_{9,15}` (`0.295063`).
- `verifiers/verify_wave6b_max_sidon_tripartite_exact.py` — Pure-stdlib zero-float verifier for **Wave 6b** ([`lean/Erdos811/PolygonWave6b.lean`](../../lean/Erdos811/PolygonWave6b.lean), 13 audited theorems, zero SNF, zero external citations):
  - **Mathematically Hardened Verification (2 soundness fixes vs. draft):**
    1. *Sound 3-stratum `s = a - 1` `N_2eq` decomposition:* separates single Type 1/2 equations (`d = a(a-1) - 2`, `≤ C(M,s)·3·C(s,2)`), single Type 3 parallelogram equations (`d = a(a-1) - 4`, `≤ C(M,s)·3·C(s,3)` — since one Type 3 equation drops `|D|` by 4), and `≥ 2` formal equations (`≤ N_2eq(M, s)`, covering all `d ≤ a(a-1) - 6`), exhaustively audited on `(M, a) ∈ {(15,4), (17,4), (21,4), (15,5)}`.
    2. *Sound 5-set `P3_poly`:* drops the fake-edge singleton terms `e1, e2, e3` and uses ONLY the 5 real forbidden sets `A1, A2, A3, S3a, S3b` (`64/64` `P2_poly` and `16/16` `P3_poly` brute-force audits).
  - **Certified Odd Bicliques (`H` & `H*`, full Kneser):** odd **$K_{5,b}$ strengthened $b \ge 59 \to b \ge 47$** (`K_{5,47}` `0.679400`, `K_{5,49}` `0.221910`, `K_{5,51}` `0.072030`, `K_{5,53}` `0.023243`, `K_{5,55}` `0.007459`, `K_{5,57}` `0.002381`, `K_{5,59..65}` `0.000756..0.000024`); odd **$K_{7,b}$ strengthened $b \ge 23 \to b \ge 21$** (`K_{7,21}` `0.084730`, `K_{7,23}` `0.002518`); cross-check `K_{9,15}` (`0.054070`).
  - **Certified Complete Tripartite (pure integer, zero exponentials):** **`K_{5,5,9}`** (`M=345`, `0.006050`), **`K_{5,7,7}`** (`M=357`, `0.000569`), **`K_{4,7,9}`** (`M=381`, `0.000182`), plus cross-checks `K_{4,7,7}` (`0.087670`) and `K_{5,6,7}` (`0.069638`).
- `verifiers/verify_wave7_master_exact.py` — Pure-stdlib zero-float verifier for **Wave 7** ([`lean/Erdos811/CantelliWave78.lean`](../../lean/Erdos811/CantelliWave78.lean), [`lean/Erdos811/CantelliCyclicWave78.lean`](../../lean/Erdos811/CantelliCyclicWave78.lean)):
  - **Mathematically Hardened Verification (soundness fixes vs. draft):**
    1. *True Polygon `M` factor & place-infinity-last:* Polygon 1-factorization lacks translation cancellation, so every Polygon tripartite bound carries `M * ub(a,b,c) + M * (a*ub(a-1,b,c) + b*ub(a,b-1,c) + c*ub(a,b,c-1))` and every Polygon prism bound carries `M * ub[a+1] + (a+1) * M * ub[a]` plus `BadRest` (draft targets failing once this true factor is restored are excluded and NOT claimed).
    2. *Sound non-prism Dirac boundary `v = 36`:* uses the universal induced-subgraph bound (no connectedness assumption), exact `m^2` factor for `H/e`, Restricted-Domain DS for `m ∈ {324, 325, 326, 327}`, and the trivial bound for all `m ≥ 328`.
    3. *Exact `K_{20,b}` step-induction:* uses exact rational binomial step limit for `m = 23b, r = 4, b ≥ 200`.
  - **Front A — Complete Two-Parameter Matching Law $m_0(K_{a,b}) = \Theta(a^2 b / \ln a)$:** all `87` valid Type-1+Type-2 triangle patterns verified, exact Tangent-Line Shearer at `a = 1000` (`b ≥ a`) beating Füredi (`871822.5 < 999001`), cyclic $\mathbb{Z}_{2rm+1}$ benchmarks (`K_{12,100}, K_{20,20}, K_{20,200}, K_{50,50}`), and `K_{20,b}` step-induction (`b ≥ 200`).
  - **Front B — Airtight Weighted-3-Graph Linear-Branching Cascade (`r K_3`):** repairs `v2.0` Theorem 5.1 with full `S2_l`/`S3_l` bookkeeping (`airtight_cascade_unroll`, `airtight_cascade_contra`, `airtight_cascade_benchmarks` in `CantelliWave78.lean`).
- `verifiers/verify_wave8_master_exact.py` — Pure-stdlib zero-float verifier for **Wave 8** ([`lean/Erdos811/CantelliWave78.lean`](../../lean/Erdos811/CantelliWave78.lean), [`lean/Erdos811/CantelliCyclicWave78.lean`](../../lean/Erdos811/CantelliCyclicWave78.lean), [`lean/Erdos811/PolygonWave8.lean`](../../lean/Erdos811/PolygonWave8.lean)):
  - **Part 1 — Restricted-Domain ($\mathbb{Z}_M \setminus V_0$, Case A = 0) + Pure Integer-Root Dawson–Sankoff:** brute-force audits on Polygon `K_{2,2,1}` (`M=15, 21`) and Cyclic `K_4` (`N=15, 21, 23`); hardened Polygon `r=3` odd-`m` tripartite disproofs **`K_{5,5,7}`**, **`K_{3,6,9}`**, **`K_{4,5,9}`**, **`K_{5,5,8}`**, **`K_{3,7,9}`** (cross-checks `K_{4,7,7}, K_{5,6,7}`); even-`m` Cyclic `r=3` tripartite disproofs **`K_{4,7,8}`** (`m=116, N=697`), **`K_{5,6,8}`** (`m=118, N=709`); hardened prisms Cyclic **`a ≥ 52`** (`v ≥ 104, r = 6`) and Polygon odd **`a ∈ {47, 49, 51}`**; universal Dirac boundary **`v ≥ 104`** (zero exceptions, down from `106`) and non-prism **`v ≥ 35`** (down from `38`).
  - **Part 2 — Zero-SNF Formal Generic-Degree Stratification `N_extra(M, a, s)`:** brute-force audits on `(M, a) ∈ {(15, 5), (17, 5)}` (`s ∈ {a-1, a-2}`, all `d_thresh`); lowers odd **`K_{5,b}` from `b ≥ 47` (`PolygonWave6b`) / `b ≥ 59` (`PolygonCC`) to `b ≥ 43`** (both `H` and `H*`, `K_{5,43..57}` certified in `PolygonWave8.lean` with `FormalConjectures` bridge).
- `diagnostics/probe_wave7_nonabelian_and_k222.py`, `diagnostics/k222_m12_sa.cpp` — **Wave 7 Stage 2 diagnostics (non-Tier-B):** non-Abelian Cayley (`Frobenius`/`Heisenberg`, `0` hits) and 1-core C++20 SA probe on `K_{2,2,2}` (`m = 12, K_{25}`).
- `diagnostics/probe_bowtie_root14_coupled_psd.py` — **Wave 6b Stage 2 diagnostic (non-Tier-B):** Coupled 30×30 trivial-irrep 6v PSD test for the tightest non-$K_4$ `M=0` Bowtie-free root `#14 (0,1,2,2,1,0)` (`21/465` zero orbit pairs, yet `K4 [0.077456, 0.181854]`, `nonW33 [0.153864, 0.289199]`, `root14 [0.005146, 0.021097]` — `0.00000` tightening vs. uncoupled baseline; closes single 4v-root 6v extensions alongside rainbow $K_4$ `507×507`).
  - *Next-wave SIS oracle targets (non-Tier-B):* Cyclic `r=2` `K_{5,6,6}` (`N=385`, `E[H] ≈ 0.00002`), Polygon `r=3` `K_{9,11}` (`SUM=0.00202`), `K_{7,13}` (`0.34963`), `K_{5,31}` (`0.03469`), tight `P3_poly` near-misses `K_{5,5,7}` (`1.71611`) and `K_{4,5,9}` (`1.71686`).
- `diagnostics/probe_open1_biclique_tripartite.py` — **Wave 6a Stage 2 diagnostic (non-Tier-B):** Polygon-dedicated Bonferroni `P2_poly` (`48/48`) / `P3_poly` (`24/24`) brute-force audit ($M \in \{15, 21, 25\}$) and odd $K_{5,b}$ SNF bulk potential sweep (`d_bulk=10 -> b=53`, `12 -> 49`, `16 -> 41`, `20 -> 37`).
- `diagnostics/probe_bowtie_m0_18roots_graphon.py` — **Wave 6a Stage 2 diagnostic (non-Tier-B):** Complete 18-root 4-vertex `M=0` Bowtie-free census (`dead6 = 0/200` for all 18 classes; tightest non-$K_4$ root `#14 (0,1,2,2,1,0)`, `Aut=24, Orb=30, Compat=65.54%` vs rainbow $K_4$ `73.17%`) and continuous graphon L-BFGS-B (`K=4,6,8`; best `(Bow, M) = (1.41e-2, 1.69e-2)`).
- `diagnostics/probe_polygon_sis_oracle.py` — **Wave 6a Stage 2 diagnostic (non-Tier-B):** Polygon $r=3$ ground-truth SIS oracle identifying unresolved counterexample candidates ($K_{5,5,5} \approx 0.00793$, $K_{4,5,7} \approx 0.00257$, $K_{3,5,7} \approx 0.526$, $K_{9,9} \approx 0.0295$, $K_{7,11} \approx 0.820$, $K_{5,25} \approx 0.056$).
- `diagnostics/probe_bowtie_k4_507_wedderburn.py` — Full $507\times 507$ $S_4$-Wedderburn decomposition (`k=25,20,45,64,60`, `spec_err=1.71e-13`) coupling rainbow-$K_4$-rooted 6v PSD with Flag5+PSD (zero tightening on $K_{4,4}$ and non-$W_{33}$ — do not spend further compute on rainbow-$K_4$-rooted extensions).
- `diagnostics/probe_positive_kab_and_k4b.py` — Füredi $K_{a,b}$ bound & Fano $H_A$ note + $K_{4,b}$ cyclic $r=2..5$ CC-occupancy/4-AP TM barrier diagnostic.
- `diagnostics/probe_affine_quotient_kab.py` — Systematic $\mathbb{F}_q^d / H$ affine/projective quotient scanner (including `AG(3,4)` on $K_{3,7}/e$ failure check, 5 L-shapes).
- `diagnostics/probe_bowtie_clarabel_profile.py` — Wedderburn-reduced `CVXPY + CLARABEL` Flag5+PSD extremal profiler for $\mathrm{Bowtie}$ ($m=6$), establishing `M=0` Flag5+PSD feasibility (`K4 ≈ 0.1324, nonW33 ≈ 0.2333`) and extremal bounds (`M ∈ [0, 0.0682], R ∈ [0.5, 0.6365], nonW33 ≤ 0.4337`).
- `diagnostics/bowtie_free_m0_sa.cpp` — 1-core C++20 `O(n^2)` inclusion-exclusion SA probe on `K_13` (`bow=272, M=3, K4=70`) and `K_25` (`bow=3,770, M=52, K4=938`).
- `diagnostics/probe_bowtie_m6_stability.py` — $\mathrm{Bowtie}$ ($m=6$) Stage 2 diagnostic:
  - Exhaustive $\mathbb{Z}_{25}$ cyclic scan (`0/10,395` hits) and $K_{25}$ 2-switch SA.
  - Corrected **true `(3,3)` balanced color split** $W_{\mathrm{cut}}(3,3)$ ($M = 1/36, R = 5/9$).
  - `Flag5 + PSD` diagnostic on pure non-$W_{33}$ (`438/1,057` orbits compatible; `619/1,057` non-$W_{33}$ orbits).
- `diagnostics/probe_bowtie_m0_6v_dissect.py` — `Bowtie` ($m=6$) `M=0` 6-vertex extension diagnostic (all 655 `M=0` orbits extend to 6v, `ext6: 670..5,524`, `K4 ∈ [0.07746, 0.18185]`).
- `diagnostics/probe_bowtie_k4_root_psd.py` — Fixed rainbow-$K_4$-rooted 507-flag (`25` $S_4$-orbits) 6-vertex color-balance LP + $25 \times 25$ PSD probe (remains feasible; closing `M=0` requires coupled Flag5/Flag6 or full $507 \times 507$ Wedderburn PSD).
- `diagnostics/probe_k24_k25_quotient.py` — $K_{2,4}$ ($m=8$) / $K_{2,5}$ ($m=10$) quotient-amplification probe across cyclotomic ($q \le 300$), $\mathbb{F}_7^2, \mathbb{F}_9^2, \mathbb{F}_3^4, \mathbb{F}_{11}^2$, random Cayley, and small cyclic SA (`0` $(K_{2,b}, K_{2,b}/e)$-free hits; $AG(2,7)$ and $AG(2,9)$ miss $K_{2,b}/e$ by one matching).
- `diagnostics/probe_bipartite_frontier.py` — Bipartite Stage 2 diagnostic:
  - $K_{5,b}$ even-$b$ cyclic `r=2,3` analysis (1-nbr `1.25`/`1.17055`, AP-run `0.93315 < 1`, 2-nbr ideal `0.91970 < 1`).
  - $K_{2,4}, K_{2,5}, K_{2,b}$ algebraic scan uncovering the $\mathbb{F}_{p^2}^*/H_{p-1}$ near-miss family ($\mathbb{F}_{49}/H_6$ avoids $K_{2,4}$, $\mathbb{F}_{121}/H_{10}$ avoids $K_{2,6}$, $\mathbb{F}_{169}/H_{12}$ avoids $K_{2,7}$, all containing $H/e$).

## Open Stage 2 Targets

1. ~~Extract an exact rational `Flag5 + PSD` certificate for $\mathrm{Bowtie}$ ($m=6$) pure non-$W_{33}$ infeasibility~~ — **COMPLETED (Tier A & B)** in [`lean/Erdos811/BowtieStability.lean`](../../lean/Erdos811/BowtieStability.lean) + `certs/cert_bowtie_nonW33_rain_psd.json` (`rho >= 19/28819 > 3/5000`, $t \ge 1$), **extended in Wave 3 Tier B** (`verify_bowtie_wave3_exact.py`: 4-block `W33 >= 14/25`, `W33 ∧ M=0` infeas, `M=0 ∧ K4-free` infeas, `K4-free ⇒ M >= 1/600`), and **strengthened in Wave 3b Tier A** ([`lean/Erdos811/BowtieWave3.lean`](../../lean/Erdos811/BowtieWave3.lean): zero-exception `W33 >= 3/20` at $t \ge 1$ and `W33 ∧ M=0` infeas at $t \ge 377$). Remaining Bowtie target: multi-block (`v1/mono/bi`) Lean 4 formalization of `14/25` / `M=0 ∧ K4-free` and Flag6/defect-explosion test for `M=0 ∧ K4>0`.
2. ~~Close the final `1/14` residue class ($b \equiv 10 \pmod{14}$) for $K_{5,b}$~~ — **COMPLETED (Wave 4a Tier B, 100% self-contained)** in `verify_k5b_snf_classify_exact.py` + `verify_k5b_all_integers_exact.py`: ALL integers $b \ge 73{,}465$ (both $K_{5,b}$ and $K_{5,b}/e$, $2|V_{\mathrm{bad}}| \le 640$, zero external citations, zero Stirling). Remaining: finite range $b < 73{,}465$ even, and full Tier A formalization beyond the `K5bAllIntegers.lean` core.
3. Resolve $K_{2,4}$ ($m=8$) and $K_{2,5}$ ($m=10$) (note: $K_{2,b}$ zero-slack counterexamples for $b \le 200$ are now expanded from `7` to **`50`** in Wave 5a/5b).
4. Push $m_0(r K_3) - 3r$ below $\sqrt{r \ln r}$ via weighted Rödl nibble / randomized augmenting swaps.
