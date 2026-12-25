# `research/v2_5/` — Post-`v2.0` Breakthroughs (`v2.5-dev`)

Zero-float exact verification suite and Stage 2 frontier diagnostics accompanying the three pure-kernel Lean 4.33.1 modules [`lean/Erdos811/LinearDegeneracy.lean`](../../lean/Erdos811/LinearDegeneracy.lean), [`lean/Erdos811/PolygonExtensions.lean`](../../lean/Erdos811/PolygonExtensions.lean), and [`lean/Erdos811/BowtieStability.lean`](../../lean/Erdos811/BowtieStability.lean).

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
- `diagnostics/probe_bowtie_m6_stability.py` — $\mathrm{Bowtie}$ ($m=6$) Stage 2 diagnostic:
  - Exhaustive $\mathbb{Z}_{25}$ cyclic scan (`0/10,395` hits) and $K_{25}$ 2-switch SA.
  - Corrected **true `(3,3)` balanced color split** $W_{\mathrm{cut}}(3,3)$ ($M = 1/36, R = 5/9$).
  - `Flag5 + PSD` diagnostic on pure non-$W_{33}$ (`438/1,057` orbits compatible; `619/1,057` non-$W_{33}$ orbits).
- `diagnostics/probe_bipartite_frontier.py` — Bipartite Stage 2 diagnostic:
  - $K_{5,b}$ even-$b$ cyclic `r=2,3` analysis (1-nbr `1.25`/`1.17055`, AP-run `0.93315 < 1`, 2-nbr ideal `0.91970 < 1`).
  - $K_{2,4}, K_{2,5}, K_{2,b}$ algebraic scan uncovering the $\mathbb{F}_{p^2}^*/H_{p-1}$ near-miss family ($\mathbb{F}_{49}/H_6$ avoids $K_{2,4}$, $\mathbb{F}_{121}/H_{10}$ avoids $K_{2,6}$, $\mathbb{F}_{169}/H_{12}$ avoids $K_{2,7}$, all containing $H/e$).

## Open Stage 2 Targets

1. ~~Extract an exact rational `Flag5 + PSD` certificate for $\mathrm{Bowtie}$ ($m=6$) pure non-$W_{33}$ infeasibility~~ — **COMPLETED (Tier A & B)** in [`lean/Erdos811/BowtieStability.lean`](../../lean/Erdos811/BowtieStability.lean) + `certs/cert_bowtie_nonW33_rain_psd.json` (`rho >= 19/28819 > 3/5000` for all $t \ge 1$, zero exceptions). Remaining Bowtie target: test odd-$n$ defect-edge explosion around $W_{\mathrm{cut}}(3,3)$.
2. Prove a general 2-neighbor / additive-energy bound on cyclic `r=2` (`N = 20b + 1`) to close $K_{5,b}$ for all **even** $b \ge b_0$.
3. Resolve $K_{2,4}$ ($m=8$) and $K_{2,5}$ ($m=10$).
4. Push $m_0(r K_3) - 3r$ below $\sqrt{r \ln r}$ via weighted Rödl nibble / randomized augmenting swaps.
