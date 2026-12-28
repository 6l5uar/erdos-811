# Release Notes Draft — `v2.5.0` (Erdős Problem #811)

> **Status:** Release candidate `v2.5.0` prepared on branch `v2.5-dev` (synced through Wave 19 `BowtieOneVertexRigidity` Section 7, Dec 27–28 external updates, & `v2.0.0` Paper II labels). **Do not merge, tag, or publish `v2.5.0` until GitHub Actions CI passes and release approval is confirmed.**

## Release `v2.5.0` — Linear Degeneracy, Universal Tree-Quotient & Zero-One Laws, $K_4$/$K_5-(P_3\sqcup K_2)$/$B_3$ Extensions, Sharp $K_{2,r}$ ($m=3r-2$), Projective Bipartite Families, Bowtie Stability & 1-Vertex Rigidity, `Latin(Z_2^d)` & `PolygonBlowup(𝔽_p^d, s)` Barriers, and 474 Pure-Kernel Lean 4.33.1 Theorems

Major milestone building on `v2.0.0` (`201` audited theorems) with **Companion Paper III** ([`paper/erdos811_universal_laws_and_barriers.pdf`](../../paper/erdos811_universal_laws_and_barriers.pdf), 32 pages, 0 errors / 0 warnings / 0 overfull hboxes), **30 logical pure-kernel Lean 4.33.1 modules / 112 files** (**273** newly audited theorems, **474 total**), **23/23 pure-stdlib zero-float exact Python verifiers** (`research/v2_5/`), and **51 direct `FormalConjectures` `TopEdgeLabeling` bridge theorems** (`50` `fc_*` + `not_fcHasRainbowProperty_K666`, plus `hasBalancedRainbowProperty_iff_fc` and `tendsto_fc_surviving_labeled_fraction_zero`).

---

### Headline Verification Metrics

- **Tier A — Pure-Kernel Lean 4.33.1 (`lean/`):**
  - **652 `.lean` files** (**650** under `lean/Erdos811/` + `lean/Erdos811.lean` + `lean/AxiomAudit.lean`), **161,637 lines** total.
  - `lake build --wfail`: **0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 0 custom axioms**.
  - All **474 audited theorems** in `lean/AxiomAudit.lean` (**114** Paper I + **87** Paper II + **273** `v2.5`) depend solely on `[propext, Classical.choice, Quot.sound]`.
  - Exact progression across `v2.5` waves: Wave 1 (`LinearDegeneracy`: planar `16.49e`, `3.733de`) → Waves 2–6b (`PolygonExtensions`, `BowtieStability`, `BowtieWave3`, `K5bAllIntegers`, `ProjectiveBipartite`, `PolygonCC`, `PolygonWave6b`) → Waves 7–8 (`357` theorems, Dirac boundary `v ≥ 104`, odd $K_{5,b}$ $b \ge 43$) → Waves 9–10 (`387` theorems, Abel planar `11.9085e` / general `2.7275de`, unconditional Dirac boundary `v ≥ 35`, prisms `a ≥ 15`, majority labeled graphs failing for all `v ≥ 59`) → Waves 11–12b (`404` theorems: `K4Ge9`, `K5MinusP4Ge8`, and 83-file RGS-sharded `BookB3Ge8`) → Wave 14 (`423` theorems: `TreeQuotientLaw` slack theorems + `UniversalLawsTierA` promoting universal slack lower bound, `K_k`/`K_{a,a}` $\Omega(\cdot^3/\ln\cdot)$, gap-free `4v ln v`, `ρ=1/4` [`v≥135`], `ρ=1/10` [`v≥380`], and full labeled/FC/unlabeled Zero-One Law to Tier A) → Wave 15 (`432` theorems: `BowtieOneVertexRigidity`, 9 audited theorems eliminating `3/13` unconditional and `6/13` `M = 0` palette classes for all $t \ge 1$) → Wave 16 (`444` theorems: `ZeroDensityBarriers`, 12 audited theorems covering exact 2-core spectrum equivalence, finite failure spectrum, and `Latin(Z_2^d)` zero-density barriers for `W_4`, `K_5-P_3`, `K_{3,3}-e`, and `Θ(2,2,4)`) → Wave 17 (`461` theorems: `PolygonAbelianBarriers`, 17 audited theorems covering zero-repair-edge `PolygonBlowup(𝔽_p^d, s)`, exact 0-copy disproof family `K_{2,(3^d-1)/2}+e` incl. `K_{2,4}+e` at `m=9`, second `m=9` planar disproof `G_{9,b}`, and odd-prime-power zero-density barriers incl. Book `B_4`) → Wave 18 (`470` theorems: `K2rSharp3rMinus2` [8] + `Erdos811.no_lex_base_K24_m8` [1], sharp universal $K_{2,r}$ at $m=3r-2, t \ge 3$, $m_0(K_{2,4}) \le 10$, infinite `AG(d,3)` $t=2$ sharpness, and $K_{2,4}/e \cong B_3$ corollary) → Wave 19 (**`474` theorems**: `BowtieOneVertexRigidity` Section 7 [`+4`], `W_cut(3,3)` 1-vertex `6/9 → 3/9` rigidity for all $t \ge 1$ + Stage 2 `K_2`-rooted `Flag6-PSD` diagnostics).
- **Tier B — Pure-Stdlib Zero-Float Exact Verification (`int`/`fractions.Fraction`, `SymPy`):**
  - `research/v2_5/run_all_verifiers.py`: **23/23 pure-stdlib PASS** (zero third-party dependencies, zero `float`/`math.log`/`math.exp` calls).
  - `research/v2_0/run_all_verifiers.py`: **4/4 pure-stdlib PASS** (**7/7 PASS** with `--include-symbolic`).
  - `research/v1_5/run_all_verifiers.py`: **15/15 PASS** (auditing all 11 rational/integer certificates in `research/v1_5/certs/`).
  - `research/` base suite: all **18 JSON certificates** (14 core + 4 Class A reduction) passing.
- **Preserved Artifacts & Manuscripts:** Paper I (`paper/erdos811.pdf`), Paper II (`paper/erdos811_general_theory.pdf`), `v1.5-dev`, `v2.0-dev`, and tag `v2.0.0` are preserved untouched. **Companion Paper III** (`paper/erdos811_universal_laws_and_barriers.{tex,pdf}`, 32 pages, 0 errors / 0 warnings / 0 overfull hboxes, `172/172` Lean IDs cross-checked) documents all `v2.5.0` breakthroughs alongside the updated audit ledger in `paper/VERIFY_BY_AI.md`.

---

### Highlights by Theme

#### 1. Positive Slack Theory (`LinearDegeneracy`, `AbelPotential`, `ProjectiveBipartite`, `CantelliWave78`)
- **Discrete Abel-Summation Non-Uniform Potential (Tier A `AbelPotential.lean`, 14 audited; all $t \ge 1$, `K = 200` bins):**
  - General $d$-degenerate ($d \ge 2$, $\Delta$-free): **$m \ge 2.7275\,de$** (`hasRainbow_abel_general_27275`, + `fc_*`).
  - $d = 2$: **$m \ge 3.8052\,e$** (`hasRainbow_abel_2deg_38052`, + `fc_*`) — **9.46×** below Paper II's `36e`.
  - $d = 3$: **$m \ge 6.4650\,e$** (`hasRainbow_abel_3deg_64650`); $d = 4$: **$m \ge 9.1852\,e$** (`hasRainbow_abel_4deg_91852`).
  - Planar ($d \le 5$): **$m \ge 11.9085\,e$** (`hasRainbow_abel_planar_119085`, + `fc_*`) — **27.7×** below Paper II's `330e`.
- **Uniform Potential-Averaging Linear Degeneracy (Tier A `LinearDegeneracy.lean`, 18 audited; $t \ge 2(m - d(e - 1))(k - 2) + 1$):**
  - General $\Delta$-free $d$-degenerate: $1000m \ge 3733de$ (`hasRainbow_of_degeneracy_linear_O_de`, + `fc_*`).
  - Planar: `16.49e`; $4$-deg: `12.75e`; $3$-deg: `9e`; $2$-deg: `5.237e`; Cliques $K_k$ ($k \ge 2$): **$m \ge \lceil \frac{3}{2} k^3 \rceil$** (`hasRainbow_clique_3_2_k3`, **3.16×** below BFPS CE-LLL `4.74 k^3`).
  - Tier B recursive clique bounds (`verify_wave9_grand_universal_laws_exact.py`): $K_{50}$ at `m_{t=1} = 60,708 ≈ 0.486 k^3` (**9.2×** below CE-LLL `557,513`).
- **End-to-End Linear $rK_3$ & Airtight Cascade (Tier A & B):**
  - `hasRainbow_rK3_linear` ($r \ge 1, m \ge 4r + 8, t \ge 9rm + 18r$, + `fc_*`).
  - `CantelliWave78.lean` repairs Paper II Theorem 5.1 with full `S2_l`/`S3_l` bookkeeping (`airtight_cascade_unroll`, `airtight_cascade_contra`, `airtight_cascade_benchmarks`).
  - Tier B sharpened weighted-3-graph cascade saves `1.30×`–`1.39×` in $m_{\mathrm{free}}$ vs `v2.0` Table 4.
- **Conditional Füredi $K_{a,b}$ Reduction & Two-Parameter Evidence (Tier A* & B):**
  - `ProjectiveBipartite.lean`: `hasRainbow_Kab_of_fracMatching_bound` & `hasRainbow_Kab_of_furedi_ratio` take the matching-ratio inequality (`hfuredi`) as an explicit Lean hypothesis; supplying Füredi (1981) gives $m \ge (a^2 - a + 1)(b - 1) + \binom{a}{2} + 1$ (all $t \ge 1$).
  - Tier B (`verify_wave7_master_exact.py`): benchmark evidence toward $m_0(K_{a,b}) = \Theta(a^2 b/\ln a)$ — all `87` valid Type-1+Type-2 triangle patterns verified with Tangent-Line Shearer beating Füredi at $a = 1000$ (`871,822.5 < 999,001`), plus exact $K_{20,b}$ ($b \ge 200$) step-induction.

#### 2. Universal Negative Theory, Tree-Quotient Amplification & Complete Dirac Closure (`TreeQuotientUniversal`, `TreeQuotientLaw`, `CantelliCyclicWave78`, `CantelliWave78`)
- **Universal Tree-Quotient Amplification (Tier A, ZERO 2-percolation, ZERO min-degree, ZERO external citations):**
  - OEIS `A000311` Schröder values $T(1..8)$ and rational EGF majorant $T(v) \le \frac{69}{100}\left(\frac{200}{77}\right)^v v!$ (`TreeQuotientUniversal.lean`).
  - `TreeQuotientLaw.lean` (`9` audited): disproves **$e \ge \lceil v^2/4 \rceil$** ($v \ge 57, r=6$, + `fc_*`), **$\rho = 1/2$** ($v \ge 58, r=7$, + `fc_*`), **majority edges $e \ge \lfloor \binom{v}{2}/2 \rfloor$** ($v \ge 59, r=8$, + `fc_*`), and proves **strictly $>50\%$ of all labeled graphs fail for every $v \ge 59$** (`card_failed_labeled_graphs_gt_half`).
- **Prism Annihilation & Unconditional Dirac Boundary Closure (Tier A):**
  - Combined tree-quotient prisms $K_a \square K_2$: **$a \ge 15$ ($v \ge 30$)** (`not_hasBalancedRainbowProperty_prism_ge_15`, + `fc_*`; sharpening Wave 7–8's `CantelliCyclicWave78.lean` $a \ge 52$ and `v2.0`'s $a \ge 53$).
  - Unconditional Dirac boundary $\delta(H) \ge v/2$: **ALL $v \ge 35$** (`not_hasBalancedRainbowProperty_dirac_boundary_ge_35`, + `fc_*` — **-71 vertices** from `v2.0`'s $v \ge 106$, and down from Wave 7–8's $v \ge 104$).
- **Hardened Tier B Density, Log-Degree, Zero-One Tails & Universal Lower Bound (`verify_wave9` / `verify_wave10`):**
  - Density: $\rho = 1/4$ ($v \ge 135, r=5$), $\rho = 1/10$ ($v \ge 380, r=8$).
  - Gap-free log-degree (zero 2-percolation): $e \ge 4v\ln v$ ($v \ge 100, r=6$), $e \ge 3v\ln v$ ($v \ge 1{,}243, r=12$).
  - 2-percolating log-degree: $e \ge \frac{7}{4}v\ln v$ ($v \ge 5{,}633, r=8$), $e \ge \frac{3}{2}v\ln v$ ($v \ge 1{,}684{,}165, r=12$).
  - KL & $G(v,p)$ Chernoff tails ($\rho=1/4, v=135$: lab $< 10^{-513.9}$; $\rho=1/10, v=380$: lab $< 10^{-11510.7}$; $p = 7\ln(v)/v, v=1{,}223$: $< e^{-307.2}$).
  - Universal lower bound under the true $4\ln v$ slope: $c_0 \in \{1/17, 1/18, 1/20, 1/24\}$ (earlier draft targets $1/15, 1/16$ are explicitly excluded).

#### 3. Projective Bipartite, Polygon Biclique/Tripartite & All-Integers $K_{5,b}$ (`ProjectiveBipartite`, `PolygonExtensions`, `PolygonCC`, `PolygonWave6b`, `PolygonWave8`, `K5bAllIntegers`)
- **Unified Coordinate-Free $\mathbb{F}_q^D / H$ Projection-Fiber Master Theorem (Tier A `ProjectiveBipartite.lean`, 21 audited):**
  - Infinite positive-density family **$K_{2,q+1}$** ($m = 2q+2$) for all odd prime powers $q \equiv 1 \pmod 4$ (+ `fc_*`), expanding zero-slack $K_{2,b}$ ($b \le 200$) from `7` (`v2.0`) to **`50`** (`43` new, incl. `K_{2,10}, K_{2,14}, K_{2,18}, K_{2,20}, K_{2,21}`).
  - $\mathbb{F}_2^d$ linear slack lower bound for **$K_{3,2^{d-2}+1}$**: $m_0 \ge 4b - 4$ ($K_{3,9} \ge 32, K_{3,17} \ge 64$).
- **Zero-SNF, Citation-Free Odd Bicliques & $K_{10}$ (Tier A):**
  - Odd **$K_{5,b}$ ($b \ge 43$)** (`PolygonWave8.lean` + `fc_*`; strengthened from $b \ge 67$ [`DegeneracyTransition`] → $b \ge 59$ [`PolygonCC`] → $b \ge 47$ [`PolygonWave6b`] → **$b \ge 43$**).
  - Odd **$K_{7,b}$** ($b \ge 23$ Tier A `PolygonExtensions.lean`, $b \ge 21$ Tier B `verify_wave6b`), **$K_{9,b}$** ($b \ge 15$), **$K_{11,b}$** ($b \ge 11$), and **$K_{10}$ at $N=136$** (halving `v2.0` $N=271$).
- **12 Hardened Complete Tripartite Disproofs (Tier A, + `fc_*`):**
  - Polygon $r=3$ (`PolygonExtensions`, `PolygonWave6b`, `CantelliWave78`): **`K_{4,7,7}`, `K_{5,6,7}`, `K_{5,5,9}`, `K_{5,7,7}`, `K_{4,7,9}`, `K_{5,5,7}`, `K_{3,6,9}`, `K_{4,5,9}`, `K_{5,5,8}`, `K_{3,7,9}`**.
  - Cyclic $r=3$ even-$m$ (`CantelliCyclicWave78`): **`K_{5,6,8}`** ($m=118, N=709$), **`K_{4,7,8}`** ($m=116, N=697$).
  - *(Note: Wave 7/8 verifiers restore the true Polygon `M` + place-infinity-last factor; draft targets failing under the true factor are excluded and not claimed.)*
- **Self-Contained All-Integers $K_{5,b}$ (Tier B `verify_k5b_*` + Tier A `K5bAllIntegers.lean` 27-theorem core):**
  - Disproves **ALL integers $b \ge 73{,}465$** (`14/14 = 100%`, both $K_{5,b}$ and $K_{5,b}/e$, zero SNF citation, zero SSSZ citation, zero Stirling).

#### 4. $\mathrm{Bowtie}$ ($m=6$) Frontier Stability & 1-Vertex Rigidity (`BowtieStability`, `BowtieWave3`, `BowtieOneVertexRigidity`)
- **Tier A (zero-exception pure-kernel Lean 4):**
  - `BowtieStability.lean`: $\rho(W_{\mathrm{cut}}(3,3)) \ge \frac{19}{28819} > \frac{3}{5000}$ for all $t \ge 1$ (+ `fc_*`).
  - `BowtieWave3.lean`: **$\rho(W_{\mathrm{cut}}(3,3)) \ge \frac{3}{20} = 0.15$** for all $t \ge 1$ (**250× stronger**) and **`W_cut(3,3) ∧ M = 0` infeasible** ($t \ge 377, n \ge 2{,}263$, + `fc_*`).
  - `BowtieOneVertexRigidity.lean` (Wave 15 & Wave 19, `9 → 13` audited, `1,013` lines): eliminates `3/13` maximal complement-free 10-triple palette classes (`86/1,024` families: `F11`, `F08`, `F06`) unconditionally and **`6/13` classes (`332/1,024` families: adds `F00`, `F07`, `F12` via 3-line Mantel)** under `M = 0` for all $t \ge 1$ (`no_vertex_in_6_killed_classes_of_M0`), and in **Wave 19** Section 7 proves `W_cut(3,3)` 1-vertex **`6/9 → 3/9` rigidity** (`wcut_sum_triCount_pair_eq`, `wcut_card_pos_inOut_ge_3` unconditional; `wcut_M0_sum_O_color_ge`, `wcut_M0_card_pos_inOut_ge_6` under `M = 0`, all $t \ge 1$).
- **Tier B (`verify_bowtie_wave3_exact.py`, 4-block `v1/mono/bi/rain`; `verify_bowtie_1v_6classes_exact.py`; `verify_bowtie_wcut_3of9_exact.py`):**
  - Unconditional $W_{\mathrm{cut}}(3,3) \ge \frac{14}{25} = 0.56$ (`64` cuts, **933×** stronger than $\frac{3}{5000}$), `W_cut(3,3) ∧ M = 0` infeasible (`13` cuts), `Bowtie-free ∧ M = 0 ∧ K_4-free` infeasible (`47` cuts), and `Bowtie-free ∧ K_4-free ⇒ M ≥ 1/600` (`80` cuts). Stage 2 Wave 19 diagnostics (`probe_bowtie_k2_flag6.cpp`, `probe_bowtie_k2_flag6_psd.py`, non-Tier-B): `GPLT` (2/3-level) stays feasible on `M=0`, Cayley/`17/18` support-graphons `UNSAT`, `c=0` Gilbert proves `TRUE Flag6 ∩ Flag5-PSD` feasible (`K4_5 ≈ 0.124, W33 ≈ 0.772`), and first `K_2`-rooted `Flag6-PSD` (`S_2 × S_5` 14 blocks, `W_6` Schur `5.67e-16`) pushes `W33 = 0.7702` with `min6` rebound `-7.47e-04` at `128` cuts.

#### 5. Finite-Threshold Extensions (`K4Ge9`, `K5MinusP4Ge8`, `BookB3Ge8`), Tier A Universal Laws (`UniversalLawsTierA`) & Zero-Density Barriers (`ZeroDensityBarriers`)
- **Waves 11–12b (Tier A, + `fc_*`):** $K_4$ for all $m \ge 9$ (`t₀ = 1` for $m \ge 10$, `t₀ = 487` for $m = 9$); $K_5 - (P_3 \sqcup K_2)$ for all $m \ge 8$ (`t₀ = 1` for $m \ge 9$, `t₀ = 22` for $m = 8$); Book $B_3 = K_2 + \overline{K_3}$ for all $m \ge 8$ (`83` RGS-sharded files, `t₀ = 1` for $m \ge 9$, `t₀ = 406,319` for $m = 8$).
- **Wave 14 (`UniversalLawsTierA.lean`, `17` audited + `TreeQuotientLaw.lean` `+2`):** Stirling-free pure-kernel proofs of $m_0(H) \ge \frac{1}{20}\bar{d}(H)e(H)/\ln(2v)$, $m_0(K_k) = \Omega(k^3/\ln k)$, $m_0(K_{a,a}) = \Omega(a^3/\ln a)$, gap-free $e \ge 4v\ln v$ ($v \ge 100$), $\rho = 1/4$ ($v \ge 135$), $\rho = 1/10$ ($v \ge 380$), and the full labeled, `FormalConjectures`, and unlabeled Asymptotic Zero-One Laws (`tendsto_surviving_*_fraction_zero`).
- **Wave 16 (`ZeroDensityBarriers.lean`, `12` audited + `verify_latin_z2d_zero_density_exact.py`):** Exact 2-core spectrum equivalence (`hasBalancedRainbowProperty_iff_of_same_core`), finite failure spectrum (`hasBalancedRainbowPropertyAt_of_degeneracy_27275`), exact balanced `latinZ2dColoring` on $K_{2^d(2^d k)+1}$, and `Latin(Z_2^d)` zero-density barriers ruling out positive-density Flag Algebra proofs for $W_4$, $K_5 - P_3$, $K_{3,3} - e$, and $\Theta(2,2,4)$.
- **Wave 17 (`PolygonAbelianBarriers.lean`, `17` audited + `verify_polygon_abelian_barriers_exact.py`):** Zero-repair-edge odd-abelian `polygonBlowupColoring` on $K_{p^d s + 1}$ ($\forall$ odd prime $p, d \ge 1, s \ge 1$), infinite planar/treewidth-2 exact 0-copy disproof family `K_{2,(3^d-1)/2}+e` ($\forall d \ge 2, \forall s \ge 1$, incl. `K_{2,4}+e` at $m = 9$; + `fc_*`), second planar/2-degenerate $m = 9$ exact 0-copy disproof `G_{9,b}` ($\forall s \ge 1$; + `fc_*`), and odd-prime-power zero-density barriers incl. Book `B_4`.
- **Wave 18 (`K2rSharp3rMinus2.lean`, `8` audited + `Erdos811.no_lex_base_K24_m8` + `verify_k2r_3r_minus_2_exact.py`):** Sharp universal $K_{2,r}$ at $m = 3r - 2$ ($\forall r \ge 2, \forall t \ge 3$, + `fc_*`), lowering $m_0(K_{2,4})$ from `11` to `10` (+ `fc_*`), infinite exact $t = 2$ sharpness via `AG(d,3) = 𝔽_3^d / {±1}` ($r = (3^{d-1}+1)/2, m = 3r-2$), 2-core extension, and $K_{2,4}/e \cong B_3$ corollary (`hasRainbow_K24_contract_of_B3`, `no_lex_base_K24_m8`). Stage 2 diagnostics: `K_{2,4}` ($m=8$) full 12-block `Flag5 + TB(8v, ν ≤ 3) + H3_dir + Putinar SOS3` remains feasible (`M ∈ [0, 0.100940]`), and `K_{2,9}..K_{2,4}` Cayley SA returns `0` hits (`best_viol ≥ 28`).

---

### Contemporaneous Late-December 2026 Comparison (Zero Overlap)

| Project / Entry | Date & Status | Scope | Positioning vs. `v2.5.0` |
|---|---|---|---|
| `PALOMAR-2026-12-19-000293` | Dec 19, 2026 (Lean 4) | Clemen–Wagner $K_4$ disproof on $K_{13^k}$ | Single graph $K_4$; we bridge `51` direct `fc_*`/`not_fc*` theorems + `iff_fc` + `tendsto_fc_*` to `FormalConjectures` |
| `coleski/erdos811-class-a` | Sept 13, 2026 | Class A reduction for $2K_3$ | Separate from our Class A No-Go Meta-Theorem & `Bowtie` stability/rigidity |
| `Javilop/erdos-811-balanced-rainbow` | Dec 24, 2026 (`PARTIAL`) | Multipartite stars, $v(\log v + 3\log\log v + C)$ via Speyer, $K_{3,3,3}/K_{4,4,4}/K_{5,5,5}$, $K_{5,b}$ ($b \ge 2{,}300$) prose | Our Lean 4.33.1 pure-kernel proofs cover **odd $K_{5,b}$ ($b \ge 43$, $53\times$ smaller)**, **all-integers $K_{5,b}$ ($b \ge 73{,}465$ Tier B)**, **zero-citation Tree-Quotient & full Zero-One Law**, **Dirac boundary $v \ge 35$**, and **Abel $O(de)$** |
| `Javilop/erdos-811-bicliques` (+ 2 suppl.) | Dec 24–27, 2026 (`PARTIAL`, `nqjvyt`) | Builds on our `ded387a` papers; Lean $K_{2,2,2}$ disproof, excludes all $K_{a,b}$ except $K_{2,4}, K_{3,4}$ (`REVIEW-nqjvyt.md` Dec 27) | Complementary finite/asymptotic biclique & octahedron classification; credits our papers |
| `palmentropyc/erdos-811` & `palmentropyc/erdos-811-b` | Dec 27–28, 2026 (**`VERIFIED`**, `k8bzij`, `6ft9bi`) | Cites our Paper II Long-Ear bound ($m \ge 2e(C)-2$); $r \ge 1, m \ge 2000(3r-2)^5$ + 3 spare edges, and $O(m/\log m)$-cycle long-ear 2-cores | Complementary large-$m$ constant-spare positive results; credits our Paper II |
| `Javilop/erdos-811-rainbow-packings` | Dec 24–25, 2026 (**`VERIFIED`**, `zchxfg`) | Cites our Paper II Open Problem 4 & `LinearDegeneracy.lean` (`95493cf`); $m_0(rK_3) \le 3r+36$, $m_0(rK_{2,q}) \le (2r+35)q$ | Independent follow-up built on our `v2.5-dev` weighted reduction; our Tier A `hasRainbow_rK3_linear` ($m \ge 4r+8$) & airtight cascade remain distinct |
| `ToskElCalcetin/erdos-lean` | Dec 26, 2026 (**`VERIFIED`**, `e4886h`) | Cites Paper I `v1.5.0` (Zenodo `25455766`); pure Lean $m \ge k+3$ for $C_k$, $k \ge 1{,}200$ ($t \ge m^2 k^2$) | Resolves the long-cycle $(1+o(1))k$ question posed in Paper I |
| `friedman-max/math` | Dec 26, 2026 (`PARTIAL`, `h3bawf`) | Cites our `v1.5.0` pure-kernel $K_{2,3}$ ($t \ge 1{,}048$); lowers to $t \ge 6$ (`native_decide` on finite cases) | Sharpens $t_0$ for $K_{2,3}$ ($m=6$) using `Lean.ofReduceBool`; our `K23m6.lean` remains pure-kernel |
| `1337isnot1337/solved-conjectures` | Dec 27–28, 2026 | `#1827` credits our `v1.5.0` $K_{2,3}$ proof; `#1809` (Bowtie, citing `v1.0.0`, `ded387a`, `7415007`) open (`claim-released`) with `FOUR`/`TOTAL`/`SIX`/`GROUPS`/`DISJOINT` | Bowtie ($m=6$) remains globally open; our `BowtieStability`/`BowtieWave3`/`BowtieOneVertexRigidity` provide zero-exception Lean 4 bounds |

---

### Reproducibility

```powershell
# Tier A — Pure-Kernel Lean 4.33.1
cd lean
lake build --wfail
lake env lean AxiomAudit.lean

# Tier B — Zero-Float Exact Suites
python research/v2_5/run_all_verifiers.py
python research/v2_0/run_all_verifiers.py --include-symbolic
python research/v1_5/run_all_verifiers.py
python research/audit_all_certs.py
python research/audit_classA_reduction_certs.py
```

### CI Status Note
- `.github/workflows/verify.yml` shards `lean-c7m10` into 6 parallel/staged jobs (`lean-c7m10-base`, `lean-c7m10-stage2b`, `lean-c7m10-dpll-0..2`, `lean-c7m10-final`) and increases `lean-v2` timeout to `90m` to fix the 120-minute `C7m10` timeout seen on `main` (`ded387a`) and earlier `v2.5-dev` runs. Do not tag `v2.5.0` until the full workflow (`Verify Certificates and Lean 4 Build`) reports `success`.
