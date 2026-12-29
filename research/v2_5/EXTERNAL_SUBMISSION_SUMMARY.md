# External Registration Summary — Erdős Problem #811 (`v2.5.0`)

Prepared from branch `v2.5-dev` (synced through Wave 19 `BowtieOneVertexRigidity` Section 7 & Dec 27–28 external updates). Target platforms: **`erdosproblemaday.com`** and **Palomar Registry (`submit.palomar-registry.org`)**.

---

## Part 1 — `erdosproblemaday.com` Submission Summary

### Metadata
- **Problem:** Erdős Problem #811 (Erdős–Tuza, 1993) — Balanced rainbow subgraphs in balanced $m$-colorings of $K_{mt+1}$
- **Repository:** `https://github.com/6l5uar/erdos-811`
- **Branch / Tag:** `main` / `v2.5.0` (with `v2.5-dev` preserved; GitHub Actions CI `#52338201831` passed `21/21` jobs)
- **Toolchain:** Lean `v4.33.1`, Mathlib `v4.33.1`, Python 3.12 stdlib (`int`/`fractions.Fraction`, zero floats)
- **Companion Paper III:** `paper/erdos811_universal_laws_and_barriers.pdf` ([`.tex`](../../paper/erdos811_universal_laws_and_barriers.tex), 34 pages, 0 errors / 0 warnings / 0 overfull hboxes; audit ledger in `paper/VERIFY_BY_AI.md`)
- **Verification Guarantees:**
  - `lake build --wfail`: **0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 0 custom axioms**
  - `lean/AxiomAudit.lean`: **474/474** audited theorems (`114` Paper I + `87` Paper II + `273` `v2.5`), strictly within `[propext, Classical.choice, Quot.sound]`
  - `research/v2_5/run_all_verifiers.py`: **23/23** pure-stdlib zero-float exact verifiers passing
  - Verbatim compatibility with Google DeepMind `FormalConjectures` `ErdosProblems/811.lean` (`hasBalancedRainbowProperty_iff_fc`, `tendsto_fc_surviving_labeled_fraction_zero`, + **51** direct `fc_*` / `not_fc*` theorems)

### Copy-Ready Summary (Orthogonal to Contemporaneous Dec 2026 Entries)
> **Independent, pure-kernel Lean 4.33.1 structural theory & exact bounds for Erdős Problem #811 (`v2.5.0`, Companion Paper III: `paper/erdos811_universal_laws_and_barriers.pdf`, 34 pp., 474 audited theorems across 652 files / 161,637 lines, 0 `sorry`, 0 `native_decide`, standard axioms only).**
>
> Strictly complementary to contemporaneous entries (`PALOMAR-2026-12-19-000293` for $K_4$, `coleski/erdos811-class-a` for $2K_3$, `Javilop/erdos-811-balanced-rainbow` [`PARTIAL`], `Javilop/erdos-811-bicliques` [`PARTIAL`, `nqjvyt`, building on our `ded387a` papers], `palmentropyc/erdos-811` & `palmentropyc/erdos-811-b` [`VERIFIED`, `k8bzij`/`6ft9bi`, citing our Paper II Long-Ear bound], `Javilop/erdos-811-rainbow-packings` [`VERIFIED`, `zchxfg`, citing our Paper II Open Problem 4 and `LinearDegeneracy.lean`], `ToskElCalcetin/erdos-lean` [`VERIFIED`, `e4886h`, resolving our Paper I long-cycle $(1+o(1))k$ question], `friedman-max/math` [`PARTIAL`, `h3bawf`, $K_{2,3}$ $t \ge 6$ via `native_decide`], and `1337isnot1337/solved-conjectures` [`#1827` crediting our `v1.5.0` $K_{2,3}$ proof; `#1809` Bowtie partial notes]), `v2.5.0` establishes:
>
> - **Tier A — $\Delta$-free linear degeneracy $O(de)$ (`AbelPotential.lean`, `LinearDegeneracy.lean`):** discrete Abel-summation non-uniform potential (`AbelPotential.lean`, all $t \ge 1$ for $k \le e$) gives $m \ge 2.7275\,de$ (general $d \ge 2$), $3.8052\,e$ ($d=2$), $6.4650\,e$ ($d=3$), $9.1852\,e$ ($d=4$), and $11.9085\,e$ (planar $d \le 5$); `LinearDegeneracy.lean` gives uniform $O(de)$ and cliques $m \ge \lceil \frac{3}{2} k^3 \rceil$ for $t \ge 2(m - A)(k - 2) + 1$.
> - **Tier A — Universal Tree-Quotient amplification, slack lower bound & full Zero-One Law (`TreeQuotientUniversal.lean`, `TreeQuotientLaw.lean`, `UniversalLawsTierA.lean`):** with zero 2-percolation, zero minimum-degree, zero Stirling, and zero external citations, proves $e \ge \lceil v^2/4 \rceil$ ($v \ge 57$), $\rho = 1/2$ ($v \ge 58$), majority edges ($v \ge 59$), $e \ge 4v\ln v$ ($v \ge 100$), $\rho = 1/4$ ($v \ge 135$), $\rho = 1/10$ ($v \ge 380$), $m_0(H) \ge \frac{1}{20}\bar{d}(H)e(H)/\ln(2v)$ (yielding $\Omega(k^3/\ln k)$ and $\Omega(a^3/\ln a)$), and **full labeled, `FormalConjectures`, and unlabeled Asymptotic Zero-One Laws**.
> - **Tier A — Finite-threshold extensions (`K4Ge9.lean`, `K5MinusP4Ge8.lean`, `BookB3Ge8.lean`):** $K_4$ for all $m \ge 9$ ($t_0 = 1$ for $m \ge 10$, $t_0 = 487$ for $m = 9$); $K_5-(P_3\sqcup K_2)$ for all $m \ge 8$ ($t_0 = 1$ for $m \ge 9$, $t_0 = 22$ for $m = 8$); Book $B_3 = K_2+\overline{K_3}$ for all $m \ge 8$ (83 RGS-sharded files, $t_0 = 1$ for $m \ge 9$, $t_0 = 406{,}319$ for $m = 8$).
> - **Tier A — Complete Dirac boundary closure (`TreeQuotientUniversal.lean`, `CantelliCyclicWave78.lean`):** disproves all prisms $K_a \square K_2$ ($a \ge 15, v \ge 30$) and **every graph with $\delta(H) \ge v/2$ and $v \ge 35$** (down from $v \ge 106$ in `v2.0`).
> - **Tier A — Projective bipartite families & zero-SNF odd $K_{5,b}$ (`ProjectiveBipartite.lean`, `PolygonWave8.lean`, `PolygonExtensions.lean`, `PolygonWave6b.lean`, `CantelliWave78.lean`):** coordinate-free $\mathbb{F}_q^D/H$ family $K_{2,q+1}$ ($q \equiv 1 \pmod 4$; `50` zero-slack $K_{2,b}$ for $b \le 200$), $\mathbb{F}_2^d$ $K_{3,2^{d-2}+1}$ ($m_0 \ge 4b-4$), Füredi $K_{a,b}$ reduction, odd $K_{5,b}$ ($b \ge 43$, $53\times$ smaller than `Javilop`'s `PARTIAL` prose $b \ge 2{,}300$), odd $K_{7,b}$ ($b \ge 23$ Tier A / $b \ge 21$ Tier B), $K_{9,b}$ ($b \ge 15$), $K_{11,b}$ ($b \ge 11$), $K_{10}$ ($N=136$), and 12 complete tripartite disproofs (`K_{4,7,7}`..`K_{5,6,8}`).
> - **Tier A — $\mathrm{Bowtie}$ ($m=6$) quantitative stability & 1-vertex rigidity (`BowtieStability.lean`, `BowtieWave3.lean`, `BowtieOneVertexRigidity.lean`):** zero-exception ($t \ge 1$) $\rho(W_{\mathrm{cut}}(3,3)) \ge 3/20 = 0.15$, `W_cut(3,3) ∧ M = 0` infeasibility ($t \ge 377$), 1-vertex palette-class eliminations (`3/13` = `86/1,024` unconditional, `6/13` = `332/1,024` under `M = 0`, all $t \ge 1$), and `W_cut(3,3)` 1-vertex `6/9 → 3/9` rigidity (all $t \ge 1$).
> - **Tier A — End-to-end linear $rK_3$ (`LinearDegeneracy.lean`):** $m \ge 4r + 8, t \ge 9rm + 18r$, plus airtight weighted-3-graph cascade (`CantelliWave78.lean`).
> - **Tier A (prior `v1.5`/`v2.0` foundation preserved):** unrestricted $K_{2,3}$ ($m=6, t_0=1{,}048$), `65/68` settled $e=6$ graphs (all 65 Tier A), 7 complete infinite 2-core families, $C_7(10)$, `K5MinusP4Mono`, $K_{6,6,6}$, $K_{2,6}$, $K_{3,5}$, $K_{4,10}$, $K_{11,11}$, and $\mathbb{F}_2^d$ double projective holes.
> - **Tier B (zero-float `int`/`Fraction` stdlib):** citation-free all-integers $K_{5,b}$ ($b \ge 73{,}465$, 14/14 = 100%, backed by 27-theorem `K5bAllIntegers.lean` core), 4-block Bowtie $W_{\mathrm{cut}}(3,3) \ge 14/25$ & `Bowtie ∧ M=0 ∧ K4-free` infeasible, hardened gap-free log-degree ($4v\ln v$ at $v \ge 100$, $3v\ln v$ at $v \ge 1{,}243$), KL/$G(v,p)$ Chernoff tails, and universal lower bound $c_0 = 1/17$.

---

## Part 2 — Palomar Registry (`submit.palomar-registry.org`) Package Summary

### `FormalConjectures` Equivalence Bridge & Palomar Mapping
- **Bridge module:** `lean/Erdos811/SlackEndToEnd.lean`
- **Core equivalence:** `Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc`
- **Verbatim definitions:** `TopEdgeLabeling (Fin n) (Fin m)`, `FCIsBalanced`, `FCIsRainbow`, `FCHasRainbowProperty` (matching Google DeepMind's `FormalConjectures/ErdosProblems/811.lean`).
- **Palomar submission layout suggestion:** When packaging individual theorems for `submit.palomar-registry.org` (`Challenge.lean`, `Solution.lean`, `formalization.yaml`), set `Challenge.lean` to the `FormalConjectures` definitions + the target `fc_*` (or `not_fc*`) theorem signature, and import/re-export the matching theorem from `Erdos811` in `Solution.lean`.
- **Axiom contract:** Every single theorem listed below is verified by `#print axioms` in `lean/AxiomAudit.lean` (`474` entries) to use ONLY `[propext, Classical.choice, Quot.sound]`.

### Complete Theorem-by-Theorem Table (All 51 Direct `fc_*`/`not_fc*` Bridges + Headline Non-`fc` Theorems)

| # | Theme / Result | Lean Module (`lean/Erdos811/`) | Exact Theorem Declaration (verbatim in `AxiomAudit.lean`) | Tier |
|---:|---|---|---|---|
| — | `FormalConjectures` equivalence bridge | `SlackEndToEnd.lean` | `Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc` | A |
| 1 | $K_{2,r}$ zero-exception ($m \ge 3r-1, t \ge 1$) | `SlackEndToEnd.lean` | `Erdos811.EndToEnd.fc_hasRainbow_K2r_zero_exc` | A |
| 2 | Book $B_r$ zero-exception ($m \ge 3r, t \ge 1$) | `SlackEndToEnd.lean` | `Erdos811.EndToEnd.fc_hasRainbow_Book_Br_zero_exc` | A |
| 3 | Finite-`Finset` asymmetric LLL ($m \ge e(4\Delta-2)e$) | `SlackEndToEnd.lean` | `Erdos811.EndToEnd.fc_hasRainbow_of_lll` | A |
| 4 | Disproof of $K_{6,6,6}$ ($N=649, r=3$) | `CollisionNegative.lean` | `Erdos811.CollisionNegative.not_fcHasRainbowProperty_K666` | A |
| 5 | Uniform $\Delta$-free $d$-deg ($m \ge 3.733de$) | `LinearDegeneracy.lean` | `Erdos811.LinearDegeneracy.fc_hasRainbow_of_degeneracy_linear_O_de` | A |
| 6 | Uniform planar ($m \ge 16.49e$) | `LinearDegeneracy.lean` | `Erdos811.LinearDegeneracy.fc_hasRainbow_planar_1649` | A |
| 7 | Cliques $K_k$ ($m \ge \lceil \frac{3}{2}k^3 \rceil$) | `LinearDegeneracy.lean` | `Erdos811.LinearDegeneracy.fc_hasRainbow_clique_3_2_k3` | A |
| 8 | End-to-end linear $rK_3$ ($m \ge 4r+8$) | `LinearDegeneracy.lean` | `Erdos811.LinearDegeneracy.fc_hasRainbow_rK3_linear` | A |
| 9 | Disproof of $K_{4,7,7}$ ($N=316$) | `PolygonExtensions.lean` | `Erdos811.PolygonExtensions.fc_not_hasBalancedRainbowProperty_K4_7_7` | A |
| 10 | Disproof of $K_{5,6,7}$ ($N=322$) | `PolygonExtensions.lean` | `Erdos811.PolygonExtensions.fc_not_hasBalancedRainbowProperty_K5_6_7` | A |
| 11 | Disproof of odd $K_{7,b}$ ($b \ge 23$) | `PolygonExtensions.lean` | `Erdos811.PolygonExtensions.fc_not_hasBalancedRainbowProperty_K7b_odd` | A |
| 12 | Disproof of odd $K_{9,b}$ ($b \ge 15$) | `PolygonExtensions.lean` | `Erdos811.PolygonExtensions.fc_not_hasBalancedRainbowProperty_K9b_odd` | A |
| 13 | Disproof of odd $K_{11,b}$ ($b \ge 11$) | `PolygonExtensions.lean` | `Erdos811.PolygonExtensions.fc_not_hasBalancedRainbowProperty_K11b_odd` | A |
| 14 | Bowtie ($m=6$) no-$W_{33}$ ($t \ge 1$) | `BowtieStability.lean` | `Erdos811.BowtieStability.fc_hasRainbow_Bowtie_of_no_W33` | A |
| 15 | Bowtie ($m=6$) $W_{\mathrm{cut}}(3,3) \ge 3/20$ ($t \ge 1$) | `BowtieWave3.lean` | `Erdos811.BowtieWave3.fc_bowtie_w33_ge_3_20` | A |
| 16 | Bowtie ($m=6$) $W_{33} \wedge M=0$ infeas ($t \ge 377$) | `BowtieWave3.lean` | `Erdos811.BowtieWave3.fc_hasRainbow_Bowtie_of_W33_M0` | A |
| 17 | Arbitrarily large $K_{a,b}$-free base | `ProjectiveBipartite.lean` | `Erdos811.ProjectiveBipartite.fc_exists_arbitrarily_large_no_Kab` | A |
| 18 | Infinite family $K_{2,q+1}$ ($q \equiv 1 \pmod 4$) | `ProjectiveBipartite.lean` | `Erdos811.ProjectiveBipartite.fc_not_hasBalancedRainbowProperty_K2_q_add_1` | A |
| 19 | Odd $K_{5,b}$ ($b \ge 59$, zero SNF) | `PolygonCC.lean` | `Erdos811.PolygonCC.fc_not_hasBalancedRainbowProperty_K5b_odd_ge_59` | A |
| 20 | Disproof of $K_{5,5,9}$ ($M=345$) | `PolygonWave6b.lean` | `Erdos811.PolygonWave6b.fc_not_hasBalancedRainbowProperty_K5_5_9` | A |
| 21 | Disproof of $K_{5,7,7}$ ($M=357$) | `PolygonWave6b.lean` | `Erdos811.PolygonWave6b.fc_not_hasBalancedRainbowProperty_K5_7_7` | A |
| 22 | Disproof of $K_{4,7,9}$ ($M=381$) | `PolygonWave6b.lean` | `Erdos811.PolygonWave6b.fc_not_hasBalancedRainbowProperty_K4_7_9` | A |
| 23 | Disproof of $K_{5,5,7}$ | `CantelliWave78.lean` | `Erdos811.CantelliWave78.fc_not_hasBalancedRainbowProperty_K5_5_7` | A |
| 24 | Disproof of $K_{3,6,9}$ | `CantelliWave78.lean` | `Erdos811.CantelliWave78.fc_not_hasBalancedRainbowProperty_K3_6_9` | A |
| 25 | Disproof of $K_{4,5,9}$ | `CantelliWave78.lean` | `Erdos811.CantelliWave78.fc_not_hasBalancedRainbowProperty_K4_5_9` | A |
| 26 | Disproof of $K_{5,5,8}$ | `CantelliWave78.lean` | `Erdos811.CantelliWave78.fc_not_hasBalancedRainbowProperty_K5_5_8` | A |
| 27 | Disproof of $K_{3,7,9}$ | `CantelliWave78.lean` | `Erdos811.CantelliWave78.fc_not_hasBalancedRainbowProperty_K3_7_9` | A |
| 28 | Disproof of even-$m$ $K_{5,6,8}$ ($N=709$) | `CantelliCyclicWave78.lean` | `Erdos811.CantelliCyclicWave78.fc_not_hasBalancedRainbowProperty_K5_6_8` | A |
| 29 | Disproof of even-$m$ $K_{4,7,8}$ ($N=697$) | `CantelliCyclicWave78.lean` | `Erdos811.CantelliCyclicWave78.fc_not_hasBalancedRainbowProperty_K4_7_8` | A |
| 30 | Dirac boundary $\delta \ge v/2, v \ge 104$ | `CantelliCyclicWave78.lean` | `Erdos811.CantelliCyclicWave78.fc_not_hasBalancedRainbowProperty_dirac_boundary_ge_104` | A |
| 31 | Non-prism Dirac boundary $v \ge 35$ | `CantelliCyclicWave78.lean` | `Erdos811.CantelliCyclicWave78.fc_not_hasBalancedRainbowProperty_dirac_boundary_nonprism_ge_35` | A |
| 32 | Odd $K_{5,b}$ ($b \ge 43$, zero SNF) | `PolygonWave8.lean` | `Erdos811.PolygonWave8.fc_not_hasBalancedRainbowProperty_K5b_odd_ge_43` | A |
| 33 | Abel general $d$-deg ($m \ge 2.7275de$) | `AbelPotential.lean` | `Erdos811.AbelPotential.fc_hasRainbow_abel_general_27275` | A |
| 34 | Abel $2$-deg ($m \ge 3.8052e$) | `AbelPotential.lean` | `Erdos811.AbelPotential.fc_hasRainbow_abel_2deg_38052` | A |
| 35 | Abel planar $d \le 5$ ($m \ge 11.9085e$) | `AbelPotential.lean` | `Erdos811.AbelPotential.fc_hasRainbow_abel_planar_119085` | A |
| 36 | Combined tree-quotient prisms $a \ge 15$ ($v \ge 30$) | `TreeQuotientUniversal.lean` | `Erdos811.TreeQuotientUniversal.fc_not_hasBalancedRainbowProperty_prism_ge_15` | A |
| 37 | Unconditional Dirac boundary $v \ge 35$ | `TreeQuotientUniversal.lean` | `Erdos811.TreeQuotientUniversal.fc_not_hasBalancedRainbowProperty_dirac_boundary_ge_35` | A |
| 38 | Universal Tree-Quotient $e \ge \lceil v^2/4 \rceil$ ($v \ge 57$) | `TreeQuotientLaw.lean` | `Erdos811.TreeQuotientLaw.fc_not_hasBalancedRainbowProperty_of_edges_ge_v_sq_div_4` | A |
| 39 | Universal Tree-Quotient $\rho = 1/2$ ($v \ge 58$) | `TreeQuotientLaw.lean` | `Erdos811.TreeQuotientLaw.fc_not_hasBalancedRainbowProperty_of_density_half` | A |
| 40 | Universal Tree-Quotient majority edges ($v \ge 59$) | `TreeQuotientLaw.lean` | `Erdos811.TreeQuotientLaw.fc_not_hasBalancedRainbowProperty_of_majority_edges_ge_59` | A |
| 41 | $K_4$ for all $m \ge 9$ | `K4Ge9.lean` | `Erdos811.K4Ge9.fc_hasRainbow_K4_ge9` | A |
| 42 | $K_5-(P_3\sqcup K_2)$ for all $m \ge 8$ | `K5MinusP4Ge8.lean` | `Erdos811.K5MinusP4Ge8.fc_hasRainbow_K5MinusP4_ge8` | A |
| 43 | Book $B_3 = K_2 + \overline{K_3}$ for all $m \ge 8$ | `BookB3Ge8.lean` | `Erdos811.BookB3Ge8.fc_hasRainbow_B3_ge8` | A |
| 44 | Gap-free log-degree $e \ge 4v\ln v$ ($v \ge 100$) | `UniversalLawsTierA.lean` | `Erdos811.UniversalLawsTierA.fc_not_hasBalancedRainbowProperty_of_log_degree_4` | A |
| 45 | Sparse density $\rho = 1/4$ ($v \ge 135$) | `UniversalLawsTierA.lean` | `Erdos811.UniversalLawsTierA.fc_not_hasBalancedRainbowProperty_of_density_quarter` | A |
| 46 | Sparse density $\rho = 1/10$ ($v \ge 380$) | `UniversalLawsTierA.lean` | `Erdos811.UniversalLawsTierA.fc_not_hasBalancedRainbowProperty_of_density_tenth` | A |
| 47 | Infinite planar family $K_{2,(3^d-1)/2}+e$ ($\forall d \ge 2$) | `PolygonAbelianBarriers.lean` | `Erdos811.PolygonAbelianBarriers.fc_not_hasBalancedRainbowProperty_K2bPlusE_F3d` | A |
| 48 | Planar $m = 9$ disproof $K_{2,4}+e$ | `PolygonAbelianBarriers.lean` | `Erdos811.PolygonAbelianBarriers.fc_not_hasBalancedRainbowProperty_K24_plus_e` | A |
| 49 | Planar $m = 9$ disproof $G_{9,b}$ | `PolygonAbelianBarriers.lean` | `Erdos811.PolygonAbelianBarriers.fc_not_hasBalancedRainbowProperty_G9b` | A |
| 50 | Sharp $K_{2,r}$ ($r \ge 2, m \ge 3r-2, t \ge 3$) | `K2rSharp3rMinus2.lean` | `Erdos811.K2rSharp3rMinus2.fc_hasRainbow_K2r_ge_3r_minus_2` | A |
| 51 | Concrete $K_{2,4}$ ($m \ge 10, t \ge 3$) | `K2rSharp3rMinus2.lean` | `Erdos811.K2rSharp3rMinus2.fc_hasRainbow_K24_ge10` | A |
| — | `FormalConjectures` labeled Zero-One Law | `UniversalLawsTierA.lean` | `Erdos811.UniversalLawsTierA.tendsto_fc_surviving_labeled_fraction_zero` | A |

#### Selected Headline Non-`fc` Tier A Theorems (convertible via `hasBalancedRainbowProperty_iff_fc` where applicable)

| Result | Lean Module (`lean/Erdos811/`) | Exact Theorem Declaration (verbatim in `AxiomAudit.lean`) |
|---|---|---|
| $>50\%$ labeled graphs fail for all $v \ge 59$ | `TreeQuotientLaw.lean` | `Erdos811.TreeQuotientLaw.card_failed_labeled_graphs_gt_half` |
| Labeled Asymptotic Zero-One Law | `UniversalLawsTierA.lean` | `Erdos811.UniversalLawsTierA.tendsto_surviving_labeled_fraction_zero` |
| Unlabeled Asymptotic Zero-One Law | `UniversalLawsTierA.lean` | `Erdos811.UniversalLawsTierA.tendsto_surviving_unlabeled_fraction_zero` |
| Universal slack LB ($10mv\ln(2v) \le e^2$) | `UniversalLawsTierA.lean` | `Erdos811.UniversalLawsTierA.not_hasBalancedRainbowPropertyAt_universal_slack_lb` |
| Bowtie ($m=6$) 6/13 palette classes (`M=0`, all $t \ge 1$) | `BowtieOneVertexRigidity.lean` | `Erdos811.BowtieOneVertexRigidity.no_vertex_in_6_killed_classes_of_M0` |
| Bowtie ($m=6$) `W_cut(3,3)` pair sum $= 3t^2$ (all $t \ge 1$) | `BowtieOneVertexRigidity.lean` | `Erdos811.BowtieOneVertexRigidity.wcut_sum_triCount_pair_eq` |
| Bowtie ($m=6$) `W_cut(3,3)` $\ge 3/9$ pos. triples (all $t \ge 1$) | `BowtieOneVertexRigidity.lean` | `Erdos811.BowtieOneVertexRigidity.wcut_card_pos_inOut_ge_3` |
| Bowtie ($m=6$) `W_cut(3,3)` `M=0` Mantel sum (all $t \ge 1$) | `BowtieOneVertexRigidity.lean` | `Erdos811.BowtieOneVertexRigidity.wcut_M0_sum_O_color_ge` |
| Bowtie ($m=6$) `W_cut(3,3)` `M=0` $\ge 6/9$ pos. triples (all $t \ge 1$) | `BowtieOneVertexRigidity.lean` | `Erdos811.BowtieOneVertexRigidity.wcut_M0_card_pos_inOut_ge_6` |
| Exact 2-core spectrum equivalence | `ZeroDensityBarriers.lean` | `Erdos811.ZeroDensityBarriers.hasBalancedRainbowProperty_iff_of_same_core` |
| `Latin(Z_2^3)` zero-density barrier for $W_4$ | `ZeroDensityBarriers.lean` | `Erdos811.ZeroDensityBarriers.not_hasPositiveRainbowDensity_W4` |
| Odd-prime-power zero-density barrier for Book $B_4$ ($m=9$) | `PolygonAbelianBarriers.lean` | `Erdos811.PolygonAbelianBarriers.not_hasPositiveRainbowDensity_B4` |
| Sharp $K_{2,r}$ at $m = 3r-2, t \ge 3$ | `K2rSharp3rMinus2.lean` | `Erdos811.K2rSharp3rMinus2.hasRainbow_K2r_3r_minus_2` |
| Exact `AG(d,3)` $t = 2$ sharpness for $K_{2,r}$ | `K2rSharp3rMinus2.lean` | `Erdos811.K2rSharp3rMinus2.ag_d3_no_rainbow_K2r_sharp_t2` |
| No `(K_{2,4}, K_{2,4}/e)`-free base at $m = 8, t \ge 406{,}319$ | `Erdos811.lean` | `Erdos811.no_lex_base_K24_m8` |
| Abel $3$-deg ($m \ge 6.4650e$) | `AbelPotential.lean` | `Erdos811.AbelPotential.hasRainbow_abel_3deg_64650` |
| Abel $4$-deg ($m \ge 9.1852e$) | `AbelPotential.lean` | `Erdos811.AbelPotential.hasRainbow_abel_4deg_91852` |
| Odd $K_{5,43}$ (zero SNF) | `PolygonWave8.lean` | `Erdos811.PolygonWave8.not_hasBalancedRainbowProperty_K5_43` |
| $K_{5,b}$ high-degree `r=2,3` core | `K5bAllIntegers.lean` | `Erdos811.K5bAllIntegers.conflictGraph_high_deg_step_r3` |
| $K_{5,b}$ high-degree base check (`r=3`) | `K5bAllIntegers.lean` | `Erdos811.K5bAllIntegers.k5b_high_deg_base_r3_check` |
| $K_{10}$ cyclic/polygon at $N=136$ | `PolygonExtensions.lean` | `Erdos811.PolygonExtensions.not_hasBalancedRainbowProperty_K10_N136` |
| $K_{2,6}$ (planar, treewidth 2, $m=12$) | `DegeneracyTransition.lean` | `Erdos811.DegeneracyTransition.not_hasBalancedRainbowProperty_K2_6` |
| $K_{3,5}$ ($m=15$) | `DegeneracyTransition.lean` | `Erdos811.DegeneracyTransition.not_hasBalancedRainbowProperty_K3_5` |
| $K_{4,10}$ ($m=40$) | `DegeneracyTransition.lean` | `Erdos811.DegeneracyTransition.not_hasBalancedRainbowProperty_K4_10` |
| $K_{11,11}$ ($r=3, N=364$) | `DegeneracyTransition.lean` | `Erdos811.DegeneracyTransition.not_hasBalancedRainbowProperty_K11_11` |
| Unrestricted $K_{2,3}$ ($m \ge 6$) | `K23m6.lean` / `K23Uniform.lean` | `Erdos811.hasRainbow_K23_all` |
| $C_7$ ($m=10, t_0=1{,}266$) | `C7m10.lean` | `Erdos811.hasRainbow_C7_m10` |
| $K_5-(P_3\sqcup K_2)$ mono lower bound | `K5MinusP4Mono.lean` | `Erdos811.k5MinusP4_monoTri_lb` |

---

## Part 3 — Exact One-Shot Reproducibility Commands

### Tier A — Pure-Kernel Lean 4.33.1 Build & 474-Theorem Axiom Audit
```powershell
cd lean
lake build --wfail
lake env lean AxiomAudit.lean
```

### Tier B — Zero-Float Exact Python Verifiers (`v2.5` + `v2.0` + `v1.5` + Base Suite)
```powershell
python research/v2_5/run_all_verifiers.py
python research/v2_0/run_all_verifiers.py --include-symbolic
python research/v1_5/run_all_verifiers.py
python research/audit_all_certs.py
python research/audit_classA_reduction_certs.py
python research/verify_k13_complement_free.py
python research/verify_constructions_and_census.py
python research/verify_review_breakthroughs.py
python research/verify_2k3_bowtie_breakthroughs.py
```
