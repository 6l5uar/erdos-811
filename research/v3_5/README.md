# Erdős Problem #811 — `v3.5-dev` Research & Verification Summary

## 1. Tier A Pure-Kernel Lean 4.33.1 Modules (`+234` audited declarations: `739 → 973`, `146` `FormalConjectures` bridges)

All modules compile under Lean 4.33.1 with `--wfail` (`0` warnings, `0` errors), `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `maxHeartbeats` overrides, and depend solely on `[propext, Classical.choice, Quot.sound]`.

| Wave | Module(s) | Files | Audited Decls | FC Bridges | Headline Results |
|---|---|---:|---:|---:|---|
| Wave 1 | `IteratedAugmentingPacking` | 1 | 12 | 6 | Multi-round augmenting-exchange packing with Depth-`L` Unwinding Lemma; exact slope-1 `r C_k` & degree-2-bipartitizable laws; Turán-minus-1 `r K_k` limit; `r K_4^-` (`5.455r`), `r B_3` (`8.75r`) |
| Wave 2 | `SuperlinearBookPacking` | 1 | 10 | 5 | Parametric `(1 - 1/K)` `K_{2,b}`-deletion book packing engine; universal all-`b` log saving; `r K_4^-` (`16/3`), `r B_3` (`25/3`), `r B_4` (`225/19`) |
| Wave 2 | `AlmostBipartiteSeqEmbed`, `AlmostBipartiteLogDegeneracy` | 2 | 8 | 4 | Almost-bipartite log-saving degeneracy law (`χ ≥ 3` lift) — core degeneracy, `d`-degenerate & `r`-partite `100 e_A ln(d+2) ≤ e`, unconditional `d_A' ≤ ⌊√(2 e_A)⌋` core law |
| Wave 3 | `BowtieW6BarrierAndRigidity` | 1 | 20 | 1 | Balanced `W_6` blowup (`K_{6(2k)+1}`), unified `Bowtie`/`2K_3` `m ∈ {6,7,8}` zero-density barriers + 1-repair-edge existence, 8-bijection `W_6` rigidity & 48 explosive templates, unconditional `M=0`-free `L_1`-stability (`∀ t ≥ 601`, `5000·|defect| ≤ t²`) |
| Wave 3 | `FurediHypergraphMatching` | 1 | 22 | 4 | Citation-free pure linear-algebra (`finrank` kernel + strong induction) proof of Füredi (1981) `r`-uniform fractional matching + Fano `r=3` sharpness, discharging `hfuredi` in `ProjectiveBipartite` for unconditional `∀ t ≥ 1` `K_{a,b}` master theorems (`K_{2,r}` `3r-1`, `K_{3,r}` `7r-4`, `K_{3,3}` `17`, `K_{3,4}` `24`, `K_{4,r}` `13r-7`, `K_{4,4}` `45`, `K_{5,r}` `21r-11`, `K_{5,5}` `94`) |
| Wave 3 | `BowtieM0K4FreeTierA`, `BowtieW33Ge1425TierA`, `BowtieK4FreeM1600TierA` | 54 | 8 | 3 | Pure-kernel Tier A promotion of Bowtie (`m=6`) Wave 3 4-block Flag Algebra PSD certificates: `M=0 ∧ K_4-free` infeasible (`t ≥ 174`), `ρ(W_cut(3,3)) > 14/25 = 0.56` (`t ≥ 5,594`, 3.73× over `BowtieWave3`), `K_4-free ⇒ M(c)/C(n,3) > 1/600` (`t ≥ 17,224`) |
| Wave 4 | `K24m9PolygonRigidity` | 1 | 28 | 3 | `K_{2,4}` (`m=9`) pure combinatorial/algebraic rigidity (0% Flag Algebra, 3,505 lines): `Polygon(F_3^2, s)` exact zero-density barrier (`≤ 2(9s+1)^5`) & apex rainbow `K_{2,4}` (`∀ s ≥ 1`); Link C (`3/3` symmetric `(3,3,3)` `9×9` Latin squares associative/order-3/`F_3^2`-isomorphic); Link D (`F_3^2` single/multi-valued affine rigidity & no `+1` extension `∀ t ≥ 1`); all-`Type-T` refutations (`|E_0| < 3t`, twin-or-zero-mono, single-vertex 4 `F_3^2`-line refutation without `monoCount` restriction); unconditional `M=0`-free `L_1`-stability (`∀ t ≥ 50`, `5000·|defect| ≤ t^2`); `Type-M1` `(5,3,1)` uniqueness & `t=2` non-all-triangles lemma |
| Wave 5 | `MultiEdgeAugmentingPacking` | 1 | 18 | 5 | 2-edge-deletion iterated augmenting-exchange packing engine breaking Wave 1's Turán-minus-1 slope `(k - 2) C(k, 2)` for ALL cliques `r K_k` (`k ≥ 4`) via `K_{2,2,1,…,1}`, pure-`ℕ` König `ν ≤ 1` maximal-matching augmenting exchange, and exact `hom(K_{k-2}, G_W)` cancellation: `r K_4` (`61r ≤ 6m`, `10.167r`), `r K_5` (`127r ≤ 5m`, `25.4r`), `r K_6` (`160r ≤ 3m`, `53.333r`), uniform all-`k ≥ 4` break `(10k - 23) C(k, 2) r ≤ 10m`, and asymptotic Turán-minus-2 limit `((k - 3) + p/q) C(k, 2) r ≤ m` (`k ≥ max 6 (4 q³ + 6)`) |
| Wave 6 | `UniversalMadLowerBound` | 1 | 35 | 5 | Subgraph monotonicity, universal MAD slack lower bound (`10 · m · v(H') · ln(2v(H')) ≤ e(H')²`), Regime I ↔ II dense-core examples (`K_k + P_L`, `K_{a,a} + P_L`, `K_k ⊔ r K_3`), and non-overlapping strict `m_0 < m_0^+` separations via 2-core lifting (6 concrete graphs + `Bowtie + 2 pendants ⊔ s·K_1` for all `s : ℕ`) |
| Wave 6 | `BookSharpRigidityT2Complete` | 1 | 10 | 2 | Complete unconditional closure of `Book B_r` at `m = 3r - 1, t = 2` for ALL `r ≥ 2`, eliminating `r ≡ 1 (mod 10)` (`B_11/S(2,5,65)`, `B_21`, `B_31`, …) via `K_5 = C_5(c_0) ⊔ C_5(a_0)` rigidity, `AG(2,3)` 9-color closure, and `5 ∣ 18` contradiction (`t = 1, 2` closed for all `r ≥ 2`) |
| Wave 6 | `DominoM8LatinStability` | 1 | 4 | 1 | Zero-`decide` pure-algebraic `Z_2^3` non-affine cherry template, unconditional `L_1`-stability around `Latin(Z_2^3)` for `Domino` (`m = 8`, `∀ t ≥ 50`, `5000·|defect| ≤ t^2`), and unified barrier/repair/stability package |
| Wave 7 | `NonUniformSubdivisionsAnd2Regular` | 1 | 59 | 9 | Variable-size doubly-stochastic contraction & disjoint-slice averaging: (A) non-uniform subdivisions `m_0 ≤ E + 2q` (`q ≥ 2, L_i ≥ 12480, 120qE ≤ L_i^2`, unbalanced `Θ` [`+6`], `K_4`-subdiv [`+12`], `K_5`-subdiv [`+20`]); (B) 2-regular `C_{k_0} ⊔ … ⊔ C_{k_{s-1}}` `m_0 ≤ E + 3s` (`2000s^2E^2 ≤ k_i^3`, zero-density vs positive-density window vs `m = 2^d`, spotlight `s = 2` and `d ≥ 16`); (C) universal 2-core pendant-tree lifting for both `HasBalancedRainbowPropertyAt` and `HasPositiveRainbowDensityAt` via `PeelsFrom` + unicyclic `≥ 3` spare edges positive density |

Total `v3.5-dev` additions: **66 `.lean` files / +234 audited declarations (incl. 48 `fc_*` bridges)**.

## 2. Tier B Pure-Stdlib Zero-Float Verifiers (`12/12 PASS`)

Run via `python research/v3_5/run_all_verifiers.py --write-logs`:

1. `verifiers/verify_iterated_augmenting_packing_exact.py` (Wave 1)
2. `verifiers/verify_superlinear_book_packing_exact.py` (Wave 2)
3. `verifiers/verify_almost_bipartite_log_degeneracy_exact.py` (Wave 2)
4. `verifiers/verify_bowtie_w6_barrier_rigidity_exact.py` (Wave 3)
5. `verifiers/verify_furedi_kab_exact.py` (Wave 3)
6. `verifiers/verify_bowtie_wave3_tierA_finite_exact.py` (Wave 3) + `certs/cert_bowtie_wave3_tierA_finite.json` (273,200 bytes; includes exact `K_13` `t=2` cyclic balanced 6-coloring sanity audit over 154,440 tuples via `Z_13 × Z_2` symmetry)
7. `verifiers/verify_k24_m9_polygon_rigidity_exact.py` (Wave 4; `Polygon(F_3^2, s)`, Link C `2,240` perms → `3/3`, Link D `40,320` apex bijections, finite `F_3^2` & `L_1` integer bounds, Tutte–Berge `m=9, ν≤3` 18 tight types)
8. `verifiers/verify_multi_edge_augmenting_packing_exact.py` (Wave 5; 2-edge-deletion global quadratics for `r K_4` [`61r ≤ 6m`], `r K_5` [`127r ≤ 5m`], `r K_6` [`160r ≤ 3m`], uniform all-`k ≥ 4` Turán-minus-1 break, and Turán-minus-2 limit)
9. `verifiers/verify_universal_mad_lower_bound_exact.py` (Wave 6; Regime I ↔ II dense-core examples & 17 `Bowtie`/`2K_3` 2-core separation graphs)
10. `verifiers/verify_book_t2_complete_exact.py` (Wave 6; `12/12` `C_5 ⊔ C_5`, Lemma A overlap-2, `AG(2,3)` 9-color closure, `99/99` `r = 2..100` incl. all `r ≡ 1 (mod 10)`)
11. `verifiers/verify_domino_m8_latin_stability_exact.py` (Wave 6; `2,688/2,688` non-affine `Z_2^3` cherries, `t ∈ [50, 500]` exact `L_1`-stability inequalities, `Latin(Z_2^3, k)` balance for `k = 1..20`)
12. `verifiers/verify_nonuniform_subdivisions_2regular_exact.py` (Wave 7; exact closed-form rational budgets `11168746083/104000000000 < 1/8` [36 Pillar A configs] and `651897983933/3200000000000 < 1/4` [45 Pillar B configs], combinatorial graph/window `d ∈ [16,30]` & peeling checks)

## 3. Stage 2 Frontier Diagnostics (Non-CI, Recorded to Prevent Duplicate Runs)

- **`m = 7` 3 targets (`Flag6 + Flag5-v3-PSD`, normalized 43-block, `|py - cpp| ≤ 6.92e-17`):**
  - `K5_minus_P4`: `ratio = -1.37e-3` (unseparated, `bi` bottleneck, `M ≥ 1/2500` cut inactive).
  - `Core6_222233c` (`Θ(2,2,3)`): `ratio = -1.20e-4` (near-boundary unseparated).
  - `Book_B3`: `ratio = -7.87e-3` (unseparated, `rain` bottleneck).
- **`K_4 (m = 8)` (normalized 45-block + irrep-compressed `6v`-PSD spectral bundle):**
  - 45-block baseline: `ratio = -6.2017e-4` (19.4× improvement over `v3.0` Wave 11).
  - `6v`-PSD spectral bundle (72 cuts, `64/72` active): monotone improvement `-6.2017e-4 → -6.0276e-4 → -5.9139e-4 → -5.8735e-4 → -5.7905e-4` (+6.6%), with `R[0,1,3]` `min_eig` reduced 49%–72%. Full `6v`-PSD matrix SDP deferred to `v4.0`.
- **`K_{2,4} (m = 9)` (`Flag6-LP ∩ Flag5-PSD`, full 46-block exact full-table ABB-SPG over all `11,038,155` `K_{2,4}`-free `K_6` extensions):**
  - Triggered genuine primal ghost next to the uniform random 9-coloring: `b4_60 = 0.297058` (vs uniform `8/27 = 0.296296`), `L1(p5, p5_unif) = 0.031348`, `||Ap|| = 1.731e-4`, `min_ev = -2.111e-5` (block 13, `k=25`), alongside rigorous dual bound `b4_60 <= 0.339447` (`min_ev_Wbest = -8.46e-17`).
  - Because `94.36%` (`14,814,938 / 15,699,669`) of `K_6` extensions are already `K_{2,4}`-free, 6-vertex Flag Algebra cannot separate `K_{2,4}(m=9)` from a perturbed random coloring; future attacks must rely on global combinatorial/algebraic rigidity (Tutte–Berge `(3,3,3)` dichotomy + `Polygon(F_3^2)` uniqueness + `F_3^2` affine rigidity).

## 4. Contemporaneous External Developments & Zero-Overlap Priority Adjustment (2027-01-02)

External landscape audit across `erdosproblemaday.com/problem/811`, GitHub, Zenodo, and arXiv (through `2027-01-02`):

- **`aperezlillo` — `wpnfft` (submitted 2026-12-31, reviewed 2027-01-02 `PARTIAL`, `aperezlillo/erdos-128-orders-20-21@12f64d2`, prose + `check.py`, no Lean):** Directly cites our `v3.0.0` Paper IV (`c06cc90`) open question on `C_{2^d - 2}` at `m = 2^d`. Claims `≥ c n^k` rainbow `C_k` for fixed `m ≥ 5, 3 ≤ k ≤ m - 2`, with unique exception `m = 2^d, k = 2^d - 2` still having `≥ c n^{k-1}` copies (`m_0(C_{2^d - 2}) ≤ 2^d < 2^d + 1 = m_0^+(C_{2^d - 2})`).
- **`aperezlillo` — `rvdash` (2026-12-31 / 2027-01-02 `PARTIAL`, `5bb0c6a`, no Lean):** Part I removes the long-ear condition from Seijo (`6ft9bi`) 3-slack (`m ≥ 65,536, t ≥ 8 m^3`); Part II proves conditional `C_{m-1}` (`m ≥ 5`) positive density under bounded-dimension spectral commutator hypotheses (citing `6l5uar` Paper I).
- **Leandro Narosky — `vxnnz3` (2026-12-29 / 2026-12-31 `PARTIAL`, `leoxs22/erdos-problems@d1baca4`, no Lean, non-constant `t_0`):** Cites our `v2.5.0` `e(G) = 7` census; claims positive density for `C_7`, `Core6_222224`, `K_3 ⊔ C_4` for all fixed `m ≥ 7` (2,840-leaf integer cert tree). If verified, combined with our `v3.0.0` `Domino (m = 7)`, the global `e(G) = 7` open frontier narrows to 5 graphs: `K_4 + pendant`, `K_4 ⊔ K_2`, `K_5 - (P_3 ⊔ K_2)`, `Book B_3`, `Θ(2,2,3)`.
- **`1337isnot1337/solved-conjectures`:** `Bowtie (m = 6)` (`#1809`) remains open (sole unresolved 6-edge graph); `K_{2,4} (m = 8)` (`#3074`) remains open (`#3847`/`#3862`, `fifteen.md` closes only `≤ 15` twin classes within `o(d^2)` edits); `K_{3,4} (m = 12)` (`#3072`) remains open.
- **Other updates:** Javi Lopez `v7aby8` promoted `PARTIAL → VERIFIED` (2026-12-29); `nqjvyt` updated (`ab57f04`, 2027-01-01, `PARTIAL`); Max Friedman `h3bawf` (`K_{2,3}, t ≥ 6`, `PARTIAL`, `native_decide`); `xsyg490423/erdos811-rainbow-leaf-extension` (`35de893`, 2027-01-02, Lean 4.36.0 `C_6` `c n^5` + 18-color 2-leaf extension). `erdosproblems.com/811` unchanged since 12/21; 0 new arXiv #811 preprints.
- **Citations & Zenodo:** `erdosproblemaday.com/problem/811` shows **9/12 explicit** citations (**12/12 total** including primary documents) of `6l5uar/erdos-811`. `v2.5.0` is indexed on Zenodo (`10.5281/zenodo.25735510`), while the `v3.0.0` release (2026-12-31) is pending Zenodo indexing check.

### Zero-Overlap Priority Adjustment (`v3.5-dev` Wave 4+)

- All `v3.5-dev` Waves 1–7 additions (`+234` audited declarations, `739 → 973`) have **0% overlap** with the external developments above.
- **Dropped / Deprioritized:** Do not duplicate `wpnfft`'s prose/Tier-B existence claim for `C_{2^d - 2} (m = 2^d)`. Also note that `PolygonBlowup(F_p^d)` does not block `C_{p^d - 2}` at `m = p^d` (since `{a, -a}` sums to `0` for odd `p`).
- **Direction B (Main Session):** Focus 100% on Paper IV Open Problem #1 — **general `d`-degenerate / `r`-chromatic (`χ ≥ 3`, no sparse-core hypothesis) `O(de / ln(d+2))` log-saving degeneracy law** (with `Book B_r (m = 3r - 1)` and `Domino (m = 8)` as secondary non-overlapping targets).
- **Direction A (Side Session — Tier 1 integrated in Wave 4):** `K24m9PolygonRigidity.lean` (3,505 lines, 28 audited declarations, 0% Flag Algebra) completes Tier 1 (`Polygon(F_3^2)` zero-density barrier, Links C & D, all-`Type-T` refutations, unconditional `L_1`-stability) plus Tier 2/3 structural reinforcement (`non_typeT_mono_eq_pred_K5_K3`, `t2_color_class_not_all_triangles`). Remaining open obstructions recorded for future work:
  - **Tier 2 (`K_{19}`, `t = 2`):** SA stabilizes at `18/171` bad pairs (mirroring `Polygon(F_3^2, 2)`); closing `K_{19}` likely needs symmetry-broken exact SAT/CDCL fixing one color class's 2-regular cycle decomposition.
  - **Tier 3 (general-`t` mixed regime):** In the coexistence of `Type-T` `(3,3,3)` and `monoCount = t - 1` `(5,3,1)`, the vertex-varying `(3,5)` fractional LP (`P[a,b,c] = 1/7`) and uncoupled `(5,3,1)` pairs survive local pair-level constraints; closing it requires 3-vertex coupling of incident `(5,3,1)` pairs.
