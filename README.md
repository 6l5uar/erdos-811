# Erdős Problem #811 — Release `v3.0.0`

**Companion Paper IV:** `paper/erdos811_asymptotic_laws_and_phase_transitions.pdf` (26 pages, `0` errors, `0` warnings, `0` overfull hboxes, `202/202` Lean IDs & `18/18` bibliography entries verified)
**Audit Ledger:** `paper/VERIFY_BY_AI.md`

## Headline Metrics (`v2.5.0` → `v3.0.0`)

| Metric | `v2.5.0` | `v3.0.0` | Delta |
| :--- | ---: | ---: | ---: |
| Pure-kernel Lean 4.33.1 files | 652 | **688** | +36 files (31 logical modules) |
| Total Lean lines (`wc -l`, LF) | 161,637 | **222,330** | +60,693 (incl. 60,311 new module lines) |
| Audited theorems (`AxiomAudit.lean`) | 474 | **739** | **+265** (`[propext, Classical.choice, Quot.sound]` only) |
| Direct `FormalConjectures` bridges | 51 | **98** (+2 struct./limit = 100) | **+47** |
| `v3_0` zero-float pure-stdlib verifiers | — | **22/22 fast + 1/1 heavy (23/23)** | +23 |
| `e(G) = 7` zero-slack census | 169/177 | **170/177** (`163` pos, `7` neg, `7` open) | **+`Domino` (`m = 7`)** |

Zero `sorry`, zero `native_decide`, zero custom `axiom`, and zero warnings under `lake build --wfail`.

## Key Breakthroughs (Waves 1–15)

### Part I — Degeneracy, Exact Matching Laws, and Bipartite Log-Saving
- **Consumption-Subtracted Abel Potentials (Tier A, `ConsumptionSubtractedAbel.lean`):** For all `t ≥ 1` and `k ≤ e` (zero exceptions), lowers general `d ≥ 2` to `1.78de`, `d ≤ 2` to exact `3e` (`2.80e` for `t ≥ 10`), `d ≤ 3` to `4.50e`, `d ≤ 4` to `6.25e`, and planar `d ≤ 5` to exact `8e` (**41.3×** below Paper II's `330e`).
- **Halved Cliques & Cyclomatic Potential (Tier A, `CliqueThreeQuarters.lean`, `CyclomaticDegeneracy.lean`):** Universal `m₀(K_k) ≤ ⌈(3/4)k³⌉` (all `k ≥ 2, t ≥ 1`; `0.71k³` for `k ≥ 100`) and exact cyclomatic identity `B + k = e + r₀` (`2`-degenerate `m₀(H) ≤ 2e + O(√(c(H)e))`, general `d`-degenerate `m₀(H) ≤ de + 2B + O(√(dBe))`).
- **Exact Two-Parameter Matching Laws (Tier A, zero citations, zero Stirling):**
  - Complete bipartite (`ShearerIndep.lean`, `KabMatchingLaw.lean`): `(1/46)·a²b/ln(a+2) ≤ m₀(K_{a,b}) ≤ 22·a²b/ln(a+2)` for all integers `2 ≤ a ≤ b` (Tier B tightens `C_up` to `10`).
  - Cliques (`VerstraeteWilson4Uniform.lean`, `CliqueMatchingLaw.lean`): first pure-kernel Lean 4 formalization of Verstraëte–Wilson 4-uniform hypergraph independence (`α(H) ≥ (1/18)·N·(ln d / d)^(1/3)`), yielding `(1/50)·k³/ln(k+2) ≤ m₀(K_k) ≤ 200,000·k³/ln(k+2)` for all `k ≥ 2, t ≥ 1`.
  - Complete multipartite (`MultipartiteMatchingLaw.lean`): zero-gap `(3,200,000·de)³ ≤ m³·ln(d+2)` for all `r ≥ 2`, all part sizes, all `t ≥ 1`.
- **Zero-Exception General Bipartite Log-Saving Law (Tier A, `BipartiteLogDegeneracy.lean` + 6 modules):** `m₀(H) ≤ 1500·de/ln(d+2)` for all bipartite graphs with no isolated vertices and `Δ(B) ≤ d` (`d ≥ 2`) and all `t ≥ 1` (crossover `d₀ = 2³⁶⁰` via greedy `6de`, iterated locally sparse nibble, finite McDiarmid, and Haxell independent transversals).

### Part II — Cycles, Constant-Slack Subdivisions, and Packing Laws
- **Cycle Spectral Barriers & `m ≥ 2k - 7` Closure:** `CycleSpectralBarriers.lean` proves `C₈(8)` is the unique zero-slack cycle (`k ≥ 5`) escaping the commuting-diagonal barrier (plus exact ratio-`1` families for `k = 4r + 2` at `m ∈ {k+1, k+2}`). Tier B (`verify_ck_2k_minus_7_complete_exact.py`) audits 8 exact PSD certificates including `C₁₅(23)` plus the `k ≥ 16` Möbius tail, closing `m ≥ 2k - 7` for all `k ≥ 8`.
- **Shadow–Janson Cycle Laws (Tier A, `JansonInequality`, `CycleJansonLaw`, `CycleJansonExtensions`):** Non-spectral sufficient condition `m ≥ k + 12·(ln m)³/(ln ln m)²` (`m ≥ 1,000, t ≥ 6ℓm²`), finite `C₆₀₀` (`m = 823`), unicyclic zero-slack, and all 2-regular disjoint cycles.
- **Constant-Slack Cycles & Exact Positive-Density Threshold (Tier A, `ConstantSlackCycles.lean`):** Hypergeometric trace moments prove `m₀(C_k) ≤ k + 3` for all `k ≥ 4,094` (`t ≥ 8k²m`), combining with an elementary cherry-sum positive-density proof for all `m ≥ 3k` and our slack-`+2` barrier to establish exact `m₀⁺(C_{2^d - 2}) = 2^d + 1` across **all** `m ≥ 2^d + 1` for every `d ≥ 12` unconditionally in Tier A.
- **Constant-Slack Subdivisions (Tier A, `ConstantSlackSubdivisions.lean`):** `m₀(H) ≤ qL + 2q` for loopless connected base multigraphs with `L ≥ 120q² + 12,000`; concretely `m₀(Θ_{L,L,L}) ≤ 3L + 6` (`L ≥ 13,080`) and `m₀(subdiv_L(K₄)) ≤ 6L + 12` (`L ≥ 16,320`). *(Exploratory `m = E + 5` does not clear `< 1/8`.)*
- **Universal & 2-for-1 Augmenting Packings (Tier A):** Bipartite slope `1` (`UniversalPackingLaw.lean`), universal `rC_k` (`m ≥ (k+1)r + k³`), `rK₄⁻` (`8r + 100`), `rB₃` (`13r + 200`), and universal `rK_k` slope `(k-2)·C(k,2) + 1` (`rK₄`: `13r + 641`, `rK₅`: `31r + 9,559`, `rK₆`: `61r + 97,590`).

### Part III — Zero-Density Separations, `Domino` (`m = 7`), and Sharp Rigidity
- **Slack `+1/+2`, Odd-Abelian Barriers, Universal `m₀ < m₀⁺` & 1-Repair Witnesses (Tier A):** `SlackOneZeroDensityBarriers` (incl. fan `K₅ - P₄ ≅ K₁ ∨ P₄` at `m = 8`, distinct from `K₅ - (P₃ ⊔ K₂)`; `graph6` `Ehf_` slack `+1`, `Ehew`/`Exf_` zero-slack `e = 9, m = 9`), `SlackTwoZeroDensityBarriers` (**universal `m₀(H) = 8 < 9 ≤ m₀⁺(H)`** for `Bowtie` and `2K₃` across all balanced colorings), `GeneralOddAbelianBarriers`, and `RepairEdgeSeparation` (constructive 1-repair existence-vs-density witnesses on `Latin(ℤ₂^d, k)` for `C_{2^d - 2}` and `Domino` at `m = 8`) prove sharpness of `m ≥ k + 3` and block all non-squarefree odd Books `B_{(m-1)/2}` and `𝔽₇^d` Books.
- **Unconditional `Domino` at `m = 7` (Tier A\*/B, `Flag6V3PsdCore.lean` + `verify_domino_m7_exact.py`):** Conditional Lean core `domino_m7_of_cert_bound` paired with the exact `Flag₆ + Flag₅-v₃-PSD` certificate (`hcert`) over 64 raw G-averaged `bi+rain` SOS terms checking all 6,457,636 `Aut(K₅)`-deduped extensions with 0 violators, sharp `t₀ = 4,664` (`n₀ = 32,649`), advancing `e(G) = 7` to **170/177** and establishing the second strict non-monotonicity of positive rainbow density in `m`.
- **Sharp Rigidity on Open Finite Frontiers (Tier A / B):**
  - `K_{2,4}` (`m = 9`, `K24m9Rigidity` + `SharpRigidityReinforcement`, Tier A/B): `t = 1` resolution, `K₁₀` 9-bad witness (Tier A) & `≤ 8`-bad extremality (Tier B: `verify_k24_m9_rigidity_exact.py`), and zero-exception all-`t ≥ 1` Type-T `(3,3,3)` forcing.
  - `Book B_r` (`BookSharpRigidity` + `SharpRigidityReinforcement`): `m = 3r - 1` at `t = 1` and `t = 2` (`r ≢ 1 mod 10`), universal `K₁({a₀}) ⊔ (r-1)K₃` pair rigidity (`∀ r ≥ 2, t ≥ 1`), and `AG(d,3)` disproofs at `m = 3r - 2`.
  - `Bowtie` (`m = 6`, `SharpRigidityReinforcement`): unconditional `W_cut(3,3)` defect-explosion gap `(9/2)t²` for all `t ≥ 1`.

## Reproducibility

```powershell
cd lean
lake build --wfail
lake env lean AxiomAudit.lean

cd ..
python research/v3_0/run_all_verifiers.py                 # 22/22 fast PASS (~62s)
python research/v3_0/run_all_verifiers.py --include-heavy # + C_9..C_15 exact PSD
```
