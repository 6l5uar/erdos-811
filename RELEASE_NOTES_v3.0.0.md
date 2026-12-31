# Erdős Problem #811 — Release `v3.0.0`

**Companion Paper IV:** [`paper/erdos811_asymptotic_laws_and_phase_transitions.pdf`](paper/erdos811_asymptotic_laws_and_phase_transitions.pdf) (26 pages, `0` errors, `0` warnings, `0` overfull hboxes, `202/202` Lean IDs & `18/18` bibliography entries verified)
**Audit Ledger:** [`paper/VERIFY_BY_AI.md`](paper/VERIFY_BY_AI.md)

## Headline Metrics (`v2.5.0` → `v3.0.0`)

| Metric | `v2.5.0` | `v3.0.0` | Delta |
| :--- | ---: | ---: | ---: |
| Pure-kernel Lean 4.33.1 files | 652 | **688** | +36 files (31 logical modules) |
| Total Lean lines (`wc -l`, LF) | 161,637 | **222,330** | +60,693 (incl. 60,311 new module lines) |
| Audited theorems (`AxiomAudit.lean`) | 474 | **739** | **+265** (`[propext, Classical.choice, Quot.sound]` only) |
| Direct `FormalConjectures` bridges | 51 | **98** (+2 struct./limit = 100) | **+47** |
| `v3_0` zero-float pure-stdlib verifiers | — | **22/22 fast + 1/1 heavy (23/23)** | +23 |
| `e(G) = 7` zero-slack census | 169/177 | **170/177** (`163` pos, `7` neg, `7` open) | **+`Domino` (`m=7`)** |

Zero `sorry`, zero `native_decide`, zero custom `axiom`, and zero warnings under `lake build --wfail`.

## Key Breakthroughs (Waves 1–15)

### Part I — Degeneracy, Exact Matching Laws, and Bipartite Log-Saving
- **Consumption-Subtracted Abel Potentials (Tier A, `ConsumptionSubtractedAbel.lean`):** For all $t \ge 1$ and $k \le e$ (zero exceptions), lowers general $d \ge 2$ to $1.78de$, $d \le 2$ to exact $3e$ ($2.80e$ for $t \ge 10$), $d \le 3$ to $4.50e$, $d \le 4$ to $6.25e$, and planar $d \le 5$ to exact $8e$ (**41.3x** below Paper II's $330e$).
- **Halved Cliques & Cyclomatic Potential (Tier A, `CliqueThreeQuarters.lean`, `CyclomaticDegeneracy.lean`):** Universal $m_0(K_k) \le \lceil \frac{3}{4}k^3 \rceil$ (all $k \ge 2, t \ge 1$; $0.71k^3$ for $k \ge 100$) and exact cyclomatic identity $B + k = e + r_0$ ($2$-degenerate $m_0(H) \le 2e + O(\sqrt{c(H)e})$, general $d$-degenerate $m_0(H) \le de + 2B + O(\sqrt{dBe})$).
- **Exact Two-Parameter Matching Laws (Tier A, zero citations, zero Stirling):**
  - Complete bipartite (`ShearerIndep.lean`, `KabMatchingLaw.lean`): $\frac{1}{46} a^2 b / \ln(a+2) \le m_0(K_{a,b}) \le 22 a^2 b / \ln(a+2)$ for all integers $2 \le a \le b$ (Tier B tightens $C_{\mathrm{up}}$ to $10$).
  - Cliques (`VerstraeteWilson4Uniform.lean`, `CliqueMatchingLaw.lean`): first pure-kernel Lean 4 formalization of Verstraëte–Wilson 4-uniform hypergraph independence ($\alpha(\mathcal{H}) \ge \frac{1}{18} N (\ln d / d)^{1/3}$), yielding $\frac{1}{50} k^3 / \ln(k+2) \le m_0(K_k) \le 200{,}000 k^3 / \ln(k+2)$ for all $k \ge 2, t \ge 1$.
  - Complete multipartite (`MultipartiteMatchingLaw.lean`): zero-gap $(3{,}200{,}000\,de)^3 \le m^3 \ln(d+2)$ for all $r \ge 2$, all part sizes, all $t \ge 1$.
- **Zero-Exception General Bipartite Log-Saving Law (Tier A, `BipartiteLogDegeneracy.lean` + 6 modules):** $m_0(H) \le 1500\,de / \ln(d+2)$ for all bipartite graphs with no isolated vertices and $\Delta(B) \le d$ ($d \ge 2$) and all $t \ge 1$ (crossover $d_0 = 2^{360}$ via greedy $6de$, iterated locally sparse nibble, finite McDiarmid, and Haxell independent transversals).

### Part II — Cycles, Constant-Slack Subdivisions, and Packing Laws
- **Cycle Spectral Barriers & $m \ge 2k - 7$ Closure:** `CycleSpectralBarriers.lean` proves $C_8(8)$ is the unique zero-slack cycle ($k \ge 5$) escaping the commuting-diagonal barrier (plus exact ratio-$1$ families for $k = 4r+2$ at $m \in \{k+1, k+2\}$). Tier B (`verify_ck_2k_minus_7_complete_exact.py`) audits 8 exact PSD certificates including $C_{15}(23)$ plus the $k \ge 16$ Möbius tail, closing $m \ge 2k - 7$ for all $k \ge 8$.
- **Shadow–Janson Cycle Laws (Tier A, `JansonInequality`, `CycleJansonLaw`, `CycleJansonExtensions`):** Non-spectral sufficient condition $m \ge k + 12(\ln m)^3/(\ln\ln m)^2$ ($m \ge 1{,}000, t \ge 6\ell m^2$), finite $C_{600}$ ($m=823$), unicyclic zero-slack, and all 2-regular disjoint cycles.
- **Constant-Slack Cycles & Exact Positive-Density Threshold (Tier A, `ConstantSlackCycles.lean`):** Hypergeometric trace moments prove $m_0(C_k) \le k + 3$ for all $k \ge 4{,}094$ ($t \ge 8k^2 m$), combining with an elementary cherry-sum positive-density proof for all $m \ge 3k$ and our slack-$+2$ barrier to establish exact $m_0^+(C_{2^d - 2}) = 2^d + 1$ across **all** $m \ge 2^d + 1$ for every $d \ge 12$ unconditionally in Tier A.
- **Constant-Slack Subdivisions (Tier A, `ConstantSlackSubdivisions.lean`):** $m_0(H) \le qL + 2q$ for loopless connected base graphs with $L \ge 120q^2 + 12{,}000$; concretely $\Theta_{L,L,L}$ at $3L + 6$ ($L \ge 13{,}080$) and $K_4$-subdivision at $6L + 12$ ($L \ge 16{,}320$). *(Exploratory $m = E + 5$ does not clear `< 1/8`.)*
- **Universal & 2-for-1 Augmenting Packings (Tier A):** Bipartite slope $1$ (`UniversalPackingLaw.lean`), universal $rC_k$ ($m \ge (k+1)r + k^3$), $rK_4^-$ ($8r+100$), $rB_3$ ($13r+200$), and universal $rK_k$ slope $(k-2)\binom{k}{2}+1$ (`rK_4`: $13r+641$, `rK_5`: $31r+9{,}559$, `rK_6`: $61r+97{,}590$).

### Part III — Zero-Density Separations, `Domino` ($m=7$), and Sharp Rigidity
- **Slack `+1/+2`, Odd-Abelian Barriers, Universal $m_0 < m_0^+$ & 1-Repair Witnesses (Tier A):** `SlackOneZeroDensityBarriers` (incl. fan $K_5 - P_4 \cong K_1 \vee P_4$ at $m=8$, distinct from $K_5 - (P_3 \sqcup K_2)$; `graph6` `Ehf_` slack $+1$, `Ehew`/`Exf_` zero-slack $e=9, m=9$), `SlackTwoZeroDensityBarriers` (**universal $m_0(H) = 8 < 9 \le m_0^+(H)$** for $\mathrm{Bowtie}$ and $2K_3$ across all balanced colorings), `GeneralOddAbelianBarriers`, and `RepairEdgeSeparation` (constructive 1-repair existence-vs-density witnesses on $\mathrm{Latin}(\mathbb{Z}_2^d, k)$ for $C_{2^d-2}$ and $\mathrm{Domino}$ at $m=8$) prove sharpness of $m \ge k + 3$ and block all non-squarefree odd Books $B_{(m-1)/2}$ and $\mathbb{F}_7^d$ Books.
- **Unconditional `Domino` at $m = 7$ (Tier A\*/B, `Flag6V3PsdCore.lean` + `verify_domino_m7_exact.py`):** Conditional Lean core `domino_m7_of_cert_bound` paired with the exact $\mathrm{Flag}_6 + \mathrm{Flag}_5\text{-}v_3\text{-PSD}$ certificate (`hcert`) over 64 raw $G$-averaged `bi+rain` SOS terms checking all 6,457,636 $\mathrm{Aut}(K_5)$-deduped extensions with 0 violators, sharp $t_0 = 4{,}664$ ($n_0 = 32{,}649$), advancing $e(G)=7$ to **170/177** and establishing the second strict non-monotonicity of positive rainbow density in $m$.
- **Sharp Rigidity on Open Finite Frontiers (Tier A):**
  - `K_{2,4}` ($m=9$, `K24m9Rigidity` + `SharpRigidityReinforcement`, Tier A/B): $t=1$ resolution, $K_{10}$ 9-bad witness (Tier A) & $\le 8$-bad extremality (Tier B: `verify_k24_m9_rigidity_exact.py`), and zero-exception all-$t \ge 1$ Type-T $(3,3,3)$ forcing.
  - `Book B_r` (`BookSharpRigidity` + `SharpRigidityReinforcement`): $m=3r-1$ at $t=1$ and $t=2$ ($r \not\equiv 1 \pmod{10}$), universal $K_1(\{a_0\}) \sqcup (r-1)K_3$ pair rigidity ($\forall r \ge 2, t \ge 1$), and $\mathrm{AG}(d,3)$ disproofs at $m=3r-2$.
  - `Bowtie` ($m=6$, `SharpRigidityReinforcement`): unconditional $W_{\mathrm{cut}}(3,3)$ defect-explosion gap $(9/2)t^2$ for all $t \ge 1$.

## Reproducibility

```powershell
cd lean
lake build --wfail
lake env lean AxiomAudit.lean

cd ..
python research/v3_0/run_all_verifiers.py                 # 22/22 fast PASS (~62s)
python research/v3_0/run_all_verifiers.py --include-heavy # + C_9..C_15 exact PSD
```
