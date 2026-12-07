# Erdős Problem #811 — Sharp Thresholds, Exact Finite-Graph Certificates, Structural Obstructions, and Pure-Kernel Lean 4 Formalization

A complete, self-contained mathematical, computational, and machine-checked investigation of **Erdős Problem #811** (Erdős–Tuza, 1993): characterizing which finite graphs $G$ with $m = e(G)$ edges satisfy the **balanced rainbow property** (every balanced $m$-coloring of $K_{mt+1}$ with $t \ge t_0(G)$ contains a rainbow copy of $G$).

> **Verification Status:**
> - **Pure-Kernel Lean 4.33.1 (`lean/`):** 17 files (15,990 lines), 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 0 custom `axiom`. All **86** exported theorems (core theory, uniform bounds including $K_{2,3}$ $m \ge 7$, $\mathrm{Bowtie}$/$2K_3$ $m \ge 8$, $m=7$ Fano disproofs, 7 starred core certificates, percolation/cyclic bases, and $\AG(2,3)/\F_2^3/\AG(2,5)/W_{12}/W_6$) are audited by `AxiomAudit.lean` to depend solely on `[propext, Classical.choice, Quot.sound]`.
> - **Exact Rational/Integer Python Audit (`research/`):** All 18 JSON certificates (14 core + 4 Class A reduction) pass independent zero-NumPy `int`/`fractions.Fraction` verification (`audit_all_certs.py`, `audit_classA_reduction_certs.py`), alongside all 4 structural/exhaustive verifiers.
> - **Manuscript (`paper/erdos811.pdf`):** Compiles cleanly with `pdflatex` (0 errors, 0 warnings, 0 overfull hboxes).

> **`v1.5-dev` Development Branch Notice:**
> Post-`v1.0.0` Python zero-float breakthroughs ($K_{2,3}$ at $m=6$, $C_6$ for all $m \ge 8$, $K_3 \sqcup C_4$ at $m=7$, and $K_5 - P_4$ monochromatic triangle forcing at $m=7$), Tier 3–4 probes, and Lean 4 formalization plans live in [`research/v1_5/README.md`](research/v1_5/README.md) and [`research/v1_5/LEAN_ROADMAP.md`](research/v1_5/LEAN_ROADMAP.md). All `v1.0.0` `lean/`, `paper/`, `bundles/`, and base `research/` files match `main` identically pending Lean formalization.

---

## Key Results

### 1. Sharp $e(G) \le 5$ Threshold & $e(G) = 6$ Classification
- **Sharp Edge Threshold:** All **45/45** non-isolated graphs with $1 \le e(G) \le 5$ satisfy the balanced rainbow property, while $K_4$ ($e(K_4) = 6$) is the exact minimum counterexample (Clemen–Wagner, 2023).
- **$e(G) = 6$ Classification (64 of 68 settled):** Exactly **63 POSITIVE**, **1 NEGATIVE ($K_4$)**, and **4 OPEN** ($K_{2,3}$ plus the three 6-edge Eulerian graphs $\{C_6, 2K_3, \mathrm{Bowtie}\}$).

### 2. Six Infinite 2-Core Families + $K_{2,3}$ ($m \ge 7$) + $\{2K_3, \mathrm{Bowtie}\}$ ($m \ge 8$ vs. $m = 7$)
Via the **Greedy Forest-Extension Lemma** (`greedy_forest_extension`), every finite graph $G$ with $m = e(G)$ edges and $v = v(G)$ vertices whose 2-core $C$ lies in $\{\emptyset, K_3, C_4, K_4^-, C_5, \mathrm{House}\}$ has the balanced rainbow property for every $m \ge e(C)$ with threshold $t \ge \max(t_0(C, m), v - 1)$, and every graph with 2-core $K_{2,3}$ has it for every $m \ge 7$ with $t \ge v - 1$:

| 2-Core $C$ | # at $e=6$ | Status at $e=6$ | Uniform Core Threshold $t_0(C, m)$ | Verification |
|---|---:|---|---|---|
| $\emptyset$ (forests) | 34 | **POSITIVE** | All $m \ge 1$: $t \ge v(G) - 1$ | Lean 4 (`Core.lean`) |
| $K_3$ | 16 | **POSITIVE** | All $m \ge 3$: $t_0 = 1$ | Lean 4 (`Core.lean`) |
| $C_4$ | 7 | **POSITIVE** | $m \ge 5$: $t_0 = 1$; $m = 4$: all adm. $t \ge 4$ ($t \ne 2$; exc. $AG(2,3)$) | Lean 4 (`Elementary.lean`, `Negative.lean`) |
| $K_4^-$ | 3 | **POSITIVE** | All $m \ge 5$: $t_0 = 1$ (zero exceptions!) | Lean 4 (`CertK4Minus5.lean`, `Elementary.lean`) |
| $C_5$ | 2 | **POSITIVE** | $m=5$: $t_0=36$ (Lean `rain`-only $375$); $m=6$: $t_0=32$; $m=7$: $t_0=2$ (sharp vs $K_8$); $m \ge 8$: $t_0=1$ | Lean 4 (`CertC5m5.lean`, `CertC5m67.lean`, `Elementary.lean`) + `audit_all_certs.py` |
| $\mathrm{House}$ | 1 | **POSITIVE** | $m=6$: $t_0=366$; $m=7$: $t_0=2$ (sharp vs $K_8$); $m=8$: $t_0=2$ (all adm.); $m \ge 9$: $t_0=1$ | Lean 4 (`CertHouse678.lean`, `Elementary.lean`) |
| $K_4$ | 1 | **NEGATIVE** | Fails at $m = 6$ (Clemen–Wagner, 2023) | Literature |
| $K_{2,3}$ | 1 | **OPEN** | **$m \ge 7$: $t_0 = 1$ (ZERO EXCEPTIONS, elementary!)**; $m=6$: see below | Lean 4 (`K23Uniform.lean`) + `audit_all_certs.py` |
| $2K_3$ | 1 | **OPEN** | **$m \ge 8$: $t_0^{2K_3}(m) \in \{28,9,7,6,5\}$; $m=7$: FAILS in $K_{8^k}$**; $m=6$: comp.-free $t \ge 2$, pert.\ $t \ge 716$ | Lean 4 (`TwoK3Bowtie.lean`) + `audit_classA_reduction_certs.py` |
| $\mathrm{Bowtie}$ | 1 | **OPEN** | **$m \ge 8$: $t_0 = 1$ (ZERO EXCEPTIONS); $m=7$: FAILS ($K_{8^k}$)**; $m=6$: $K_{13}$ UNSAT | Lean 4 (`TwoK3Bowtie.lean`) + `verify_2k3_bowtie_breakthroughs.py` |
| $C_6$ | 1 | **OPEN** | $m \ge 10$: $t_0 = 3$ (all adm. $t \ge 4$ at $m=10$); $m = 6$: avoided by $W_{\mathrm{cut}}$ | Lean 4 (`Negative.lean`) + Python verifiers |

### 3. Sharp Structural Theorems on the 4 Remaining 6-Edge Graphs
- **$K_{2,3}$ at $m = 6$:**
  - **Monochromatic Triangle Forcing (`cert_K23_m6_M0_sdp.json`):** Restricting to the 682 `K2,3-free & M=0` orbits (out of 1,100 `K2,3-free` orbits total) makes the single-block `rain`-only SDP infeasible (`min_gap = 784`, $n_0 = 597$), forcing $M / \binom{n}{3} \ge \frac{7}{24310} - O(1/n)$ monochromatic triangles in every rainbow-$K_{2,3}$-free balanced 6-coloring ($\beta = 272{,}272$ verified across all 418 `M>0` orbits). Numerically, the unconstrained 5-vertex SDP exhibits an approximate ADMM iterate to $< 10^{-16}$ (`worst_eig = -3.31e-17`, $M \approx 0.0283$).
  - **Finite Exception & Non-Amplification:** $AG(2, 5)$ on $K_{25}$ ($m=6, t=4$) avoids rainbow $K_{2,3}$, yet the lexicographic square $c^2$ of *every* balanced 6-coloring contains a rainbow $K_{2,3}$ (`no_lex_amplification_K23`).
- **Eulerian 6-Edge Graphs $\{C_6, 2K_3, \mathrm{Bowtie}\}$:**
  - General Eulerian parity-cut obstruction (`eulerian_parity_cut_obstruction`) for all $m \equiv 2 \pmod 4$ and Bowtie one-step lexicographic equivalence (`hasRainbow_Bowtie_lexSquare_of_not_complementFree`).
  - **Convex-Mixture No-Go Meta-Theorem for Class A:** Under $\mathrm{Aut}(F_A) \cong S_3$ (orbits of sizes $1 + 3 + 6$ on $F_A$), the uniform mixture $p_{\mathrm{avg}} = \frac{1}{6} \sum_{\sigma \in \mathrm{Aut}(F_A)} p(\sigma(W_{12}))$ satisfies every finite-order Flag Algebra SDP (averaged or non-averaged) with strictly positive densities $1/12$ (on $\mathcal{O}_1 \cup \mathcal{O}_3$) and $1/24$ (on $\mathcal{O}_6$), ruling out any finite-order Flag Algebra refutation of Class A even with 9- or 10-palette positivity constraints.
  - **Self-Contained Checked Order-13 Impossibility (`verify_k13_complement_free.py`):** Exhaustive bitmask propagation across all 13 $S_6$-orbits (1,024 maximal complement-free 10-triple systems) proves UNSAT on $K_{13}$ in **34,345 nodes (~4.8s)**, supplying the checked order-13 UNSAT certificate noted as missing in `erdosproblemaday.com/report/811` §8.
  - **Complete $m \ge 7$ Resolution of $\{2K_3, \mathrm{Bowtie}\}$ & Sharpened $m=6$ Class A Reduction (`TwoK3Bowtie.lean`, `verify_2k3_bowtie_breakthroughs.py`):**
    - **$m \ge 8$ Positive:** Zero-exception $\mathrm{Bowtie}$ ($m \ge 8, t \ge 1$) and sharpened $2K_3$ ($t_0^{2K_3}(8)=28, 9\mapsto 9, 10\mapsto 7$ [adm. 8], $11\dots 14\mapsto 6, \ge 15\mapsto 5$) via Gallai disconnected-color lemma ($m \ge 3, t \ge 1$) and Erdős–Lovász $\tau=3 \implies |V| \le 7$, both machine-checked in Lean 4.33.1 (`TwoK3Bowtie.lean`).
    - **$m = 7$ Fano Disproof & $e=7$ Census:** Iterated Fano powers $(\mathbb{F}_2^3)^{\circ k}$ on $K_{8^k}$ avoid both $2K_3$ and $\mathrm{Bowtie}$, disproving HBRP for all 6 non-2-percolating 7-edge extensions of $2K_3$/$\mathrm{Bowtie}$ together with the graph join $K_1 \vee P_4$ (7 of 177 graphs on 7 edges; explicit $C_6$ in $K_{64}$).
    - **Complement-Free & $D_{\mathrm{bad}}$-Perturbed $m = 6$ Class A Reduction & Structure:** Under complement-free rainbow triangles, 3-way coarsenings and 4 exact zero-float certificates (`audit_classA_reduction_certs.py`) eliminate all 12 non-Class-A orbits for all admissible $t \ge 2$ ($n \ge 5$), while perturbation audits extend Orbit 1 ($D_{\mathrm{bad}}=120 \implies t \ge 72$), Orbit 6 ($D_{\mathrm{bad}}=120 \implies t \ge 716$, vs. `coleski/erdos811-class-a`'s $t \ge 629{,}137$), and $F_9$ ($D_{\mathrm{bad}}=24 \implies t \ge 356$), with Orbit 13's `rain`-1cut holding globally for all $n \ge 5$; plus closed-form $W_6$ graphon (`TwoK3Bowtie.lean`), `CORE7` UNSAT, $N=12$ Class A classification (0 H-diag, 641 L-diag), and explicit $2K_3$-free $K_{13}$ vs direct Bowtie-free 13-orbit $K_{13}$ UNSAT (over all 13 local $H_0$-orbits without assuming global complement-freeness).

### 4. General Non-Clique Negative Theorem
- **2-Bootstrap Percolation Lexicographic Amplification** + **Odd-Order Free-Edge-Action Stabilizer Lemma** + **Random Cyclic $r$-Partition Criterion** (`Negative.lean`):
  - Disproves the balanced rainbow property for complete tripartite graphs $K_{a,a,a}$ for all $a \ge 7$ (uniformly at $r=3$, non-asymptotic proof).
  - Disproves it for all $2$-percolating graphs with $m \ge (1+o(1)) v \ln v$.
  - Extends the single-step random cyclic $r$-partition threshold on cliques from $r=2$ ($K_{12}$) to **$K_{11}$ ($r=3, N=331$)**.

---

## Repository Structure

```text
erdos-811/
├── LICENSE
├── README.md
├── paper/
│   ├── erdos811.tex              # Journal-grade LaTeX manuscript
│   └── erdos811.pdf              # Compiled PDF (0 errors, 0 warnings, 0 overfull hboxes)
├── lean/
│   ├── lakefile.toml             # Lean 4.33.1 project config (reuses Mathlib v4.33.1)
│   ├── lean-toolchain            # leanprover/lean4:v4.33.1
│   ├── Erdos811.lean             # Master theorem exports
│   ├── AxiomAudit.lean           # #print axioms audit on every exported theorem
│   └── Erdos811/
│       ├── Core.lean             # BalancedColoring, PeelsFrom, greedy forest, Theorem A
│       ├── Elementary.lean       # Uniform C4, K4^-, C5 (m>=8), House (m>=9), K23 non-amp
│       ├── K23Uniform.lean       # Complete zero-exception proof of K23 for ALL m>=7, t>=1
│       ├── FlagBridge.lean       # Pure-integer finite-graph algebraic bridge (LP + rain-PSD)
│       ├── FastKernel.lean       # Pure-kernel accelerators (Pat5Tree, witness DFS, Bell-203 trie, Vec5 rain)
│       ├── Orbits5.lean..Orbits8.lean  # Pure-kernel RGS completeness for m = 5, 6, 7, 8
│       ├── CertK4Minus5.lean     # K4^- at m=5 (ALL t>=1, n0=5, 15 rain cuts)
│       ├── CertC5m5.lean         # C5 at m=5 (t>=375, n0=1875, 17 rain cuts)
│       ├── CertC5m67.lean        # C5 at m=6 (n0=183) & m=7 (n0=9, SHARP)
│       ├── CertHouse678.lean     # House at m=6 (n0=2196), m=7 (n0=9, SHARP), m=8 (ALL t>=1)
│       ├── Negative.lean         # 2-percolation, cyclic stabilizer/criteria, Eulerian, AG(2,3)/F2^3/AG(2,5)/W12
│       └── TwoK3Bowtie.lean      # Zero-exc Bowtie (m>=8), 2K3 (m>=8), Fano m=7 (7 e=7 graphs), W6, Gallai, tau=3
└── research/
    ├── ROUND2_REPORT.md          # Detailed audited mathematical & computational report
    ├── audit_all_certs.py        # Zero-NumPy pure-Python exact Fraction auditor (14 core certs)
    ├── audit_classA_reduction_certs.py  # Zero-float exact Fraction auditor (4 Class A reduction certs)
    ├── verify_k13_complement_free.py    # 4.8s exhaustive K13 UNSAT verifier (all 13 S6-orbits)
    ├── verify_constructions_and_census.py
    ├── verify_review_breakthroughs.py
    ├── verify_2k3_bowtie_breakthroughs.py  # Verifies m=7 e=7 census, W8/W6, CORE7, N=12, K13 sep, coarsening
    ├── generate_lean_certs.py    # Deterministic generator from JSON certificates to Lean 4
    ├── flag5_core.py, flag5_admm.py, extract_*.py
    └── cert_*.json, k13_complement_free_unsat.json (18 exact audited certificates)
```

---

## Reproducibility Commands

### 1. Exact Pure-Python Verification (Zero Floats / Zero NumPy for Certificates)
```powershell
python research/audit_all_certs.py
python research/audit_classA_reduction_certs.py
python research/verify_k13_complement_free.py
python research/verify_constructions_and_census.py
python research/verify_review_breakthroughs.py
python research/verify_2k3_bowtie_breakthroughs.py
```

### 2. Pure-Kernel Lean 4.33.1 Build & Axiom Audit
```powershell
cd lean
lake build
lake env lean AxiomAudit.lean
```

### 3. Build PDF Manuscript
```powershell
cd paper
pdflatex erdos811.tex
pdflatex erdos811.tex
```

---

## Acknowledgments & AI-Assistance Disclosure

Portions of the exploratory Flag Algebra computations, manuscript drafting, and Lean 4 formalization were developed with AI assistance. All mathematical claims, finite-graph bounds, and rational certificates have been independently verified by the standalone exact integer/`fractions.Fraction` Python auditors in `research/` and machine-checked in Lean 4.33.1 (`lean/AxiomAudit.lean`) using only the standard axioms `[propext, Classical.choice, Quot.sound]`.
