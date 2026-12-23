# Erdős Problem #811 — `v2.0-dev` General Structural Theory Suite

This directory collects the exact zero-float (`int`/`fractions.Fraction`) and symbolic (`SymPy`/`Fraction`) verification scripts accompanying the 6 new pure-kernel Lean 4.33.1 modules integrated in `v2.0-dev`.

## Tier A — Pure-Kernel Lean 4.33.1 Modules (`lean/Erdos811/`)

All 6 modules depend strictly on `[propext, Classical.choice, Quot.sound]` (0 `sorry`, 0 `native_decide`, 0 `maxHeartbeats`, 0 `maxRecDepth`, 0 custom axioms) and are audited centrally in `lean/AxiomAudit.lean`:

| Module | Namespace | Audited Theorems | Key Results |
|---|---|---:|---|
| `SlackTheorems.lean` | `Erdos811.Slack` | 24 | `B_α` pruning, `K_4` (`m ≥ 12`), union bound, vertex peeling, Reverse-Markov Long-Ear (`hasRainbow_2regular_linear_t0`, `hasRainbow_of_longEarDecomp`), Sparse-`C_0` `r K_{2,q}`, mixed-cherry cascade (`O(√(r log r))`), CE-LLL arithmetic |
| `SlackEndToEnd.lean` | `Erdos811.EndToEnd` | 12 | Hypothesis-free Tutte–Berge (`SimpleGraph.tutte` + Berge universal vertices) for `K_{2,r}`, `B_r`, `r K_{2,q}`; finite-`Finset` asymmetric LLL (`hasRainbow_of_lll`, `hasRainbow_clique_lll`); Google DeepMind `FormalConjectures` `811.lean` equivalence bridge |
| `CollisionNegative.lean` | `Erdos811.CollisionNegative` | 13 | Odd-`D_N` free action, Bonferroni pair/triple collision bounds (`N_2`, `N_3`), disproof of `K_{6,6,6}` (`N = 649`), and `K_{10}` (`N = 271`) sharpening |
| `TheoryOf811.lean` | `Erdos811.TheoryOf811` | 16 | Sharp Dirac 2-percolation (`δ > v/2`), `𝔽_2^{2j+1}` triangle-decomp projective holes, `K_{a,b}` quotient amplification, universal Dirac `v ≥ 34` disproof, and `K_{a,a}` (`a ≥ 12`) disproof |
| `TheoryOf811Extensions.lean` | `Erdos811.TheoryOf811Ext` | 11 | `𝔽_2^d` Eulerian 2-percolating `e(C) ∈ {2^d - 2, 2^d - 3}` projective holes & `K_5 ⊔ r' K_3` family, 5-line zero-exception `K_{a,b}` upper bound, `K_{6,b}` (`b ≥ 80`) disproof, Dirac boundary `δ ≥ v/2` quotient classification + `v ≥ 38` (non-prism) / `v ≥ 106` (exception-free, prisms `a ≥ 53`) disproof |
| `DegeneracyTransition.lean` | `Erdos811.DegeneracyTransition` | 11 | Degeneracy phase transition `d ∈ {2,3,4,5}`: `𝔽_p^2` `K_{2,(p^2-1)/4}` (`K_{2,6}` planar, treewidth 2, `m=12`), `𝔽_2^{2j}` `K_{3,5}` (`m=15`), `𝔽_3^{2j}` `K_{4,10}` (`m=40`), Polygon 1-factorization `K_{5,b}` (all odd `b ≥ 67`), and sharpened `K_{a,a}` (`a ≥ 11`, `K_{11,11}` at `r=3, N=364`) |

## Tier B — Exact Zero-Float & Symbolic Python Verifiers

| Script | Dependencies | Scope |
|---|---|---|
| `verifiers/verify_k666_collision_exact.py` | Python stdlib only | `D_N` free action, `N_2`/`N_3` brute-force audit (`N ∈ {23,25,29,31}`), `K_{6,6,6}` (`N=649`), `K_{10}` (`N=271`) |
| `verifiers/verify_theory_of_811_exact.py` | Python stdlib only | `K_{a,b}` quotients, `K_{12,12}`/`K_{13,13}`, `K_k` & `K_{a,a}` matching laws, Dirac `v ≥ 34`, `𝔽_2^{2j+1}` holes |
| `verifiers/verify_theory_of_811_v2_exact.py` | Python stdlib only | `𝔽_2^d` double extension (`2^d - 2`, `2^d - 3`), `K_{6,b}` (`b ≥ 80`) + `K_{a,b}` upper bound, Dirac boundary `δ ≥ v/2` (`v ≥ 38`, `v ≥ 106`), log-degree (`v ≥ 418`), Paley `P_q` (`q ≥ 37`), `K_{2^7}` |
| `verifiers/verify_degeneracy_transition_exact.py` | Python stdlib only | `d=2..5` degeneracy phase transition (`K_{2,6}`, `K_{3,5}`, `K_{4,10}`, `K_{5,b}` odd `b ≥ 67`, `K_{11,11}`), `K_{2,b}` Goal 2 diagnosis |
| `symbolic/verify_b_alpha_theorems.py` | `sympy` (optional `--lp-scan`: `numpy`, `scipy`) | `B_α` general theorems 1–3, `K_4` (`m ≥ 12` vs `13`), optional 5-vertex Pure-LP scan |
| `symbolic/verify_6_weapons_exact.py` | `sympy` | Multiplicative vertex-peeling, `B_α` super-extensions, Long-Ear, `Δ`-free Theorem 2, Tutte–Berge `K_{2,r}`/`B_r`, augmenting cascade |
| `symbolic/verify_4_breakthroughs_exact.py` | `sympy` | Reverse-Markov Long-Ear, Sparse-`C_0` `r K_{2,q}`, mixed-cherry `O(√(r log r))` cascade, independent-map CE-LLL |

## Reproducibility Commands

```powershell
# Pure-stdlib zero-float verifiers (4/4)
python research/v2_0/run_all_verifiers.py

# All 7 verifiers including SymPy/Fraction symbolic checks
python research/v2_0/run_all_verifiers.py --include-symbolic --write-logs

# Optional 5-vertex Pure-LP scan for K_4 (m = 7..10; requires numpy + scipy)
python research/v2_0/symbolic/verify_b_alpha_theorems.py --lp-scan
```
