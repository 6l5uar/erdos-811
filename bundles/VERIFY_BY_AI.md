# Independent Verification Guide for External Reviewers & AI Systems

This package contains the self-contained manuscript, exact rational/integer certificates, standalone Python verifiers, and pure-kernel Lean 4.33.1 formalization for **Erdős Problem #811**.

---

## Option A: Full Reproducible Verification (Environments with Lean 4 + Python 3)

If you have shell access with **Lean 4** (`elan` / `lake`) and **Python 3** (standard library + `networkx` for graph census):

1. **Exact Pure-Python Rational & Exhaustive Audit** (~1–2 min, zero NumPy / zero floats for certificates):
   ```bash
   python research/audit_all_certs.py
   python research/audit_classA_reduction_certs.py
   python research/verify_k13_complement_free.py
   python research/verify_constructions_and_census.py
   python research/verify_review_breakthroughs.py
   python research/verify_2k3_bowtie_breakthroughs.py
   ```
   - Checks all 18 JSON certificates (14 core + 4 Class A reduction) in exact `fractions.Fraction` arithmetic (including all 1,100 $K_{2,3}$-free $m=6$ orbits and $\beta = 272{,}272 \implies M/\binom{n}{3} \ge \frac{7}{24310}$).
   - Verifies all 13 $S_6$-orbits (1,024 maximal complement-free families) UNSAT on $K_{13}$ in 34,345 search nodes, plus the 177-graph $e=7$ Fano census, $W_6$, `CORE7`, $N=12$, and direct Bowtie-free $K_{13}$ UNSAT across all 13 local $H_0$-orbits.

2. **Clean Pure-Kernel Lean 4.33.1 Build & Axiom Audit** (~10–15 min from clean cache):
   ```bash
   cd lean
   lake exe cache get          # Fetch precompiled Mathlib v4.33.1 oleans (matching lake-manifest.json)
   lake build                  # Compile all 17 files (15,990 lines) with pure kernel decide +kernel
   lake env lean AxiomAudit.lean
   ```
   Verify that:
   - `lake build` exits with code 0, zero warnings, zero `sorry`, zero `native_decide`, zero custom `axiom`.
   - `AxiomAudit.lean` prints ONLY `[propext, Classical.choice, Quot.sound]` (or `[propext]`) for all 86 exported theorems (including `Erdos811/TwoK3Bowtie.lean`).
   - Check definitions in `lean/Erdos811/Core.lean` (`BalancedColoring`, `HasRainbow`, `HasBalancedRainbowProperty`, `PeelsFrom`) match standard mathematical definitions without hidden assumptions.

3. **(Optional) Regenerate Lean Certificates from JSON:**
   ```bash
   python research/generate_lean_certs.py
   ```
   Deterministic cross-check & regeneration of `Orbits5..8.lean` and `Cert*.lean` from the audited JSONs.

---

## Option B: Web / Python-Only Sandbox Verification (No `lean` Binary Installed)

Use `erdos811_web_bundle.zip`, which omits only the generated data tables (`Orbits*.lean`, `Cert*.lean` — all reproducible via `research/generate_lean_certs.py`) so every handwritten Lean definition, bridge proof, Python verifier, exact JSON certificate, and LaTeX manuscript fits cleanly in one upload.

1. Run the 6 Python verification scripts listed in Option A directly inside your Python sandbox.
2. Audit `paper/erdos811.pdf` (`paper/erdos811.tex`) line-by-line against `lean/Erdos811/Core.lean`, `Elementary.lean`, `K23Uniform.lean`, `FlagBridge.lean`, `FastKernel.lean`, `Negative.lean`, `TwoK3Bowtie.lean`, `Erdos811.lean`, and `AxiomAudit.lean`.
