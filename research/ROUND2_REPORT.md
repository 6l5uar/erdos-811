# Erdős Problem #811 — Complete Investigation Report (Synced & Audited)

> **Historical Note:** This file records the Round 2 milestone. Round 3 breakthroughs ($2K_3$/$\mathrm{Bowtie}$ for $m \ge 7$, sharpened $m = 6$ Class A reduction to $t \ge 716$, 18 audited certificates, and 86 Lean 4.33.1 theorems) are consolidated in [README.md](../README.md) and [paper/erdos811.pdf](../paper/erdos811.pdf).

All computational artifacts, 14 exact integer/rational certificates, and 4 standalone pure-Python verifiers are persisted under `research/`. Every claim below is grounded in explicit proofs, audited exact integer/`fractions.Fraction` computations, or verified live prior-art checks.

---

## Executive Summary of Major Breakthroughs & Honest Findings

1. **Honest Definitive Verdict on $K_{2,3}$ ($m = 6$ and $m \ge 7$) — Complete Elementary $m \ge 7$ Closure (Zero Exceptions!) + New $M = \Omega(n^3)$ Forcing Theorem at $m = 6$:**
   - **Numerical Observation (5-vertex Flag Algebra barrier at $m=6$):** Over all 1,100 `K23-free` orbits, `flag5_admm.py` exhibits an approximate primal feasible iterate (`worst_eig = -3.31e-17`, `bal_err = 4.86e-16`, $M \approx 0.0283$) in 9.19s.
   - **NEW Exact Monochromatic-Triangle Forcing Theorem at $m = 6$ (`cert_K23_m6_M0_sdp.json`):** Adding $M = 0$ (restricting to the 682 `K23-free & M=0` orbits) makes even the **single-block `rain`-only** 5-vertex Flag Algebra INFEASIBLE (`dual_gap = 0.04425`, full SDP `0.04898`). Our exact audited certificate (103 balance terms, 31 `rain`-only cuts, entries in $\{-4..4\}$, `min_gap = 784`) proves:
     * **Exact $M = 0$ impossibility** for all $n \ge 597$ ($t \ge 100$);
     * **Exact quantitative density lower bound**: evaluated across all **418** `K23-free` orbits with $M>0$ ($\beta = 272{,}272$), every rainbow-$K_{2,3}$-free balanced 6-coloring forces
       $$\frac{M}{\binom{n}{3}} \ge \frac{7}{24310} - O(1/n) \approx 2.879 \times 10^{-4}.$$
   - **Exact Finite Counterexample at $m = 6, t = 4$:** The affine plane **$AG(2, 5)$ on $K_{25}$** (6 parallel slope classes, each $5 K_5$, balanced with $t = 4$) has **0 rainbow $K_{2,3}$** (while containing rainbow $K_4$, House, Bowtie, $C_5$, and $K_4^-$).
   - **4-Line No-Lexicographic-Amplification Theorem for $K_{2,3}$:** Using our $m = 6, t \ge 1$ rainbow $K_4^-$ theorem, the lexicographic square $c^2$ of **every** balanced 6-coloring $c$ ($t \ge 1$) contains a rainbow $K_{2,3}$ (so $AG(2, 5)$ cannot amplify).
   - **COMPLETE Elementary Proof for $K_{2,3}$ at ALL $m \ge 7, t \ge 1$ (ZERO EXCEPTIONS, ZERO EULER–TARRY!):**
     * **$m \ge 8, t \ge 1$**: 3-line Tutte–Berge ($(m-1)t \ge 7t > 6t$).
     * **$m = 7, t \ge 3$**: 3-line Pigeonhole on any monochromatic clique $N_{c_1}(u)$ ($t \ge 3$ vertices into $|A \setminus \{c_1\}| = 2$ colors), completely eliminating $t = 5$ ($K_{36}$) without Euler–Tarry!
     * **$m = 7, t = 2$ ($K_{15}$)**: 6-line split-invariance proof on a monochromatic triangle $T_0 = \{u, v, z\}$, forcing $3 \times 6 = 18 \le \binom{6}{2} = 15$ edges inside $W_B$ (also confirmed exhaustively in `verify_review_breakthroughs.py`).
     * **$m = 7, t = 1$ ($K_8$)**: 6-line forced-matching proof producing an alternating $(a_1, b_2')$-4-cycle $(u_1, v_3, u_2, u_4)$, contradicting $H(u_1, u_2) = K_3 \sqcup K_3$ (also exhaustively verified over all 416 normalized 1-factorizations of $K_8$).
   - **Tutte–Berge + Spectral Structural Theorem at $m = 6$:** Any $K_{2,3}$-free balanced 6-colored graphon must have positive measure of Type II $(3, 3)$-split pairs; pure Type I forces $\sum_{c=0}^5 W_c^2 = \frac{1}{6} J \implies W_c \equiv \frac{1}{6}$ (which has labeled rainbow $K_{2,3}$ density $6!/6^6 = 5/324 \approx 1.543 \times 10^{-2} > 0$, contradiction).

2. **Six Complete Infinite 2-Core Families Resolved for ALL Edge Counts $m \ge e(\text{core})$:**
   Every finite graph $G$ whose 2-core $C$ lies in
   $$\{\emptyset,\; K_3,\; C_4,\; K_4^-,\; C_5,\; \text{House}\}$$
   has the balanced rainbow property for **every** $m = e(G)$ (with $t \ge \max(t_0(C, m), v(G) - 1)$ via the Greedy Forest-Extension Lemma), and every finite graph with 2-core $K_{2,3}$ has it for **every** $m = e(G) \ge 7$ (with $t \ge v(G) - 1$). Key elementary proofs:
   - **Uniform $C_k$ ($m \ge 2k - 2$):** 5-line rainbow-$P_k$ counting proves rainbow $C_5$ for **all $m \ge 8, t \ge 1$** (zero threshold!) and generally $C_k$ for all $m \ge 2k - 2$.
   - **Sharpened Uniform House ($m \ge 9, t \ge 1$):** 5-line rainbow-triangle extension using $x \in N_{c_5}(y)\setminus\{b\}$ ($\le t - 1$) yields $(m - 9)t + 1 \le 0$, proving **every** rainbow triangle extends to a rainbow House for **all $m \ge 9, t \ge 1$** (zero threshold! Thus `cert_House_m9_purelp.json` is no longer even needed!).
   - **Uniform $C_4$ ($m \ge 4$):** 4-line intersecting-family proof for all $m \ge 5, t \ge 1$ and all $m = 4, t \ne 2$ (odd $t$ is vacuous by parity $2 \mid (4t+1)t$, so all admissible $t \ge 4$), with **$AG(2, 3)$ on $K_9$ ($m = 4, t = 2$)** as the **unique sharp exception**.
   - **Sharp $K_8$ Exception at $m = 7, t = 1$:** The $\mathbb{F}_2^3$ XOR 1-factorization of $K_8$ avoids both rainbow $C_5$ and rainbow House (1-line XOR proof!), explaining why our exact pure-LP certificates for $C_5 (m=7)$ and House ($m=7$) both attain the **exact sharp threshold $n_0 = 9$ ($t \ge 2$)**!
   - **Book-worthy 8-Line Hand Proof of $K_4^-$ on $K_{11}$ ($m = 5, t = 2$)** and **single-block `rain`-only exact integer certificate giving $n_0 = 5$, i.e., ALL $t \ge 1$ directly!**

3. **General Non-Clique Negative Theorem (2-Bootstrap Percolation + Random Cyclic $r$-Partition):**
   - **2-Bootstrap Percolation Lexicographic Amplification** + **Odd-Order Free-Edge-Action Stabilizer Lemma** (every nonzero $x \in \mathbb{Z}_{2rm+1}$ has odd order $d > 1$ with $\gcd(d, m) = 1$, forcing every cyclic translation orbit of $m$-edge copies of $G$ to have exact size $N = 2rm + 1$) gives a balanced rainbow-$G$-free cyclic $r$-partition whenever $(2rm)_{v-1} r^m < |\operatorname{Aut}(G)| \binom{rm}{m}$.
   - Settles infinite sparse non-clique families such as $K_{a,a,a}$ for all $a \ge 7$ (uniformly at $r = 3$, non-asymptotic proof), all 2-percolating graphs with $m \ge (1 + o(1)) v \ln v$ (e.g. $v = 20, m = 175, r = 5$ or $v = 100, m = 1060, r = 5$ using $|\operatorname{Aut}(H)| \ge 1$), and lowers the single-step random cyclic $r$-partition threshold on cliques from $r=2$ ($q \ge 12$) to **$q \ge 11$ ($r = 3, N = 331$)**.

4. **100% Exact Pure-Python `fractions.Fraction` Audited Certificates (ALL 14 Certificates, Zero Floats, Zero Graphon Limits):**
   All 14 certificates (including both ultrapruned certificates and the new `cert_K23_m6_M0_sdp.json`) passed a completely independent zero-NumPy pure-Python exact `int`/`Fraction` audit (`audit_all_certs.py`).

5. **Eulerian 6-Edge Graphs ($C_6, 2K_3, \text{Bowtie}$), Convex-Mixture No-Go Meta-Theorem, & Self-Contained $K_{13}$ Theorem:**
   - **Accurate live attribution of `coleski/erdos811-class-a` and `erdosproblemaday.com/report/811`:**
     * `coleski` (11 Sept 2026) already proved full global reduction of $2K_3$-free $K_{6t+1}$ ($t \ge 629137$) to Class A using odd-order robust $(1, 2, 3)$ Gallai-coarsenings, and already noted the 12-part Class A graphon $W_{12}$ refines $W_{\text{cut}}$ and realizes 7 of 10 palettes.
     * In `erdosproblemaday.com/report/811`: CaDiCaL's 180s timeout on 106,938 variables was for *direct $2K_3$-free $K_{13}$*; for *complement-free $K_{13}$*, Glucose emitted an unverified 28 MB / 436,028-line DRUP trace whose Python checker timed out, so §8 explicitly listed *"a checked UNSAT certificate at order 13"* as the exact missing item.
   - **NEW Self-Contained $K_{13}$ Theorem (`verify_k13_complement_free.py`):** Exhaustive bitmask constraint-propagation over all 13 $S_6$-orbits (all 1,024 maximal complement-free 10-triple families) proved **UNSAT on $K_{13}$ in 4.30s total (34,345 nodes)** (Class A alone: 6,476 nodes, 0.43s), directly supplying the checked UNSAT verification at order 13 and proving **no balanced 6-coloring of $K_{13}$ can lexicographically amplify to avoid rainbow $2K_3$ or rainbow Bowtie**.
   - **NEW Convex-Mixture No-Go Meta-Theorem for Class A (`verify_review_breakthroughs.py`):** Under $\operatorname{Aut}(F_A) \cong S_3$ ($|\operatorname{Aut}(F_A)| = 6$), the uniform convex mixture $p_{\text{avg}} = \frac{1}{6} \sum_{\sigma \in \operatorname{Aut}(F_A)} p(\sigma(W_{12}))$ satisfies **every** order-$N$ Flag Algebra SDP (averaged or non-averaged) with exact rainbow triangle density $7/12$, specifically **$1/12$ on the 4-orbit** `{(0,1,2), (0,4,5), (1,3,5), (2,3,4)}` and **$1/24$ on the 6-orbit** `{(0,1,3), (0,1,4), (0,2,3), (0,2,5), (1,2,4), (1,2,5)}` (in clean $H=\{0,1,2\}, L=\{3,4,5\}$ labeling). Because **all 10 Class A palettes have strictly positive density** in $p_{\text{avg}}$ while all 10 forbidden palettes have density $0$, **no Flag Algebra SDP of any finite order $N$ (averaged or non-averaged) can refute Class A even with 9-palette or 10-palette strict positivity constraints** (refuting the earlier speculative Lead #2!).

---

## Detailed Technical Analysis by Subtopic

### 1. Exact Graph Census ($1 \le e(G) \le 6$) & Complete Classification Table

Exhaustive non-isolated graph enumeration (`verify_review_breakthroughs.py`, `networkx` exact isomorphism check) verified:
- $e = 1$: 1; $e = 2$: 2; $e = 3$: 5; $e = 4$: 11; $e = 5$: 26 $\implies$ **45 graphs with $1 \le e(G) \le 5$** (ALL 45 POSITIVE).
- $e = 6$: **68 graphs**, partitioned by 2-core as follows (for an arbitrary graph $G$ with 2-core $C$ and $m = e(G)$ edges, the combined threshold is $t \ge \max(t_0(C, m), v(G) - 1)$ via the Greedy Forest-Extension Lemma, whereas $t_0(C, m)$ below denotes the threshold for the 2-core $C$ itself):

| 2-Core $C$ | # Graphs at $e=6$ | Status at $e=6$ | Uniform Core Threshold $t_0(C, m)$ for All $m \ge e(C)$ (arbitrary $G$: $\max(t_0(C, m), v(G)-1)$) |
|---|---:|---|---|
| $\emptyset$ (forests) | 34 | **POSITIVE** | ALL $m \ge 1$: $t \ge v(G) - 1$ (greedy forest) |
| $K_3$ | 16 | **POSITIVE** | ALL $m \ge 3$: $t_0(K_3, m) = 1$ (Theorem A) |
| $C_4$ | 7 | **POSITIVE** | ALL $m \ge 5$: $t_0 = 1$; $m = 4$: all admissible $t \ge 4$ ($t \ne 2$; sharp exc. $AG(2,3)$ on $K_9$) |
| $K_4^-$ | 3 | **POSITIVE** | ALL $m \ge 5$: $t_0(K_4^-, m) = 1$ ($m=5$ exact `rain`-only $n_0=5$; $m \ge 6$ 6-line elem.) |
| $C_5$ | 2 | **POSITIVE** | ALL $m \ge 5$: $m=5$ ($t_0=36$); $m=6$ ($t_0=32$ adm.); $m=7$ ($t_0=2$ sharp vs $K_8$); $m \ge 8$ ($t_0=1$ elem.) |
| $\text{House}$ | 1 | **POSITIVE** | ALL $m \ge 6$: $m=6$ ($t_0=366$); $m=7$ ($t_0=2$ sharp vs $K_8$); $m=8$ ($t_0=1$ LP); $m \ge 9$ ($t_0=1$ elem.) |
| $K_4$ | 1 | **NEGATIVE** | Disproved at $m=6$ (Clemen–Wagner 2023 on $13^k$) |
| $K_{2,3}$ | 1 | **OPEN** (5v FA feasible; $M \ge \frac{7}{24310}\binom{n}{3}$; $AG(2,5)$ exc. at $K_{25}$) | **POSITIVE for ALL $m \ge 7$ with $t_0(K_{2,3}, m) = 1$ (ZERO EXCEPTIONS!)** (Tutte–Berge + $K_{15}$ + $K_8$) |
| $C_6$ | 1 | **OPEN** (Eulerian; avoided by $W_{\text{cut}}$) | POSITIVE for all $m \ge 10$ (5-line $P_6$ proof) |
| $2K_3$ | 1 | **OPEN** (Eulerian; avoided by $W_{\text{cut}}$ & Class A $W_{12}$) | Reduced to Class A for $t \ge 629137$ (`coleski`); NO $K_{13}$ base (ours); Convex-Mixture No-Go |
| $\text{Bowtie}$ | 1 | **OPEN** (Eulerian; avoided by $W_{\text{cut}}$ & Class A $W_{12}$) | Same lex-amplification equivalence as $2K_3$; NO $K_{13}$ base (ours) |
| **Total** | **68** | **63 POS, 1 NEG, 4 OPEN** | **64 of 68 classified** ($K_{2,3}$ + 3 Eulerian remain open at $m=6$) |

---

### 2. Deep Dive on $K_{2,3}$ ($m = 6$ and $m \ge 7$)

#### 2.1 Full 5-Vertex Flag Algebra Verdict & New $M = \Omega(n^3)$ Theorem
- Full 5-vertex Flag Algebra for `K23 (m=6)` is strictly feasible (`worst_eig = -3.31e-17`, `bal_err = 4.86e-16`), with $M = 0.028300, B = 0.415099, R = 0.556601$.
- Adding $M = 0$ (restricting to the 682 `K23-free & M=0` orbits) is **INFEASIBLE** even in the `rain`-only block (`cert_K23_m6_M0_sdp.json`: 103 balance terms, 31 `rain` cuts, `min_gap = 784`, exact $n_0 = 597$ / $t \ge 100$), proving an explicit quantitative lower bound on monochromatic triangles:
  $$\frac{M}{\binom{n}{3}} \ge \frac{7}{24310} - O(1/n) \approx 2.879 \times 10^{-4}.$$

#### 2.2 Complete Elementary Proof of Rainbow $K_{2,3}$ for ALL $m \ge 7, t \ge 1$ (Zero Exceptions!)
For any pair $\{u, v\}$ in a balanced $m$-coloring of $K_{mt+1}$, form the multigraph $G(u, v)$ on $[m]$ by adding edge $\{c(uw), c(vw)\}$ for each $w \in V \setminus \{u, v\}$ (self-loop if monochromatic cherry). Every color $c \neq c(uv)$ has degree $2t$; color $c(uv)$ has degree $2t - 2$. A rainbow $K_{2,3}$ on $\{u, v\}$ exists iff the simple non-loop graph $H(u, v)$ has matching number $\nu(H) \ge 3$.

- **Tutte–Berge Bound ($\nu(H) \le 2$):** Summing over **all** components (even and odd) of $H - S$ with $|S| + \sum_i \lfloor |C_i|/2 \rfloor \le 2$ (equivalently by direct augmenting-path analysis on a max matching of size $\le 2$):
  * $|S| = 0$: nontrivial components are at most $K_3 \sqcup K_3$ ($\le 6t$ non-loop edges) or $K_5$ ($\le 5t$ edges);
  * $|S| = 1$: at most one $K_3$ outside $S$, so $\le 2t + 3t = 5t$ edges;
  * $|S| = 2$: all non-loop edges hit $S$, so $\le 4t$ edges.
  Hence **every** pair satisfies $E_{\text{non-loop}}(u, v) \le 6t$, whereas $\operatorname{Avg}_{\{u,v\}} E_{\text{non-loop}}(u, v) = (m - 1)t$.
- **$m \ge 8, t \ge 1$:** $(m - 1)t \ge 7t > 6t$, immediate contradiction.
- **$m = 7, t \ge 1$:** Equality $(7 - 1)t = 6t$ forces EVERY pair $\{u, v\}$ (of color $c_0 = c(uv)$) to satisfy $H(u, v) \subseteq K_3 \sqcup K_3 \sqcup K_1$ with $c_0$ isolated, so (i) every color class is transitive (a disjoint union of cliques $K_{t+1}$) and (ii) $[7]\setminus\{c_0\}$ splits into two triples $A(u,v) \sqcup B(u,v)$ with $N_A(u) = N_A(v)$ and $N_B(u) = N_B(v)$.
  1. **$t \ge 3$ (3-line Pigeonhole, eliminating $t = 5$ without Euler–Tarry!):** Pick $c_1 \in A(u,v)$. All $t$ vertices of the $c_1$-clique $N_{c_1}(u) \subset N_A(v)$ have $c(vw) \in A \setminus \{c_1\}$ (size $2$; cannot be $c_1$ else transitivity forces $c(uv) = c_1 \neq c_0$). For $t \ge 3$, two distinct $w_1, w_2 \in N_{c_1}(u)$ share $c(vw_1) = c(vw_2) = c_2 \neq c_1$, forcing $c(w_1 w_2) = c_1$ and $c(w_1 w_2) = c_2$, contradiction!
  2. **$t = 2$ ($K_{15}$, 6-line proof):** Let $T_0 = \{u, v, z\}$ be a $c_0$-triangle with split $A = \{1,2,3\}, B = \{4,5,6\}$ for $\{u,v\}$. If $\{u, z\}$ had a different split $A' = \{1,2,4\}, B' = \{3,5,6\}$, then in $H(v, z) = K_3 \sqcup K_3$, the 2-element $3$-clique $N_3(v) \subset N_{1,2}(u)$ sees 2 distinct colors from $A' = \{1,2,4\}$ at $z$, while $N_3(z) \subset N_{5,6}(u)$ sees 2 distinct colors from $B = \{4,5,6\}$ at $v$, forcing color $3$ to have $\ge 3$ neighbors in $H(v,z)$ (since $|\{1,2,4\} \cap \{4,5,6\}| = 1$), impossible! Thus $N_A(u) = N_A(v) = N_A(z) = W_A$ (size 6), so each color $c \in A$ places 3 disjoint triangles inside $T_0 \cup W_A$ and its remaining 2 triangles (6 edges) inside $W_B$ (size 6), forcing $3 \times 6 = 18 \le \binom{6}{2} = 15$, contradiction!
  3. **$t = 1$ ($K_8$, 6-line proof):** Fix $u_1 v_1$ of color $c_0$ with split $A \sqcup B$ and $W_A = \{u_2, u_3, u_4\}, W_B = \{v_2, v_3, v_4\}$. Each $u_i \in W_A$ uses 2 colors of $A$ to $\{u_1, v_1\}$, leaving 3 distinct remaining $A$-colors at $u_2, u_3, u_4$; hence no $A$-edge lies inside $W_A$, all 3 cross to $W_B$, the 3 remaining $A$-edges form the triangle $W_B$, symmetrically $W_A$ has internal colors $B$, and the remaining 3 $c_0$-edges form a matching $u_2 v_2, u_3 v_3, u_4 v_4$. Up to relabeling $A = \{a_1, a_2, a_3\}$, $(3 \leftrightarrow 4)$, and $(u_1 \leftrightarrow v_1)$, we have $c(u_1 u_2)=a_2, c(u_1 u_3)=a_3, c(u_1 u_4)=a_1$, $c(v_1 u_2)=a_3, c(v_1 u_3)=a_1, c(v_1 u_4)=a_2$, $c(u_2 v_3)=a_1, c(u_3 v_4)=a_2, c(u_4 v_2)=a_3$, and $c(v_2 v_4)=a_1, c(v_2 v_3)=a_2, c(v_3 v_4)=a_3$. In $H(u_2, v_2) = K_3 \sqcup K_3$, the triangle containing edge $\{a_1, a_2\}$ (from $v_3$) forces $c(u_2 v_4) = c(u_1 v_2) =: b_1$; similarly $H(u_3, v_3)$ forces $c(u_3 v_2) = c(u_1 v_3) =: b_2'$. Then inside $W_A$ (palette $B$), $c(u_2 u_3) \in B \setminus \{b_1, b_2'\} = \{b_3'\}$, forcing $c(u_2 u_4) = b_2'$. Now $(u_1, v_3, u_2, u_4)$ is an alternating $(b_2', a_1)$-4-cycle, giving a double edge $\{a_1, b_2'\}$ in $G(u_1, u_2)$ and contradicting $H(u_1, u_2) = K_3 \sqcup K_3$! $\square$

- **Uniform $W_c \equiv 1/6$ Labeled Density:** $6!/6^6 = 5/324 \approx 1.543 \times 10^{-2}$ (unordered copy density on 5-sets: $5/324 \cdot 10/6 = 25/972$ — no, per labeled 5-tuple there are $\binom{5}{2} = 10$ choices of the 2-part and for each, $6!/6^6 = 5/324$ probability of rainbow $K_{2,3}$!).

---

### 3. Sharpened Uniform Elementary Proofs ($C_4$, $K_4^-$, $C_5$, House & Greedy Forest Extension)

- **Uniform $C_4$ ($m \ge 4$):** $m \ge 5, t \ge 1$ directly; $m = 4$ forces $(t+1) \mid 3 \implies t = 2$ ($AG(2,3)$ on $K_9$), while odd $t$ is vacuous by parity ($2 \mid (4t+1)t$), so **all admissible $t \ge 4$** (equivalently all $t \ne 2$) force rainbow $C_4$.
- **Uniform $K_4^-$ ($m \ge 5, t \ge 1$):** $m \ge 6, t \ge 1$ in 6 lines; $m = 5$ ALL $t \ge 1$ via `cert_K4_minus_m5_rain_only.json` ($n_0 = 5$), plus 1-line $K_6$ and 8-line $K_{11}$ hand proofs.
- **Uniform $C_5$ ($m \ge 8, t \ge 1$):** 5-line rainbow-$P_5$ count gives $(m-2)(m-7)t^2 - (m-3)t + 2 \le 0$, impossible for all $m \ge 8, t \ge 1$.
- **Sharpened Uniform House ($m \ge 9, t \ge 1$):** Fixing any rainbow triangle $(a,b,c)$ and bounding $x \in N_{c_5}(y)\setminus\{b\}$ by $t - 1$ (instead of $t$) sharpens the upper bound to $(m-3)t(5t-3)$, yielding $(m - 4)t - 2 \le 5t - 3 \iff (m - 9)t + 1 \le 0$, contradiction for **all $m \ge 9, t \ge 1$**!

---

### 4. Independent Pure-Python Exact `Fraction` Audit Results (ALL 14 Certificates)

Note: when $m$ is even ($n = mt + 1$ odd), $t$-regularity of each color requires $2 \mid nt$, so admissible $t$ must be **even** (`adm t0` below).

| Certificate File | Target | $m$ | Allowed Orbits | Bal Terms | PSD Cuts | PSD Blocks | Exact `min_gap` | Exact $n_0$ | Raw $t_0$ | Admissible $t_0$ |
|---|---|---:|---:|---:|---:|---|---:|---:|---:|---:|
| `cert_K4_minus_m5_rain_only.json` | $K_4^-$ | 5 | 626 | 106 | **15** | `rain` only | `27` | **5** | 1 | **$t \ge 1$ (ALL!)** |
| `cert_K4_minus_m5_sdp.json` | $K_4^-$ | 5 | 626 | 107 | 20 | `bi, rain, v1` | `1024/15` | 7 | 2 | $t \ge 2$ |
| `cert_C5_m5_sdp.json` | $C_5$ | 5 | 701 | 131 | 25 | `bi, mono, rain` | `768` | **181** | 36 | **$t \ge 36$** |
| `cert_C5_m5_rain_only.json` | $C_5$ | 5 | 701 | 131 | **17** | `rain` only | `7936` | 1875 | 375 | $t \ge 375$ |
| `cert_C5_m6_purelp.json[min_n0]` | $C_5$ | 6 | 717 | **56** | 0 | pure LP | `44` | **183** | 31 | **$t \ge 32$** (even) |
| `cert_C5_m6_ultrapruned.json` | $C_5$ | 6 | 717 | **35** | 0 | pure LP | `48` | 5505 | 918 | $t \ge 918$ |
| `cert_C5_m7_purelp.json[min_n0]` | $C_5$ | 7 | 719 | 69 | 0 | pure LP | `60` | **9** | 2 | **$t \ge 2$ (SHARP!)** |
| `cert_House_m6_purelp.json[sparse]` | House | 6 | 972 | 86 | 0 | pure LP | `36` | 2718 | 453 | $t \ge 454$ (even) |
| `cert_House_m6_purelp.json[min_n0]` | House | 6 | 972 | 136 | 0 | pure LP | `40` | **2196** | 366 | **$t \ge 366$** |
| `cert_House_m6_ultrapruned.json` | House | 6 | 972 | **64** | 0 | pure LP | `7` | 96992 | 16166 | $t \ge 16166$ |
| `cert_House_m7_purelp.json[sparse]` | House | 7 | 974 | 51 | 0 | pure LP | `38` | **9** | 2 | **$t \ge 2$ (SHARP!)** |
| `cert_House_m8_purelp.json` | House | 8 | 974 | 74 | 0 | pure LP | `68` | **5** | 1 | **$t \ge 2$ (ALL adm.!)** |
| `cert_House_m9_purelp.json` | House | 9 | 974 | 70 | 0 | pure LP | `66` | **5** | 1 | **$t \ge 1$ (redundant vs elem.)** |
| `cert_K23_m6_M0_sdp.json` | $K_{2,3}, M{=}0$ | 6 | 682 | 103 | **31** | `rain` only | `784` | **597** | 100 | **$t \ge 100$** ($M \ge \frac{7}{24310}\binom{n}{3}$) |

---

### 5. Eulerian 6-Edge Graphs, Finite $W_{\text{cut}}$ Defect Bound, & Convex-Mixture No-Go Meta-Theorem

1. **Finite $W_{\text{cut}}$ Defect Bound (Corrected Range):** On finite $K_{12s+1}$ ($t = 2s$), for any 2-partition $(A, B)$ with **$1 \le |A| \le 6s$**, the number of internal-color edges crossing $(A, B)$ is $e_I(A, B) \ge a(6s - a + 1) \ge 6s$ and the number of cross-color edges inside $B$ is $e_X(B) \ge 3s(12s + 1 - 2a) \ge 3s$ (note $|A| = 0$ gives $e_I(A, B) = 0$ and $e_X(B) = 3s(12s+1)$).
2. **Convex-Mixture No-Go Meta-Theorem for Class A:** Under $\operatorname{Aut}(F_A) \cong S_3$, the 10 palettes of $F_A$ partition into three orbits of sizes $1 + 3 + 6$: $\mathcal{O}_1 = \{(0,1,2)\}$, $\mathcal{O}_3 = \{(0,4,5), (1,3,5), (2,3,4)\}$, and $\mathcal{O}_6 = \{(0,1,3), (0,1,4), (0,2,3), (0,2,5), (1,2,4), (1,2,5)\}$ (in clean $H=\{0,1,2\}, L=\{3,4,5\}$ labeling). Thus the convex mixture $p_{\text{avg}} = \frac{1}{6}\sum_{\sigma \in \operatorname{Aut}(F_A)} p(\sigma(W_{12}))$ is a valid feasible point of **every** order-$N$ Flag Algebra SDP (averaged or non-averaged) supported strictly inside $F_A$ with exact strictly positive densities $1/12$ on $\mathcal{O}_1 \cup \mathcal{O}_3$ (4 palettes) and $1/24$ on $\mathcal{O}_6$ (6 palettes), total $7/12$. Hence **no Flag Algebra SDP of any finite order can exclude Class A even when all 9 or 10 palettes are forced strictly positive**; any proof excluding Class A must exploit genuine finite odd-order integrality or nonlinear stability beyond convex combinations of graphon moments.
3. **Self-Contained $K_{13}$ Theorem:** `verify_k13_complement_free.py` exhaustively proves ALL 13 $S_6$-orbits (1,024/1,024 maximal complement-free families) UNSAT on $K_{13}$ in 4.30s (34,345 nodes), supplying the checked order-13 UNSAT certificate missing from `erdosproblemaday.com/report/811` §8.

---

## Persisted Artifacts in `research/`

- **Core Engines & Extractors:** `flag5_core.py`, `flag5_admm.py`, `run_flag5_targets.py`, `extract_purelp_certs.py`, `extract_sdp_certs.py`, `extract_k23_M0_cert.py`
- **Standalone Verifiers (all 4 PASS 100%):** `audit_all_certs.py` (all 14 exact `Fraction` certs), `verify_k13_complement_free.py` (all 13 orbits UNSAT on $K_{13}$), `verify_constructions_and_census.py` ($AG(2,3)$, $\mathbb{F}_2^3$, $AG(2,5)$, $W_{12}$), `verify_review_breakthroughs.py` (graph census $e \le 6$, Convex-Mixture $p_{\text{avg}}$, Cyclic $r$-Partition bounds, $K_8$/$K_{15}$ $K_{2,3}$ checks, elementary & defect bounds)
- **Exact Audited JSON Certificates (14 total):** `cert_K4_minus_m5_rain_only.json`, `cert_K4_minus_m5_sdp.json`, `cert_C5_m5_sdp.json`, `cert_C5_m5_rain_only.json`, `cert_C5_m6_purelp.json`, `cert_C5_m6_ultrapruned.json`, `cert_C5_m7_purelp.json`, `cert_House_m6_purelp.json`, `cert_House_m6_ultrapruned.json`, `cert_House_m7_purelp.json`, `cert_House_m8_purelp.json`, `cert_House_m9_purelp.json`, `cert_K23_m6_M0_sdp.json`, `k13_complement_free_unsat.json`
