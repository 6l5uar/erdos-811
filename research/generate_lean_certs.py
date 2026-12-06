"""
Generates pure-kernel Lean 4.33.1 orbit and certificate modules for Erdős Problem #811
directly from the audited exact integer JSON certificates in research/, using the
FastKernel accelerator (balanced Pat5Tree, witness-stream RGS completeness, Bell-203
YRowFn + single-pass balAB20Fast, fused 10-triangle Vec5 rainEvalPack, and
symmetry-reduced pattern detectors).

Outputs:
  - lean/Erdos811/Orbits5.lean       (956 canonical K5 orbits for m=5)
  - lean/Erdos811/Orbits6.lean       (1205 canonical K5 orbits for m=6)
  - lean/Erdos811/Orbits7.lean       (1281 canonical K5 orbits for m=7)
  - lean/Erdos811/Orbits8.lean       (1296 canonical K5 orbits for m=8)
  - lean/Erdos811/CertK4Minus5.lean  (K4^- at m=5, ALL t>=1, n0=5, 15 rain cuts)
  - lean/Erdos811/CertC5m5.lean      (C5 at m=5, t>=375, n0=1875, 17 rain cuts)
  - lean/Erdos811/CertC5m67.lean     (C5 at m=6 [n0=183] & m=7 [n0=9, SHARP], pure LP)
  - lean/Erdos811/CertHouse678.lean  (House at m=6 [n0=2196], m=7 [n0=9, SHARP], m=8 [n0=5, ALL t>=1], pure LP)

Cross-checks EVERY certificate and witness stream in Python before writing!
"""
import json
import os
import sys
import time

RESEARCH_DIR = os.path.dirname(os.path.abspath(__file__))
LEAN_DIR = os.path.normpath(os.path.join(RESEARCH_DIR, "..", "lean", "Erdos811"))

sys.path.insert(0, RESEARCH_DIR)
import audit_all_certs as A

# Exact 56 witness permutations (index 0 = id, 1..55 = hitting set) matching FastKernel.lean
WITNESS_VPERMS = [
    (0, 1, 2, 3, 4), (0, 2, 1, 3, 4), (0, 1, 2, 4, 3), (0, 1, 3, 2, 4),
    (1, 0, 3, 2, 4), (0, 3, 4, 1, 2), (0, 2, 1, 4, 3), (1, 2, 4, 0, 3),
    (3, 1, 0, 4, 2), (1, 2, 3, 4, 0), (1, 0, 2, 4, 3), (2, 3, 4, 0, 1),
    (2, 1, 4, 0, 3), (1, 0, 2, 3, 4), (3, 2, 4, 1, 0), (3, 1, 2, 0, 4),
    (3, 4, 0, 1, 2), (0, 3, 4, 2, 1), (4, 1, 3, 0, 2), (0, 3, 1, 2, 4),
    (3, 2, 0, 1, 4), (4, 1, 2, 0, 3), (4, 2, 3, 0, 1), (2, 1, 3, 0, 4),
    (4, 0, 2, 1, 3), (4, 3, 0, 1, 2), (0, 4, 3, 1, 2), (1, 3, 4, 2, 0),
    (3, 1, 4, 2, 0), (4, 0, 2, 3, 1), (4, 1, 0, 3, 2), (4, 1, 2, 3, 0),
    (1, 0, 4, 3, 2), (3, 0, 1, 4, 2), (1, 2, 3, 0, 4), (1, 4, 2, 3, 0),
    (2, 3, 4, 1, 0), (2, 1, 0, 4, 3), (1, 2, 0, 3, 4), (3, 4, 2, 1, 0),
    (0, 2, 3, 1, 4), (2, 4, 3, 0, 1), (4, 0, 1, 2, 3), (2, 4, 3, 1, 0),
    (3, 1, 4, 0, 2), (1, 3, 4, 0, 2), (0, 2, 3, 4, 1), (2, 1, 3, 4, 0),
    (0, 4, 3, 2, 1), (2, 3, 1, 0, 4), (1, 2, 4, 3, 0), (2, 4, 1, 3, 0),
    (4, 2, 0, 3, 1), (3, 2, 1, 0, 4), (4, 0, 1, 3, 2), (3, 4, 0, 2, 1),
]
assert len(WITNESS_VPERMS) == 56 and WITNESS_VPERMS[0] == (0, 1, 2, 3, 4)

EIDX = {}
_idx = 0
for _i in range(5):
    for _j in range(_i + 1, 5):
        EIDX[(_i, _j)] = _idx
        EIDX[(_j, _i)] = _idx
        _idx += 1

WITNESS_EPERMS = [
    tuple(EIDX[(pi[a], pi[b])] for a in range(5) for b in range(a + 1, 5))
    for pi in WITNESS_VPERMS
]


def fmt_pat5(t):
    return "⟨" + ",".join(str(x) for x in t) + "⟩"


def rgs_tuple(seq):
    mp = {}
    out = []
    nxt = 0
    for x in seq:
        v = mp.get(x)
        if v is None:
            v = nxt
            mp[x] = v
            nxt += 1
        out.append(v)
    return tuple(out)


def profile_code4(a, b, c, d):
    vals = (a, b, c, d)
    cnts = [vals.count(x) for x in vals]
    mx = max(cnts)
    if mx == 4:
        return 0
    if mx == 3:
        return 1
    if mx == 2:
        return 2 if sum(cnts) == 8 else 3
    return 4


def canon_r4(a0, a1, a2, a3, a4, a5, c):
    return min(
        rgs_tuple((a0, a1, a2, a3, a4, a5, c)),
        rgs_tuple((a0, a2, a1, a4, a3, a5, c)),
        rgs_tuple((a1, a0, a2, a3, a5, a4, c)),
        rgs_tuple((a1, a2, a0, a5, a3, a4, c)),
        rgs_tuple((a2, a0, a1, a4, a5, a3, c)),
        rgs_tuple((a2, a1, a0, a5, a4, a3, c)),
    )


def build_pat5_tree_expr(sorted_pats):
    if not sorted_pats:
        return ".leaf"
    mid = len(sorted_pats) // 2
    val = fmt_pat5(sorted_pats[mid])
    left = build_pat5_tree_expr(sorted_pats[:mid])
    right = build_pat5_tree_expr(sorted_pats[mid + 1:])
    if left == ".leaf" and right == ".leaf":
        return f"(.node {val} .leaf .leaf)"
    return f"(.node {val} {left} {right})"


def build_witness_streams(m, orbits):
    orbits_set = set(orbits)
    prefixes = [
        (0, 0, 0, 0, 0, 0),
        (0, 0, 0, 1, 1, 1),
        (0, 0, 1, 1, 1, 2),
        (0, 0, 1, 2, 2, 3),
        (0, 1, 2, 3, 3, 4),
    ]
    streams = []
    seen_min = set()
    for e0, e1, e2, e3, mx3, c0 in prefixes:
        ws = []
        # Exact descending order matching forallLtW!
        for e4 in range(min(m, mx3 + 2) - 1, -1, -1):
            mx4 = max(mx3, e4)
            for e5 in range(min(m, mx4 + 2) - 1, -1, -1):
                mx5 = max(mx4, e5)
                for e6 in range(min(m, mx5 + 2) - 1, -1, -1):
                    if c0 > profile_code4(e0, e4, e5, e6):
                        continue
                    mx6 = max(mx5, e6)
                    for e7 in range(min(m, mx6 + 2) - 1, -1, -1):
                        mx7 = max(mx6, e7)
                        for e8 in range(min(m, mx7 + 2) - 1, -1, -1):
                            if c0 > profile_code4(e1, e4, e7, e8):
                                continue
                            mx8 = max(mx7, e8)
                            for e9 in range(min(m, mx8 + 2) - 1, -1, -1):
                                if c0 > profile_code4(e2, e5, e7, e9) or c0 > profile_code4(e3, e6, e8, e9):
                                    continue
                                p = (e0, e1, e2, e3, e4, e5, e6, e7, e8, e9)
                                if p in orbits_set:
                                    ws.append(0)
                                    seen_min.add(p)
                                else:
                                    found = None
                                    for w in range(1, 56):
                                        ep = WITNESS_EPERMS[w]
                                        q = rgs_tuple(tuple(p[i] for i in ep))
                                        if q < p:
                                            found = w
                                            break
                                    assert found is not None, f"No witness perm for non-minimal {p} (m={m})"
                                    ws.append(found)
        streams.append(ws)
    assert seen_min == orbits_set, f"Missing orbits in DFS for m={m}: {len(seen_min)} vs {len(orbits_set)}"
    return streams


def fmt_wstream(name, ws, chunk_size=64):
    chunks = [ws[i:i + chunk_size] for i in range(0, len(ws), chunk_size)]
    lines = [f"def {name} : WStream := ["]
    for i, ch in enumerate(chunks):
        comma = "," if i + 1 < len(chunks) else ""
        lines.append("  [" + ",".join(str(x) for x in ch) + f"]{comma}")
    lines.append("]")
    return "\n".join(lines)


def write_orbits_module(m, orbits):
    orbits = sorted(orbits)
    streams = build_witness_streams(m, orbits)
    mid = len(orbits) // 2
    r_root = orbits[mid]
    left_slice = orbits[:mid]
    right_slice = orbits[mid + 1:]
    midL = len(left_slice) // 2
    r_L = left_slice[midL]
    q0 = left_slice[:midL]
    q1 = left_slice[midL + 1:]
    midR = len(right_slice) // 2
    r_R = right_slice[midR]
    q2 = right_slice[:midR]
    q3 = right_slice[midR + 1:]

    path = os.path.join(LEAN_DIR, f"Orbits{m}.lean")
    lines = [
        "import Erdos811.FastKernel",
        "",
        "namespace Erdos811",
        "",
        f"/-! Complete balanced BST of all {len(orbits)} canonical $(S_5 \\times S_{m})$-orbits of $K_5$ with $< {m}$ colors, plus witness-stream completeness proof. -/",
        "",
        f"def orbitsTree{m}_r : Pat5 := {fmt_pat5(r_root)}",
        f"def orbitsTree{m}_rL : Pat5 := {fmt_pat5(r_L)}",
        f"def orbitsTree{m}_rR : Pat5 := {fmt_pat5(r_R)}",
        f"def orbitsTree{m}_q0 : Pat5Tree := {build_pat5_tree_expr(q0)}",
        f"def orbitsTree{m}_q1 : Pat5Tree := {build_pat5_tree_expr(q1)}",
        f"def orbitsTree{m}_q2 : Pat5Tree := {build_pat5_tree_expr(q2)}",
        f"def orbitsTree{m}_q3 : Pat5Tree := {build_pat5_tree_expr(q3)}",
        f"def orbitsTree{m}_L : Pat5Tree := .node orbitsTree{m}_rL orbitsTree{m}_q0 orbitsTree{m}_q1",
        f"def orbitsTree{m}_R : Pat5Tree := .node orbitsTree{m}_rR orbitsTree{m}_q2 orbitsTree{m}_q3",
        f"def orbitsTree{m} : Pat5Tree := .node orbitsTree{m}_r orbitsTree{m}_L orbitsTree{m}_R",
        "",
        f"lemma orbitsTree{m}_all_of_quarters {{f : Pat5 → Bool}}",
        f"    (h0 : orbitsTree{m}_q0.all f = true) (h1 : orbitsTree{m}_q1.all f = true)",
        f"    (h2 : orbitsTree{m}_q2.all f = true) (h3 : orbitsTree{m}_q3.all f = true)",
        f"    (hr : f orbitsTree{m}_r = true) (hL : f orbitsTree{m}_rL = true) (hR : f orbitsTree{m}_rR = true) :",
        f"    orbitsTree{m}.all f = true :=",
        f"  Pat5Tree.all_of_split hr (Pat5Tree.all_of_split hL h0 h1) (Pat5Tree.all_of_split hR h2 h3)",
        "",
    ]
    for p_idx in range(5):
        lines.append(fmt_wstream(f"orbitsWs{m}_{p_idx}", streams[p_idx]))
        lines.append("")

    prefixes_meta = [
        (0, "0 0 0 0 0 0"),
        (1, "0 0 0 1 1 1"),
        (2, "0 0 1 1 1 2"),
        (3, "0 0 1 2 2 3"),
        (4, "0 1 2 3 3 4"),
    ]
    for p_idx, p_args in prefixes_meta:
        lines += [
            f"private lemma orbits{m}_p{p_idx} :",
            f"    (checkRGSWitnessPrefix {m} orbitsTree{m} {p_args} orbitsWs{m}_{p_idx}).isSome = true := by",
            "  decide +kernel",
            "",
        ]
    lines += [
        f"/-- Pure-kernel proof that `orbitsTree{m}` contains EVERY valid $S_5$-minimal RGS with $< {m}$ colors. -/",
        f"theorem orbits{m}_complete :",
        f"    checkRGSWitness {m} orbitsTree{m} orbitsWs{m}_0 orbitsWs{m}_1 orbitsWs{m}_2 orbitsWs{m}_3 orbitsWs{m}_4 = true := by",
        f"  simp [checkRGSWitness, orbits{m}_p0, orbits{m}_p1, orbits{m}_p2, orbits{m}_p3, orbits{m}_p4]",
        "",
        "end Erdos811",
        "",
    ]
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines))
    tot_w = sum(len(s) for s in streams)
    print(f"  Wrote {path} ({len(orbits)} orbits, {tot_w} witness leaves: {[len(s) for s in streams]})")


def format_yrow_fn(def_name, gammas_sparse):
    ymap = {tuple(g): int(v) for _, g, v in gammas_sparse if int(v) != 0}
    # Build table for all Bell_6 = 203 RGS6 prefixes -> Vec7 (r6 = 0..6)
    rows = {}
    for a1 in range(2):
        for a2 in range(a1 + 2):
            m2 = max(a1, a2)
            for a3 in range(m2 + 2):
                m3 = max(m2, a3)
                for a4 in range(m3 + 2):
                    m4 = max(m3, a4)
                    for a5 in range(m4 + 2):
                        m5 = max(m4, a5)
                        vec = []
                        for a6 in range(7):
                            if a6 < m5 + 2:
                                val = ymap.get(canon_r4(0, a1, a2, a3, a4, a5, a6), 0)
                            else:
                                val = 0
                            vec.append(val)
                        if any(v != 0 for v in vec):
                            rows[(a1, a2, a3, a4, a5)] = tuple(vec)

    # Verify S3 invariance over all 877 RGS7 tuples
    def eval_row(r1, r2, r3, r4, r5, r6):
        vec = rows.get((r1, r2, r3, r4, r5))
        return 0 if vec is None else vec[min(r6, 6)]

    for a1 in range(2):
        for a2 in range(a1 + 2):
            m2 = max(a1, a2)
            for a3 in range(m2 + 2):
                m3 = max(m2, a3)
                for a4 in range(m3 + 2):
                    m4 = max(m3, a4)
                    for a5 in range(m4 + 2):
                        m5 = max(m4, a5)
                        for a6 in range(m5 + 2):
                            v = eval_row(a1, a2, a3, a4, a5, a6)
                            q1 = rgs_tuple((0, a2, a1, a4, a3, a5, a6))
                            q2 = rgs_tuple((a1, 0, a2, a3, a5, a4, a6))
                            assert eval_row(*q1[1:]) == v and eval_row(*q2[1:]) == v

    # Emit nested 5-level match
    def emit_level(depth, prefix, indent):
        if depth == 5:
            vec = rows[prefix]
            return "some ⟨" + ", ".join(str(x) for x in vec) + "⟩"
        keys = sorted({k[depth] for k in rows if k[:depth] == prefix})
        if not keys:
            return "none"
        var = f"r{depth + 1}"
        out = [f"match {var} with"]
        for k in keys:
            sub = emit_level(depth + 1, prefix + (k,), indent + "  ")
            if "\n" in sub:
                out.append(f"{indent}| {k} =>\n{indent}  {sub}")
            else:
                out.append(f"{indent}| {k} => {sub}")
        out.append(f"{indent}| _ => none")
        return "\n".join(out)

    body = emit_level(0, (), "  ")
    code = f"def {def_name} (r1 r2 r3 r4 r5 : ℕ) : Option (Vec7 ℤ) :=\n  {body}"
    return code, len(ymap), len(rows)


def format_cut5_pack(ws_name, pack_name, psd_cuts):
    ws = []
    arrs = []
    for cut in psd_cuts:
        assert cut["block"] == "rain"
        w = int(cut["weight"])
        assert w > 0
        v = [int(x) for x in cut["v_int"]]
        assert len(v) == 125
        ws.append(w)
        arrs.append(v)

    ws_code = f"def {ws_name} : List ℤ := [" + ", ".join(str(w) for w in ws) + "]"

    def fmt_vec5_d(a, b):
        cells = []
        for d in range(5):
            idx = 25 * a + 5 * b + d
            vals = [arr[idx] for arr in arrs]
            cells.append("[" + ",".join(str(x) for x in vals) + "]")
        return "⟨" + ", ".join(cells) + "⟩"

    lines = [f"def {pack_name} : Cut5 (List ℤ) := ⟨"]
    for a in range(5):
        comma_a = "," if a < 4 else ""
        lines.append("  ⟨")
        for b in range(5):
            comma_b = "," if b < 4 else ""
            lines.append("    " + fmt_vec5_d(a, b) + comma_b)
        lines.append(f"  ⟩{comma_a}")
    lines.append("⟩")
    return ws_code, "\n".join(lines), len(ws)


def verify_rain_lean_match(cert, orbits, target_key):
    m = cert["m"]
    assert m == 5
    n0 = int(cert["n0"])
    edges = A.TARGET_GRAPHS[target_key]
    y_by_g = {tuple(g): int(v) for _, g, v in cert["gammas_sparse"]}
    cuts = [(int(c["weight"]), [int(x) for x in c["v_int"]]) for c in cert["psd_cuts"]]
    for col5 in orbits:
        if A.indep_has_rainbow(col5, edges):
            continue
        a, b = A.eval_balance_for_orbit(col5, 5, y_by_g)
        acc_s, acc_d = 0, 0
        for w, arr in cuts:
            s5 = 0
            d4 = 0
            for u0 in range(5):
                for u1 in range(5):
                    if u1 == u0:
                        continue
                    for u2 in range(5):
                        if u2 == u0 or u2 == u1:
                            continue
                        x, y = [v for v in range(5) if v not in (u0, u1, u2)]
                        c01 = col5[A.E5_IDX[(u0, u1)]]
                        c02 = col5[A.E5_IDX[(u0, u2)]]
                        c12 = col5[A.E5_IDX[(u1, u2)]]
                        if c01 == c02 or c01 == c12 or c02 == c12:
                            continue
                        r3, r4 = [c for c in range(5) if c not in (c01, c02, c12)]
                        m1 = {c01: 0, c02: 1, c12: 2, r3: 3, r4: 4}
                        m2 = {c01: 0, c02: 1, c12: 2, r4: 3, r3: 4}
                        ex0, ex1, ex2 = col5[A.E5_IDX[(u0, x)]], col5[A.E5_IDX[(u1, x)]], col5[A.E5_IDX[(u2, x)]]
                        ey0, ey1, ey2 = col5[A.E5_IDX[(u0, y)]], col5[A.E5_IDX[(u1, y)]], col5[A.E5_IDX[(u2, y)]]
                        fx1 = arr[25 * m1[ex0] + 5 * m1[ex1] + m1[ex2]]
                        fy1 = arr[25 * m1[ey0] + 5 * m1[ey1] + m1[ey2]]
                        fx2 = arr[25 * m2[ex0] + 5 * m2[ex1] + m2[ex2]]
                        fy2 = arr[25 * m2[ey0] + 5 * m2[ey1] + m2[ey2]]
                        s5 += 2 * (fx1 * fy1 + fx2 * fy2)
                        d4 += fx1 * fx1 + fy1 * fy1 + fx2 * fx2 + fy2 * fy2
            acc_s += w * s5
            acc_d += w * d4
        gap2 = 2 * a - acc_s
        e4_2 = 2 * b + acc_d
        assert gap2 > 0 and (n0 - 4) * gap2 > e4_2, f"Failed for {target_key} on {col5}"
    print(f"  [VERIFIED] Exact Lean rain-PSD check matches 100% for {target_key} (m=5, n0={n0})")


def verify_purelp_lean_match(cert, orbits, target_key):
    m = cert["m"]
    n0 = int(cert["n0"])
    edges = A.TARGET_GRAPHS[target_key]
    y_by_g = {tuple(g): int(v) for _, g, v in cert["gammas_sparse"]}
    for col5 in orbits:
        if A.indep_has_rainbow(col5, edges):
            continue
        a, b = A.eval_balance_for_orbit(col5, m, y_by_g)
        assert a > 0 and (n0 - 4) * a > b, f"Failed for {target_key} m={m} on {col5}"
    print(f"  [VERIFIED] Exact Lean pure-LP check matches 100% for {target_key} (m={m}, n0={n0})")


def quarter_check_block(prefix, m, pred_expr):
    return f"""private def {prefix}_ok (p : Pat5) : Bool :=
  {pred_expr}

private lemma {prefix}_q0 : orbitsTree{m}_q0.all {prefix}_ok = true := by decide +kernel
private lemma {prefix}_q1 : orbitsTree{m}_q1.all {prefix}_ok = true := by decide +kernel
private lemma {prefix}_q2 : orbitsTree{m}_q2.all {prefix}_ok = true := by decide +kernel
private lemma {prefix}_q3 : orbitsTree{m}_q3.all {prefix}_ok = true := by decide +kernel
private lemma {prefix}_sp :
    {prefix}_ok orbitsTree{m}_r = true ∧
    {prefix}_ok orbitsTree{m}_rL = true ∧
    {prefix}_ok orbitsTree{m}_rR = true := by decide +kernel

private lemma {prefix}_check : orbitsTree{m}.all {prefix}_ok = true :=
  orbitsTree{m}_all_of_quarters {prefix}_q0 {prefix}_q1 {prefix}_q2 {prefix}_q3 {prefix}_sp.1 {prefix}_sp.2.1 {prefix}_sp.2.2"""


def write_cert_K4Minus5(cert):
    yrow_str, n_bal, n_rows = format_yrow_fn("yRow_K4Minus_m5", cert["gammas_sparse"])
    ws_str, pack_str, n_cuts = format_cut5_pack("ws_K4Minus_m5", "pack_K4Minus_m5", cert["psd_cuts"])
    n0 = int(cert["n0"])
    assert n0 == 5
    pred = """if patHasK4MinusFast p then true
  else
    let ab := balAB20Fast 5 yRow_K4Minus_m5 p
    let sd := rainEvalPack ws_K4Minus_m5 pack_K4Minus_m5 p
    let gap2 := 2 * ab.1 - sd.1
    let e4_2 := 2 * ab.2 + sd.2
    decide (0 < gap2 ∧ ((5 : ℤ) - 4) * gap2 > e4_2)"""
    qblock = quarter_check_block("cert_K4Minus_m5", 5, pred)
    content = f"""import Erdos811.FastKernel
import Erdos811.Orbits5

namespace Erdos811

/-!
# Pure-Kernel Certificate: Rainbow $K_4^-$ at $m = 5$ for ALL $t \\ge 1$ ($n_0 = 5$)

Verified from `research/cert_K4_minus_m5_rain_only.json`:
- {n_bal} rooted-$K_4$ balance weights ({n_rows}/203 active RGS6 rows) + {n_cuts} exact integer `rain`-block PSD rank-1 cuts.
- Proves every balanced 5-coloring of $K_{{5t+1}}$ ($t \\ge 1$) contains a rainbow $K_4^-$ with **zero** exceptions!
-/

{yrow_str}

{ws_str}

{pack_str}

private lemma cert_K4Minus_m5_yS3 : checkYRowS3 yRow_K4Minus_m5 = true := by decide +kernel
private lemma cert_K4Minus_m5_wpos : ws_K4Minus_m5.all (fun w => decide (0 ≤ w)) = true := by decide +kernel
private lemma cert_K4Minus_m5_plen : Cut5.allLen ws_K4Minus_m5.length pack_K4Minus_m5 = true := by decide +kernel

{qblock}

/-- **Exact Zero-Exception Theorem for $K_4^-$ at $m = 5$**:
Every balanced 5-coloring of $K_{{5t+1}}$ ($t \\ge 1$) contains a rainbow $K_4^-$! -/
theorem hasRainbow_K4Minus_m5 {{n t : ℕ}} (c : BalancedColoring n 5 t)
    (hn : n = 5 * t + 1) (ht : 1 ≤ t) : HasRainbow c graphK4Minus :=
  hasRainbow_of_rainPSD_fast c hn orbitsTree5
    orbitsWs5_0 orbitsWs5_1 orbitsWs5_2 orbitsWs5_3 orbitsWs5_4
    patHasK4MinusFast yRow_K4Minus_m5 ws_K4Minus_m5 pack_K4Minus_m5 5 (le_refl 5) (by omega)
    (fun _ => patHasK4MinusFast_sound) orbits5_complete
    cert_K4Minus_m5_yS3 cert_K4Minus_m5_wpos cert_K4Minus_m5_plen cert_K4Minus_m5_check

end Erdos811
"""
    path = os.path.join(LEAN_DIR, "CertK4Minus5.lean")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(content)
    print(f"  Wrote {path} (bal={n_bal}, rows={n_rows}, cuts={n_cuts}, n0={n0})")


def write_cert_C5m5(cert):
    yrow_str, n_bal, n_rows = format_yrow_fn("yRow_C5_m5", cert["gammas_sparse"])
    ws_str, pack_str, n_cuts = format_cut5_pack("ws_C5_m5", "pack_C5_m5", cert["psd_cuts"])
    n0 = int(cert["n0"])
    assert n0 == 1875
    t0 = (n0 - 1 + 5 - 1) // 5  # 375
    pred = f"""if patHasC5Fast p then true
  else
    let ab := balAB20Fast 5 yRow_C5_m5 p
    let sd := rainEvalPack ws_C5_m5 pack_C5_m5 p
    let gap2 := 2 * ab.1 - sd.1
    let e4_2 := 2 * ab.2 + sd.2
    decide (0 < gap2 ∧ (({n0} : ℤ) - 4) * gap2 > e4_2)"""
    qblock = quarter_check_block("cert_C5_m5", 5, pred)
    content = f"""import Erdos811.FastKernel
import Erdos811.Orbits5

namespace Erdos811

/-!
# Pure-Kernel Certificate: Rainbow $C_5$ at $m = 5$ ($n \\ge {n0}$, i.e., $t \\ge {t0}$)

Verified from `research/cert_C5_m5_rain_only.json`:
- {n_bal} rooted-$K_4$ balance weights ({n_rows}/203 active RGS6 rows) + {n_cuts} exact integer `rain`-block PSD rank-1 cuts.
- Note: The multi-block SDP certificate `cert_C5_m5_sdp.json` sharpens the threshold further to
  $n \\ge 181$ ($t \\ge 36$); this pure-`rain` certificate already proves the full asymptotic
  threshold for $C_5$ at $m = 5$ in the Lean 4 kernel with zero `sorry` and zero `native_decide`.
-/

{yrow_str}

{ws_str}

{pack_str}

private lemma cert_C5_m5_yS3 : checkYRowS3 yRow_C5_m5 = true := by decide +kernel
private lemma cert_C5_m5_wpos : ws_C5_m5.all (fun w => decide (0 ≤ w)) = true := by decide +kernel
private lemma cert_C5_m5_plen : Cut5.allLen ws_C5_m5.length pack_C5_m5 = true := by decide +kernel

{qblock}

/-- **Pure-Kernel Theorem for $C_5$ at $m = 5$**:
Every balanced 5-coloring of $K_{{5t+1}}$ with $t \\ge {t0}$ ($n \\ge {n0}$) contains a rainbow $C_5$! -/
theorem hasRainbow_C5_m5 {{n t : ℕ}} (c : BalancedColoring n 5 t)
    (hn : n = 5 * t + 1) (ht : {t0} ≤ t) : HasRainbow c graphC5 :=
  hasRainbow_of_rainPSD_fast c hn orbitsTree5
    orbitsWs5_0 orbitsWs5_1 orbitsWs5_2 orbitsWs5_3 orbitsWs5_4
    patHasC5Fast yRow_C5_m5 ws_C5_m5 pack_C5_m5 {n0} (by omega) (by omega)
    (fun _ => patHasC5Fast_sound) orbits5_complete
    cert_C5_m5_yS3 cert_C5_m5_wpos cert_C5_m5_plen cert_C5_m5_check

end Erdos811
"""
    path = os.path.join(LEAN_DIR, "CertC5m5.lean")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(content)
    print(f"  Wrote {path} (bal={n_bal}, rows={n_rows}, cuts={n_cuts}, n0={n0}, t0={t0})")


def write_cert_C5m67(cert6, cert7):
    y6_str, nb6, nr6 = format_yrow_fn("yRow_C5_m6", cert6["gammas_sparse"])
    y7_str, nb7, nr7 = format_yrow_fn("yRow_C5_m7", cert7["gammas_sparse"])
    n0_6, t0_6 = int(cert6["n0"]), (int(cert6["n0"]) - 1 + 5) // 6
    n0_7, t0_7 = int(cert7["n0"]), (int(cert7["n0"]) - 1 + 6) // 7
    assert n0_6 == 183 and n0_7 == 9
    pred6 = f"""if patHasC5Fast p then true
  else
    let ab := balAB20Fast 6 yRow_C5_m6 p
    decide (0 < ab.1 ∧ (({n0_6} : ℤ) - 4) * ab.1 > ab.2)"""
    pred7 = f"""if patHasC5Fast p then true
  else
    let ab := balAB20Fast 7 yRow_C5_m7 p
    decide (0 < ab.1 ∧ (({n0_7} : ℤ) - 4) * ab.1 > ab.2)"""
    qb6 = quarter_check_block("cert_C5_m6", 6, pred6)
    qb7 = quarter_check_block("cert_C5_m7", 7, pred7)
    content = f"""import Erdos811.FastKernel
import Erdos811.Orbits6
import Erdos811.Orbits7

namespace Erdos811

/-!
# Pure-Kernel Pure-LP Certificates: Rainbow $C_5$ at $m = 6$ and $m = 7$

- $m = 6$: `cert_C5_m6_purelp.json[min_n0]` ({nb6} balance terms, {nr6}/203 rows, exact $n_0 = {n0_6}$, $t \\ge {t0_6}$).
- $m = 7$: `cert_C5_m7_purelp.json[min_n0]` ({nb7} balance terms, {nr7}/203 rows, exact $n_0 = {n0_7}$, $t \\ge {t0_7}$ —
  **SHARP** against the $\\mathbb{{F}}_2^3$ XOR coloring on $K_8$!).
-/

{y6_str}

{y7_str}

private lemma cert_C5_m6_yS3 : checkYRowS3 yRow_C5_m6 = true := by decide +kernel
private lemma cert_C5_m7_yS3 : checkYRowS3 yRow_C5_m7 = true := by decide +kernel

{qb6}

{qb7}

theorem hasRainbow_C5_m6 {{n t : ℕ}} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (ht : {t0_6} ≤ t) : HasRainbow c graphC5 :=
  hasRainbow_of_pureLP_fast c hn orbitsTree6
    orbitsWs6_0 orbitsWs6_1 orbitsWs6_2 orbitsWs6_3 orbitsWs6_4
    patHasC5Fast yRow_C5_m6 {n0_6} (by omega) (by omega)
    (fun _ => patHasC5Fast_sound) orbits6_complete cert_C5_m6_yS3 cert_C5_m6_check

/-- **Sharp Theorem for $C_5$ at $m = 7$**: holds for ALL $t \\ge 2$ ($n \\ge 15$); $t = 1$ ($K_8$) fails via $\\mathbb{{F}}_2^3$! -/
theorem hasRainbow_C5_m7 {{n t : ℕ}} (c : BalancedColoring n 7 t)
    (hn : n = 7 * t + 1) (ht : {t0_7} ≤ t) : HasRainbow c graphC5 :=
  hasRainbow_of_pureLP_fast c hn orbitsTree7
    orbitsWs7_0 orbitsWs7_1 orbitsWs7_2 orbitsWs7_3 orbitsWs7_4
    patHasC5Fast yRow_C5_m7 {n0_7} (by omega) (by omega)
    (fun _ => patHasC5Fast_sound) orbits7_complete cert_C5_m7_yS3 cert_C5_m7_check

end Erdos811
"""
    path = os.path.join(LEAN_DIR, "CertC5m67.lean")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(content)
    print(f"  Wrote {path} (m=6: bal={nb6}/{nr6}, n0={n0_6}; m=7: bal={nb7}/{nr7}, n0={n0_7})")


def write_cert_House678(cert6, cert7, cert8):
    y6_str, nb6, nr6 = format_yrow_fn("yRow_House_m6", cert6["gammas_sparse"])
    y7_str, nb7, nr7 = format_yrow_fn("yRow_House_m7", cert7["gammas_sparse"])
    y8_str, nb8, nr8 = format_yrow_fn("yRow_House_m8", cert8["gammas_sparse"])
    n0_6, t0_6 = int(cert6["n0"]), (int(cert6["n0"]) - 1 + 5) // 6
    n0_7, t0_7 = int(cert7["n0"]), (int(cert7["n0"]) - 1 + 6) // 7
    n0_8 = int(cert8["n0"])
    assert n0_6 == 2196 and n0_7 == 9 and n0_8 == 5
    pred6 = f"""if patHasHouseFast p then true
  else
    let ab := balAB20Fast 6 yRow_House_m6 p
    decide (0 < ab.1 ∧ (({n0_6} : ℤ) - 4) * ab.1 > ab.2)"""
    pred7 = f"""if patHasHouseFast p then true
  else
    let ab := balAB20Fast 7 yRow_House_m7 p
    decide (0 < ab.1 ∧ (({n0_7} : ℤ) - 4) * ab.1 > ab.2)"""
    pred8 = f"""if patHasHouseFast p then true
  else
    let ab := balAB20Fast 8 yRow_House_m8 p
    decide (0 < ab.1 ∧ (({n0_8} : ℤ) - 4) * ab.1 > ab.2)"""
    qb6 = quarter_check_block("cert_House_m6", 6, pred6)
    qb7 = quarter_check_block("cert_House_m7", 7, pred7)
    qb8 = quarter_check_block("cert_House_m8", 8, pred8)
    content = f"""import Erdos811.FastKernel
import Erdos811.Orbits6
import Erdos811.Orbits7
import Erdos811.Orbits8

namespace Erdos811

/-!
# Pure-Kernel Pure-LP Certificates: Rainbow House at $m = 6, 7, 8$

- $m = 6$: `cert_House_m6_purelp.json[min_n0]` ({nb6} balance terms, {nr6}/203 rows, exact $n_0 = {n0_6}$, $t \\ge {t0_6}$).
- $m = 7$: `cert_House_m7_purelp.json[sparse]` ({nb7} balance terms, {nr7}/203 rows, exact $n_0 = {n0_7}$, $t \\ge {t0_7}$ —
  **SHARP** against the $\\mathbb{{F}}_2^3$ XOR coloring on $K_8$!).
- $m = 8$: `cert_House_m8_purelp.json` ({nb8} balance terms, {nr8}/203 rows, exact $n_0 = {n0_8}$, ALL $t \\ge 1$!).
-/

{y6_str}

{y7_str}

{y8_str}

private lemma cert_House_m6_yS3 : checkYRowS3 yRow_House_m6 = true := by decide +kernel
private lemma cert_House_m7_yS3 : checkYRowS3 yRow_House_m7 = true := by decide +kernel
private lemma cert_House_m8_yS3 : checkYRowS3 yRow_House_m8 = true := by decide +kernel

{qb6}

{qb7}

{qb8}

theorem hasRainbow_House_m6 {{n t : ℕ}} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (ht : {t0_6} ≤ t) : HasRainbow c graphHouse :=
  hasRainbow_of_pureLP_fast c hn orbitsTree6
    orbitsWs6_0 orbitsWs6_1 orbitsWs6_2 orbitsWs6_3 orbitsWs6_4
    patHasHouseFast yRow_House_m6 {n0_6} (by omega) (by omega)
    (fun _ => patHasHouseFast_sound) orbits6_complete cert_House_m6_yS3 cert_House_m6_check

/-- **Sharp Theorem for House at $m = 7$**: holds for ALL $t \\ge 2$ ($n \\ge 15$); $t = 1$ ($K_8$) fails via $\\mathbb{{F}}_2^3$! -/
theorem hasRainbow_House_m7 {{n t : ℕ}} (c : BalancedColoring n 7 t)
    (hn : n = 7 * t + 1) (ht : {t0_7} ≤ t) : HasRainbow c graphHouse :=
  hasRainbow_of_pureLP_fast c hn orbitsTree7
    orbitsWs7_0 orbitsWs7_1 orbitsWs7_2 orbitsWs7_3 orbitsWs7_4
    patHasHouseFast yRow_House_m7 {n0_7} (by omega) (by omega)
    (fun _ => patHasHouseFast_sound) orbits7_complete cert_House_m7_yS3 cert_House_m7_check

/-- **Zero-Exception Theorem for House at $m = 8$**: holds for ALL $t \\ge 1$! -/
theorem hasRainbow_House_m8 {{n t : ℕ}} (c : BalancedColoring n 8 t)
    (hn : n = 8 * t + 1) (ht : 1 ≤ t) : HasRainbow c graphHouse :=
  hasRainbow_of_pureLP_fast c hn orbitsTree8
    orbitsWs8_0 orbitsWs8_1 orbitsWs8_2 orbitsWs8_3 orbitsWs8_4
    patHasHouseFast yRow_House_m8 {n0_8} (le_refl 5) (by omega)
    (fun _ => patHasHouseFast_sound) orbits8_complete cert_House_m8_yS3 cert_House_m8_check

end Erdos811
"""
    path = os.path.join(LEAN_DIR, "CertHouse678.lean")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(content)
    print(f"  Wrote {path} (m=6: bal={nb6}/{nr6}, n0={n0_6}; m=7: bal={nb7}/{nr7}, n0={n0_7}; m=8: bal={nb8}/{nr8}, n0={n0_8})")


def main():
    t0 = time.time()
    print("=== GENERATING FAST-KERNEL LEAN 4.33.1 ORBIT & CERTIFICATE MODULES ===", flush=True)
    orbits_map = {}
    for m in (5, 6, 7, 8):
        orbits = A.indep_enumerate_orbits(m)
        orbits_map[m] = orbits
        write_orbits_module(m, orbits)

    def load(fname, sub=None):
        with open(os.path.join(RESEARCH_DIR, fname), encoding="utf-8") as f:
            d = json.load(f)
        return d[sub] if sub is not None else d

    c_k4m_5 = load("cert_K4_minus_m5_rain_only.json")
    c_c5_5  = load("cert_C5_m5_rain_only.json")
    c_c5_6  = load("cert_C5_m6_purelp.json", "min_n0")
    c_c5_7  = load("cert_C5_m7_purelp.json", "min_n0")
    c_h_6   = load("cert_House_m6_purelp.json", "min_n0")
    c_h_7   = load("cert_House_m7_purelp.json", "sparse")
    c_h_8   = load("cert_House_m8_purelp.json")

    verify_rain_lean_match(c_k4m_5, orbits_map[5], "K4_minus")
    verify_rain_lean_match(c_c5_5,  orbits_map[5], "C5")
    verify_purelp_lean_match(c_c5_6, orbits_map[6], "C5")
    verify_purelp_lean_match(c_c5_7, orbits_map[7], "C5")
    verify_purelp_lean_match(c_h_6,  orbits_map[6], "House")
    verify_purelp_lean_match(c_h_7,  orbits_map[7], "House")
    verify_purelp_lean_match(c_h_8,  orbits_map[8], "House")

    write_cert_K4Minus5(c_k4m_5)
    write_cert_C5m5(c_c5_5)
    write_cert_C5m67(c_c5_6, c_c5_7)
    write_cert_House678(c_h_6, c_h_7, c_h_8)
    print(f"=== ALL 8 MODULES GENERATED & CROSS-CHECKED in {time.time() - t0:.2f}s ===")


if __name__ == "__main__":
    main()
