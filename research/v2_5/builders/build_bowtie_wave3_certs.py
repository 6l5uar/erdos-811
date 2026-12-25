#!/usr/bin/env python3
r"""
Builder / Exporter for Wave 3 Bowtie (m = 6) exact Flag5 + PSD certificates:
  research/v2_5/certs/cert_bowtie_w33_quantitative_and_m0.json

Exports 4 non-overlapping exact theorems (skipping Pure_nonW33_infeas which Wave 2
already certifies in cert_bowtie_nonW33_rain_psd.json):
  1. Bowtie_W33_ge_14_25     : unconditional W_cut(3,3) >= 14/25 (= 0.56) on all 1,057 orbits (64 PSD cuts)
  2. W33_and_M0_infeas       : W_cut(3,3) & M == 0 infeasible (13 PSD cuts)
  3. Bowtie_M0_K4free_infeas : Bowtie-free & M == 0 & K4-free infeasible (47 PSD cuts)
  4. Bowtie_K4free_M_ge_1_600: Bowtie-free & K4-free => M >= 1/600 (80 PSD cuts)

Every balance multiplier is stored by canonical rooted-4 + color key
  gammas_sparse: [[list(g), y_num_str, y_den_str], ...]
so the certificate bundle is 100% self-contained and independent of row ordering.

Usage:
  # Export from already-verified scratch JSONs:
  python research/v2_5/builders/build_bowtie_wave3_certs.py --export-from-scratch <scratch_dir>
"""
import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
V25_DIR = os.path.abspath(os.path.join(HERE, ".."))
RESEARCH_DIR = os.path.abspath(os.path.join(V25_DIR, ".."))
OUT_PATH = os.path.join(V25_DIR, "certs", "cert_bowtie_w33_quantitative_and_m0.json")

sys.path.insert(0, RESEARCH_DIR)
import flag5_core as fc


def export_from_scratch(scratch_dir: str):
    w33_path = os.path.join(scratch_dir, "EXACT_BOWTIE_W33_LB_CERT.json")
    m0_path = os.path.join(scratch_dir, "EXACT_BOWTIE_M6_FLAG5_CERTS.json")
    with open(w33_path, "r", encoding="utf-8") as f:
        w33_cert = json.load(f)
    with open(m0_path, "r", encoding="utf-8") as f:
        m0_certs = json.load(f)

    all_orbits = fc.enumerate_k5_orbits(6)
    bt_edges = fc.TARGET_GRAPHS["Bowtie"]
    bf_orbits = [o for o in all_orbits if not fc.has_rainbow_subgraph(o, bt_edges)]
    model = fc.Flag5Model(6, orbits=bf_orbits)
    assert model.num_types == 1057

    selected = [
        w33_cert,
        m0_certs["W33_and_M0_infeas"],
        m0_certs["Bowtie_M0_K4free_infeas"],
        m0_certs["Bowtie_K4free_M_ge_1_600"],
    ]

    bundle = {
        "schema": "erdos811.flag5_psd_bundle.v1",
        "m": 6,
        "target": "Bowtie",
        "num_bf_orbits": 1057,
        "farkas_convention": "obj_term + A_bal^T y - sum_k w_k * (L_b * S5_cut_k) >= min_slack > 0 (w_k > 0)",
        "theorems": {},
    }

    for cert in selected:
        cname = cert["name"]
        gammas_sparse = []
        for r, yn_s, yd_s in cert["y_bal"]:
            g = model.gammas[int(r)]
            gammas_sparse.append([list(g), str(yn_s), str(yd_s)])
        bundle["theorems"][cname] = {
            "name": cname,
            "m": 6,
            "target": "Bowtie",
            "mode": cert["mode"],
            "target_c": cert["target_c"],
            "allowed_count": cert["allowed_count"],
            "allowed_indices": cert["allowed_indices"],
            "lcm_by_block": cert["lcm_by_block"],
            "gammas_sparse": gammas_sparse,
            "cuts": cert["cuts"],
            "min_slack_exact": cert["min_slack_exact"],
        }

    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8", newline="\n") as f:
        json.dump(bundle, f)
    sz_mb = os.path.getsize(OUT_PATH) / (1024 * 1024)
    print(f"Exported {len(bundle['theorems'])} self-contained Bowtie Wave 3 certs -> {OUT_PATH} ({sz_mb:.2f} MB)")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--export-from-scratch",
        type=str,
        required=True,
        help="Directory containing EXACT_BOWTIE_W33_LB_CERT.json and EXACT_BOWTIE_M6_FLAG5_CERTS.json.",
    )
    args = parser.parse_args()
    export_from_scratch(args.export_from_scratch)


if __name__ == "__main__":
    main()
