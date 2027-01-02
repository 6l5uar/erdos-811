#!/usr/bin/env python3
"""DAG-aware, memory-bounded Lean 4 build driver for GitHub Actions CI.

Builds the transitive Erdos811.* dependency closure of --targets in topological
order while guaranteeing that heavy modules (large data/bridge files or
decide+kernel shards) run exclusively (1 process at a time) so peak RAM stays
comfortably below the 16 GB ubuntu-latest limit.
"""

from __future__ import annotations

import argparse
import os
import pathlib
import re
import subprocess
import sys
import tarfile
import time
from collections import deque
from typing import Dict, List, Optional, Set, Tuple

IMPORT_RE = re.compile(r"^import\s+Erdos811\.([A-Za-z0-9_]+)", re.MULTILINE)

HEAVY_NAME_RE = re.compile(
    r"(QShard\d+_\d+|SOS3Snap|SOS3Data|SOS3Sound|CertK4Minus5|CertC5m|CertHouse"
    r"|OrbitsBridge|CertMatData|CertEvalData|QTreeData|DPLLHeavy|CoversData"
    r"|Covers[0-7]|Stage2B|DPLLCore|^C7m10DPLL$|TwoK3Bowtie|CkUniform|FlagBridge"
    r"|K4Ge9Core|K4m(9|10|11)"
    r"|(BM0K4|BW33|BK4M)(Check|Data|QTree|Rain|Bi)|Bowtie(M0K4Free|W33Ge1425|K4FreeM1600)TierA|K24m9PolygonRigidity|MultiEdgeAugmentingPacking)"
)

HEAVY_SIZE_BYTES = 50 * 1024


def mem_available_mb() -> Optional[float]:
    proc_meminfo = pathlib.Path("/proc/meminfo")
    if not proc_meminfo.exists():
        return None
    try:
        for line in proc_meminfo.read_text(encoding="utf-8", errors="ignore").splitlines():
            if line.startswith("MemAvailable:"):
                kb = int(line.split()[1])
                return kb / 1024.0
    except Exception:
        return None
    return None


def scan_library(lean_dir: pathlib.Path) -> Tuple[Dict[str, List[str]], Dict[str, pathlib.Path]]:
    src_dir = lean_dir / "Erdos811"
    if not src_dir.is_dir():
        raise FileNotFoundError(f"Missing Lean source directory: {src_dir}")

    deps: Dict[str, List[str]] = {}
    paths: Dict[str, pathlib.Path] = {}
    for f in sorted(src_dir.glob("*.lean")):
        mod = f.stem
        paths[mod] = f
        text = f.read_text(encoding="utf-8", errors="ignore")
        deps[mod] = sorted(set(IMPORT_RE.findall(text)))

    for mod, imps in deps.items():
        missing = [d for d in imps if d not in deps]
        if missing:
            raise ValueError(f"Module {mod} imports missing Erdos811 module(s): {missing}")

    return deps, paths


def compute_closure(targets: List[str], deps: Dict[str, List[str]]) -> Set[str]:
    unknown = [t for t in targets if t not in deps]
    if unknown:
        raise ValueError(f"Unknown target module(s): {unknown}")
    closure: Set[str] = set()
    stack = list(targets)
    while stack:
        m = stack.pop()
        if m in closure:
            continue
        closure.add(m)
        for d in deps[m]:
            if d not in closure:
                stack.append(d)
    return closure


def is_heavy(mod: str, path: pathlib.Path) -> bool:
    if HEAVY_NAME_RE.search(mod):
        return True
    try:
        return path.stat().st_size > HEAVY_SIZE_BYTES
    except OSError:
        return False


def is_already_built(lean_dir: pathlib.Path, mod: str) -> bool:
    trace_file = lean_dir / ".lake" / "build" / "lib" / "lean" / "Erdos811" / f"{mod}.trace"
    return trace_file.is_file()


def check_acyclic(nodes: Set[str], deps: Dict[str, List[str]]) -> List[str]:
    in_deg: Dict[str, int] = {m: 0 for m in nodes}
    rev: Dict[str, List[str]] = {m: [] for m in nodes}
    for m in nodes:
        for d in deps[m]:
            if d in nodes:
                in_deg[m] += 1
                rev[d].append(m)
    q = deque(sorted(m for m, deg in in_deg.items() if deg == 0))
    order: List[str] = []
    while q:
        u = q.popleft()
        order.append(u)
        for v in sorted(rev[u]):
            in_deg[v] -= 1
            if in_deg[v] == 0:
                q.append(v)
    if len(order) != len(nodes):
        remaining = sorted(nodes - set(order))
        raise ValueError(f"Dependency cycle detected among modules: {remaining[:20]}")
    return order


def collect_module_artifacts(lean_dir: pathlib.Path, mod: str) -> List[pathlib.Path]:
    files: List[pathlib.Path] = []
    prefix = f"{mod}."
    for subdir in (
        lean_dir / ".lake" / "build" / "lib" / "lean" / "Erdos811",
        lean_dir / ".lake" / "build" / "ir" / "Erdos811",
    ):
        if not subdir.is_dir():
            continue
        for f in sorted(subdir.glob(f"{mod}.*")):
            if f.is_file() and f.name.startswith(prefix):
                files.append(f)
    return files


def pack_artifacts(lean_dir: pathlib.Path, mods: List[str], tar_path: pathlib.Path) -> None:
    tar_path.parent.mkdir(parents=True, exist_ok=True)
    count = 0
    total_bytes = 0
    with tarfile.open(tar_path, "w") as tf:
        for mod in sorted(set(mods)):
            for fp in collect_module_artifacts(lean_dir, mod):
                rel = fp.relative_to(lean_dir).as_posix()
                tf.add(fp, arcname=rel)
                count += 1
                total_bytes += fp.stat().st_size
    print(
        f"[PACK] Wrote {tar_path} ({len(set(mods))} modules, {count} files, "
        f"{total_bytes / (1024 * 1024):.1f} MB)",
        flush=True,
    )


def format_mem() -> str:
    avail = mem_available_mb()
    if avail is None:
        return "MemAvail=n/a"
    return f"MemAvail={avail:.0f}MB"


def terminate_running(running: Dict[str, Tuple[subprocess.Popen, float]]) -> None:
    for mod, (proc, _) in running.items():
        if proc.poll() is None:
            print(f"[ABORT] Terminating in-flight build for Erdos811.{mod}", flush=True)
            proc.terminate()
    for _, (proc, _) in running.items():
        try:
            proc.wait(timeout=10)
        except Exception:
            proc.kill()


def build_modules(
    lean_dir: pathlib.Path,
    todo: Set[str],
    deps: Dict[str, List[str]],
    paths: Dict[str, pathlib.Path],
    workers: int,
    dry_run: bool,
) -> List[str]:
    order = check_acyclic(todo, deps)
    heavy_set = {m for m in todo if is_heavy(m, paths[m])}
    light_set = todo - heavy_set
    print(
        f"[PLAN] To build: {len(todo)} modules "
        f"(heavy/exclusive={len(heavy_set)}, light/parallel(w={workers})={len(light_set)})",
        flush=True,
    )
    if dry_run:
        heavy_sample = [m for m in order if m in heavy_set]
        print(f"[DRY-RUN] Heavy modules ({len(heavy_sample)}): {', '.join(heavy_sample)}")
        return order

    remaining = set(todo)
    completed: Set[str] = set()
    built_list: List[str] = []
    running: Dict[str, Tuple[subprocess.Popen, float]] = {}

    def spawn_build(mod: str) -> subprocess.Popen:
        return subprocess.Popen(
            ["lake", "build", "--wfail", f"Erdos811.{mod}"],
            cwd=str(lean_dir),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
        )

    def wait_one(mod: str, proc: subprocess.Popen, start: float) -> None:
        out, _ = proc.communicate()
        elapsed = time.monotonic() - start
        tag = "HEAVY" if mod in heavy_set else "LIGHT"
        idx = len(completed) + 1
        if proc.returncode != 0:
            print(
                f"[FAIL {idx}/{len(todo)}] [{tag}] Erdos811.{mod} "
                f"rc={proc.returncode} ({elapsed:.1f}s, {format_mem()})",
                flush=True,
            )
            if out:
                print(out, flush=True)
            raise RuntimeError(f"lake build --wfail Erdos811.{mod} failed with exit code {proc.returncode}")
        completed.add(mod)
        built_list.append(mod)
        print(
            f"[OK {idx}/{len(todo)}] [{tag}] Erdos811.{mod} ({elapsed:.1f}s, {format_mem()})",
            flush=True,
        )

    def reap_finished() -> bool:
        finished = [m for m, (p, _) in running.items() if p.poll() is not None]
        for m in sorted(finished):
            proc, start = running.pop(m)
            wait_one(m, proc, start)
        return bool(finished)

    try:
        while remaining or running:
            ready = sorted(
                m
                for m in remaining
                if all((d not in todo) or (d in completed) for d in deps[m])
            )
            ready_heavy = [m for m in ready if m in heavy_set]
            ready_light = [m for m in ready if m in light_set]

            # If a heavy module is ready, drain running light jobs and run 1 heavy exclusively.
            if ready_heavy:
                if running:
                    # Wait for all currently running light workers to exit cleanly first.
                    for m in sorted(list(running.keys())):
                        proc, start = running.pop(m)
                        wait_one(m, proc, start)
                mod = ready_heavy[0]
                remaining.remove(mod)
                start = time.monotonic()
                print(
                    f"[START] [HEAVY] Erdos811.{mod} ({format_mem()})",
                    flush=True,
                )
                proc = spawn_build(mod)
                wait_one(mod, proc, start)
                continue

            # Otherwise fill up to `workers` concurrent light builds.
            launched = False
            while len(running) < workers and ready_light:
                mod = ready_light.pop(0)
                remaining.remove(mod)
                start = time.monotonic()
                print(
                    f"[START] [LIGHT] Erdos811.{mod} (in-flight={len(running)+1}/{workers}, {format_mem()})",
                    flush=True,
                )
                running[mod] = (spawn_build(mod), start)
                launched = True

            if running:
                if not reap_finished() and not launched:
                    time.sleep(0.5)
                else:
                    # Give tight loops a tiny breather only if nothing finished.
                    continue
            elif remaining:
                raise RuntimeError(f"Deadlock: {len(remaining)} remaining modules but none ready")
    except Exception:
        if running:
            terminate_running(running)
        raise

    return built_list


def main() -> int:
    parser = argparse.ArgumentParser(description="DAG-aware memory-bounded Lean 4 CI builder")
    parser.add_argument("--lean-dir", default="lean", help="Path to Lean project root")
    parser.add_argument("--targets", nargs="+", required=True, help="Erdos811 module names (without prefix)")
    parser.add_argument("--workers", type=int, default=2, help="Max concurrent light module builds")
    parser.add_argument("--pack-tar", default=None, help="Output tar path for built artifacts")
    parser.add_argument(
        "--pack-all",
        action="store_true",
        help="Pack all modules in target closure instead of only newly built ones",
    )
    parser.add_argument("--dry-run", action="store_true", help="Print plan without running lake")
    args = parser.parse_args()

    if args.workers < 1:
        raise ValueError("--workers must be >= 1")

    lean_dir = pathlib.Path(args.lean_dir).resolve()
    deps, paths = scan_library(lean_dir)
    closure = compute_closure(args.targets, deps)
    already_built = {m for m in closure if is_already_built(lean_dir, m)}
    todo = closure - already_built

    print(
        f"[INIT] Targets={len(args.targets)} | Closure={len(closure)} | "
        f"AlreadyBuilt={len(already_built)} | Todo={len(todo)} | {format_mem()}",
        flush=True,
    )

    if todo:
        t0 = time.monotonic()
        built = build_modules(lean_dir, todo, deps, paths, args.workers, args.dry_run)
        if not args.dry_run:
            print(
                f"[DONE] Built {len(built)} modules in {time.monotonic() - t0:.1f}s",
                flush=True,
            )
    else:
        built = []
        print("[DONE] Nothing to build (all target closure modules already built).", flush=True)

    if args.pack_tar and not args.dry_run:
        to_pack = sorted(closure) if args.pack_all else sorted(built)
        pack_artifacts(lean_dir, to_pack, pathlib.Path(args.pack_tar))

    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"[ERROR] {exc}", file=sys.stderr, flush=True)
        sys.exit(1)
