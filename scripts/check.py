"""Replay the selected Lean modules serially using a fresh directory of imports."""
import argparse
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^(?:public )?import (?:all )?(FisherKPP(?:\.\w+)*)\s*$", re.M)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXCLUDED = re.compile(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|extern|run_tac|run_cmd)\b")
AXIOMS = re.compile(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])")


def check(name, source, target, env):
    body = (ROOT / source).read_text(encoding="utf-8")
    if match := EXCLUDED.search(body):
        raise SystemExit(f"{source}: disallowed token {match[0]}")
    expected = re.findall(r"^#print axioms (\S+)", body, re.M)
    if name != "FisherKPP" and not expected:
        raise SystemExit(f"{name}: include axiom checks")
    cmd = ["lean", "-j1", "-R", ".", "-o", str(target), str(source)]
    if sys.platform == "darwin":
        cmd = ["/usr/bin/time", "-l"] + cmd
    elif sys.platform == "linux" and Path("/usr/bin/time").exists():
        cmd = ["/usr/bin/time", "-v"] + cmd
    start = time.monotonic()
    run = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         text=True, env=env, cwd=ROOT)
    elapsed = time.monotonic() - start
    out = run.stdout
    if run.returncode or re.search(r"(?:error|warning):|sorryAx", out):
        raise SystemExit(f"{name} failed\n{out}")
    audits = AXIOMS.findall(out)
    if len(audits) != len(expected):
        raise SystemExit(f"{name}: incomplete audit\n{out}")
    for short, (full, axioms) in zip(expected, audits):
        if full != short and not full.endswith("." + short):
            raise SystemExit(f"{name}: expected {short}, found {full}")
        if set(axioms.replace(",", " ").split()) - ALLOWED:
            raise SystemExit(f"{name}: unexpected dependency of {full}: {axioms}")
    stats = [f"{elapsed:.2f} s", f"{len(audits)} audits"]
    if sys.platform == "darwin":
        for label in ("maximum resident set size", "peak memory footprint", "swaps"):
            value = re.search(r"(\d+)\s+" + label, out)
            if value:
                stats.append(f"{label}={value[1]}")
    elif value := re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", out):
        stats.append(f"RSS_KiB={value[1]}")
    print(f"PASS {name} | " + " | ".join(stats), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="Module names, e.g. FisherKPP.LongTaylor")
    parser.add_argument("--output", type=Path, help="Keep products in a new directory")
    args = parser.parse_args()
    files = sorted((ROOT / "FisherKPP").rglob("*.lean"))
    files += [ROOT / "FisherKPP.lean"]
    sources = {".".join(f.relative_to(ROOT).with_suffix("").parts): f.relative_to(ROOT)
               for f in files if f.is_file()}
    graph = {m: IMPORT.findall((ROOT / p).read_text(encoding="utf-8"))
             for m, p in sources.items()}
    order = list(TopologicalSorter(graph).static_order())
    selected = set(args.modules or ["FisherKPP"])
    for m in reversed(order):
        if m in selected:
            selected.update(graph.get(m, ()))
    if selected - sources.keys():
        raise SystemExit(f"Missing modules: {sorted(selected - sources.keys())}")
    if not args.modules and sources.keys() - selected:
        raise SystemExit(f"Missing from FisherKPP.lean: {sorted(sources.keys() - selected)}")
    with TemporaryDirectory(prefix="fisher-check-") as temp:
        dest = (args.output or Path(temp) / "lib").resolve()
        dest.mkdir(parents=True, exist_ok=False)
        path = os.pathsep.join(filter(None, (str(dest), os.getenv("LEAN_PATH"))))
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=path)
        for m in order:
            if m in selected:
                target = dest / sources[m].with_suffix(".olean")
                target.parent.mkdir(parents=True, exist_ok=True)
                check(m, sources[m], target, env)
    print(f"Verified {len(selected)} modules.")


if __name__ == "__main__":
    main()
