#!/usr/bin/env python3
"""Check the published Lean sources and optionally rebuild them without project objects."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
V = ROOT / "verification"
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check_paper(output):
    theorems = re.findall(r"^theorem (\w+)\b", (ROOT / "Paper.lean").read_text(), re.M)
    require(len(theorems) == 10, "Paper theorem count")
    for thm in theorems:
        m = re.search(r"'Paper\." + thm + r"' depends on axioms: \[(.*?)\]", output)
        require(m and set(m[1].split(", ")) == AXIOMS, "Unexpected paper axioms " + thm)


def sources():
    main = (V / "modules.txt").read_text().splitlines()
    extra = (V / "supplement.txt").read_text().splitlines()
    hashes = {}
    for line in (V / "SOURCES.sha256").read_text().splitlines():
        h, path = line.split("  ", 1)
        require(path not in hashes and not Path(path).is_absolute() and ".." not in Path(path).parts, path)
        hashes[path] = h
        p = ROOT / path
        require(not p.is_symlink() and digest(p) == h, "Source digest mismatch " + path)
    expected = {"TreeAudit.lean", "Acceptance.lean"} | {
        p.relative_to(ROOT).as_posix() for folder in ("TreeAudit", "supplement")
        for p in (ROOT/folder).rglob("*.lean")
    }
    require(len(main) == 1351 and len(extra) == 12 and main[-1] == "TreeAudit.lean", "File counts")
    require(len(expected) == len(main) + len(extra) and set(main + extra) == expected, "Source list")
    require({k for k in hashes if k.endswith(".lean")} == expected | {"Paper.lean"}, "Missing source digest")
    check_paper((V / "paper.log").read_text())
    receipts = list(csv.DictReader((V / "compiled.csv").read_text().splitlines()))
    require(len(receipts) == len(main) and {r["module"] for r in receipts} == set(main), "Receipt names")
    seen = set()
    for row in receipts:
        f = row["module"]
        require(row["source_sha256"] == hashes[f] and row["exit_code"] == "0", "Build receipt " + f)
        log = {"TreeAudit.lean": V / "root.log", "Acceptance.lean": V / "acceptance.log"}.get(
            f, V / "diagnostics" / (f.replace("/", ".") + ".log"))
        data = log.read_bytes() if log.exists() else b""
        require(hashlib.sha256(data).hexdigest() == row["output_sha256"], "Compiler output " + f)
    report = (V / "supplement.log").read_text()
    for f in extra:
        require("PASS " + Path(f).name + " " + hashes[f] in report, "Missing receipt " + f)
    for f in main + extra + ["Paper.lean"]:
        text = (ROOT / f).read_text(encoding="utf-8")
        code = re.sub(r'"(?:[^"\\]|\\.)*"', '""', text)  # Exclude messages printed by the auditor.
        require(not re.search(r"\b(sorry|sorryAx|admit|native_decide|skipKernelTC|unsafe|implemented_by|extern)\b|^axiom\s+",
                              code, re.M), "Unexpected marker in " + f)
        for dep in re.findall(r"^import ([A-Za-z][\w.]*)", text, re.M):
            require(dep.startswith(("Mathlib.", "Lean.")) or dep in seen, f"{f}: missing {dep}")
        seen.add(f.removeprefix("supplement/")[:-5].replace("/", "."))
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    pkgs = {p["name"]: p for p in lock["packages"]}
    require(pkgs["mathlib"]["rev"] == MATHLIB and len(pkgs) == 9, "Mathlib pin")
    require(all(p["type"] == "git" and re.fullmatch("[0-9a-f]{40}", p["rev"]) for p in pkgs.values()), "Dependency pin")
    for name in ["one_extra", "all_depths", "binary_form", "optimal_slack", "sharp_binary_form"]:
        for fn in ["root.log", "acceptance.log"]:
            m = re.search(r"'TreeAudit\." + name + r"' depends on axioms: \[(.*?)\]", (V / fn).read_text())
            require(m and set(m[1].split(", ")) == AXIOMS, "Unexpected recorded axioms " + name)
    print("Matched 1,351 source files, 12 supplements, Paper.lean, build receipts and import order.", flush=True)
    return main, extra, pkgs


def build(files, pkgs):
    if not os.environ.get("LEAN_PATH"):
        raise SystemExit("Run in the project root with lake env python3 tools/verify.py --full")
    lean = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()) / "bin" / "lean"
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    require("version 4.19.0," in version, version)
    print(version, flush=True)
    for name, info in pkgs.items():
        path = ROOT / ".lake/packages" / name
        rev = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
        require(rev == info["rev"], f"{name} revision mismatch")
    # Only use library roots of the nine pinned third-party packages.
    libs = [str((ROOT / ".lake/packages" / name / ".lake/build/lib/lean").resolve()) for name in pkgs]
    for lib in libs:
        require(not any((Path(lib)/x).exists() for x in ("TreeAudit", "TreeAudit.olean", "Acceptance.olean")),
                "Project cache inside dependency " + lib)
    with tempfile.TemporaryDirectory(prefix="monotone-tree-") as tmp:
        tmp = Path(tmp)
        out = tmp / "objects"
        (out / "TreeAudit").mkdir(parents=True)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *libs]))
        for i, name in enumerate(files, 1):
            rel = Path(name.removeprefix("supplement/"))
            source = tmp / rel
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes((ROOT / name).read_bytes())
            print(f"[{i}/{len(files)}] {name}", flush=True)
            start = time.monotonic()
            proc = subprocess.run([lean, "-j1", "-s65536", "-o", out / rel.with_suffix(".olean"), rel],
                                  cwd=tmp, env=env, check=True,
                                  stdout=subprocess.PIPE if name == "Paper.lean" else None, text=True)
            if name == "Paper.lean":
                print(proc.stdout)
                check_paper(proc.stdout)
            print(f"PASS {name} {time.monotonic()-start:.1f}s", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--full", action="store_true", help="Rebuild all 1,364 Lean sources in an empty directory")
    mode.add_argument("--smoke", action="store_true", help="Only test the toolchain and the statement bridge")
    args = cli.parse_args()
    core, supplement, packages = sources()
    if args.full:
        build(core + supplement + ["Paper.lean"], packages)
    elif args.smoke:
        build(["TreeAudit/Tree.lean", "TreeAudit/Original.lean", *supplement[:9]], packages)
    else:
        print("Source and receipt check only. Lean was not run.")


if __name__ == "__main__":
    main()
