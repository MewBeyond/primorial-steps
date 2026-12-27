"""Compile serially in a clean object tree. Replay every declaration in a fresh kernel."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean"
REPORT = ROOT / "checks" / "lean.txt"
FLAGS = ["-j1", "--trust=0", "-DwarningAsError=true"]
IMPORT = re.compile(r"^import ([\w.]+)$", re.MULTILINE)


def fail(message):
    raise SystemExit(message)


def execute(command, env):
    p = subprocess.run(command, cwd=SOURCE, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if p.returncode:
        print(p.stdout, file=sys.stderr)
        fail(f"Command failed with exit code {p.returncode}")
    return p.stdout.replace("\r\n", "\n")


def order():
    inputs = {p.stem: p for p in SOURCE.glob("Steps.lean")}
    inputs.update({"Steps." + p.stem: p for p in (SOURCE / "Steps").glob("*.lean")})
    active, done = set(), []

    def visit(name):
        if name in active:
            fail(f"Cyclic import at {name}")
        if name in done:
            return
        if name not in inputs:
            fail(f"No local source for {name}")
        active.add(name)
        for module in IMPORT.findall(inputs[name].read_text(encoding="utf-8")):
            if module.startswith("Steps."):
                visit(module)
            elif not module.startswith("Mathlib."):
                fail(f"Unexpected import {module}")
        done.append(name)
        active.remove(name)

    visit("Steps")
    if set(done) != set(inputs):
        fail("Unreachable module in the source tree")
    return [inputs[name].relative_to(SOURCE) for name in done]


def build(args, directory):
    base = os.environ.copy()
    base["LEAN_NUM_THREADS"] = "2"
    paths = []
    for p in base.get("LEAN_PATH", "").split(os.pathsep):
        if not p:
            continue
        dep = Path(p).resolve()
        if (dep / "Steps.olean").exists() or (dep / "Steps").is_dir():
            continue
        if dep.is_dir() and dep != SOURCE:
            paths.append(str(dep))
    if not any((Path(p) / "Mathlib" / "NumberTheory" / "Primorial.olean").is_file() for p in paths):
        fail("Provide the pinned Mathlib objects with LEAN_PATH or use lake env.")
    base["LEAN_PATH"] = os.pathsep.join(paths)
    info = execute([args.lean, "--version"], base)
    if "version 4.24.0," not in info:
        fail("Expected Lean 4.24.0")
    env = base.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(directory), *paths])
    lines = ["Lean 4.24.0, Mathlib v4.24.0", "Serial build, trust level 0, warnings fatal."]
    for item in order():
        dst = directory / item.with_suffix(".olean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        print("Checking", item.as_posix(), flush=True)
        out = execute([args.lean, *FLAGS, "-o", str(dst), item.as_posix()], env)
        if out.strip() or not dst.is_file():
            fail(f"Unexpected compiler output for {item.name}\n{out}")
        lines.append("OK " + item.as_posix())
    print("Replaying all project declarations", flush=True)
    proof = execute([args.lean, *FLAGS, "--run", "Kernel.lean", str(directory)], base)
    if "Replayed " not in proof:
        fail("Missing kernel report")
    print(proof, end="", flush=True)
    lines.extend(proof.rstrip().splitlines())
    text = "\n".join(lines) + "\n"
    if args.record:
        REPORT.write_text(text, encoding="utf-8", newline="\n")
    if text != REPORT.read_text(encoding="utf-8"):
        fail("The fresh kernel report differs from the checked report")
    print("Matched checks/lean.txt")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--build", type=Path, help="retain objects in a new directory")
    parser.add_argument("--record", action="store_true", help="refresh the checked report")
    options = parser.parse_args()
    if options.build:
        target = options.build.resolve()
        target.mkdir(parents=True, exist_ok=False)
        build(options, target)
    else:
        with tempfile.TemporaryDirectory(prefix="steps-") as tmp:
            build(options, Path(tmp).resolve())
