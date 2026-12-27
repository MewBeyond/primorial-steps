"""Rebuild independent calculations without changing published records."""
from argparse import ArgumentParser
from pathlib import Path
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CASES = ("certificates", "independent", "extended", "selection",
         "spacing", "three", "conic", "grid", "transfer", "short", "inverse", "moduli", "sampling", "intervals",
         "boxes", "curve", "free", "returns", "translated", "frames", "reflection")
PROGRAMS = ("sweep", "four_census", "four_pairs", "four_tail", "four_outer")


def run(name, *args):
    print("Checking", name, flush=True)
    subprocess.run([sys.executable, "-B", str(HERE / (name+".py")), *args], check=True)


def compile_c(directory, cc):
    for name in PROGRAMS:
        exe = directory / (name + (".exe" if os.name == "nt" else ""))
        subprocess.run([*cc, "-O3", "-std=c11", str(HERE/(name+".c")), "-o", str(exe), "-lm"],
                       check=True)


def main():
    p = ArgumentParser(description=__doc__)
    choice = p.add_mutually_exclusive_group()
    choice.add_argument("--cc", nargs="+", help="C compiler with 128-bit integers, e.g. --cc zig cc")
    choice.add_argument("--programs", type=Path, help="use already compiled C programs")
    p.add_argument("--deep", action="store_true", help="also evaluate the largest order-five example")
    p.add_argument("--full", action="store_true",
                   help="also repeat both four-term searches and the entire 64-bit sweep")
    args = p.parse_args()
    if args.full and not (args.cc or args.programs):
        p.error("--full requires either --cc or --programs")
    for name in CASES:
        run(name, *(["--deep"] if args.deep and name == "spacing" else []))
    with tempfile.TemporaryDirectory() as tmp:
        directory = None
        if args.cc:
            directory = Path(tmp)
            compile_c(directory, args.cc)
        elif args.programs:
            directory = args.programs.resolve()
        if directory is None:
            run("check_sweep")
            run("check_four")
        else:
            full = ["--full"] if args.full else []
            exe = directory / ("sweep.exe" if os.name == "nt" else "sweep")
            run("check_sweep", "--program", str(exe), *full)
            run("check_four", "--programs", str(directory), *full)
    print("Matched arithmetic and coefficient records.")
    if not args.full:
        print("Large searches checked against recorded outputs only. Use --full for regeneration.")
    if not args.deep:
        print("Use --deep to repeat the largest order-five divisions.")


if __name__ == "__main__":
    main()
