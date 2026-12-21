"""Build the proof in small topological batches with the pinned Lake project."""

import argparse
import os
from pathlib import Path
import subprocess


def modules():
    ordered = []
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        source = Path(*name.split(".")).with_suffix(".lean")
        with source.open(encoding="utf-8") as stream:
            for line in stream:
                if line.startswith("public import SquareFree."):
                    visit(line.split()[2])
                elif line.strip() and not line.startswith(("module", "public import ")):
                    break
        ordered.append(name)

    visit("SquareFree")
    return ordered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", type=int, default=2, help="proof modules per batch")
    args = parser.parse_args()
    if args.j < 1:
        parser.error("-j must be positive")
    os.chdir(Path(__file__).resolve().parent)
    targets = modules()
    for start in range(0, len(targets), args.j):
        batch = targets[start:start + args.j]
        print(f"[{start + 1}–{start + len(batch)}/{len(targets)}]", *batch, flush=True)
        subprocess.run(["lake", "build", *batch], check=True)
    subprocess.run(["lake", "build", "Challenge", "Solution"], check=True)
    subprocess.run(["lake", "env", "lean", "-j2", "Check.lean"], check=True)


if __name__ == "__main__":
    main()
