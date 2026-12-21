"""Cross-check the reference table, payments and all comparison inequalities."""

from pathlib import Path
from subprocess import run
from sys import executable

if not __debug__:
    raise RuntimeError("The independent verifier requires assertions.")
root = Path(__file__).resolve().parent.parent
for script, inputs in (
    ("check.py", []),
    ("prices.py", []),
    ("adaptive.py", ["transfer/q.json", "prices/first.txt"]),
):
    print("Checking", script, flush=True)
    run(
        [executable, "-I", root / "independent" / script, *inputs], cwd=root, check=True
    )
