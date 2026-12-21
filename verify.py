"""Regenerate both tables from source, compare them byte for byte, and check the bound."""

from pathlib import Path
from shutil import copyfile
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory


def main():
    if not __debug__:
        raise RuntimeError("The verification requires assertions.")
    source = Path(__file__).resolve().parent
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        for folder in ("transfer", "words", "prices"):
            (root / folder).mkdir()
        for rel in (
            "transfer/q.py",
            "transfer/q.cpp",
            "prices/fees.py",
            "words/check_inputs.py",
            "words/bellman.py",
            "words/bellman.cpp",
        ):
            copyfile(source / rel, root / rel)

        def check(*args):
            print("+", *args, flush=True)
            run([executable, "-I", *args], cwd=root, check=True)

        bounds = "transfer/q.json"
        prices = "prices/first.txt"
        check("transfer/q.py")
        check(
            "prices/fees.py", bounds, prices, "28", "4=0", "5=0", "6=0.070", "9=0.064"
        )
        for rel in (bounds, prices):
            if (root / rel).read_bytes() != (source / rel).read_bytes():
                raise RuntimeError(
                    f"The regenerated {rel} differs from the supplied table."
                )
            print("Reproduced", rel, flush=True)
        check("words/check_inputs.py", bounds, prices)
        check("words/bellman.py", bounds, prices, "160")


if __name__ == "__main__":
    main()
