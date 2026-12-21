"""All horizons, adaptive single coordinate."""

from pathlib import Path
from os import environ
from sys import argv
from tempfile import TemporaryDirectory
from subprocess import run
from fractions import Fraction as F
from math import ceil
import json

if not __debug__:
    raise RuntimeError("This proof requires assertions.")
a = json.loads(Path(argv[1]).read_text())
p = 13
w = [F(u, v) for u, v in a["W"]]
w0 = a["k0"]
upper = F(*a["upper"])
words = a["words"]
K = 10**8


def canon(s):
    d = {}
    return "".join(str(d.setdefault(x, len(d))) for x in s)


def enc(s):
    return sum(int(x) << (2 * i) for i, x in enumerate(canon(s[::-1])))


def entries(s):
    return [s + x for x in "012" if s + x in words]


S = sorted((s for s in words if len(set(s)) == 3), key=lambda s: (len(s), s))
N = len(S)
print("number of words", N, "stationary after", w0, "latest", S[-1], flush=True)
data = [N, w0, 75000, int(argv[3]) if len(argv) > 3 else 160]
for i, s in enumerate(S):
    data.extend((len(s), enc(s)))
L = [1 << ((K // t).bit_length() - 1) for t in w[:w0]]
for k in range(w0 + 1):
    if k < w0:
        num, den = (L[k + 1], L[k]) if k + 1 < w0 else (K, ceil(w[k + 1] * L[k]))
        data.extend((num, den, ceil(w[k] * L[k])))
    else:
        data.extend((upper.denominator, upper.numerator, K))
    for s in S:
        row = words[s]
        if k < w0:
            lo = hi = row["short"][k] * L[k]
            old = max([words[z]["short"][k] * L[k] for z in entries(s)] + [0])
        else:
            lo = row["lo"] * (K // 10**6)
            hi = row["hi"] * (K // 10**6)
            old = max([words[z]["hi"] * (K // 10**6) for z in entries(s)] + [0])
        data.extend((lo, old, hi))
prices = Path(argv[2]).read_text()
body = " ".join(map(str, data + [len(prices.splitlines())])) + "\n" + prices
with TemporaryDirectory() as t:
    exe = t + "/verify"
    run(
        [
            environ.get("CXX", "c++"),
            "-std=c++20",
            "-O3",
            "-g0",
            str(Path(__file__).with_suffix(".cpp")),
            "-o",
            exe,
        ],
        check=True,
    )
    run([exe, str(p)], input=body, text=True, check=True)
