"""Reconstruct the ternary continuation bounds and exact values for short extensions."""

from pathlib import Path
from os import environ
from subprocess import run
from tempfile import TemporaryDirectory
from sys import argv
from fractions import Fraction as F
from math import floor, ceil
import json

if not __debug__:
    raise RuntimeError("This proof requires assertions.")
here = Path(__file__).resolve().parent
with TemporaryDirectory() as t:
    exe = t + "/q"
    run(
        [
            environ.get("CXX", "c++"),
            "-std=c++20",
            "-O3",
            "-g0",
            "-DB=36",
            str(here / "q.cpp"),
            "-o",
            exe,
        ],
        check=True,
    )
    raw = run([exe], check=True, text=True, stdout=-1).stdout.splitlines()
b, k0, m, t, D, R = map(int, raw[0].split())
a, u, beta = F(1301769, 10**6), F(1301770, 10**6), F(130143, 10**5)
assert b == 36 and k0 + 13 <= 2 * b + 1 and a - beta ** (1 - b) / (beta - 1) >= beta
tail = beta ** (-b) / (beta - 1) * (u / beta) ** t
stretch = (u / beta) ** m
words = {}
for row in raw[2:]:
    s, *values = row.split()
    d, lo, hi, pos, neg, *short = map(int, values)
    assert len(short) == k0 and s not in words and short[0] == 1
    if d:
        L = F(R, d) * (1 - (1 - F(lo, D)) * stretch - F(pos, D) * tail)
        H = F(R, d) * (1 + (F(hi, D) - 1) * stretch + F(neg, D) * tail)
        assert L <= H
    else:
        L = H = 0
    words[s] = dict(lo=max(0, floor(L * 10**6)), hi=ceil(H * 10**6), short=short)


def gen(s):
    if len(s) >= 3:
        yield s
    if len(s) < 13:
        for a in "012"[: 1 + len(set(s))]:
            w = s + a
            if all(w[-i:] != w[-2 * i : -i] for i in range(1, len(w) // 2 + 1)):
                yield from gen(w)


assert set(words) == set(gen(""))
W = [[int(x), 6 * R] for x in raw[1].split()]
assert len(W) == 2 * b + 2
res = {
    "k0": k0,
    "W": W,
    "words": words,
    "beta": [beta.numerator, beta.denominator],
    "upper": [u.numerator, u.denominator],
}
print(
    "words",
    len(words),
    "max width",
    max((r["hi"] - r["lo"], s) for s, r in words.items()),
    "012",
    words["012"],
    flush=True,
)
(here / "q.json").write_text(json.dumps(res, sort_keys=True, indent=1) + "\n")
