"""Independent mixed Bellman verification. Arguments are q.json and first.txt."""

from pathlib import Path
from os import environ

if not __debug__:
    raise RuntimeError("The checks require assertions.")
from fractions import Fraction as F
from hashlib import sha256
from tempfile import TemporaryDirectory
from subprocess import run
import json, math, sys

here = Path(__file__).resolve().parent


def read(p):
    t = Path(p).read_bytes()
    print(Path(p).name, sha256(t).hexdigest(), flush=True)
    return t


data = json.loads(read(sys.argv[1]))
prices = read(sys.argv[2]).decode()
source = read(here / "adaptive.cpp")
J = 50
K = 10**8
assert data["k0"] == J
W = [F(*w) for w in data["W"]]
U = F(*data["upper"])
assert U == F(130177, 100000)


def scale(w):
    v = 1
    assert v * w <= K
    while 2 * v * w <= K:
        v *= 2
    return v


L = list(map(scale, W[:J]))
fact = [F(L[j + 1], L[j]) for j in range(J - 1)] + [
    F(K, math.ceil(W[J] * L[J - 1])),
    1 / U,
]
units = [math.ceil(v * w) for v, w in zip(L, W)] + [K]
assert max(units) <= K and all(max(x.numerator, x.denominator) <= K for x in fact)
records = data["words"]


def legal(s):
    return all(
        s[i : i + k] != s[i + k : i + 2 * k]
        for k in range(1, len(s) // 2 + 1)
        for i in range(len(s) + 1 - 2 * k)
    )


def gen(s):
    if len(s) >= 3:
        yield s
    if len(s) < 13:
        for a in "012"[: len(set(s)) + 1]:
            if legal(s + a):
                yield from gen(s + a)


assert set(records) == set(gen(""))
assert all(x >= y for x, y in zip(records["012"]["short"], records["010"]["short"]))
assert records["012"]["lo"] >= records["010"]["hi"]
names = [s for s in records if len(set(s)) == 3]
inp = [str(len(names))]
for s in names:
    t = records[s]
    assert len(t["short"]) == J and t["short"][0] == 1
    assert 0 <= t["lo"] <= t["hi"]
    values = [x * y for x, y in zip(L, t["short"])] + [100 * t["lo"], 100 * t["hi"]]
    assert min(values) >= 0 and max(values) <= 101000000
    inp.append(" ".join([s] + list(map(str, values))))
for f, u in zip(fact, units):
    inp.append(f"{f.numerator} {f.denominator} {u}")
assert len(prices.splitlines()) == 2580
inp.append(prices)
with TemporaryDirectory() as work:
    exe = work + "/independent"
    run(
        [
            environ.get("CXX", "c++"),
            "-std=c++20",
            "-O3",
            "-g0",
            "-Wall",
            "-Wextra",
            "-x",
            "c++",
            "-",
            "-o",
            exe,
        ],
        input=source,
        cwd=work,
        check=True,
    )
    run([exe], input="\n".join(inp), text=True, cwd=work, check=True)
