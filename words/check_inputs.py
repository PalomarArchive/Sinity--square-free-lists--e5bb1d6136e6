"""Small independent invariant checks for the mixed Bellman verifier's inputs."""

from sys import argv
from fractions import Fraction
from pathlib import Path
from math import ceil
from hashlib import sha256
import json

if not __debug__:
    raise RuntimeError("This proof requires assertions.")
q, fees = map(Path, argv[1:3])
for f in (
    q,
    fees,
    Path(__file__).with_name("bellman.cpp"),
    Path(__file__).with_name("bellman.py"),
):
    print(f.name, sha256(f.read_bytes()).hexdigest())
d = json.loads(q.read_text())
S = d["words"]
assert S["012"]["lo"] >= S["010"]["hi"]
assert all(x >= y for x, y in zip(S["012"]["short"], S["010"]["short"], strict=True))


def canon(s):
    a = {}
    return "".join(str(a.setdefault(x, len(a))) for x in s)


def enc(s):
    return int(canon(s), 4)


def squarefree(s):
    return all(
        s[j - k : j] != s[j : j + k]
        for j in range(1, len(s))
        for k in range(1, min(j, len(s) - j) + 1)
    )


V = {""}
for n in range(1, 14):
    V = {w + c for w in V for c in "012" if squarefree(w + c)}
    if n < 3:
        continue
    P = {canon(w) for w in V}
    assert P == {w for w in S if len(w) == n}
    assert len({enc(w[::-1]) for w in P}) == len(P)
    for s in P:
        assert S[s]["short"][0] == 1
        if n < 13 and len(set(s)) == 3:
            for j, t in enumerate(S[s]["short"][1:]):
                assert t == sum(S[s + x]["short"][j] for x in "012" if s + x in S)
K = 10**8
assert d["k0"] == 50
assert Fraction(*d["upper"]) == Fraction(130177, 100000)
W = [Fraction(*pair) for pair in d["W"]]
assert len(W) >= 51
for i in range(50):
    l = 1 << ((K // W[i]).bit_length() - 1)
    assert l * W[i] <= K < 2 * l * W[i] and ceil(W[i + 1] * l) < 2 * K
P = {}
for line in fees.read_text().splitlines():
    c, a, n, y, d, r = map(int, line.split())
    assert c in (3, 4) and c <= a <= 13 and n <= 13 - a and 0 <= y < 4**n
    assert 0 <= d <= r <= 10**6
    assert (c, a, n, y) not in P
    P[c, a, n, y] = d, r
assert len(P) == 2580
print(
    "prices",
    len(P),
    "maxima",
    max(t[0] for t in P.values()),
    max(t[1] for t in P.values()),
)
print("PASS A>=B, all short reference checks, canonical history coverage and units")
