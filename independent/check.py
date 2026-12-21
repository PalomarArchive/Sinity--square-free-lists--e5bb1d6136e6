from pathlib import Path
from os import environ

if not __debug__:
    raise RuntimeError("The checks require assertions.")
import subprocess, tempfile, json, math
from fractions import Fraction as F

base = Path(__file__).resolve().parent
q = json.loads((base / "../transfer/q.json").read_text())
with tempfile.TemporaryDirectory() as tmp:
    subprocess.run(
        [
            environ.get("CXX", "c++"),
            "-std=c++20",
            "-O3",
            "-ftrapv",
            str(base / "dfa.cpp"),
            "-o",
            tmp + "/dfa",
        ],
        check=True,
    )
    data = subprocess.run(
        [tmp + "/dfa"], check=True, text=True, stdout=subprocess.PIPE
    ).stdout.splitlines()
W = list(map(int, data[0].split()))
R = 40956113984280
assert q["W"] == [[w, R * 6] for w in W]
a, b = F(130177, 100000), F(130143, 100000)
assert F(*q["beta"]) == b and F(*q["upper"]) == a and q["k0"] == 50
assert F(1301769, 10**6) - b ** (-35) / (b - 1) >= b
seen = set()
diff = []
for line in data[1:]:
    s, *v = line.split()
    v = list(map(int, v))
    seen.add(s)
    w = q["words"][s]
    assert v[:50] == w["short"]
    d, L, H, P, N = v[51:]
    if s == "012":
        assert R == d
    l = h = 0
    if d:
        factor = F(R * 10**6, d)
        err = (a / b) ** 100 * b ** (-36) / (b - 1)
        l = max(
            0,
            math.floor(
                factor * (1 - (a / b) ** 84 * (1 - F(L, 10**8)) - err * F(P, 10**8))
            ),
        )
        h = math.ceil(
            factor * (1 + (a / b) ** 84 * (F(H, 10**8) - 1) + err * F(N, 10**8))
        )
    if l != w["lo"] or h != w["hi"]:
        diff.append((s, l, h, w["lo"], w["hi"]))
assert seen == set(q["words"])
print("W", len(W), "short", 50 * len(seen), "bounds differ", len(diff), diff[:10])
assert not diff
