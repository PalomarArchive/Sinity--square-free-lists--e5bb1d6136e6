from pathlib import Path

if not __debug__:
    raise RuntimeError("The checks require assertions.")
import json
from fractions import Fraction as F
from math import ceil
from hashlib import sha256

base = Path(__file__).parent.parent
inp = (base / "transfer/q.json").read_bytes()
out = (base / "prices/first.txt").read_bytes()
print(sha256(inp).hexdigest(), sha256(out).hexdigest())
q = json.loads(inp)
p = 13
H = 28
b = F(*q["beta"])
assert b == F(130143, 100000) and q["k0"] == 50
rho = F(3, 40)
m = {
    s: max([t["hi"]] + [ceil(1000000 * c / F(*w)) for c, w in zip(t["short"], q["W"])])
    for s, t in q["words"].items()
}
for target in ["012", "0102"]:
    t = q["words"][target]
    bound = max(
        [F(t["hi"], 10**6) - rho]
        + [n / F(*q["W"][k]) - (rho if k >= p else 0) for k, n in enumerate(t["short"])]
    )
    m[target] = ceil(10**6 * bound)
    print("net", target, m[target])
assert (m["012"], m["0102"]) == (926171, 765499)


def sqfree(w):
    return all(
        w[i : i + j] != w[i + j : i + 2 * j]
        for j in range(1, len(w) // 2 + 1)
        for i in range(len(w) - 2 * j + 1)
    )


def canon(s):
    return "".join(str(list(dict.fromkeys(s)).index(a)) for a in s)


def words(s, n):
    yield s
    if len(s) < n:
        for a in "012":
            if sqfree(s + a):
                yield from words(s + a, n)


rows = {}
for line in out.splitlines():
    c, a, l, t, d, r = map(int, line.split())
    y = "".join(str((t >> (2 * i)) & 3) for i in reversed(range(l)))
    assert t < 4**l and (c, a, y) not in rows and 0 <= d <= r
    rows[c, a, y] = d, r
keys = set()


def extend(s, n):
    yield s
    if n:
        for x in "012":
            w = s + x
            if not any(w[-j:] == w[-2 * j : -j] for j in range(1, len(w) // 2 + 1)):
                yield from extend(w, n - 1)


allY = list(extend("", H))
assert len(set(allY)) == len(allY)
print("Y count", len(allY), flush=True)
discount = [b ** (-i - 1) for i in range(H + 1)]
rat = {4: F(0), 5: F(0), 6: F(70, 1000), 9: F(64, 1000)}
for c, start in [(3, "012"), (4, "0102")]:
    active = []
    assert rho * (1 - b**-2) * b**20 > F(max(m.values()), 10**6)
    for u in words(start, 19):
        key = canon(u[-p:])
        assert (key in ("012", "0102")) == (len(u) == c)
        mass = F(m[key], 1000000)
        if len(u) <= 9 or mass > rho * (1 - b**-2) * b ** len(u):
            active.append((u, mass))
    rem = ceil(
        10**12
        * sum(mass * b ** (-2 * (len(u) - c)) for u, mass in active)
        * b ** (-H - 2)
        / (1 - b**-1)
    )
    # For each possible Z, enumerate U such that UZ is square-free.
    valid = {y: [] for y in allY}
    for u, _ in active:
        for uz in extend(u, H):
            valid[uz[len(u) :]].append(u)
    print(
        "shape, active, max, rem, matches",
        c,
        len(active),
        max(len(u) for u, _ in active),
        rem,
        sum(map(len, valid.values())),
        flush=True,
    )
    roots = {}
    for a in reversed(range(c, p + 1)):
        prices = {}
        for u, mass in active:
            r = len(u) - c
            cases = []
            for horizon, rate in rat.items():
                k = horizon - a - r
                if k >= 0:
                    cases.append(
                        (q["words"][canon(u)]["short"][k] / F(*q["W"][k]), rate)
                    )
            for h in range(1, H + 2):
                if a + r + h <= p:
                    continue
                credit = (1 - b ** -max(2, h)) * b ** (max(p, len(u) + h - 1) + 1 - h)
                basic = max(0, mass - rho * credit)
                upper = max([basic] + [v - rate * credit for v, rate in cases])
                scale = 10**12 * b ** (-2 * r - h)
                prices[u, h] = ceil(basic * scale) + ceil((upper - basic) * scale)
        # For each visible suffix Z, total contribution by predecessor.
        sums = {}
        for y, options in valid.items():
            h = len(y) + 1
            total = 0
            block = [0, 0, 0, 0]
            for u in options:
                value = prices.get((u, h), 0)
                total += value
                if len(y) < H:
                    block[int(u[-1])] += value
            sums[y] = [total - x for x in block]
        # Directly sum every retained suffix. At the cutoff there is no predecessor.
        vals = {}
        peak = [0] * (H + 1)
        for y in allY:
            t = rem + sums[y][3]
            z = y
            while z:
                t += sums[z[1:]][ord(z[0]) - 48]
                z = z[1:]
            vals[y] = t
            if t > peak[len(y)]:
                peak[len(y)] = t
        if a == p:
            roots[p] = max(ceil(x / (1 - f)) for x, f in zip(peak, discount))
        following = [ceil(roots[min(p, a + 1 + l)] * discount[l]) for l in range(H + 1)]
        # Maximize over all completions, without the parent recurrence.
        result = {}
        for y, v in vals.items():
            z = v + following[len(y)]
            for l in range(min(len(y), p - a) + 1):
                s = y[len(y) - l :]
                if result.get(s, 0) < z:
                    result[s] = z
        assert a != p or roots[p] == result[""]
        roots[a] = result[""]
        for y, r in result.items():
            keys.add((c, a, y))
            mul = b**-a / 10**6
            actual = (ceil(vals[y] * mul), ceil(r * mul))
            assert rows[c, a, y] == actual, (c, a, y, rows[c, a, y], actual)
    print("root", c, rows[c, c, ""], flush=True)
assert set(rows) == keys
print("all D and R match", len(keys), max(max(t) for t in rows.values()))
