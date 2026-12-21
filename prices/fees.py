"""Exact upper bounds for mixed-square fees, given certified bounds on F/W.

Input q.json records forward canonical words and continuation bounds in millionths.
All arithmetic used for inequalities is integer or rational. No third-party modules.
"""

from fractions import Fraction as Q
from pathlib import Path
import json
import sys

P = 13
BETA = Q(130143, 100000)
RHO = Q(3, 40)
SCALE = 10**12
MICRO = 10**6
START = {3: bytes([0, 1, 2]), 4: bytes([0, 1, 0, 2])}


def ceil(z):
    return -(-z.numerator // z.denominator)


def up(n, r):
    """ceil(n*r) for nonnegative integer n and positive rational r."""
    return (n * r.numerator + r.denominator - 1) // r.denominator


def canon(w):
    ids = {}
    return "".join(str(ids.setdefault(a, len(ids))) for a in w)


def grow(words):
    """Append letters, skipping any new square. The input words are square-free."""
    for word in words:
        for x in range(3):
            z = word + bytes([x])
            if all(z[-q:] != z[-2 * q : -q] for q in range(1, len(z) // 2 + 1)):
                yield z


def caps(data):
    """Net terminal caps in millionths, including the r=0 terminal credit."""
    k0 = data["k0"]
    W = [Q(a, b) for a, b in data["W"]]
    assert len(W) >= k0 and all(x > 0 for x in W)
    assert all(b >= a * BETA for a, b in zip(W, W[1:]))
    result = {}
    for s, t in data["words"].items():
        if not 3 <= len(s) <= P:
            continue
        assert len(t["short"]) == k0
        assert 0 <= t["lo"] <= t["hi"]
        assert all(x >= 0 for x in t["short"])
        result[s] = max(
            [t["hi"]]
            + [ceil(MICRO * count / W[k]) for k, count in enumerate(t["short"])]
        )
    # Only these keys have r=0. The rejected terminal is itself fresh,
    # so the incoming second fee is always available there from k=P on.
    for key in ("012", "0102"):
        result[key] = max(
            [result[key] - int(RHO * MICRO)]
            + [
                ceil(MICRO * n / W[k])
                for k, n in enumerate(data["words"][key]["short"][:P])
            ]
        )
    return result


def sigma(m, c, last):
    """All active prefixes U, with F(U,k)/W_k bounded via their last P letters."""
    frontier = [START[c]]
    top = Q(max(m.values()), MICRO)
    assert top <= 10  # Also prevents a mistaken scale causing runaway enumeration.
    r = 0
    while c + r <= last or RHO * (1 - BETA**-2) * BETA ** (c + r) < top:
        for u in frontier:
            mass = Q(m[canon(u[-P:])], MICRO)
            if c + r <= last or RHO * (1 - BETA**-2) * BETA ** len(u) < mass:
                yield r, u, mass
        frontier = list(grow(frontier))
        r += 1


def trie(H):
    ws = [b""]
    begin = 0
    for _ in range(H):
        nxt = list(grow(ws[begin:]))
        begin = len(ws)
        ws.extend(nxt)
    idx = {s: i for i, s in enumerate(ws)}
    assert len(idx) == len(ws)
    return ws, idx, [idx[s[1:]] for s in ws]


def charges(c, m, H, ws, idx, data, waive):
    """Trie differences for truncated d at each minimum distance a.

    Upward-round a summand once. The subtracted occurrence uses that very same
    integer, so the total for any fixed history is still an upper bound.
    """
    diffs = [[0] * len(ws) for _ in range(P + 1)]
    tail = Q(0)
    last = max(waive, default=0)
    assert last < P and last < data["k0"]
    for r, u, mass in sigma(m, c, last):
        tail += mass * BETA ** (-2 * r)
        # For a waived horizon j' the invalid child has k=j'-a-r.
        waived = {}
        for a in range(c, last - r + 1):
            for j in waive:
                k = j - a - r
                if k >= 0:
                    raw = data["words"][canon(u)]["short"][k]
                    cap = raw / Q(*data["W"][k])
                    assert cap <= mass
                    waived.setdefault(a, []).append((cap, waive[j]))
        frontier = [u]
        for h in range(1, H + 2):
            if not frontier:
                break
            credit = RHO * (1 - BETA ** (-max(2, h))) * BETA ** max(P + 1 - h, c + r)
            start = max(c, P + 1 - r - h)
            basic = max(0, mass - credit)
            steps = {start: ceil(SCALE * basic * BETA ** (-2 * r - h))}
            for a, cases in waived.items():
                cap = max(x - rate * credit / RHO for x, rate in cases)
                if a >= start and cap > basic:
                    extra = ceil(SCALE * (cap - basic) * BETA ** (-2 * r - h))
                    steps[a] = steps.get(a, 0) + extra
                    steps[a + 1] = steps.get(a + 1, 0) - extra
            for i, price in steps.items():
                if not price:
                    continue
                row = diffs[i]
                for w in frontier:
                    y = w[len(u) :]
                    row[idx[y]] += price
                    if len(y) < H:
                        z = u[-1:] + y
                        assert z in idx
                        row[idx[z]] -= price
            if h <= H:
                frontier = list(grow(frontier))
    # For a fixed (r,U,h), only one suffix Y of length h−1 can apply.
    rem = ceil(SCALE * tail * BETA ** (-H - 2) / (1 - BETA**-1))
    return diffs, rem


def table(c, m, H, ws, idx, suffix, data, waive):
    assert H >= P
    D, rem = charges(c, m, H, ws, idx, data, waive)
    weight = [BETA ** (-i - 1) for i in range(H + 1)]
    for a in range(c, P + 1):
        row = D[a]
        if a > c:
            for j, cost in enumerate(D[a - 1]):
                row[j] += cost
    for a in range(c, P + 1):
        row = D[a]
        row[0] += rem
        for j in range(1, len(ws)):
            row[j] += row[suffix[j]]
        assert min(row) >= rem
    # The region a >= P is invariant except for the discount. Its blank
    # continuation bound solves the one-variable maximum analytically.
    root = {P: max(ceil(d / (1 - weight[len(y)])) for d, y in zip(D[P], ws))}
    for a in range(P, c - 1, -1):
        R = [0] * len(ws)
        for j in range(len(ws) - 1, -1, -1):
            l = len(ws[j])
            following = root[min(P, a + 1 + l)]
            R[j] = max(R[j], D[a][j] + up(following, weight[l]))
            if j:
                i = suffix[j]
                R[i] = max(R[i], R[j])
        if a == P:
            assert R[0] == root[P]
        root[a] = R[0]
        mul = Q(MICRO, SCALE) * BETA ** (-a)
        for j, y in enumerate(ws):
            if len(y) > P - a:
                break
            encoded = sum(x << (2 * i) for i, x in enumerate(reversed(y)))
            yield c, a, len(y), encoded, up(D[a][j], mul), up(R[j], mul)


def generate(data, out, H, waive=None):
    assert Q(*data["beta"]) >= BETA
    waive = waive or {}
    m = caps(data)
    t = trie(H)
    rows = [row for c in START for row in table(c, m, H, *t, data, waive)]
    print("H, nodes, prices, max caps", H, len(t[0]), len(rows), max(m.values()))
    print("root fees", [(c, r) for c, a, l, _, _, r in rows if a == c and not l])
    assert len(set(row[:4] for row in rows)) == len(rows)
    out.write_text("".join(" ".join(map(str, row)) + chr(10) for row in rows))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    data = json.loads(Path(sys.argv[1]).read_text())
    generate(
        data,
        Path(sys.argv[2]),
        int(sys.argv[3]) if len(sys.argv) > 3 else 28,
        {int(h): Q(rate) for h, rate in (x.split("=") for x in sys.argv[4:])},
    )
