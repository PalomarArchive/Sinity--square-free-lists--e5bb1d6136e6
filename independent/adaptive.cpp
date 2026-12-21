#ifdef NDEBUG
#error Build with assertions enabled.
#endif
// Independent verification of the mixed-state subsolution.
// Equality constraints are computed on concrete positions, no wildcard labels.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint32_t;
using Z = uint64_t;
constexpr int P = 13, J = 50, K = 100000000;
constexpr U WINDOW = (1u << P) - 1;
double elapsed() {
  static auto start = chrono::steady_clock::now();
  return chrono::duration<double>(chrono::steady_clock::now() - start).count();
}
struct Record {
  string name;
  int price[J + 2]; // exact entries then lo, hi
  int lower(int j) const { return price[j]; }
  int upper(int j) const { return price[j + (j == J)]; }
};
struct Scale {
  Z num, den, w;
  int charge(int millionths) const {
    assert(0 <= millionths && millionths < 1000000);
    return (w * millionths + 999999) / 1000000;
  }
  int convert(int amount, int roof) const {
    assert(0 <= amount && amount <= 303000000);
    return min<Z>(num * amount / den, roof);
  }
} scaleData[J + 1];
vector<Record> history;
map<string, U> nameId;
map<U, pair<int, int>> price[5][P + 1];
void read() {
  int n;
  cin >> n;
  assert(n == 216);
  history.resize(n + 1);
  for (int i = 1; i <= n; ++i) {
    Record &r = history[i];
    cin >> r.name;
    for (int &a : r.price) {
      cin >> a;
      assert(a >= 0 && a <= 101000000);
    }
    nameId.emplace(r.name, i);
  }
  for (auto &d : scaleData) {
    cin >> d.num >> d.den >> d.w;
    assert(d.num && d.den && d.w <= K);
  }
  for (int row = 0; row < 2580; row++) {
    int c, a, l, d, r;
    U encoded;
    cin >> c >> a >> l >> encoded >> d >> r;
    assert(cin && (c == 3 || c == 4) && a >= c && a <= P && l >= 0 &&
           l <= P - a);
    assert(0 <= d && d <= r && r <= 72536 && encoded < (1u << (2 * l)));
    bool added =
        price[c][a].emplace((1u << (2 * l)) + encoded, pair(d, r)).second;
    assert(added);
  }
}
// x,y,z are occurrence sets of three most recent letters, newest at bit zero.
// live is the set of actual positions. No elements outside live participate.
struct Key {
  Z overlaps;
  uint16_t x, y, z, live;
  bool operator==(const Key &) const = default;
};
struct Hash {
  size_t operator()(const Key &s) const {
    Z letters = (Z(s.live) << 48) | (Z(s.x) << 32) | (Z(s.y) << 16) | s.z;
    Z q = s.overlaps * 0xd6e8feb86659fd93ULL + letters;
    q = (q ^ (q >> 32)) * 0xd6e8feb86659fd93ULL;
    return q ^ (q >> 32);
  }
};
Z spread[1u << P];
struct Arc {
  U to, mask;
};
struct Vertex {
  U old1, old2, begin, end;
  int firstFee;
  U label;
  int echoMin;
};
struct Seed {
  U to;
  vector<U> alternatives;
  int echoMin;
};
vector<Arc> arc;
vector<Vertex> graph;
vector<Seed> seed;
unordered_map<Key, U, Hash> ids;
vector<Key> nodes;
unordered_map<Z, U> pure;
U mixedBegin;
U lookup(Key k) {
  auto [it, created] = ids.emplace(k, nodes.size());
  if (created)
    nodes.push_back(k);
  return it->second;
}
Z paletteKey(U x, U y, U z) { return Z(x) | (Z(y) << 16) | (Z(z) << 32); }
Key encode(const string &s) {
  U sets[3] = {};
  int count = 0;
  int rank[3] = {-1, -1, -1};
  for (int j = 0; j < int(s.size()); j++) {
    int a = s[s.size() - 1 - j] - '0';
    if (rank[a] < 0)
      rank[a] = count++;
    sets[rank[a]] |= 1u << j;
  }
  assert(count == 3);
  return {0, uint16_t(sets[0]), uint16_t(sets[1]), uint16_t(sets[2]),
          uint16_t((1u << s.size()) - 1)};
}
U lengthen(U a) { return (a << 1) & WINDOW; }
Key append(Key k, U mask) {
  // Called only after the short-square check or to append an unseen letter.
  Z selections = spread[mask];
  Z r = (k.overlaps & (15 * selections)) + selections;
  return {r, uint16_t(1 + lengthen(mask)), uint16_t(lengthen(k.x)),
          uint16_t(lengthen(mask == k.y ? k.z : k.y)),
          uint16_t(1 + lengthen(k.live))};
}
void start() {
  for (U i = 1; i <= WINDOW; i++)
    spread[i] = spread[i & (i - 1)] | (Z(1) << (4 * countr_zero(i)));
  // Record IDs 1..216 are reserved for exact ternary values, 0 is the sink.
  mixedBegin = history.size();
  nodes.resize(mixedBegin);
  for (U i = 1; i < history.size(); i++) {
    auto &s = history[i].name;
    Key k = encode(s);
    auto [it, ok] = pure.emplace(paletteKey(k.x, k.y, k.z), i);
    assert(ok);
    if (s.size() == P)
      continue;
    Seed t{lookup(append(k, 0)), {}, s.size() == P - 1 ? 3 : 999};
    for (char a : string("012")) {
      auto jt = nameId.find(s + a);
      if (jt != nameId.end())
        t.alternatives.push_back(jt->second);
    }
    seed.push_back(t);
  }
  assert(seed.size() == 159);
}
int charge(Key k, int e) {
  if (k.x & ((1u << e) - 2))
    return 0;
  assert(e == 3 || e == 4);
  // Rename by chronological order of appearance in the new ternary suffix.
  int rename[3] = {-1, -1, -1}, seen = 0;
  auto rank = [&](int j) -> int {
    U bit = 1u << j;
    return k.x & bit ? 0 : k.y & bit ? 1 : k.z & bit ? 2 : 3;
  };
  for (int j = e - 1; j >= 0; --j) {
    int &c = rename[rank(j)];
    if (c < 0)
      c = seen++;
  }
  assert(seen == 3);
  int total = 0;
  bool unknown = (k.live == WINDOW);
  U code = 1; // leading 1 records the length
  for (int j = popcount(k.live) - 1; j >= e; --j) {
    int r = rank(j);
    if (r < 3)
      code = 4 * code + rename[r];
    else {
      const auto &t = price[e][j].at(code);
      total += unknown ? t.second : t.first;
      unknown = false;
      code = 1;
    }
  }
  assert(code == 1 && total <= 725360);
  return total;
}
struct Constraints {
  U forced[P + 1] = {}, bad = 0;
  int n;
  U need[P + 1] = {}, diff[P + 1] = {};
  explicit Constraints(Key k) : n(popcount(k.live)) {
    U equal[P];
    for (int j = 0; j < n; j++) {
      U b = 1u << j;
      equal[j] = b & k.x ? k.x : b & k.y ? k.y : b & k.z ? k.z : b;
    }
    for (int q = 1; q <= P; q++) {
      int r = (k.overlaps >> (4 * (q - 1))) & 15;
      assert(r < q);
      if (r == q - 1)
        bad |= 1u << (q - 1);
      need[q] = (1u << min(r, max(0, n - q))) - 1;
      if (q + r < n)
        diff[q] = 1u << r;
      for (int j = 0; j < r && j + q < n; j++) {
        equal[j] |= 1u << (j + q);
        equal[j + q] |= 1u << j;
      }
    }
    for (int t = 0; t < n; t++)
      for (int i = 0; i < n; i++)
        if (equal[i] & (1u << t))
          equal[i] |= equal[t];
    for (int q = 1; 2 * q <= n; q++)
      for (int j = 0; j + q < n; j++)
        if (equal[j] & (1u << (j + q)))
          forced[q] |= 1u << j;
  }
  bool possible(U m) const {
    for (int q = 1; q < n; q++) {
      U t = m >> q;
      if (((t ^ m) & need[q]) || (t & m & diff[q]))
        return false;
    }
    for (int q = 1; 2 * q <= n; q++) {
      U pairs = forced[q] | (m & (m >> q)), run = pairs;
      for (int t = 1; t < q && run; t++)
        run = (run >> 1) & pairs;
      if (run)
        return false;
    }
    return true;
  }
};
void build() {
  ids.reserve(1800000);
  nodes.reserve(1800000);
  arc.reserve(24000000);
  graph.reserve(1800000);
  start();
  graph.resize(mixedBegin);
  Z pairCount = 0, maxChoices = 0;
  for (U i = mixedBegin; i < nodes.size(); i++) {
    assert(nodes.size() < 3000000 && arc.size() < 65000000);
    Key k = nodes[i];
    U outside = k.live & ~(k.x | k.y | k.z);
    assert(outside && k.x && k.y && k.z);
    int e = countr_zero(outside);
    U mask = (1u << e) - 1;
    Constraints cons(k);
    U label = pure.at(paletteKey(k.x & mask, k.y & mask, k.z & mask));
    auto next = [&](U m) -> U {
      if (m & cons.bad)
        return 0;
      Key a = append(k, m);
      if ((a.x | a.y | a.z) == WINDOW)
        return pure.at(paletteKey(a.x, a.y, a.z));
      return lookup(a);
    };
    Vertex g{next(k.y),
             next(k.z),
             U(arc.size()),
             0,
             charge(k, e),
             label,
             k.live == WINDOW ? P + 3 - e : 999};
    U m = 0;
    do {
      if (cons.possible(m))
        arc.push_back({next(m), m});
      m = (m - outside) & outside;
    } while (m != 0);
    g.end = arc.size();
    assert(g.begin < g.end && arc[g.begin].mask == 0);
    maxChoices = max(maxChoices, Z(g.end - g.begin));
    for (U a = g.begin; a < g.end; a++)
      for (U b = g.begin; b <= a; b++)
        pairCount += !(arc[a].mask & arc[b].mask);
    graph.push_back(g);
  }
  cout << "Mixed states " << graph.size() - mixedBegin << " fresh edges "
       << arc.size() << " unordered pairs " << pairCount << " max choices "
       << maxChoices << " elapsed " << elapsed() << endl;
  unordered_map<Key, U, Hash>().swap(ids);
  vector<Key>().swap(nodes);
}

vector<int> current, after;
vector<int> fee;
int echoRate(int j) {
  switch (j) {
  case 4:
  case 5:
    return 0;
  case 6:
    return 70000;
  case 9:
    return 64000;
  default:
    return 75000;
  }
}
int second;
void prepare(int j) {
  for (U i = 0; i < mixedBegin; i++) {
    int a = history[i].lower(j);
    current[i] = a;
  }
  if (j >= P + 1) {
    for (U i = mixedBegin; i < graph.size(); i++)
      fee[i] = scaleData[j].charge(graph[i].firstFee);
  }
  second = scaleData[j].charge(echoRate(j));
}
void checkStarts(int j) {
  int diff = K * 2;
  for (auto &s : seed) {
    int old = 0;
    for (U a : s.alternatives)
      old = max(old, history[a].upper(j));
    int micro = (j >= s.echoMin ? echoRate(j) : 0) +
                (j >= P + 1 ? graph[s.to].firstFee : 0);
    int net = max(0, current[s.to] - scaleData[j].charge(micro));
    diff = min(diff, net - old);
  }
  if (diff < 0 || j < 16 || j % 10 == 0)
    cout << "seed minimum at " << j << ": " << diff << " time " << elapsed()
         << endl;
  assert(diff >= 0);
}
// Every actual list supplies two distinct actions other than the immediate
// repeat. The two old ranks are disjoint from each other and every outsider.
// For fresh pairs require disjoint occurrences, allowing two unseen colors.
int minimum(const Vertex &g, int j) {
  int echo = j >= g.echoMin ? second : 0;
  int left = current[g.old1], right = current[g.old2];
  int best = left + right;
  int values[1024];
  assert(g.end - g.begin <= 1024);
  for (U a = g.begin; a < g.end; ++a) {
    U dest = arc[a].to;
    int x = max(0, current[dest] - fee[dest] - echo);
    values[a - g.begin] = x;
    best = min(best, x + min(left, right));
    int partner = 101000000;
    for (U b = g.begin; b <= a; b++) {
      if (!(arc[a].mask & arc[b].mask))
        partner = min(partner, values[b - g.begin]);
    }
    best = min(best, x + partner);
  }
  return best;
}
int sweep(int j) {
  int drop = 0;
  for (U i = mixedBegin; i < graph.size(); i++) {
    auto &g = graph[i];
    int roof = history[g.label].upper(min(J, j + 1));
    int x = scaleData[j].convert(minimum(g, j), roof);
    if (j == J) {
      x = min(x, current[i]);
      drop = max(drop, current[i] - x);
    }
    after[i] = x;
  }
  current.swap(after);
  return drop;
}
// Independent per-pair comparison. At the boundary check the actual
// frozen vector against horizon 49 too, without assuming monotonicity.
void verify(int j, const vector<int> &parent) {
  Z tested = 0, tight = 0;
  Scale d = scaleData[j];
  for (U i = mixedBegin; i < graph.size(); ++i) {
    auto &g = graph[i];
    assert(parent[i] >= 0 &&
           parent[i] <= history[g.label].upper(min(J, j + 1)));
    auto pairCheck = [&](int sum) {
      Z L = parent[i] * d.den, R = sum * d.num;
      assert(L <= R);
      tight += (L == R);
      tested++;
    };
    pairCheck(current[g.old1] + current[g.old2]);
    int v[1024];
    for (U a = g.begin; a < g.end; a++) {
      U out = arc[a].to;
      int total =
          max(0, current[out] - scaleData[j].charge(graph[out].firstFee) -
                     (j >= g.echoMin ? scaleData[j].charge(75000) : 0));
      pairCheck(total + current[g.old1]);
      pairCheck(total + current[g.old2]);
      v[a - g.begin] = total;
    }
    for (U b = g.begin; b < g.end; b++)
      for (U a = b; a < g.end; a++)
        if (!(arc[a].mask & arc[b].mask))
          pairCheck(v[a - g.begin] + v[b - g.begin]);
  }
  cout << "horizon " << j << " inequalities " << tested << " tight " << tight
       << " elapsed " << elapsed() << endl;
}
int main() {
  elapsed();
  read();
  build();
  current.resize(graph.size());
  after.resize(graph.size());
  fee.resize(graph.size());
  for (U i = mixedBegin; i < graph.size(); i++)
    current[i] = history[graph[i].label].upper(0);
  vector<int> boundary;
  for (int j = 0; j < J; j++) {
    prepare(j);
    checkStarts(j);
    if (j == J - 1)
      boundary = current;
    sweep(j);
  }
  for (int t = 1; t <= 500; t++) {
    prepare(J);
    int drop = sweep(J);
    if (t % 20 == 0 || !drop)
      cout << "synchronous sweep " << t << " largest drop " << drop << " time "
           << elapsed() << endl;
    if (drop == 0) {
      prepare(J);
      checkStarts(J);
      auto stationary = current;
      verify(J, stationary);
      current.swap(boundary);
      verify(J - 1, stationary);
      cout << "Adaptive verification passed" << endl;
      return 0;
    }
  }
  return 3;
}
