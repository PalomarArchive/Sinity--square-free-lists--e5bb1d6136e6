// A finite subsolution for all depths of an adaptively labelled tree.
// Words use two bits per position, newest first. Ranks 0,1,2 name the
// three most recent distinct letters. Rank 3 means any other letter.
#include <array>
#include <cstdlib>
#include <string>
#ifdef NDEBUG
#error Build the certificate with assertions enabled.
#endif
#include <algorithm>
#include <bit>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint32_t;
using R = uint64_t;
using Clock = chrono::steady_clock;
double elapsed() {
  static auto t = Clock::now();
  return chrono::duration<double>(Clock::now() - t).count();
}
int p, L;
struct State {
  R r;
  U s;
  int n;
  bool operator==(State const &y) const {
    return r == y.r && s == y.s && n == y.n;
  }
};
struct Hash {
  size_t operator()(State k) const {
    R x = k.r ^ (R(k.s) * 0x9e3779b97f4a7c15ULL);
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    return x;
  }
};
struct Edge {
  U target;
  uint16_t mask;
  uint8_t fresh;
  uint8_t type;
};
unordered_map<State, U, Hash> id;
vector<State> states;
vector<Edge> edge;
vector<U> beg;
vector<U> wordID;
vector<pair<U, U>> seeds;
map<pair<int, U>, U> ev;

map<U, U> pure;
U bits(int k) { return (1u << k) - 1; }
int letter(U s, int j) { return (s >> (j * 2)) & 3; }
int ov(R r, int q) { return (r >> (4 * (q - 1))) & 15; }
U add(State t) {
  auto [i, f] = id.try_emplace(t, states.size());
  if (f)
    states.push_back(t);
  return i->second;
}
U advance_s(U s, int x, int stop, U m) {
  U z = 0;
  for (int j = 0; j + 1 < p; j++) {
    int a = letter(s, j), b = 3;
    if (m >> j & 1)
      b = 0;
    else if (j + 1 < stop) {
      if (a == 0)
        b = 1;
      else if ((x == 1 && a == 2) || (x != 1 && a == 1))
        b = 2;
    }
    z |= U(b) << (2 * (j + 1));
  }
  return z;
}
// Compute equality classes forced by the ranks and overlaps. Outsider
// occurrences of one proposed label form a union of these classes. The
// exclusions below follow from known mismatches and square-freeness.
struct Problem {
  int e = 0, c;
  State st;
  U base[3] = {}, forbidOld = 0, groups[16] = {}, ng = 0;
  vector<U> ban[3];
  Problem(State t) : st(t) {
    while (e < p && letter(st.s, e) != 3)
      e++;
    assert(e >= 3 && e < p);
    c = letter(st.s, 2) == 0 ? 4 : 3;
    U G[16] = {};
    for (int j = 0; j < p; j++)
      G[j] = 1u << j;
    auto merge = [&](int i, int j) {
      if (G[i] == G[j])
        return;
      U m = G[i] | G[j];
      for (U a = m; a; a &= a - 1)
        G[countr_zero(a)] = m;
    };
    int first[3] = {-1, -1, -1};
    for (int j = 0; j < p; j++) {
      U x = letter(st.s, j);
      if (x < 3) {
        if (first[x] < 0)
          first[x] = j;
        else
          merge(j, first[x]);
      }
    }
    for (int q = 1; q <= p; q++) {
      int a = ov(st.r, q);
      for (int j = 0; j < a && j + q < p; j++)
        merge(j, j + q);
    }
    for (int x = 0; x < 3; x++) {
      assert(first[x] >= 0);
      base[x] = G[first[x]];
    }
    assert(!(base[0] & base[1]) && !(base[0] & base[2]) &&
           !(base[1] & base[2]));
    for (int j = 0; j < p; j++) {
      if (letter(st.s, j) == 3 && (j == e || j < L))
        forbidOld |= G[j];
      if ((base[0] | base[1] | base[2]) >> j & 1)
        continue;
      if (j < st.n && countr_zero(G[j]) == j)
        groups[ng++] = G[j];
    }
    assert(!(forbidOld & (base[0] | base[1] | base[2])));
    auto reject = [&](U m) {
      if (m & base[0])
        return;
      for (int a = 0; a < 3; a++) {
        U w = m;
        if (a < 2)
          w &= ~base[a + 1];
        if (w & (base[1] | base[2]))
          continue;
        if (a < 2 && (w & forbidOld))
          continue;
        if (!w) {
          cerr << "unexpected equality\n";
          abort();
        }
        ban[a].push_back(w);
      }
    };
    for (int q = 1; q < p; q++) {
      int a = ov(st.r, q);
      if (q + a < p)
        reject(G[a] | G[q + a]);
    }
    for (int q = 1; 2 * q <= p; q++)
      for (int j = 0; j + 2 * q <= p; j++) {
        U m = 0;
        for (int k = j; k < j + q; k++)
          if (G[k] != G[k + q])
            m |= G[k] | G[k + q];
        reject(m);
      }
  }
  void action(int a, U m) {
    for (U z : ban[a])
      if ((m & z) == z)
        return;
    if (a < 2)
      m |= base[a + 1];
    R r = 0;
    U target = 0;
    bool good = true;
    for (U w = m; w; w &= w - 1) {
      int q = 1 + countr_zero(w), u = ov(st.r, q) + 1;
      if (u >= q) {
        good = false;
        break;
      }
      r |= R(u) << (4 * (q - 1));
    }
    if (good) {
      int d = a < 2 ? e + 1 : c;
      U s = advance_s(st.s, a + 1, max(L, d), m);
      if (d == p) {
        auto it = pure.find(s);
        assert(it != pure.end());
        target = it->second;
      } else
        target = add({r, s, min(p, st.n + 1)});
    }
    edge.push_back({target, uint16_t(m), uint8_t(a == 2), uint8_t(a)});
  }
  void run() {
    auto f = [&](auto &&self, U i, U m) -> void {
      if (i >= ng) {
        if (!(m & forbidOld)) {
          action(0, m);
          action(1, m);
        }
        action(2, m);
        return;
      }
      self(self, i + 1, m);
      U u = m | groups[i];
      if (!(u & (u << 1)))
        self(self, i + 1, u);
    };
    f(f, 0, 0);
  }
};

int n0;

// Close all fresh resets from pure histories under every allowed mask.
void graph() {
  states.push_back({0, 0, 0});
  wordID.push_back(0);
  for (auto [k, w] : ev)
    if (k.first == p) {
      pure[k.second] = states.size();
      states.push_back({0, k.second, p});
      wordID.push_back(w);
    }
  n0 = states.size();
  for (auto [k, w] : ev)
    if (k.first < p) {
      U s = k.second | (bits(2 * p) ^ bits(2 * k.first));
      U z = advance_s(s, 3, L, 0);
      U i = add({0, z, k.first + 1});
      seeds.push_back({i, w});
    }
  beg.resize(n0);
  for (U i = n0; i < states.size(); i++) {
    assert(states.size() <= 3000000 && edge.size() <= 70000000);
    beg.push_back(edge.size());
    Problem B(states[i]);
    wordID.push_back(ev.at({B.e, states[i].s & bits(2 * B.e)}));
    B.run();
    assert(edge.size() >= beg.back() + 3);
    assert(edge[beg.back()].type == 0 && edge[beg.back() + 1].type == 1 &&
           edge[beg.back() + 2].mask == 0);
  }
  beg.push_back(edge.size());
  cout << "p,states,actions,time " << p << " " << states.size() << " "
       << edge.size() << " " << elapsed() << endl;
  id.clear();
  id.rehash(0);
}
using Price = map<array<U, 4>, pair<U, U>>;
// Scan known outsider positions. The last block uses R in a full window.
vector<U> price_tags(const Price &prices) {
  vector<U> fee(states.size());
  map<U, U> cache;
  for (U i = n0; i < states.size(); i++) {
    U s = states[i].s;
    U c = letter(s, 2) == 0                        ? 0
          : letter(s, 3) == 3                      ? 3
          : letter(s, 4) == 3 && letter(s, 3) == 1 ? 4
                                                   : 0;
    if (!c)
      continue;
    U n = states[i].n;
    U key = s + (n << (2 * p));
    auto it = cache.find(key);
    if (it != cache.end()) {
      fee[i] = it->second;
      continue;
    }
    U a = c, j = 0, t = 0, z = 0;
    assert(c < n);
    for (U k = c + 1; k < n; k++) {
      int x = letter(s, k);
      if (x == 3) {
        z += prices.at({c, a, j, t}).first;
        a = k;
        j = 0;
        t = 0;
      } else {
        U u = c == 3 ? 2 - x : x == 0 ? 2 : x - 1;
        t |= u << (2 * j);
        j++;
      }
    }
    auto last = prices.at({c, a, j, t});
    z += n == (U)p ? last.second : last.first;
    assert(z < 1000000);
    fee[i] = cache[key] = z;
  }
  return fee;
}
struct Step {
  U horizon, sc_num, sc_den; // conversion H_j units -> H_(j+1) units
  U wceil;                   // ceil(W_j * units_j)
  vector<int> pure_lo, old_hi, cap;
};
vector<Step> horizon;
vector<int> histlen;
vector<U> initial_fee;
int rho;
int echo_rate(int h) {
  return h == 4 || h == 5 ? 0 : h == 6 ? 70000 : h == 9 ? 64000 : rho;
}
vector<int> v, w;
void set_pure(const Step &d) {
  for (int i = 0; i < n0; i++)
    v[i] = d.pure_lo[wordID[i]];
}
int ceil_product(U micro, U wceil) {
  return int((R(micro) * wceil + 999999) / 1000000);
}
bool check_seeds(const Step &d, bool verbose) {
  int gap = 1000000000;
  U seed = 0, word = 0;
  for (auto [i, x] : seeds) {
    int fee = ceil_product(
        (d.horizon >= (U)(p + 1) ? initial_fee[i] : 0) +
            (histlen[x] == p - 1 && d.horizon >= 3 ? echo_rate(d.horizon) : 0),
        d.wceil);
    int diff = max(0, v[i] - fee) - d.old_hi[x];
    if (diff < gap) {
      gap = diff;
      seed = i;
      word = x;
    }
  }
  if (verbose || gap < 0) {
    cout << "j,seed gap,seed word,length,clock " << d.horizon << " " << gap
         << " " << word << " " << histlen[word] << " " << elapsed() << endl;
  }
  return gap >= 0;
}
int step(const Step &d, const Step &nxt, bool stationary) {
  set_pure(d);
  vector<int> fees(states.size());
  if (d.horizon >= (U)(p + 1))
    for (U i = n0; i < states.size(); i++)
      fees[i] = ceil_product(initial_fee[i], d.wceil);
  const int second = ceil_product(echo_rate(d.horizon), d.wceil);
  int gap = 0;
  for (U i = n0; i < states.size(); i++) {
    U lo = beg[i], hi = beg[i + 1];

    const int sec =
        (states[i].n == p && int(d.horizon) + histlen[wordID[i]] >= p + 3)
            ? second
            : 0;
    auto val = [&](U a) {
      U j = edge[a].target;
      return a < lo + 2 ? v[j] : max(0, v[j] - fees[j] - sec);
    };
    // The two actual labels other than the last have disjoint masks.
    // Only the empty mask may occur twice.
    int best = 1000000000;
    for (U a = lo; a < hi; a++) {
      int x = val(a);
      if (x >= best)
        continue;
      U A = edge[a].mask;
      for (U b = a + (A != 0); b < hi; b++)
        if (!(A & edge[b].mask)) {
          best = min(best, x + val(b));
          if (best <= x)
            break;
        }
    }
    assert(0 <= best && best < 600000000);
    const int roof = nxt.cap[wordID[i]];
    int y = min<R>(roof, R(best) * d.sc_num / d.sc_den);
    if (stationary)
      y = min(y, v[i]);
    w[i] = y;
    gap = max(gap, abs(y - v[i]));
    if (stationary)
      v[i] = y;
  }
  if (!stationary)
    v.swap(w);
  return gap;
}
int main(int argc, char **argv) {
  assert(argc == 2);
  elapsed();
  p = L = stoi(argv[1]);
  assert(p == 13);
  int n, k0, ns;
  cin >> n >> k0 >> rho >> ns;
  assert(cin && n == 216 && k0 == 50 && rho == 75000);
  histlen.resize(n + 1);
  for (int i = 1; i <= n; i++) {
    int e;
    U s;
    cin >> e >> s;
    ev[{e, s}] = i;
    histlen[i] = e;
  }
  horizon.resize(k0 + 1);
  for (int h = 0; h <= k0; h++) {
    auto &d = horizon[h];
    d.horizon = h;
    cin >> d.sc_num >> d.sc_den >> d.wceil;
    d.pure_lo.resize(n + 1);
    d.old_hi.resize(n + 1);
    d.cap.resize(n + 1);
    for (int j = 1; j <= n; j++) {
      cin >> d.pure_lo[j] >> d.old_hi[j] >> d.cap[j];
      assert(0 <= d.pure_lo[j] && d.pure_lo[j] <= d.cap[j] &&
             d.cap[j] < 300000000);
      assert(0 <= d.old_hi[j] && d.old_hi[j] < 300000000);
    }
    assert(cin && d.sc_num && d.sc_den && d.sc_num <= 200000000 &&
           d.sc_den <= 200000000 && d.wceil <= 200000000);
  }
  int nprice;
  cin >> nprice;
  Price prices;
  for (int n = 0; n < nprice; n++) {
    U c, a, l, w, d, r;
    cin >> c >> a >> l >> w >> d >> r;
    assert(d <= r && r <= 1000000);
    prices[{c, a, l, w}] = {d, r};
  }
  assert(cin && prices.size() == 2580);
  graph();
  initial_fee = price_tags(prices);
  v.resize(states.size());
  w.resize(states.size());
  for (U i = n0; i < states.size(); i++)
    v[i] = horizon[0].cap[wordID[i]];
  bool pass = true;
  for (int h = 0; h < k0; h++) {
    pass &= check_seeds(horizon[h], h < 20 || h % 10 == 0);
    if (!pass)
      return 2;
    step(horizon[h], horizon[h + 1], false);
  }
  const auto &d = horizon[k0];
  for (int t = 0; t < ns; t++) {
    pass &= check_seeds(d, t % 5 == 0);
    if (!pass)
      return 3;
    int gap = step(d, d, true);
    if (t % 10 == 0 || !gap)
      cout << "stationary step,max reduction,time " << t << " " << gap << " "
           << elapsed() << endl;
    if (!gap) {
      // Log the margin for the stationary vector itself, even off the periodic schedule.
      pass &= check_seeds(d, true);
      cout << (pass ? "PASS adaptive" : "FAILED SOME SEEDS") << " all horizons"
           << endl;
      return pass ? 0 : 4;
    }
  }
  cerr << "failed to stabilize" << endl;
  return 5;
}
