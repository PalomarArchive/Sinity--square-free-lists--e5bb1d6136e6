#ifdef NDEBUG
#error "The certificate requires C++ assertions."
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using U = uint64_t;
using V = __uint128_t;
// A state stores recent letters in order of last use and the matching suffix at each distance.
struct Key {
  array<uint8_t, B> s, r;
  bool operator==(const Key &) const = default;
};
struct Hash {
  size_t operator()(const Key &k) const {
    U t = 0;
    for (int x : k.s)
      t = 4 * t + x;
    for (int x : k.r)
      t = 37 * t + x;
    return t ^ (t >> 29);
  }
};
struct Row {
  int a, b;
};
vector<Row> Q(1);
vector<Key> keys(1);
int N;
void graph() {
  unordered_map<Key, int, Hash> seen;
  auto reg = [&](const Key &k) {
    auto [it, ok] = seen.try_emplace(k, keys.size());
    if (ok) keys.push_back(k);
    return it->second;
  };
  Key k{};
  k.s.fill(3);
  reg(k);
  for (int i = 1; i < (int)keys.size(); ++i) {
    Key s = keys[i];
    Row q{};
    for (int x = 0; x < 3; ++x) {
      Key z{};
      bool bad = false;
      for (int j = 0; j < B; ++j)
        if (s.s[j] == x) {
          z.r[j] = s.r[j] + 1;
          if (z.r[j] == j + 1) {
            bad = true;
            break;
          }
        }
      if (bad) continue;
      int y = 1;
      uint8_t map[4] = {4, 4, 4, 3};
      map[x] = 0;
      for (int j = 0; j < B - 1; ++j) {
        int a = s.s[j];
        if (map[a] == 4) map[a] = y++;
        z.s[j + 1] = map[a];
      }
      int id = reg(z);
      if (!q.a)
        q.a = id;
      else if (!q.b)
        q.b = id;
      else
        assert(i == 1 && q.a == id && q.b == id);
    }
    Q.push_back(q);
  }
  N = Q.size();
}
// Multiply a column by Q. The three choices at the empty word have the same renamed state.
template <class T> void advanceQ(vector<T> &v, vector<T> &z) {
  for (int i = 1; i < N; ++i)
    z[i] = v[Q[i].a] + v[Q[i].b];
  z[1] += v[Q[1].a];
  v.swap(z);
}
extern map<string, int> source;
constexpr int P = 13;
int tag(const Key &k) {
  int s = 0;
  for (int j = 0; j < P && k.s[j] != 3; ++j)
    s = s * 4 + k.s[j] + 1;
  return s;
}
string display(int s) {
  string z;
  for (; s; s >>= 2)
    z = char('0' + (s % 4) - 1) + z;
  return z;
}
// Refine by child multiplicities, keeping all length-13 cylinder indicators measurable.
void quotient() {
  vector<int> id(N), next(N);
  map<int, int> tags;
  for (int i = 1; i < N; ++i)
    id[i] = tags.try_emplace(tag(keys[i]), tags.size() + 1).first->second;
  cerr << "tags " << tags.size() << "\n";
  int m = tags.size();
  for (;;) {
    unordered_map<U, int> parts;
    for (int i = 1; i < N; ++i) {
      int x = id[Q[i].a], y = id[Q[i].b];
      U code = (U(id[i]) * N + min(x, y)) * N + max(x, y);
      next[i] = parts.try_emplace(code, parts.size() + 1).first->second;
    }
    id.swap(next);
    if (m == (int)parts.size()) break;
    m = parts.size();
  }
  vector<Row> q(m + 1);
  vector<Key> s(m + 1);
  for (int i = 1; i < N; ++i)
    q[id[i]] = {id[Q[i].a], id[Q[i].b]}, s[id[i]] = keys[i];
  assert(id[1] == 1);
  for (auto &[w, i] : source)
    i = id[i];
  Q.swap(q);
  keys.swap(s);
  N = Q.size();
  cerr << "quotient " << N - 1 << "\n";
}
constexpr int T0 = 120, M = 84, T = M + 16, K = 50;
constexpr U scale = 100000000;
string str(V x) {
  string s;
  do {
    s = char('0' + int(x % 10)) + s;
    x /= 10;
  } while (x);
  return s;
}
vector<vector<V>> z;
map<string, int> source;
map<string, vector<U>> small;
string prefix(const Key &k) {
  int len = 0;
  while (len < B && k.s[len] != 3)
    ++len;
  if (len > P) return "";
  string s;
  int a[3] = {-1, -1, -1};
  int next = 0;
  for (int i = len - 1; i >= 0; --i) {
    int x = k.s[i];
    if (a[x] < 0) a[x] = next++;
    s += char('0' + a[x]);
  }
  return s;
}
// Calculate short counts and Z_j. The growth certificate is a pair of componentwise inequalities.
void init() {
  graph();
  assert(N < (1 << 21));
  for (int i = 1; i < N; ++i) {
    string s = prefix(keys[i]);
    if (s.size() >= 3) source[s] = i;
  }
  quotient();
  vector<V> f(N, 1), g(N);
  f[0] = 0;
  for (int t = 0; t <= T0 + T; ++t) {
    assert(t > T + P || f[1] < (V(1) << 50));
    if (t <= K)
      for (auto &[s, i] : source)
        small[s].push_back(U(f[i]));
    if (t >= T0) z.push_back(f);
    advanceQ(f, g);
    assert(f[1] < (V(1) << 100));
    if (t == T0) {
      for (int i = 1; i < N; ++i) {
        assert(g[i] * 1301769 <= f[i] * 1000000);
        assert(g[i] * 1301770 >= f[i] * 1000000);
      }
    }
  }
}
// Round each endpoint outward. pos and neg bound the two propagated error sums.
struct Stats {
  U lo = scale, hi = scale, pos = 0, neg = 0;
  void main(V a, V z) {
    if (!z) {
      assert(!a);
      return;
    }
    assert(a < ~V(0) / scale);
    V w = a * scale / z;
    assert(w < ~U(0));
    lo = min(lo, U(w));
    hi = max(hi, U(w) + 1);
  }
  void err(V a, V z, V d, int n, int l) {
    if (!z) {
      assert(!a && !d);
      return;
    }
    V t = d + z * n;
    assert(t >= a * (n + l));
    V e = t - a * (n + l);
    assert(max(d, e) < ~V(0) / scale);
    V x = d * scale / z, y = e * scale / z;
    assert(max(x, y) < ~U(0));
    pos = max(pos, U(x) + 1);
    neg = max(neg, U(y) + 1);
  }
};
U center(string s) {
  V v = small[s][K];
  if (!v) return 0;
  V d = z[K][1] / (6 * v);
  assert(d > 0 && d < ~U(0));
  return U(d);
}
// Here a is A_j and pos is D_j^+ in the proof of the signed comparison.
Stats check(string s) {
  U d = center(s);
  if (!d) return {0, 0, 0, 0};
  int l = s.size();
  vector<U> a(N), b(N);
  vector<V> pos(N), buf(N);
  for (int i = 1; i < N; ++i) {
    a[i] = 1;
    for (int j = 0; j < l; ++j)
      if (keys[i].s[j] != s[j] - '0') {
        a[i] = 0;
        break;
      }
  }
  for (int j = 0; j < l; ++j)
    advanceQ(a, b);
  for (int i = 1; i < N; ++i)
    pos[i] = V(a[i]) * d * l;
  Stats ans;
  for (int j = 0; j <= T; ++j) {
    auto &w = z[j];
    if (j < M) {
      for (int i = 1; i < N; ++i) {
        V y = V(a[i]) * d;
        if (y > w[i]) pos[i] += y - w[i];
      }
    }
    if (j <= K) assert(a[1] == small[s][j] * 6);
    if (j >= K && j < M) ans.main(V(a[1]) * d, w[1]);
    if (j == M)
      for (int i = 1; i < N; ++i)
        ans.main(V(a[i]) * d, w[i]);
    if (j >= B + 1 - l && j < T) ans.err(V(a[1]) * d, w[1], pos[1], min(j + 1, M), l);
    if (j == T)
      for (int i = 1; i < N; ++i)
        ans.err(V(a[i]) * d, w[i], pos[i], M, l);
    if (j < T) {
      advanceQ(a, b);
      advanceQ(pos, buf);
    }
  }
  return ans;
}
int main(int argc, char **argv) {
  init();
  U R = center("012");
  cerr << "N " << N << " R " << R << " W0 " << double(z[0][1]) / (6 * R) << "\n";
  cout << B << " " << K << " " << M << " " << T << " " << scale << " " << R << "\n";
  for (int j = 0; j <= 2 * B + 1; ++j)
    cout << str(z[j][1]) << " ";
  cout << "\n";
  for (auto &[s, i] : source) {
    if (argc > 1 && s != argv[1] && s != "012" && s != "0102" && s != "0120212012102") continue;
    auto w = check(s);
    cout << s << " " << center(s) << " " << w.lo << " " << w.hi << " " << w.pos << " " << w.neg;
    for (int j = 0; j < K; ++j)
      cout << " " << small[s][j];
    cout << endl;
  }
}
