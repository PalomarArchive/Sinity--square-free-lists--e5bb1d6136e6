#ifdef NDEBUG
#error Build with assertions enabled.
#endif
#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using I = __int128_t;
constexpr int B = 36, S = 100000000;
string show(I x) {
  return x >= 10 ? show(x / 10) + char('0' + x % 10) : string(1, char('0' + x));
}
bool safe(const string &s, int skip = 0) {
  int n = s.size();
  for (int p = 2; p * 2 <= n - skip; ++p)
    if (!s.compare(n - p, p, s, n - 2 * p, p))
      return false;
  return true;
}
string code(const string &s) {
  string u;
  for (int j = 2; j < int(s.size()); ++j)
    u += s[j] == s[j - 2] ? '0' : '1';
  return u;
}
map<string, int> hist;
struct Node {
  int dest[2] = {0, 0};
  int fail = 0;
  bool forbidden = false;
  unsigned suffix = 1;
  int size = 0;
};
vector<Node> dfa(1);
int insertcode(const string &w) {
  int i = 0;
  for (char c : w) {
    int j = c - '0';
    if (!dfa[i].dest[j]) {
      Node u;
      u.suffix = (dfa[i].suffix * 2 + j) & 4095;
      u.size = dfa[i].size + 1;
      dfa[i].dest[j] = dfa.size();
      dfa.push_back(u);
    }
    i = dfa[i].dest[j];
  }
  return i;
}
int bad = 0;
void roots(const string &s) {
  if (s.size() >= 3 && s.size() <= 13)
    hist[s] = insertcode(code(s));
  // Check every proper factor of the square indirectly by the two windows
  // omitting its first and last character, respectively.
  if (s.front() != s.back()) {
    string w = s;
    for (int i = 0; i < int(s.size()); ++i) {
      w += s[i];
      if (!safe(w, i + 1 == int(s.size())))
        break;
      if (w.size() == 2 * s.size()) {
        ++bad;
        dfa[insertcode(code(w))].forbidden = true;
      }
    }
  }
  if (s.size() == B)
    return;
  for (char c = '0'; c <= '2'; ++c)
    if (c != s.back() && safe(s + c))
      roots(s + c);
}
vector<array<int, 2>> Q;
int nodes;
void make() {
  roots("01");
  queue<int> bfs;
  for (int j : dfa[0].dest)
    if (j)
      bfs.push(j);
  while (!bfs.empty()) {
    int i = bfs.front();
    bfs.pop();
    for (int c : {0, 1}) {
      int j = dfa[i].dest[c], back = dfa[dfa[i].fail].dest[c];
      if (!j)
        dfa[i].dest[c] = back;
      else {
        dfa[j].fail = back;
        assert(!dfa[back].forbidden);
        bfs.push(j);
      }
    }
  }
  nodes = dfa.size();
  for (auto &u : dfa) {
    array<int, 2> e;
    for (int c : {0, 1})
      e[c] = dfa[u.dest[c]].forbidden ? nodes : u.dest[c];
    Q.push_back(e);
  }
  cerr << "forbidden " << bad << " states " << nodes - bad << " histories "
       << hist.size() << "\n";
}
using V = vector<I>;
void step(V &u, V &v) {
  for (int i = 0; i < nodes; ++i)
    v[i] = u[Q[i][0]] + u[Q[i][1]];
  v[nodes + 1] = 2 * u[0];
  v[nodes + 2] = 3 * u[nodes + 1];
  swap(u, v);
}
int main() {
  make();
  vector<V> z;
  V v(nodes + 3, 1), buf(nodes + 3);
  v[nodes] = 0;
  map<string, V> shortc;
  vector<I> W;
  for (int j = 0; j <= 220; ++j) {
    if (j >= 120)
      W.push_back(v[nodes + 2]);
    if (j <= 50)
      for (auto [s, i] : hist)
        shortc[s].push_back(v[i]);
    if (j >= 120)
      z.push_back(v);
    step(v, buf);
    if (j == 120)
      for (int i = 0; i < nodes; ++i)
        if (!dfa[i].forbidden)
          assert(1301769 * buf[i] <= 1000000 * v[i] &&
                 1000000 * v[i] <= 1301770 * buf[i]);
  }
  for (int k = 0; k < 74; ++k)
    cout << show(W[k]) << " ";
  cout << endl;
  for (auto [s, ii] : hist) {
    int l = s.size(), mask = (1 << (l - 2)) - 1, val = 0;
    for (char c : code(s))
      val = (val >> 1) | ((c - 48) << (l - 3));
    auto &shorts = shortc[s];
    cout << s;
    for (auto a : shorts)
      cout << " " << show(a);
    if (!shorts[50]) {
      cout << " 0 0 0 0 0" << endl;
      continue;
    }
    I d = W[50] / (6 * shorts[50]);
    V a(nodes + 3), p(nodes + 3), r(nodes + 3);
    for (int i = 0; i < nodes; ++i)
      a[i] = dfa[i].size >= l - 2 && (int(dfa[i].suffix) & mask) == val;
    // Empty word coordinate at powers j>=2 is 6 times root at j-2.
    // For the nonempty coordinates start D^+ at the indicator itself.
    I L = S, H = S, P = 0, N = 0;
    for (int j = -l; j <= 100; ++j) {
      if (j < 84)
        for (int i = 0; i < nodes + 3; ++i) {
          I g = d * a[i] - (j >= 0 ? z[j][i] : 0);
          p[i] += max(I(0), g);
          r[i] += max(I(0), -g);
        }
      if (j >= 0 && j <= 50)
        assert(a[nodes + 2] == 6 * shorts[j]);
      auto update = [&](int i, bool main) {
        I den = z[j][i];
        if (!den) {
          assert(a[i] == 0 && p[i] == 0 && r[i] == 0);
          return;
        }
        if (main) {
          L = min(L, d * a[i] * S / den);
          H = max(H, d * a[i] * S / den + 1);
        } else {
          P = max(P, p[i] * S / den + 1);
          N = max(N, r[i] * S / den + 1);
        }
      };
      if (j >= 50 && j < 84)
        update(nodes + 2, true);
      if (j >= 37 - l && j < 100)
        update(nodes + 2, false);
      if (j == 84 || j == 100) {
        for (int i = 0; i < nodes; ++i)
          if (!dfa[i].forbidden)
            update(i, j == 84);
        update(nodes + 1, j == 84);
        update(nodes + 2, j == 84);
      }
      // e Q^m = 6 e_root Q^(m-2) applies to propagated terms, but
      // positive parts at empty and one letter need their own recurrence.
      if (j < 100) {
        step(a, buf);
        step(p, buf);
        step(r, buf);
      }
    }
    cout << " " << show(d) << " " << show(L) << " " << show(H) << " " << show(P)
         << " " << show(N) << endl;
  }
}
