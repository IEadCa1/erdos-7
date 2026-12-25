// Forward lower tests for arbitrary real distortion schedules.
// All values are scaled DOWN unless explicitly marked as upper endpoints.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error The forward certificate requires assertions
#endif
using namespace std;
using I = int64_t;
using B = __int128;
constexpr I unit = 10000000000000LL;
constexpr I top = 10000 * unit;
// q indexes a slope node.  All integer thresholds from k through last
// have the same pure slope mass. h is the scaled denominator at k.
struct Band {
  int q, k, last;
  I h;
};
// Floor of unit * B_i(h_j), where h_j(x)=(x-j)_+.
// The infinite geometric tail is summed in closed form.
I bval(int p, int i, int j, const vector<B> &pow) {
  if (i >= j)
    return unit * i / (p - 1);
  int v = max(2, j / i + 1);
  if (v > int(pow.size()))
    return 0;
  int64_t t = p - 1;
  return (unit * (B(t) * (v * i - j) + i)) / (B(t) * pow[v - 1]);
}
vector<I> advance_row(int p, const vector<int> &x, const vector<I> &H,
                      int fixed, int iter) {
  int n = int(x.size()), t = p - 1;
  assert(7 <= p && p <= 8192 && x.back() >= t - 1 && x.back() <= 16384);
  // The input lists tail sums of a measure on slope indices x[q].
  // Writing lower for 1 + x[q-1], each band is [lower,x[q]] intersect [1,t-1].
  vector<I> w(n);
  vector<B> lam(n);
  vector<Band> bands;
  int lower = 1;
  for (int q = 0; q < n; q++) {
    int i = x[q];
    assert(H[q] >= 0 && H[q] <= top);
    w[q] = H[q] - (q + 1 < n ? H[q + 1] : 0);
    assert(w[q] >= 0);
    if (i < t - 1)
      lam[q] = B(w[q]) * t / ((t - i - 1) * (t - i));
    if (lower >= t)
      continue;
    int last = min(i, t - 1);
    I h = unit * (t - lower) - H[q];
    if (fixed)
      assert(last == lower);
    if (h > 0 && (!fixed || fixed == lower))
      bands.push_back({q, lower, last, h});
    lower = last + 1;
  }
  assert(lower == t);
  if (bands.empty())
    return {};
  // Beyond this list the entire positive value of unit*B_i(h_j) is <1.
  vector<B> pow{1};
  while (pow.back() <= unit * 32768)
    pow.push_back(pow.back() * p);
  vector<I> out(n);
  vector<I> b(n), d(n), base(n);
  vector<B> a(n + 1), L(n + 1), s(n + 1), u(n + 1);
  int qmax = bands.back().q;
  for (int l = 0; l < n; l++) {
    int j = x[l];
    for (int q = 0; q < n; q++) {
      int i = x[q];
      b[q] = bval(p, i, j, pow);
      // b[q]+1 is an upper endpoint, capping the loss in the difference.
      I upper = b[q] + 1;
      d[q] = max<I>(0, bval(p, i + 1, j, pow) - upper);
      assert(b[q] >= 0 && B(p) * d[q] <= 3 * unit);
    }
    // Suffix of w times Delta B.  Prefix a uses eta_{i+1}=t/(t-i-1).
    // L and u are prefix sums of lambda and lambda times floor(B).
    s[n] = 0;
    for (int q = n - 1; q >= 0; q--)
      s[q] = s[q + 1] + B(w[q]) * d[q];
    a[0] = 0;
    L[0] = 0;
    u[0] = 0;
    for (int q = 0; q < qmax; q++) {
      int i = x[q];
      a[q + 1] = a[q] + B(w[q]) * t * d[q] / (unit * (t - i - 1));
      L[q + 1] = L[q] + lam[q];
      u[q + 1] = u[q] + B(lam[q]) * b[q];
      assert(b[q + 1] >= b[q]);
    }
    // First drop the nonnegative clipped term. Then use the previous
    // lower bound z to recover part of that term at each update.
    I z = top;
    for (auto [q, k, last, h] : bands) {
      B y = H[l] + B(b[0]) * t / (t - 1) + a[q] + s[q] * t / (unit * (t - k));
      assert(y >= 0 && y <= B(6) * top);
      base[q] = I(y);
      z = I(min<B>(z, y * unit * (t - k) / h));
    }
    for (int step = 0; step < iter; step++) {
      int bound = qmax;
      I y = top;
      for (auto [q, k, last, h] : bands) {
        I cap = I(max<B>(z / p, B(z) * (t - last - 1) / t));
        // b is nondecreasing, while cap decreases along the bands.
        while (bound > 0 && b[bound - 1] > cap)
          --bound;
        int m = min(bound, q);
        B bonus = (u[m] + (L[q] - L[m]) * cap) / unit;
        assert(bonus >= 0 && bonus <= B(t) * top);
        B nd = (base[q] + bonus) * unit * (t - k);
        y = I(min<B>(y, nd / h));
      }
      assert(y >= z);
      z = y;
    }
    out[l] = l ? min(z, out[l - 1]) : z;
  }
  return out;
}
bool prime(int p) {
  if (p < 2)
    return false;
  for (int d = 2; d * d <= p; d++)
    if (p % d == 0)
      return false;
  return true;
}
int main(int argc, char **argv) {
  const bool trace = argc == 2 && string(argv[1]) == "--trace";
  assert(argc == 1 || trace);
  int p0, N, m, steps, choice, count;
  while (cin >> p0 >> N >> m >> steps >> choice >> count) {
    assert(m >= 8 && m <= 1024 && p0 >= 7 && N <= 8192 && p0 <= N &&
           choice >= 0 && choice < 10 && steps >= 0 && steps <= 5);
    vector<int> x;
    for (int i = 1; i < m; i++)
      x.push_back(i);
    for (int j = 1; x.back() < N; j *= 2)
      for (int i = m; i < 2 * m; i++)
        x.push_back(i * j);
    assert(x.back() <= 16384 && count > 0 && count <= int(x.size()));
    vector<int> fixed(choice);
    for (auto &v : fixed) {
      cin >> v;
      assert(cin);
    }
    vector<I> W(x.size());
    for (int i = 0; i < count; i++) {
      cin >> W[i];
      assert(cin);
    }
    int stop = 0;
    int i = 0;
    for (int p = p0; p <= N; p++)
      if (prime(p)) {
        int use = i < choice ? fixed[i] : 0;
        assert(use == 0 || (use >= 1 && use <= p - 2 && p - 2 <= m));
        W = advance_row(p, x, W, use, steps);
        if (trace) {
          cout << p;
          for (auto v : W)
            cout << " " << v;
          cout << '\n';
        }
        i++;
        if (W.empty()) {
          stop = p;
          break;
        }
      }
    cout << stop << " " << i;
    for (auto u : W)
      cout << " " << u;
    cout << endl;
  }
}
