#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
#include "grid.hpp"
// The count vectors are followed by one test measure for each order.
struct Task {
    int i, j;
    Site digits[3] = {}, w[8] = {};
};
struct Bank {
    vector<vector<int>> cols;
    vector<vector<V>> rows;

    void read(int r) {
        int d, m;
        cin >> d >> m;
        assert(1 <= d && d <= 8 * r && m >= 1 && m <= 10000000);
        cols.resize(d);
        rows.resize(m);
        for (auto &c : cols) {
            int k;
            cin >> k;
            assert(k >= 1 && k <= 8 * r);
            c.resize(k);
            for (auto &x : c) {
                cin >> x;
                assert(0 <= x && x < 8 * r);
            }
        }
        for (auto &v : rows) {
            v.resize(d);
            Big b = 0;
            for (int i = 0; i < d; i++) {
                auto &g = v[i];
                for (auto &x : g)
                    cin >> x;
                assert(is_sorted(g.begin(), g.end()));
                b += Big(g.back()) * cols[i].size();
            }
            assert(b < 10000000000000ULL);
        }
        assert(cin);
    }
    Big calculate(const Grid &X, const L f[64][17]) const {
        // The dot product bound is checked separately for every row.
        // Each site contributes at most five increments.

        L a[64][17] = {};
        for (size_t j = 0; j < cols.size(); j++)
            for (int col : cols[j])
                for (int i = 0; i < X.n; i++)
                    a[j][i] += f[col][i];
        L weights[64] = {};
        for (size_t j = 0; j < cols.size(); j++)
            for (int i = 0; i < X.n; i++)
                weights[j] += a[j][i];
        Big ans = 0;
        for (auto &row : rows) {
            Big ub = 0;
            for (size_t j = 0; j < row.size(); j++)
                ub += Big(weights[j]) * row[j][4];
            assert(ub * 5 < numeric_limits<L>::max());
            V g[17] = {};
            for (size_t j = 0; j < cols.size(); j++) {
                const auto &h = row[j];
                for (int i = 0; i < X.n; i++) {
                    L y = a[j][i];
                    for (int k = 0; k < 5; k++)
                        g[i][k] += y * h[k];
                }
            }
            ans += X.support(g);
        }
        return ans;
    }
};
struct Rates {
    int r, dim, limit;
    int64_t prime[3], den[3], rem[3];
    L unit, c[8], tail[8][6];
    vector<Bank> bank;
    void read() {
        int n;
        cin >> dim >> r >> unit >> n;
        assert(2 <= dim && dim <= 3 && (r == 4 || r == 8));
        assert((unit == 1000000000ULL || unit == 10000000000ULL) && n > 0 && n <= 1728);
        limit = 1 << dim;
        for (int i = 0; i < dim; i++) {
            cin >> prime[i] >> den[i] >> rem[i];
            assert(prime[i] >= 7 && prime[i] <= 64 && den[i] >= 1 && den[i] <= 64);
            assert(rem[i] >= 0 && rem[i] <= 64);
        }
        for (int j = 0; j < limit; j++) {
            cin >> c[j];
            assert(c[j] <= 1000 * unit);
        }
        for (int j = 0; j < limit; j++)
            for (auto &x : tail[j]) {
                cin >> x;
                assert(x <= 1000 * unit);
            }
        bank.resize(n);
        for (auto &b : bank)
            b.read(r);
    }
    pair<Big, Big> eval(const Grid &X, const Task &task) const {
        Big cost = 0, goal = 0;
        L mass = 0, f[64][17] = {}, a[8][17] = {}, y[8][17] = {};
        for (int i = 0; i < X.n; i++) {
            int64_t g[3], b[3];
            L w = 0;
            for (int o = 0; o < r; o++) {
                int x = task.w[o][i];
                assert(0 <= x && x <= 50000);
                w += x;
            }
            if (!w)
                continue;
            mass += w;
            // Each of at most three factors has absolute value at most
            // 4096. The product and all signed corrections fit int64_t.
            int64_t vol = 1;
            for (int j = 0; j < dim; j++) {
                int x = task.digits[j][i];
                assert(1 <= x && x <= 6);
                g[j] = den[j] * (prime[j] - x) - 2 * rem[j];
                b[j] = g[j] - den[j];
                assert(b[j] >= 0);
                vol *= g[j];
            }
            goal += Big(w) * unit * vol;
            for (int B = 1; B < limit; B++) {
                int64_t v = 1;
                bool pure = __builtin_popcount(B) == 1;
                for (int j = 0; j < dim; j++)
                    v *= ((B >> j) & 1) ? (pure ? rem[j] : den[j] + rem[j]) : g[j];
                assert(0 <= v && v <= 1000000);
                y[B][i] = v * w;
            }
            for (int m = 0; m < limit; m++) {
                int64_t v = 1;
                for (int j = 0; j < dim; j++)
                    v *= ((m >> j) & 1) ? den[j] : b[j];
                // Remove the credit for every disjoint cross support.
                for (int B = 1; B < limit; B++)
                    if (!(m & B) && __builtin_popcount(B) >= 2) {
                        int64_t tax = 1;
                        for (int j = 0; j < dim; j++)
                            tax *= ((m >> j) & 1)   ? den[j]
                                   : ((B >> j) & 1) ? den[j] + rem[j]
                                                    : b[j];
                        v -= tax;
                    }
                assert(v >= 0 && v <= 1000000);
                cost += Big(w) * v * c[m];
                for (int o = 0; o < r; o++)
                    f[m * r + o][i] = L(v) * task.w[o][i];
                a[m][i] = w * v;
            }
        }
        assert(0 < mass && mass <= 50000);
        for (int b = 1; b < limit; b++) {
            bool pure = __builtin_popcount(b) == 1;
            L start = 0;
            V g[17] = {};
            for (int i = 0; i < X.n; i++) {
                if (!pure)
                    start += y[b][i];
                for (int j = int(pure); j < 5; j++)
                    g[i][j] = y[b][i];
            }
            cost += Big(unit) * (start + X.support(g));
        }
        for (int m = 0; m < limit; m++) {
            // Six-point convex-order bound for the product tail.
            L H[8] = {};
            for (int idx = 1; idx < 6; idx++) {
                V g[17] = {};
                for (int i = 0; i < X.n; i++)
                    for (int j = idx - 1; j < 5; j++)
                        g[i][j] = a[m][i];
                H[idx] = X.support(g);
            }
            H[0] = H[1];
            for (int i = 0; i < X.n; i++)
                H[0] += a[m][i];
            for (int j = 1; j <= 6; j++) {
                assert(H[j - 1] + H[j + 1] >= 2 * H[j]);
                cost += Big(H[j - 1] + H[j + 1] - 2 * H[j]) * tail[m][j - 1];
            }
        }
        for (auto &b : bank)
            cost += b.calculate(X, f);
        return {cost, goal};
    }
};
void output(Big x) {
    if (x >= 10)
        output(x / 10);
    cout << char('0' + x % 10);
}
int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    Rates R;
    R.read();
    array<Grid, 6> X;
    for (auto &x : X)
        x.read();
    int n;
    cin >> n;
    assert(n > 0 && n <= 1000000);
    vector<Task> tasks(n);
    for (auto &t : tasks) {
        cin >> t.i >> t.j;
        assert(0 <= t.i && t.i < 6);
        int m = X[t.i].n;
        for (int v = 0; v < R.dim; v++)
            for (int j = 0; j < m; j++)
                cin >> t.digits[v][j];
        for (int j = 0; j < R.r; j++)
            for (int k = 0; k < m; k++)
                cin >> t.w[j][k];
        assert(cin);
    }
    vector<pair<Big, Big>> out(n);
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic, 1)
#endif
    for (int i = 0; i < n; i++)
        out[i] = R.eval(X[tasks[i].i], tasks[i]);
    for (int i = 0; i < n; i++) {
        cout << tasks[i].i << ' ' << tasks[i].j << ' ';
        output(out[i].first);
        cout << ' ';
        output(out[i].second);
        cout << '\n';
    }
}
