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
// Triple rows are the 3 fixed count vectors followed by eight test measures.
struct Task {
    int i, j;
    Site z = {}, t = {}, u = {}, w[8] = {};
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
    int r;
    L unit, c[8], tail[8][6];
    vector<Bank> bank;
    void read() {
        int n;
        cin >> unit >> r >> n;
        assert(unit == 1000000000ULL && r == 8 && n > 0 && n <= 1728);
        for (auto &v : c) {
            cin >> v;
            assert(v <= 1000 * unit);
        }
        for (auto &row : tail)
            for (auto &v : row) {
                cin >> v;
                assert(v <= 1000 * unit);
            }
        bank.resize(n);
        for (auto &b : bank)
            b.read(r);
    }
    pair<Big, Big> eval(const Grid &X, const Task &task) const {
        Big cost = 0, goal = 0;
        L mass = 0, f[64][17] = {}, a[8][17] = {}, y[8][17] = {};
        const int p[3] = {7, 11, 13};
        for (int i = 0; i < X.n; i++) {
            int d[3] = {task.z[i], task.t[i], task.u[i]}, q[3], j0[3];
            L w = 0;
            for (int o = 0; o < r; o++) {
                int x = task.w[o][i];
                assert(0 <= x && x <= 50000);
                w += x;
            }
            if (!w)
                continue;
            mass += w;
            int vol = 1;
            for (int j = 0; j < 3; j++) {
                assert(1 <= d[j] && d[j] <= 6);
                q[j] = (p[j] - 1) * (p[j] - d[j]) - 2;
                j0[j] = q[j] - (p[j] - 1);
                assert(j0[j] > 0);
                vol *= q[j];
            }
            goal += Big(w) * unit * vol;
            for (int b = 1; b < 8; b++) {
                int v = 1;
                for (int j = 0; j < 3; j++)
                    v *= ((b >> j) & 1) ? (__builtin_popcount(b) == 1 ? 1 : p[j]) : q[j];
                y[b][i] = v * w;
            }
            // The coefficients remove all discounts for subsets disjoint
            // from the active set m. At m=0 this checks the total budget.
            for (int m = 0; m < 8; m++) {
                int v = 1;
                for (int j = 0; j < 3; j++)
                    v *= ((m >> j) & 1) ? (p[j] - 1) : j0[j];
                for (int b = 1; b < 8; b++)
                    if (!(b & m) && __builtin_popcount(b) >= 2) {
                        int t = 1;
                        for (int j = 0; j < 3; j++)
                            t *= ((m >> j) & 1)   ? (p[j] - 1)
                                 : ((b >> j) & 1) ? p[j]
                                                  : j0[j];
                        v -= t;
                    }
                assert(v >= 0 && v <= 500000);
                cost += Big(w) * v * c[m];
                for (int o = 0; o < r; o++)
                    f[m * r + o][i] = L(v) * task.w[o][i];
                a[m][i] = w * v;
            }
        }
        assert(0 < mass && mass <= 50000);
        for (int b = 1; b < 8; b++) {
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
        for (int m = 0; m < 8; m++) {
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
        for (auto s : {&t.z, &t.t, &t.u})
            for (int j = 0; j < m; j++)
                cin >> (*s)[j];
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
