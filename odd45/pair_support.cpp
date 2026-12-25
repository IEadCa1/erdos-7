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
// z=Z_7, t=Z_11. Each site has one test weight for each ordering.
struct Task {
    int i, j;
    Site z = {}, t = {}, w[8] = {};
};
struct Bank {
    vector<vector<int>> cols;
    vector<vector<V>> rows;
    L bound = 0;
    void read(int r) {
        int d, m;
        cin >> d >> m;
        assert(1 <= d && d <= 4 * r && m >= 1 && m <= 10000000);
        cols.resize(d);
        rows.resize(m);
        for (auto &c : cols) {
            int k;
            cin >> k;
            assert(k >= 1 && k <= 4 * r);
            c.resize(k);
            for (auto &x : c) {
                cin >> x;
                assert(0 <= x && x < 4 * r);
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
            bound = max(bound, (L)b);
        }
        assert(cin);
    }
    Big calculate(const Grid &X, const L f[32][17], L mass) const {
        // At most 5 marginal increments are used, each bounded by
        // sum_i max_j c_ij * |cols_i| times 4*17*49 times the site weight.
        assert(Big(bound) * mass * 5 * 3332 < numeric_limits<L>::max());
        L a[32][17] = {};
        for (size_t j = 0; j < cols.size(); j++)
            for (int col : cols[j])
                for (int i = 0; i < X.n; i++)
                    a[j][i] += f[col][i];
        Big ans = 0;
        for (auto &row : rows) {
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
    int r, cap;
    L unit, c[4], tail[4];
    vector<Bank> bank;
    void read() {
        int n;
        cin >> unit >> r >> n >> cap;
        assert(cap == 0 || cap == 2);
        assert(unit == 10000000000ULL && r == 4 && 0 < n && n <= 144);
        for (auto &v : c) {
            cin >> v;
            assert(v <= 100 * unit);
        }
        for (auto &v : tail) {
            cin >> v;
            assert(v <= 100 * unit);
        }
        bank.resize(n);
        for (auto &b : bank)
            b.read(r);
    }
    pair<Big, Big> eval(const Grid &X, const Task &task) const {
        Big cost = 0, goal = 0;
        L mass = 0, f[32][17] = {};
        V terms[7][17] = {};
        for (int i = 0; i < X.n; i++) {
            int z = task.z[i], t = task.t[i];
            assert(1 <= z && z <= 6 && 1 <= t && t <= 6);
            int x = cap ? 7 : 3, D = cap ? 1 : 4, cross = cap ? 44 : 77;
            int g = (cap ? 47 : 20) - x * z, h = 54 - 5 * t;
            L w = 0;
            for (int o = 0; o < r; o++) {
                int y = task.w[o][i];
                assert(0 <= y && y <= 50000);
                w += y;
            }
            if (!w)
                continue;
            assert(g >= x && h >= 5);
            // Coefficients of the four event masks, in units of 1/60 (1/35 at height two).
            int co[] = {D * (g - x) * (h - 5) - cross, D * x * (h - 5), 5 * D * (g - x),
                        5 * D * x};
            mass += w;
            goal += Big(w) * unit * D * g * h;
            for (int m = 0; m < 4; m++) {
                assert(co[m] >= 0 && co[m] <= 3332);
                cost += Big(w) * co[m] * c[m];
                for (int o = 0; o < r; o++)
                    f[m * r + o][i] = L(co[m]) * task.w[o][i];
                for (int j = 0; j < 5; j++)
                    terms[m][i][j] = co[m] * w;
                cost += Big(tail[m]) * co[m] * w;
            }
            for (int j = 0; j < 5; j++) {
                if (j >= 1) {
                    terms[4][i][j] = (cap ? 10 : 20) * h * w;
                    terms[5][i][j] = (cap ? 5 : 20) * g * w;
                }
                terms[6][i][j] = cross * w;
            }
        }
        assert(0 < mass && mass <= 50000);
        for (int j = 0; j < 4; j++)
            cost += Big(X.support(terms[j])) * tail[j];
        for (int j = 4; j < 7; j++)
            cost += Big(X.support(terms[j])) * (j == 6 ? unit : unit / 10);
        cost += Big(mass) * (cap ? 44 : 77) * unit;
        for (auto &b : bank)
            cost += b.calculate(X, f, mass);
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
        for (auto s : {&t.z, &t.t})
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
