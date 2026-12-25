// Read exact hinge vectors and integrate their supports over all candidate actions.
// All comparisons use nonnegative integers. No LP or floating-point evaluation.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
#ifdef NDEBUG
#error Keep all proof checks enabled
#endif
using namespace std;
using u64 = uint64_t;
using i128 = __int128;
constexpr int N = 36;
using site = array<int, N>;
template <size_t K> using Vec = array<u64, K>;
template <size_t K> using Rows = vector<Vec<K>>;
// A task consists of the seven-count z, the two test measures a,b,
// and their charge q for higher pure powers of 7.
struct Task {
    int h, t, n;
    site z = {}, a = {}, b = {}, q = {};
};
struct Result {
    u64 num, den;
    int main, other;
};
using Act = vector<site>;
template <size_t K> u64 sumv(const Vec<K> &a) {
    u64 x = 0;
    for (auto q : a)
        x += q;
    return x;
}
template <size_t K> void pareto(Rows<K> &r) {
    // Sort by a positive linear form, then remove vectors dominated componentwise.
    vector<pair<u64, int>> order;
    for (int i = 0; i < int(r.size()); i++)
        order.emplace_back(sumv(r[i]), i);
    sort(order.rbegin(), order.rend());
    Rows<K> m;
    for (auto [s, i] : order) {
        const auto &x = r[i];
        bool hit = false;
        for (auto &y : m) {
            size_t j = 0;
            while (j < K && y[j] >= x[j])
                ++j;
            if (j == K) {
                hit = true;
                break;
            }
        }
        if (!hit)
            m.push_back(x);
    }
    r.swap(m);
}
template <size_t K> u64 envelope(const Rows<K> &pos, const Rows<K> &price) {
    u64 ans = 0;
    for (const auto &u : price) {
        u64 best = 0;
        for (const auto &v : pos) {
            u64 s = 0;
            for (size_t j = 0; j < K; j++)
                s += u[j] * v[j];
            best = max(best, s);
        }
        ans += best;
    }
    return ans;
}
struct Packet {
    u64 unit, c;
    Rows<15> main;
    Rows<10> other;
    u64 sm, sb;
    template <size_t K> u64 bank(Rows<K> &A, int n) {
        i128 s = 0;
        A.resize(n);
        for (auto &t : A)
            for (auto &v : t) {
                cin >> v;
                assert(v <= 100000000000000ULL);
                s += v;
            }
        assert(cin && s < 1000000000000000ULL);
        return (u64)s;
    }
    void input() {
        int n, m;
        cin >> unit >> c >> n >> m;
        assert(cin && n >= 0 && m >= 0 && unit == 100000000000ULL && c < 100 * unit);
        sm = bank(main, n);
        sb = bank(other, m);
    }
    Result run(const Task &T, const Act &Z, int cap) const {
        int n = T.n;
        const int scale = (cap == 2 ? 7 : 6);
        u64 w = 0, init = 0;
        site A = {}, B = {}, R = {}, W = {};
        for (int j = 0; j < n; j++) {
            int z = T.z[j], a = T.a[j], b = T.b[j], u = T.q[j];
            assert(a >= 0 && b >= 0 && a <= 150000 && b <= 150000 && z >= 0 && z <= 6);
            int h = a + b;
            assert(0 <= u && u <= 6 * h && u <= scale * (6 - z) * h &&
                   (cap != 1 || u == 0));
            W[j] = h;
            w += h;
            A[j] = scale * a;
            B[j] = scale * b;
            R[j] = scale * (6 - z) * h - u;
            init += scale * z * h + u;
        }
        assert(0 < w && w <= 150000);
        i128 upper = (i128)w * (60 * unit + scale * c + 5 * (6 * scale * sm + scale * sb));
        assert(upper < numeric_limits<u64>::max());
        Rows<15> f;
        Rows<10> g;
        f.reserve(Z.size());
        g.reserve(Z.size());
        u64 overflow = 0;
        for (auto &h : Z) {
            Vec<15> x = {};
            u64 part = 0;
            for (int i = 0; i < n; i++) {
                int z = h[i];
                part += max(0, z * W[i] - T.q[i]);
                for (int j = 0; j < z - 1; j++) {
                    x[j] += R[i];
                    x[5 + j] += A[i];
                    x[10 + j] += B[i];
                }
            }
            if (cap != 1)
                overflow = max(overflow, part);
            // Suffix sums turn weighted threshold counts into hinge costs.
            for (int i = 3; i >= 0; i--)
                for (int j : {0, 5, 10})
                    x[j + i] += x[j + i + 1];
            Vec<10> y;
            copy(x.begin() + 5, x.end(), y.begin());
            f.push_back(x);
            g.push_back(y);
        }
        pareto(f);
        pareto(g);
        u64 num = (init + overflow) * unit + scale * w * c + envelope(f, main) +
                  envelope(g, other);
        return {num, 7 * scale * w * unit, int(f.size()), int(g.size())};
    }
};
int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    Packet P;
    P.input();
    int H, cap;
    cin >> H >> cap;
    assert(H > 0 && H <= 30 && (cap == 0 || cap == 1 || cap == 2));
    vector<Act> Z(H);
    vector<int> sizes(H);
    for (int h = 0; h < H; h++) {
        int n, m;
        cin >> n >> m;
        assert((n >= 1 && n <= N) && m > 0);
        sizes[h] = n;
        Z[h].resize(m);
        for (auto &a : Z[h])
            for (int j = 0; j < n; j++) {
                cin >> a[j];
                assert(a[j] >= 1 && a[j] <= 6);
            }
    }
    int M;
    cin >> M;
    assert(cin && M > 0);
    vector<Task> tasks(M);
    vector<Result> out(M);
    for (auto &T : tasks) {
        cin >> T.h >> T.t;
        assert(T.h >= 0 && T.h < H);
        T.n = sizes[T.h];
        for (auto u : {&T.z, &T.a, &T.b, &T.q})
            for (int j = 0; j < T.n; j++)
                cin >> (*u)[j];
        assert(cin);
    }
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic, 1)
#endif
    for (int i = 0; i < M; i++)
        out[i] = P.run(tasks[i], Z[tasks[i].h], cap);
    for (int i = 0; i < M; i++) {
        auto R = out[i];
        cout << tasks[i].h << ' ' << tasks[i].t << ' ' << R.num << ' ' << R.den << ' '
             << R.main << ' ' << R.other << '\n';
    }
}
