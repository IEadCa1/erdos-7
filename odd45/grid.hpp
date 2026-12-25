#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using L = uint64_t;
using Big = __uint128_t;
using V = array<L, 5>;
using Site = array<int, 17>;
// The paired test is used only on the six full mod-45 charts.
struct Grid {
    int n, block[17], u[40][17];
#ifdef ODD45_LITERAL
    vector<Site> masks;
#endif
    void read() {
        cin >> n;
        assert(n > 0 && n <= 17);
        for (int k = 0; k < n; k++) {
            int r, i, c;
            cin >> r >> i >> c;
            assert(r >= 0 && r < 2 && i >= 0 && i < 5 && c >= 0 && c < 4);
            block[k] = 4 * r + c;
            assert(0 <= block[k] && block[k] < 8);
            for (int j = 0; j < 40; j++)
                u[j][k] = (r == j / 20) + (i == j / 4 % 5) + (c == j % 4);
        }
#ifdef ODD45_LITERAL
        int m;
        cin >> m;
        assert(m > 0);
        masks.resize(m);
        for (auto &row : masks)
            for (int i = 0; i < n; i++) {
                cin >> row[i];
                assert(row[i] >= 1 && row[i] <= 6);
            }
#endif
    }
    // Five increments at each site, zero price at 1. For each of the
    // 40 branch/row/column choices the block and point are optimized
    // together. See (P9). No sorting of the site weights is assumed.
    L support(const V *g) const {
#ifdef ODD45_LITERAL
        // Audit path: exhaust the actual CRT vectors, with no (P9) shortcut.
        L table[17][7] = {};
        L ans = 0;
        for (int i = 0; i < n; i++)
            for (int k = 1; k <= 5; k++)
                table[i][k + 1] = table[i][k] + g[i][k - 1];
        for (auto &row : masks) {
            L v = 0;
            for (int i = 0; i < n; i++)
                v += table[i][row[i]];
            ans = max(ans, v);
        }
        return ans;
#else
        V pref[17];
        L ans = 0;
        for (int k = 0; k < n; k++) {
            pref[k][0] = 0;
            for (int j = 1; j <= 4; j++)
                pref[k][j] = pref[k][j - 1] + g[k][j - 1];
        }
        for (auto &cnt : u) {
            L b[8] = {}, dp[8] = {};
            L d = 0, all = 0;
            for (int k = 0; k < n; k++) {
                int h = block[k], j = cnt[k];
                all += pref[k][j];
                b[h] += g[k][j];
                d = max(d, g[k][j]);
                dp[h] = max(dp[h], g[k][j + 1]);
            }
            for (int i = 0; i < 8; i++)
                ans = max(ans, all + b[i] + max(d, dp[i]));
        }
        return ans;
#endif
    }
};
