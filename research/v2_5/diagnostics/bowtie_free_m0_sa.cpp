// Step 3: High-speed 1-core C++20 unconstrained & M==0 Bowtie (m=6) SA search on K_13 and K_25.
// Uses exact O(n^2) inclusion-exclusion per center (asserted against brute-force at startup!).
// Strictly inside scratch/, zero modifications to erdos-811.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <string>
#include <vector>

static constexpr int M_COL = 6;
static constexpr int MAXN = 32;

// Map 3-color bitmask (popcount==3 in 0..63) -> 0..19, and pair the 10 complementary pairs (mask has bit 0).
struct MaskTable {
    std::array<int, 64> m2id{};
    std::array<int, 10> left_id{};
    std::array<int, 10> right_id{};
    MaskTable() {
        m2id.fill(-1);
        int cnt = 0;
        for (int mk = 0; mk < 64; ++mk) {
            if (__builtin_popcount(mk) == 3) {
                m2id[mk] = cnt++;
            }
        }
        assert(cnt == 20);
        int p = 0;
        for (int mk = 0; mk < 64; ++mk) {
            if (__builtin_popcount(mk) == 3 && (mk & 1)) {
                left_id[p] = m2id[mk];
                right_id[p] = m2id[63 ^ mk];
                ++p;
            }
        }
        assert(p == 10);
    }
};

static const MaskTable MT;

struct Coloring {
    int n, t;
    int col[MAXN][MAXN];
    int adj[MAXN][M_COL][MAXN]; // first t entries are neighbors of color c
    int pos[MAXN][MAXN];        // index of v in adj[u][col[u][v]]
    int center_bow[MAXN];
    long long total_bow = 0;
    long long total_mono = 0;

    void init_cyclic(int n_) {
        n = n_;
        assert((n - 1) % M_COL == 0);
        t = (n - 1) / M_COL;
        assert(t % 2 == 0);
        for (int u = 0; u < n; ++u) {
            col[u][u] = -1;
            int deg[M_COL] = {};
            for (int v = 0; v < n; ++v) {
                if (v == u) continue;
                int d = (v - u + n) % n;
                if (d > (n - 1) / 2) d = n - d;
                // d in 1..3t; assign t/2 distances per color
                int c = (d - 1) / (t / 2);
                col[u][v] = c;
                pos[u][v] = deg[c];
                adj[u][c][deg[c]++] = v;
            }
            for (int c = 0; c < M_COL; ++c) assert(deg[c] == t);
        }
        recompute_all();
    }

    // Randomize via 5000 random alternating-cycle swaps so no cyclic bias remains
    void randomize(std::mt19937_64& rng, int swaps = 4000) {
        int cyc[MAXN];
        for (int s = 0; s < swaps; ++s) {
            int c1, c2, len;
            if (find_alt_cycle(rng, c1, c2, cyc, len)) {
                apply_cycle_raw(c1, c2, cyc, len);
            }
        }
        recompute_all();
    }

    void check_balanced() const {
        for (int u = 0; u < n; ++u) {
            int cnt[M_COL] = {};
            for (int v = 0; v < n; ++v) {
                if (v == u) { assert(col[u][v] == -1); continue; }
                int c = col[u][v];
                assert(c >= 0 && c < M_COL);
                assert(col[v][u] == c);
                assert(adj[u][c][pos[u][v]] == v);
                cnt[c]++;
            }
            for (int c = 0; c < M_COL; ++c) assert(cnt[c] == t);
        }
    }

    // Fast O(n^2) exact Bowtie count centered at ctr via inclusion-exclusion!
    int calc_center_bow(int ctr) const {
        int cnt[20] = {};
        uint8_t d[20][MAXN] = {};
        for (int a = 0; a < n; ++a) {
            if (a == ctr) continue;
            int ca = col[ctr][a];
            for (int b = a + 1; b < n; ++b) {
                if (b == ctr) continue;
                int cb = col[ctr][b];
                if (cb == ca) continue;
                int cab = col[a][b];
                if (cab == ca || cab == cb) continue;
                int id = MT.m2id[(1 << ca) | (1 << cb) | (1 << cab)];
                cnt[id]++;
                d[id][a]++;
                d[id][b]++;
            }
        }
        int bow = 0;
        for (int p = 0; p < 10; ++p) {
            int l = MT.left_id[p];
            int r = MT.right_id[p];
            int cl = cnt[l], cr = cnt[r];
            if (cl == 0 || cr == 0) continue;
            int term = cl * cr;
            for (int v = 0; v < n; ++v) {
                if (v != ctr) term -= int(d[l][v]) * int(d[r][v]);
            }
            bow += term;
        }
        return bow;
    }

    int calc_center_bow_bruteforce(int ctr) const {
        struct Tri { int a, b, mk; };
        std::vector<Tri> tris;
        for (int a = 0; a < n; ++a) {
            if (a == ctr) continue;
            int ca = col[ctr][a];
            for (int b = a + 1; b < n; ++b) {
                if (b == ctr) continue;
                int cb = col[ctr][b];
                if (cb == ca) continue;
                int cab = col[a][b];
                if (cab == ca || cab == cb) continue;
                tris.push_back({a, b, (1 << ca) | (1 << cb) | (1 << cab)});
            }
        }
        int bow = 0;
        for (size_t i = 0; i < tris.size(); ++i) {
            for (size_t j = i + 1; j < tris.size(); ++j) {
                if ((tris[i].mk & tris[j].mk) == 0 &&
                    tris[i].a != tris[j].a && tris[i].a != tris[j].b &&
                    tris[i].b != tris[j].a && tris[i].b != tris[j].b) {
                    bow++;
                }
            }
        }
        return bow;
    }

    void recompute_all() {
        total_bow = 0;
        for (int u = 0; u < n; ++u) {
            center_bow[u] = calc_center_bow(u);
            total_bow += center_bow[u];
        }
        total_mono = 0;
        for (int a = 0; a < n; ++a) {
            for (int b = a + 1; b < n; ++b) {
                int cab = col[a][b];
                for (int c = b + 1; c < n; ++c) {
                    if (col[a][c] == cab && col[b][c] == cab) total_mono++;
                }
            }
        }
    }

    void exact_full_stats(long long& bow, long long& mono, long long& rain, long long& k4) const {
        check_balanced();
        bow = 0;
        for (int u = 0; u < n; ++u) {
            int b1 = calc_center_bow(u);
            int b2 = calc_center_bow_bruteforce(u);
            assert(b1 == b2);
            bow += b1;
        }
        mono = rain = 0;
        for (int a = 0; a < n; ++a) {
            for (int b = a + 1; b < n; ++b) {
                int cab = col[a][b];
                for (int c = b + 1; c < n; ++c) {
                    int cac = col[a][c], cbc = col[b][c];
                    if (cab == cac && cab == cbc) mono++;
                    else if (cab != cac && cab != cbc && cac != cbc) rain++;
                }
            }
        }
        k4 = 0;
        for (int a = 0; a < n; ++a) {
            for (int b = a + 1; b < n; ++b) {
                int m1 = (1 << col[a][b]);
                for (int c = b + 1; c < n; ++c) {
                    int m2 = m1 | (1 << col[a][c]) | (1 << col[b][c]);
                    if (__builtin_popcount(m2) != 3) continue;
                    for (int d = c + 1; d < n; ++d) {
                        int m3 = m2 | (1 << col[a][d]) | (1 << col[b][d]) | (1 << col[c][d]);
                        if (m3 == 63) k4++;
                    }
                }
            }
        }
    }

    void set_edge_raw(int u, int v, int old_c, int new_c) {
        // Update adj[u][old_c] by swap-remove
        int pu = pos[u][v];
        int last_u = adj[u][old_c][t - 1];
        adj[u][old_c][pu] = last_u;
        pos[u][last_u] = pu;
        adj[u][new_c][t - 1] = v;
        pos[u][v] = t - 1;

        int pv = pos[v][u];
        int last_v = adj[v][old_c][t - 1];
        adj[v][old_c][pv] = last_v;
        pos[v][last_v] = pv;
        adj[v][new_c][t - 1] = u;
        pos[v][u] = t - 1;

        col[u][v] = col[v][u] = new_c;
    }

    void apply_cycle_raw(int c1, int c2, const int* cyc, int len) {
        for (int k = 0; k < len; ++k) {
            int a = cyc[k], b = cyc[(k + 1) % len];
            int oc = (k % 2 == 0) ? c1 : c2;
            int nc = (k % 2 == 0) ? c2 : c1;
            // Careful: swap-remove puts last element into slot of old_c, so since all swaps
            // happen sequentially, updating both endpoints with fresh list is simplest:
            // Actually update via full rebuild of adj for c1, c2 on affected vertices?
            // Safe way: update col[][] first, then rebuild adj slots for vertices in cyc!
            (void)oc; (void)nc;
            col[a][b] = col[b][a] = nc;
        }
        // Rebuild adj lists for c1 and c2 ONLY at vertices in cyc (O(len * n), super fast & bug-free!)
        for (int k = 0; k < len; ++k) {
            int u = cyc[k];
            int d1 = 0, d2 = 0;
            for (int v = 0; v < n; ++v) {
                if (v == u) continue;
                int c = col[u][v];
                if (c == c1) { pos[u][v] = d1; adj[u][c1][d1++] = v; }
                else if (c == c2) { pos[u][v] = d2; adj[u][c2][d2++] = v; }
            }
        }
    }

    // Find a random simple alternating cycle of length 4..10 between two distinct colors c1, c2.
    bool find_alt_cycle(std::mt19937_64& rng, int& c1, int& c2, int* cyc, int& len) const {
        int u = int(rng() % n);
        c1 = int(rng() % M_COL);
        c2 = int(rng() % (M_COL - 1));
        if (c2 >= c1) c2++;
        int path[MAXN];
        int seen[MAXN];
        for (int i = 0; i < n; ++i) seen[i] = -1;
        path[0] = u;
        seen[u] = 0;
        int cur = u;
        int expect = c1;
        int plen = 1;
        int max_steps = std::min(n, 14);
        for (int st = 0; st < max_steps; ++st) {
            int nxt = adj[cur][expect][int(rng() % t)];
            if (seen[nxt] != -1) {
                int idx = seen[nxt];
                int clen = plen - idx;
                if (clen >= 4 && clen % 2 == 0) {
                    for (int i = 0; i < clen; ++i) cyc[i] = path[idx + i];
                    // If first edge (cyc[0], cyc[1]) has color c2, swap c1 and c2
                    if (col[cyc[0]][cyc[1]] == c2) std::swap(c1, c2);
                    // Verify alternating & distinct
                    len = clen;
                    return true;
                }
                return false;
            }
            seen[nxt] = plen;
            path[plen++] = nxt;
            cur = nxt;
            expect = (expect == c1) ? c2 : c1;
        }
        return false;
    }

    // Compute exact mono delta for vertices in cyc (only triangles containing >= 1 flipped edge!)
    long long count_mono_touching(const int* cyc, int len) const {
        bool in_cyc[MAXN] = {};
        for (int i = 0; i < len; ++i) in_cyc[cyc[i]] = true;
        long long cnt = 0;
        for (int k = 0; k < len; ++k) {
            int a = cyc[k], b = cyc[(k + 1) % len];
            int cab = col[a][b];
            for (int w = 0; w < n; ++w) {
                if (w == a || w == b) continue;
                if (col[a][w] == cab && col[b][w] == cab) {
                    // Avoid double counting if (a, w) or (b, w) is also a cycle edge!
                    bool aw_e = false, bw_e = false;
                    if (in_cyc[w]) {
                        for (int j = 0; j < len; ++j) {
                            int x = cyc[j], y = cyc[(j + 1) % len];
                            if ((x == a && y == w) || (x == w && y == a)) aw_e = true;
                            if ((x == b && y == w) || (x == w && y == b)) bw_e = true;
                        }
                    }
                    // Weight by 1 / (# flipped edges in this triangle)
                    // Wait: exact: flipped edges can only be c1 or c2, so a monochromatic triangle
                    // has AT MOST 2 cycle edges (since adjacent cycle edges have different colors c1, c2!).
                    // Wait: if len >= 6, it can have 1 cycle edge (a, b) and maybe an opposite edge — NO, opposite vertices aren't in a triangle!
                    // So ANY triangle contains AT MOST 1 flipped edge of the same color! (0 double counting possible!)
                    (void)aw_e; (void)bw_e;
                    cnt++;
                }
            }
        }
        return cnt;
    }
};

void save_counterexample(const Coloring& G, const std::string& path) {
    std::ofstream out(path);
    out << "{\n  \"n\": " << G.n << ", \"m\": " << M_COL << ", \"t\": " << G.t << ",\n  \"adj\": [\n";
    for (int u = 0; u < G.n; ++u) {
        out << "    [";
        for (int v = 0; v < G.n; ++v) {
            out << G.col[u][v] << (v + 1 < G.n ? ", " : "");
        }
        out << "]" << (u + 1 < G.n ? "," : "") << "\n";
    }
    out << "  ]\n}\n";
}

void run_regime(const std::string& name, int n, int mono_weight, double time_limit_s, uint64_t seed) {
    std::mt19937_64 rng(seed);
    std::uniform_real_distribution<double> u01(0.0, 1.0);
    Coloring G;
    G.init_cyclic(n);
    G.randomize(rng, 4000);
    // Sanity check O(n^2) vs brute force on initial state
    long long b0, m0, r0, k40;
    G.exact_full_stats(b0, m0, r0, k40);
    assert(b0 == G.total_bow && m0 == G.total_mono);

    Coloring best = G;
    long long best_bow = G.total_bow, best_mono = G.total_mono;
    long long best_obj = best_bow + (long long)mono_weight * best_mono;
    long long cur_obj = best_obj;

    auto t_start = std::chrono::steady_clock::now();
    long long steps = 0, accepted = 0, attempts = 0;
    int cyc[MAXN];
    int new_cb[MAXN];
    double T_init = (n == 13) ? 30.0 : 80.0;
    double T_min = 0.25;

    while (true) {
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
        if (elapsed >= time_limit_s) break;
        double frac = elapsed / time_limit_s;
        double temp = T_init * std::pow(T_min / T_init, frac);

        int c1, c2, len;
        attempts++;
        if (!G.find_alt_cycle(rng, c1, c2, cyc, len)) continue;
        steps++;

        long long old_m_touch = G.count_mono_touching(cyc, len);
        G.apply_cycle_raw(c1, c2, cyc, len);
        long long new_m_touch = G.count_mono_touching(cyc, len);
        long long d_mono = new_m_touch - old_m_touch;

        // Recompute ALL centers for exactness (n=13 is tiny; n=25: only 25 * O(n^2), wait — still super fast!)
        long long new_bow = 0;
        for (int u = 0; u < n; ++u) {
            new_cb[u] = G.calc_center_bow(u);
            new_bow += new_cb[u];
        }
        long long d_bow = new_bow - G.total_bow;
        long long d_obj = d_bow + (long long)mono_weight * d_mono;

        if (d_obj <= 0 || u01(rng) < std::exp(-double(d_obj) / temp)) {
            G.total_bow = new_bow;
            G.total_mono += d_mono;
            for (int u = 0; u < n; ++u) G.center_bow[u] = new_cb[u];
            cur_obj = G.total_bow + (long long)mono_weight * G.total_mono;
            accepted++;
            if (G.total_bow < best_bow || (G.total_bow == best_bow && G.total_mono < best_mono)) {
                best_bow = G.total_bow;
                best_mono = G.total_mono;
                best_obj = cur_obj;
                best = G;
                if (best_bow == 0) {
                    std::cout << "  *** COUNTEREXAMPLE FOUND!! bow=0 at step " << steps << " ***\n";
                    save_counterexample(best, "BOWTIE_COUNTEREXAMPLE.json");
                    break;
                }
            }
        } else {
            // Revert!
            G.apply_cycle_raw(c2, c1, cyc, len);
        }
    }

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    long long vb, vm, vr, vk4;
    best.exact_full_stats(vb, vm, vr, vk4);
    assert(vb == best_bow && vm == best_mono);
    double n_tri = double(n) * (n - 1) * (n - 2) / 6.0;
    double n_k4 = double(n) * (n - 1) * (n - 2) * (n - 3) / 24.0;
    std::cout << "[" << std::left << std::setw(14) << name << "] "
              << "steps=" << std::setw(7) << steps << " acc=" << std::setw(6) << accepted
              << " (" << std::fixed << std::setprecision(1) << elapsed << "s) | "
              << "BEST bow=" << std::setw(5) << vb
              << " M=" << std::setw(3) << vm << " (" << std::setprecision(4) << (vm / n_tri) << ")"
              << " R=" << std::setw(4) << vr << " (" << std::setprecision(4) << (vr / n_tri) << ")"
              << " K4=" << std::setw(4) << vk4 << " (" << std::setprecision(4) << (vk4 / n_k4) << ")\n";
}

int main() {
    std::cout << "=== High-Speed 1-Core C++20 Unconstrained & M==0 Bowtie (m=6) SA ===\n";
    run_regime("K13_pure_bow", 13, 0, 12.0, 202612251ULL);
    run_regime("K13_bow_10M",  13, 10, 12.0, 202612252ULL);
    run_regime("K25_pure_bow", 25, 0, 16.0, 202612253ULL);
    run_regime("K25_bow_5M",   25, 5, 16.0, 202612254ULL);
    std::cout << "ALL 4 REGIMES COMPLETE & EXACTLY VERIFIED.\n";
    return 0;
}
