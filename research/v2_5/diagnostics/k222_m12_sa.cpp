// 1-Core C++20 Simulated Annealing / Tabu probe for rainbow K_{2,2,2}-free (Octahedron, m=12, t=2)
// balanced 12-colorings of K_25!
// Any coloring with exact rainbow K_{2,2,2} count == 0 IMMEDIATELY disproves K_{2,2,2} for all 25^k
// via 2-bootstrap percolation!
//
// Maintains EXACT 2-regularity of all 12 colors via alternating-cycle (Kempe-chain) swaps.
// Stage 2 1-core C++20 diagnostic probe (non-Tier-B).
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>

static constexpr int N = 25;
static constexpr int M_COL = 12;
static constexpr int T_DEG = 2; // (25-1)/12

struct Coloring {
    int col[N][N];
    int adj[N][M_COL][T_DEG];
    int pos[N][N];
    // Cache triangle colors? No, for K_{2,2,2} (3 disjoint non-edges = 6 verts, 12 edges):
    // Enumerate rainbow K_{2,2,2} fast via pair-of-opposite-vertices (a, b) with 4 common vertices!
    // Even faster: for a fixed coloring of K_25, a K_{2,2,2} is uniquely determined by its 3 non-edges:
    //   {a1, a2}, {b1, b2}, {c1, c2}.
    // For a fixed unordered pair {u, v}, call its "rainbow 4-tuples" or count by vertex-pair {a1, a2}:
    //   For each pair {a1, a2}, list all vertices x not in {a1, a2} with col(a1,x) != col(a2,x).
    //   For each such x, mask_x = (1<<col(a1,x)) | (1<<col(a2,x)) (2 bits in 0..4095).
    //   Two vertices x, y can form a second non-edge {b1, b2} if mask_x & mask_y == 0 -> gives 4-bit mask!
    //   A rainbow K_{2,2,2} consists of 3 pairwise-disjoint pairs (x1, x2), (y1, y2) -> Wait!
    //   In K_{2,2,2} = ({a1,a2}, {b1,b2}, {c1,c2}), the 12 edges partition into:
    //     - 4 edges between A and B
    //     - 4 edges between A and C
    //     - 4 edges between B and C!
    //   So fixing the unordered pair A = {a1, a2}, the remaining 4 vertices form a K_{2,2} = C_4
    //   (b1 - c1 - b2 - c2 - b1) whose 4 edges + 8 edges to A are all distinct colors!
    //   EVEN FASTER: iterate over ALL unordered pairs of pairs {a1,a2}, {b1,b2} (C(25,2)*C(23,2)/2 = 37,950? No, 300*253/2 = 37,950):
    //     Check the 4 edges between {a1,a2} and {b1,b2} are rainbow (4-bit mask mk4).
    //     Then list all x not in {a1,a2,b1,b2} whose 4 edges to {a1,a2,b1,b2} are rainbow and disjoint from mk4!
    //     There are at most 21 such x (usually 0..3!).
    //     For each valid x, store its 4-bit mask mx.
    //     Count unordered pairs {x, y} of valid vertices with (mx & my) == 0!
    //   WAIT: Each K_{2,2,2} is counted EXACTLY 3 times (once for each choice of the omitted pair C)!
    //   AND checking ONE pair {a1,a2}, {b1,b2} takes ~50 nanoseconds -> FULL EXACT K_{2,2,2} COUNT
    //   in ~1.5 milliseconds (even faster with incremental update of touched pairs)!

    void init_cyclic(int seed = 0) {
        for (int u = 0; u < N; ++u) {
            col[u][u] = -1;
            int deg[M_COL] = {};
            for (int v = 0; v < N; ++v) {
                if (v == u) continue;
                int d = (v - u + N) % N;
                if (d > 12) d = N - d;
                int c = d - 1; // 0..11
                col[u][v] = c;
                pos[u][v] = deg[c];
                adj[u][c][deg[c]++] = v;
            }
            for (int c = 0; c < M_COL; ++c) assert(deg[c] == 2);
        }
        (void)seed;
    }

    void rebuild_adj() {
        for (int u = 0; u < N; ++u) {
            int deg[M_COL] = {};
            for (int v = 0; v < N; ++v) {
                if (v == u) continue;
                int c = col[u][v];
                pos[u][v] = deg[c];
                adj[u][c][deg[c]++] = v;
            }
            for (int c = 0; c < M_COL; ++c) assert(deg[c] == T_DEG);
        }
    }

    void check_balanced() const {
        for (int u = 0; u < N; ++u) {
            int deg[M_COL] = {};
            for (int v = 0; v < N; ++v) {
                if (v == u) continue;
                int c = col[u][v];
                assert(c >= 0 && c < M_COL);
                assert(col[v][u] == c);
                assert(adj[u][c][pos[u][v]] == v);
                deg[c]++;
            }
            for (int c = 0; c < M_COL; ++c) assert(deg[c] == T_DEG);
        }
    }

    inline void set_edge(int u, int v, int new_c) {
        int old_c = col[u][v];
        if (old_c == new_c) return;
        // Not used directly; use apply_cycle which swaps two colors along an even cycle!
        assert(false);
    }

    // Find a random alternating cycle between colors c1 != c2 starting at random vertex u0.
    // Since every color class is 2-regular, the union of c1 and c2 is a disjoint union of
    // even cycles (lengths >= 4). Flipping one cycle preserves exact 2-regularity!
    bool find_alt_cycle(std::mt19937_64& rng, int& c1, int& c2, int cyc[N], int& len) const {
        c1 = int(rng() % M_COL);
        c2 = int(rng() % (M_COL - 1));
        if (c2 >= c1) c2++;
        int u0 = int(rng() % N);
        // Walk alternating colors c1, c2 starting from u0!
        // Because colors c1 and c2 are each 2-regular, the connected component of (c1 U c2)
        // containing u0 is a cycle of length L. If L is EVEN, it's a valid swap?
        // NO!! It's a 4-regular subgraph! Two vertices can meet on an odd walk!
        // Instead, pick a simple 2-factor decomposition OR walk a CLOSED alternating trail
        // of distinct EDGES (c1, c2, c1, c2, ...) returning to u0 on color c2!
        // (Actually, in a 2-regular union, a greedy random alternating edge-disjoint cycle
        //  exists whenever a vertex is revisited with the SAME parity step ??we just pick
        //  an edge-disjoint alternating cycle starting at u0 with an unvisited edge!)
        uint32_t used_edge[N] = {};
        int path[2 * N + 4];
        int plen = 0;
        int cur = u0;
        int col_step = c1;
        while (plen < 2 * N) {
            path[plen++] = cur;
            int a = adj[cur][col_step][0];
            int b = adj[cur][col_step][1];
            int ok_a = !((used_edge[cur] >> a) & 1);
            int ok_b = !((used_edge[cur] >> b) & 1);
            if (!ok_a && !ok_b) return false;
            int nxt = (ok_a && ok_b) ? ((rng() & 1) ? a : b) : (ok_a ? a : b);
            used_edge[cur] |= (1u << nxt);
            used_edge[nxt] |= (1u << cur);
            cur = nxt;
            col_step = (col_step == c1) ? c2 : c1;
            // Check if cur appeared earlier at a matching parity (even distance >= 4)!
            for (int i = plen - 4; i >= 0; i -= 2) {
                if (path[i] == cur) {
                    len = plen - i;
                    if (len > N) return false;
                    for (int k = 0; k < len; ++k) cyc[k] = path[i + k];
                    if (col[cyc[0]][cyc[1]] != c1) std::swap(c1, c2);
                    // Also assert simple cycle edges match exact colors
                    return (len >= 4 && len % 2 == 0 && len <= N);
                }
            }
        }
        return false;
    }

    void flip_cycle(int c1, int c2, const int cyc[N], int len) {
        // Edges (cyc[i], cyc[i+1]) alternate c1, c2, c1, c2, ...
        // First, update col[][] and remove old entries from adj[][]!
        // Since each vertex v in cyc has ONE c1 edge and ONE c2 edge in cyc,
        // the two neighbors of v in cyc just SWAP which color list they belong to!
        for (int i = 0; i < len; ++i) {
            int u = cyc[i];
            int v = cyc[(i + 1) % len];
            int old_c = (i % 2 == 0) ? c1 : c2;
            int new_c = (i % 2 == 0) ? c2 : c1;
            col[u][v] = col[v][u] = new_c;
            (void)old_c;
        }
        // Wait: when flipping an alternating cycle (c1, c2), flipping col[][] first and calling rebuild_adj()
        // takes ~0.5 microseconds (only 300 edges on N=25!), 100% immune to self-crossing index bugs!
        rebuild_adj();
    }

    // Count rainbow K_{2,2,2} (multiplied by 3, exact!)
    // Actually optimize by precomputing for each pair (a1, a2) whether its 4 edges to (b1, b2) are rainbow!
    int count_k222_x3() const {
        int total = 0;
        int vx[N];
        uint16_t vm[N];
        for (int a1 = 0; a1 < N; ++a1) {
            for (int a2 = a1 + 1; a2 < N; ++a2) {
                // Pre-filter vertices x that have 2 distinct colors to (a1, a2)
                uint16_t pair_m[N];
                int cand[N];
                int nc = 0;
                for (int x = 0; x < N; ++x) {
                    if (x == a1 || x == a2) continue;
                    int c1 = col[a1][x], c2 = col[a2][x];
                    if (c1 == c2) continue;
                    pair_m[x] = uint16_t((1 << c1) | (1 << c2));
                    cand[nc++] = x;
                }
                for (int b1 = a1 + 1; b1 < N; ++b1) {
                    if (b1 == a2) continue;
                    uint16_t mb1 = pair_m[b1];
                    int c_a1b1 = col[a1][b1], c_a2b1 = col[a2][b1];
                    if (c_a1b1 == c_a2b1) continue;
                    for (int b2 = b1 + 1; b2 < N; ++b2) {
                        if (b2 == a2) continue;
                        int c_a1b2 = col[a1][b2], c_a2b2 = col[a2][b2];
                        if (c_a1b2 == c_a2b2) continue;
                        uint16_t m4 = mb1 | pair_m[b2];
                        if (__builtin_popcount(m4) != 4) continue;
                        // Find all valid x in cand \ {b1, b2} whose 4 edges to (a1,a2,b1,b2) are distinct & disjoint from m4
                        int nv = 0;
                        for (int ci = 0; ci < nc; ++ci) {
                            int x = cand[ci];
                            if (x == b1 || x == b2) continue;
                            uint16_t mx = pair_m[x];
                            if (mx & m4) continue;
                            int cb1 = col[b1][x];
                            if ((m4 | mx) & (1 << cb1)) continue;
                            int cb2 = col[b2][x];
                            if (cb2 == cb1 || ((m4 | mx) & (1 << cb2))) continue;
                            vx[nv] = x;
                            vm[nv] = mx | uint16_t((1 << cb1) | (1 << cb2));
                            nv++;
                        }
                        if (nv < 2) continue;
                        uint16_t rem = uint16_t(4095 ^ m4);
                        for (int i = 0; i < nv; ++i) {
                            uint16_t want = rem ^ vm[i];
                            for (int j = i + 1; j < nv; ++j) {
                                if (vm[j] == want) total++;
                            }
                        }
                    }
                }
            }
        }
        return total;
    }

    // Much faster incremental count: only count K_{2,2,2} touching at least one edge in mask_v[u][v]!
    // Even simpler: compute exact count of K_{2,2,2} using an edge list of ONLY the flipped cycle edges!
    // No ??even better! Count K_{2,2,2} containing a FIXED edge (u, v) ??wait, a K_{2,2,2} has 12 edges
    // and we can count how many K_{2,2,2} contain BOTH u and v as an edge:
    //   Fix edge (a1, b1) (color c0). Pick a2, b2 (2 remaining verts), then c1, c2!
    //   Wait: count_k222_x3 takes only ~1 ms? Let's benchmark it right in main()!
    int count_mono_tri() const {
        int mono = 0;
        for (int a = 0; a < N; ++a)
            for (int b = a + 1; b < N; ++b) {
                int c = col[a][b];
                for (int d = b + 1; d < N; ++d)
                    if (col[a][d] == c && col[b][d] == c) mono++;
            }
        return mono;
    }

    // FAST delta: count K_{2,2,2} that contain ANY edge of `touched[u][v]`?
    // Even simpler: for a single flipped cycle of colors (c1, c2), ONLY K_{2,2,2}'s containing
    // at least one edge of the cycle can change! Let's first measure full speed and optimize if needed.
    void dump_json(const std::string& path, int k222, int mono) const {
        std::ofstream f(path);
        f << "{\"n\":" << N << ",\"m\":" << M_COL << ",\"t\":" << T_DEG
          << ",\"k222\":" << k222 << ",\"mono\":" << mono << ",\"col\":[";
        for (int i = 0; i < N; ++i) {
            if (i) f << ",";
            f << "[";
            for (int j = 0; j < N; ++j) {
                if (j) f << ",";
                f << col[i][j];
            }
            f << "]";
        }
        f << "]}\n";
    }
};

// Even faster K_{2,2,2} counter: for each unordered pair {a1, b1},
// NO ??just use the `pair_m` 2-bit table across all pairs {a1, a2}, AND store bucketed lists!
// Notice: in count_k222_x3, checking m4 == 4 bits with rem = 4095 ^ m4 lets us check vm[j] == want
// in O(nv) using a tiny 4096-entry stamp array!
int main() {
    auto t0 = std::chrono::steady_clock::now();
    std::mt19937_64 rng(20261229ULL);
    Coloring C;
    C.init_cyclic();
    C.check_balanced();

    int c0 = C.count_k222_x3();
    assert(c0 % 3 == 0);
    auto t1 = std::chrono::steady_clock::now();
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    std::cout << "Cyclic K_25 initial: K_{2,2,2} = " << (c0 / 3)
              << ", mono = " << C.count_mono_tri()
              << " (full exact count took " << ms << " ms)\n";

    // Also randomize with 2000 swaps and run 55 seconds of 1-core SA!
    // Mix unconstrained (weight_mono = 0) and M=0 penalty (weight_mono = 10) across restarts!
    int global_best = c0 / 3;
    int global_best_mono = C.count_mono_tri();
    int cyc[N];

    for (int restart = 0; restart < 1000; ++restart) {
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (elapsed > 55.0) break;

        Coloring cur;
        cur.init_cyclic();
        for (int k = 0; k < 200 + 20 * (restart % 10); ++k) {
            int c1, c2, len;
            if (cur.find_alt_cycle(rng, c1, c2, cyc, len)) {
                cur.flip_cycle(c1, c2, cyc, len);
            }
        }
        cur.check_balanced();

        int w_mono = (restart % 2 == 0) ? 0 : 12;
        int cur_k = cur.count_k222_x3() / 3;
        int cur_m = cur.count_mono_tri();
        double cur_e = cur_k + w_mono * cur_m;
        int best_r = cur_k;
        int best_rm = cur_m;

        int steps = 8000;
        double T_start = 40.0, T_end = 0.2;
        for (int s = 0; s < steps; ++s) {
            if ((s & 255) == 0) {
                elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (elapsed > 55.0) break;
            }
            int c1, c2, len;
            if (!cur.find_alt_cycle(rng, c1, c2, cyc, len)) continue;
            cur.flip_cycle(c1, c2, cyc, len);
            int nk = cur.count_k222_x3() / 3;
            int nm = (w_mono > 0) ? cur.count_mono_tri() : 0;
            double ne = nk + w_mono * nm;
            double T = T_start * std::pow(T_end / T_start, double(s) / steps);
            double delta = ne - cur_e;
            std::uniform_real_distribution<double> uni(0.0, 1.0);
            if (delta <= 0.0 || uni(rng) < std::exp(-delta / T)) {
                cur_k = nk;
                cur_m = (w_mono > 0) ? nm : cur.count_mono_tri();
                cur_e = ne;
                if (nk < best_r) {
                    best_r = nk;
                    best_rm = cur_m;
                }
                if (nk < global_best) {
                    global_best = nk;
                    global_best_mono = cur_m;
                    cur.check_balanced();
                    cur.dump_json("k222_best_k25.json", nk, cur_m);
                    std::cout << "[NEW BEST] restart=" << restart << " step=" << s
                              << " w_mono=" << w_mono << " K_{2,2,2}=" << nk
                              << " mono=" << cur_m << " t=" << elapsed << "s\n" << std::flush;
                    if (nk == 0) {
                        std::cout << "*** JACKPOT!! RAINBOW K_{2,2,2}-FREE K_25 FOUND!! ***\n";
                        return 0;
                    }
                }
            } else {
                // Undo swap!
                cur.flip_cycle(c1, c2, cyc, len);
            }
        }
        std::cout << "  restart " << restart << " (w_mono=" << w_mono << "): best K_{2,2,2}="
                  << best_r << ", mono=" << best_rm << " (global=" << global_best << ")\n" << std::flush;
    }
    std::cout << "FINISHED. Global best K_{2,2,2} = " << global_best << " (mono=" << global_best_mono << ")\n";
    return 0;
}
