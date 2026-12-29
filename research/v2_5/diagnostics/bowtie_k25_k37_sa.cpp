// stage15_bowtie_k25_sa.cpp — Single-threaded C++20 Exact 2-Switch SA on K_25 (t=4) & K_37 (t=6)
// Note: K_19 (t=3) is parity-impossible (19*3 = 57 odd, so NO balanced 6-coloring exists!).
// Strictly preserves deg_c(v) = t at every vertex on every alternating 4-cycle 2-switch!
// Exact brute-force verification of (bow, M) and degree balance at start and end.
// Compile: g++ -O3 -std=c++20 stage15_bowtie_k25_sa.cpp -o stage15_bowtie_k25_sa.exe
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using namespace std;

static constexpr int M = 6;

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed) {}
    inline uint64_t next() {
        uint64_t x = s;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        return s = x;
    }
    inline double uniform() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
    inline int randint(int n) { return int(next() % uint64_t(n)); }
};

struct ColorState {
    int n, t;
    vector<uint8_t> c; // n*n
    // Track exact counts of rainbow triangles per vertex as a 20-bit mask?
    // Even faster & cleaner: for each vertex v and rainbow triple ti in 0..19, store rcnt[v][ti]!
    // Then bow(v) = sum_{i=0..9} rcnt[v][T_i] * rcnt[v][COMP_i]!
    // And total mono triangles M_cnt = sum_{a<b<d} [c(a,b)=c(a,d)=c(b,d)]!
    int RTI[6][6][6];
    int PAIRS[10][2];
    int COMP_OF[20];
    vector<int32_t> rcnt; // n * 20
    int64_t bow_tot = 0;
    int64_t mono_tot = 0;

    ColorState(int n_, int t_) : n(n_), t(t_), c(n_ * n_, 0), rcnt(n_ * 20, 0) {
        int idx = 0;
        int tr[20][3];
        for (int a = 0; a < 6; ++a)
            for (int b = 0; b < 6; ++b)
                for (int d = 0; d < 6; ++d) RTI[a][b][d] = -1;
        for (int a = 0; a < 6; ++a)
            for (int b = a + 1; b < 6; ++b)
                for (int d = b + 1; d < 6; ++d) {
                    tr[idx][0] = a; tr[idx][1] = b; tr[idx][2] = d;
                    RTI[a][b][d] = RTI[a][d][b] = RTI[b][a][d] =
                    RTI[b][d][a] = RTI[d][a][b] = RTI[d][b][a] = idx;
                    ++idx;
                }
        int pi = 0;
        for (int i = 0; i < 20; ++i) {
            int mk = (1 << tr[i][0]) | (1 << tr[i][1]) | (1 << tr[i][2]);
            int q[3], qi = 0;
            for (int x = 0; x < 6; ++x) if (!((mk >> x) & 1)) q[qi++] = x;
            COMP_OF[i] = RTI[q[0]][q[1]][q[2]];
            if (i < COMP_OF[i]) { PAIRS[pi][0] = i; PAIRS[pi][1] = COMP_OF[i]; ++pi; }
        }
        init_cyclic();
        // Scramble slightly? We'll do random 2-switches in restarts.
        recompute_all();
    }

    inline uint8_t col(int u, int v) const { return c[u * n + v]; }
    inline void set_col(int u, int v, uint8_t k) { c[u * n + v] = c[v * n + u] = k; }

    void init_cyclic() {
        // K_{6t+1} with t even: for d = 1..3t, assign color (d-1) % 6? Wait: color k needs t/2 differences!
        // Assign d in 1..3t into 6 buckets of size t/2 each.
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v) {
                int d = v - u;
                if (d > n / 2) d = n - d;
                uint8_t k = uint8_t((d - 1) % 6);
                set_col(u, v, k);
            }
    }

    bool verify_balanced() const {
        for (int u = 0; u < n; ++u) {
            int cnt[6] = {};
            for (int v = 0; v < n; ++v) if (v != u) cnt[col(u, v)]++;
            for (int k = 0; k < 6; ++k) if (cnt[k] != t) return false;
        }
        return true;
    }

    void recompute_all() {
        fill(rcnt.begin(), rcnt.end(), 0);
        mono_tot = 0;
        for (int a = 0; a < n; ++a)
            for (int b = a + 1; b < n; ++b) {
                uint8_t cab = col(a, b);
                for (int d = b + 1; d < n; ++d) {
                    uint8_t cad = col(a, d), cbd = col(b, d);
                    if (cab == cad && cab == cbd) {
                        ++mono_tot;
                    } else {
                        int ti = RTI[cab][cad][cbd];
                        if (ti >= 0) {
                            rcnt[a * 20 + ti]++;
                            rcnt[b * 20 + ti]++;
                            rcnt[d * 20 + ti]++;
                        }
                    }
                }
            }
        bow_tot = 0;
        for (int v = 0; v < n; ++v) {
            const int32_t* rv = &rcnt[v * 20];
            for (int p = 0; p < 10; ++p)
                bow_tot += int64_t(rv[PAIRS[p][0]]) * int64_t(rv[PAIRS[p][1]]);
        }
    }

    inline void update_tri(int a, int b, int d, int sgn) {
        uint8_t cab = col(a, b), cad = col(a, d), cbd = col(b, d);
        if (cab == cad && cab == cbd) {
            mono_tot += sgn;
            return;
        }
        int ti = RTI[cab][cad][cbd];
        if (ti < 0) return;
        int ci = COMP_OF[ti];
        bow_tot += int64_t(sgn) * (rcnt[a * 20 + ci] + rcnt[b * 20 + ci] + rcnt[d * 20 + ci]);
        rcnt[a * 20 + ti] += sgn;
        rcnt[b * 20 + ti] += sgn;
        rcnt[d * 20 + ti] += sgn;
    }

    // Apply 2-switch on (u1, v1) [c1], (u2, v2) [c1] -> c2 and (u1, v2) [c2], (u2, v1) [c2] -> c1
    inline void apply_switch(int u1, int v1, int u2, int v2, uint8_t c1, uint8_t c2) {
        // Triangles affected: those containing at least one of the 4 edges {u1v1, u2v2, u1v2, u2v1}
        // Namely: (u1,v1,u2), (u1,v1,v2), (u2,v2,u1), (u2,v2,v1) [all 4 are the 4 triples inside {u1,v1,u2,v2}!]
        // plus (u1,v1,x), (u2,v2,x), (u1,v2,x), (u2,v1,x) for x not in {u1,v1,u2,v2}!
        update_tri(u1, v1, u2, -1);
        update_tri(u1, v1, v2, -1);
        update_tri(u1, u2, v2, -1);
        update_tri(v1, u2, v2, -1);
        for (int x = 0; x < n; ++x) {
            if (x == u1 || x == v1 || x == u2 || x == v2) continue;
            update_tri(u1, v1, x, -1);
            update_tri(u2, v2, x, -1);
            update_tri(u1, v2, x, -1);
            update_tri(u2, v1, x, -1);
        }
        set_col(u1, v1, c2);
        set_col(u2, v2, c2);
        set_col(u1, v2, c1);
        set_col(u2, v1, c1);
        update_tri(u1, v1, u2, +1);
        update_tri(u1, v1, v2, +1);
        update_tri(u1, u2, v2, +1);
        update_tri(v1, u2, v2, +1);
        for (int x = 0; x < n; ++x) {
            if (x == u1 || x == v1 || x == u2 || x == v2) continue;
            update_tri(u1, v1, x, +1);
            update_tri(u2, v2, x, +1);
            update_tri(u1, v2, x, +1);
            update_tri(u2, v1, x, +1);
        }
    }

    // Randomize via k valid 2-switches
    void scramble(Rng& rng, int steps) {
        int done = 0, tries = 0;
        while (done < steps && tries < steps * 30) {
            ++tries;
            int u1 = rng.randint(n);
            int v1 = rng.randint(n);
            if (u1 == v1) continue;
            uint8_t c1 = col(u1, v1);
            int u2 = rng.randint(n);
            if (u2 == u1 || u2 == v1) continue;
            uint8_t c2 = col(u1, u2); // wait: we want c(u1, v2) == c2 and c(u2, v1) == c2 and c(u2, v2) == c1!
            // Pick v2 random, check!
            int v2 = rng.randint(n);
            if (v2 == u1 || v2 == v1 || v2 == u2) continue;
            if (col(u2, v2) != c1) continue;
            c2 = col(u1, v2);
            if (c2 == c1 || col(u2, v1) != c2) continue;
            apply_switch(u1, v1, u2, v2, c1, c2);
            ++done;
        }
    }

    // Better O(1) move proposal: pick c1 != c2, pick u1, pick v1 in N_{c1}(u1), pick v2 in N_{c2}(u1),
    // find u2 in N_{c1}(v2) cap N_{c2}(v1)!
    bool propose_switch(Rng& rng, int& u1, int& v1, int& u2, int& v2, uint8_t& c1, uint8_t& c2) const {
        u1 = rng.randint(n);
        c1 = uint8_t(rng.randint(6));
        c2 = uint8_t((c1 + 1 + rng.randint(5)) % 6);
        int l1[32], l2[32], n1 = 0, n2 = 0;
        for (int x = 0; x < n; ++x) if (x != u1) {
            uint8_t kx = col(u1, x);
            if (kx == c1) l1[n1++] = x;
            else if (kx == c2) l2[n2++] = x;
        }
        v1 = l1[rng.randint(n1)];
        v2 = l2[rng.randint(n2)];
        int cand[32], nc = 0;
        for (int x = 0; x < n; ++x) {
            if (x == u1 || x == v1 || x == v2) continue;
            if (col(v2, x) == c1 && col(v1, x) == c2) cand[nc++] = x;
        }
        if (nc == 0) return false;
        u2 = cand[rng.randint(nc)];
        return true;
    }
};

struct RunResult {
    int n, t;
    string label;
    int64_t best_bow, best_mono;
    int64_t iters;
    bool bal_ok, counts_ok;
    double elapsed;
};

RunResult run_sa(int n, int t, int64_t mono_w, double secs, uint64_t seed, const string& label) {
    Rng rng(seed);
    ColorState st(n, t);
    st.scramble(rng, 200);
    st.recompute_all();
    int64_t curE = st.bow_tot + mono_w * st.mono_tot;
    int64_t bestE = curE, best_bow = st.bow_tot, best_mono = st.mono_tot;
    auto best_c = st.c;
    auto t0 = chrono::steady_clock::now();
    int64_t it = 0;
    double T_hi = (n == 25) ? 40.0 : 120.0;
    double T_lo = 0.5;
    while (true) {
        if ((it & 255) == 0) {
            double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            if (dt >= secs) break;
            // Periodic restart if stuck long? Simple cosine/multi-cycle schedule
        }
        double frac = fmod(chrono::duration<double>(chrono::steady_clock::now() - t0).count(), max(secs / 3.0, 5.0)) / max(secs / 3.0, 5.0);
        double T = T_hi * pow(T_lo / T_hi, frac);
        int u1, v1, u2, v2;
        uint8_t c1, c2;
        if (!st.propose_switch(rng, u1, v1, u2, v2, c1, c2)) { ++it; continue; }
        st.apply_switch(u1, v1, u2, v2, c1, c2);
        int64_t newE = st.bow_tot + mono_w * st.mono_tot;
        int64_t dE = newE - curE;
        if (dE <= 0 || rng.uniform() < exp(-double(dE) / T)) {
            curE = newE;
            if (newE < bestE || (mono_w > 0 && st.mono_tot == 0 && (best_mono > 0 || st.bow_tot < best_bow))) {
                bestE = newE;
                best_bow = st.bow_tot;
                best_mono = st.mono_tot;
                best_c = st.c;
                if (best_bow == 0 && (mono_w == 0 || best_mono == 0)) break;
            }
        } else {
            st.apply_switch(u1, v1, u2, v2, c2, c1); // revert
        }
        ++it;
    }
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    // Exact brute-force verification on best_c
    int64_t save_b = best_bow, save_m = best_mono;
    st.c = best_c;
    bool bal_ok = st.verify_balanced();
    st.recompute_all();
    bool cnt_ok = (st.bow_tot == save_b && st.mono_tot == save_m);
    cout << "  [" << label << "] n=" << n << " t=" << t
         << " iters=" << it << " (" << dt << "s)"
         << " best_bow=" << st.bow_tot << " best_mono=" << st.mono_tot
         << " bal_ok=" << bal_ok << " cnt_ok=" << cnt_ok << endl;
    return {n, t, label, st.bow_tot, st.mono_tot, it, bal_ok, cnt_ok, dt};
}

int main() {
    cout << "=== Stage 15 Prong B3: Exact 2-Switch SA on K_25 (t=4) & K_37 (t=6) ===" << endl;
    cout << "Note: K_19 (t=3) is parity-impossible (19*3 = 57 odd => no balanced 6-coloring exists)." << endl;
    vector<RunResult> res;
    res.push_back(run_sa(25, 4, 50, 45.0, 0xA1B2C3D4E5F60001ull, "K25_M0_focus"));
    res.push_back(run_sa(25, 4,  0, 45.0, 0xA1B2C3D4E5F60002ull, "K25_uncond"));
    res.push_back(run_sa(37, 6, 80, 20.0, 0xA1B2C3D4E5F60003ull, "K37_M0_focus"));
    res.push_back(run_sa(37, 6,  0, 20.0, 0xA1B2C3D4E5F60004ull, "K37_uncond"));

    ofstream ofs("stage15_k25_sa_summary.json");
    ofs << "{\n  \"k19_note\": \"parity-impossible (19*3=57 odd)\",\n  \"runs\": [\n";
    for (size_t i = 0; i < res.size(); ++i) {
        const auto& r = res[i];
        ofs << "    {\"label\": \"" << r.label << "\", \"n\": " << r.n << ", \"t\": " << r.t
            << ", \"best_bow\": " << r.best_bow << ", \"best_mono\": " << r.best_mono
            << ", \"iters\": " << r.iters << ", \"bal_ok\": " << (r.bal_ok ? "true" : "false")
            << ", \"counts_ok\": " << (r.counts_ok ? "true" : "false")
            << ", \"elapsed\": " << r.elapsed << "}" << (i + 1 < res.size() ? "," : "") << "\n";
    }
    ofs << "  ]\n}\n";
    ofs.close();
    return 0;
}
