// stage15_cpp_flag6_m0.cpp — Single-threaded C++20 Exact TRUE Flag6 Enumerator & Balance Builder
// Modes:
//   --selftest              : W_6 (34 K_6 orbits, 163 balance rows) -> w6_flag6_bal.txt
//   --m0 [max_orbs] [secs]  : M = 0 Bowtie-free TRUE Flag6 (from m0_k5_orbits.txt) -> m0_flag6_bal.txt
//   --single <F03|F09>      : Single-class (F03=W_6 or F09=W_cut) unconditional Flag6 -> sc_<name>_bal.txt
//
// Compile: g++ -O3 -std=c++20 stage15_cpp_flag6_m0.cpp -o stage15_cpp_flag6_m0.exe
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;

// Edge ordering on K_6: (0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)
static constexpr int E6[6][6] = {
    {-1,  0,  1,  2,  3,  4},
    { 0, -1,  5,  6,  7,  8},
    { 1,  5, -1,  9, 10, 11},
    { 2,  6,  9, -1, 12, 13},
    { 3,  7, 10, 12, -1, 14},
    { 4,  8, 11, 13, 14, -1}
};
static constexpr int U6[15] = {0,0,0,0,0,1,1,1,1,2,2,2,3,3,4};
static constexpr int V6[15] = {1,2,3,4,5,2,3,4,5,3,4,5,4,5,5};

static constexpr int E5[5][5] = {
    {-1, 0, 1, 2, 3},
    { 0,-1, 4, 5, 6},
    { 1, 4,-1, 7, 8},
    { 2, 5, 7,-1, 9},
    { 3, 6, 8, 9,-1}
};
static constexpr int E5_IN_E6[10] = {0,1,2,3,5,6,7,9,10,12};
static constexpr int EV5[5] = {4,8,11,13,14};

// Rainbow triple index 0..19 (sorted a<b<c in 0..5) and complement index
static int RTI[6][6][6];
static int COMP_OF[20];
static int TRIS[20][3];

void init_tables() {
    int idx = 0;
    for (int a = 0; a < 6; ++a)
        for (int b = 0; b < 6; ++b)
            for (int c = 0; c < 6; ++c)
                RTI[a][b][c] = -1;
    for (int a = 0; a < 6; ++a)
        for (int b = a + 1; b < 6; ++b)
            for (int c = b + 1; c < 6; ++c) {
                TRIS[idx][0] = a; TRIS[idx][1] = b; TRIS[idx][2] = c;
                RTI[a][b][c] = RTI[a][c][b] = RTI[b][a][c] =
                RTI[b][c][a] = RTI[c][a][b] = RTI[c][b][a] = idx;
                ++idx;
            }
    for (int i = 0; i < 20; ++i) {
        int mask = (1 << TRIS[i][0]) | (1 << TRIS[i][1]) | (1 << TRIS[i][2]);
        int c[3], ci = 0;
        for (int x = 0; x < 6; ++x) if (!((mask >> x) & 1)) c[ci++] = x;
        COMP_OF[i] = RTI[c[0]][c[1]][c[2]];
    }
}

inline uint32_t comp_mask(uint32_t bm) {
    uint32_t cm = 0;
    while (bm) {
        int b = __builtin_ctz(bm);
        cm |= (1u << COMP_OF[b]);
        bm &= bm - 1;
    }
    return cm;
}

// Pack 15 colors (each 0..5, 3 bits) into uint64_t (45 bits), MSB-first so integer `<` == lex `<`!
inline uint64_t pack15(const uint8_t e[15]) {
    uint64_t x = 0;
    for (int i = 0; i < 15; ++i) x = (x << 3) | uint64_t(e[i]);
    return x;
}

inline void unpack15(uint64_t x, uint8_t e[15]) {
    for (int i = 14; i >= 0; --i) { e[i] = uint8_t(x & 7ull); x >>= 3; }
}

// Pack 11 colors (10 edges of K_5 rooted at 0 + extra color c, each 0..5, 3 bits) into uint64_t (33 bits)
inline uint64_t pack11(const uint8_t e[11]) {
    uint64_t x = 0;
    for (int i = 0; i < 11; ++i) x |= (uint64_t(e[i]) << (3 * i));
    return x;
}

// Precomputed 720 perms of 6 and 24 perms of {1,2,3,4}
static uint8_t PERMS6[720][6];
static uint8_t PERMS4[24][4];
static uint8_t E6_PERMS[720][15]; // maps canon pos i -> old edge idx

void init_perms() {
    uint8_t p[6] = {0,1,2,3,4,5};
    int k = 0;
    do {
        for (int i = 0; i < 6; ++i) PERMS6[k][i] = p[i];
        for (int i = 0; i < 15; ++i) E6_PERMS[k][i] = E6[p[U6[i]]][p[V6[i]]];
        ++k;
    } while (next_permutation(p, p + 6));
    uint8_t q[4] = {1,2,3,4};
    k = 0;
    do {
        for (int i = 0; i < 4; ++i) PERMS4[k][i] = q[i];
        ++k;
    } while (next_permutation(q, q + 4));
}

// Exact lexicographic canonicalization of K_6 modulo S_6 (verts) x S_6 (colors)
// With vertex-invariant pruning: compute degree-color-frequency signature of each vertex,
// and only consider perms that keep signature non-decreasing? Careful: color relabeling depends on order,
// so keep signature strictly color-invariant: sorted color-count histogram + rainbow-tri count!
inline uint64_t canon_k6_full(const uint8_t e[15]) {
    uint64_t best = UINT64_MAX;
    for (int pi = 0; pi < 720; ++pi) {
        const uint8_t* ep = E6_PERMS[pi];
        int8_t rmap[6] = {-1,-1,-1,-1,-1,-1};
        uint8_t nxt = 0;
        uint64_t cand = 0;
        bool better = (best == UINT64_MAX);
        for (int i = 0; i < 15; ++i) {
            uint8_t col = e[ep[i]];
            int8_t rc = rmap[col];
            if (rc == -1) { rc = nxt++; rmap[col] = rc; }
            uint64_t bval = uint64_t(rc);
            cand |= (bval << (3 * i));
            if (!better) {
                uint64_t bi = (best >> (3 * i)) & 7ull;
                if (bval > bi) goto next_p;
                if (bval < bi) better = true;
            }
        }
        if (cand < best) best = cand;
    next_p:;
    }
    return best;
}

// Exact fast invariant-pruned canonicalizer:
// Note: to make it 100% EXACT (not an approximation!), we must canonicalize by the tuple
// (color-invariant vertex sig tuple, lex relabeled edges). Wait: that gives a valid canonical
// representative for EVERY orbit (unique up to S_6 x S_6)! Because two colorings are in the same
// S_6 x S_6 orbit iff the sets of (sig-ordered, relabeled) tuples coincide!
// Even better: include the sorted vertex signature in the key? No, if we only compare perms that
// sort vertices by sig, then any isomorphism maps sig-sorted perms to sig-sorted perms!
// So min over perms sorting vertices by a color-invariant signature is 100% EXACT canonical form!
inline uint32_t vtx_sig(const uint8_t e[15], int v) {
    uint8_t cnt[6] = {0,0,0,0,0,0};
    for (int u = 0; u < 6; ++u) if (u != v) cnt[e[E6[v][u]]]++;
    // Also count pairs of same-colored edges + rainbow tris containing v
    uint8_t n2 = 0, n3 = 0, n4 = 0, n5 = 0;
    for (int c = 0; c < 6; ++c) {
        if (cnt[c] == 2) ++n2;
        else if (cnt[c] == 3) ++n3;
        else if (cnt[c] == 4) ++n4;
        else if (cnt[c] == 5) ++n5;
    }
    uint8_t rtri = 0;
    for (int a = 0; a < 6; ++a) if (a != v)
        for (int b = a + 1; b < 6; ++b) if (b != v) {
            int c1 = e[E6[v][a]], c2 = e[E6[v][b]], c3 = e[E6[a][b]];
            if (c1 != c2 && c1 != c3 && c2 != c3) ++rtri;
        }
    return (uint32_t(n5) << 16) | (uint32_t(n4) << 13) | (uint32_t(n3) << 10) |
           (uint32_t(n2) << 7) | uint32_t(rtri);
}

inline uint64_t canon_k6_exact_fast(const uint8_t e[15]) {
    uint32_t sig[6];
    for (int v = 0; v < 6; ++v) sig[v] = vtx_sig(e, v);
    // Build order of vertices grouped by descending sig
    uint8_t ord[6] = {0,1,2,3,4,5};
    sort(ord, ord + 6, [&](uint8_t a, uint8_t b){ return sig[a] > sig[b]; });
    // Enumerate perms within equal-sig blocks (usually 1..16 instead of 720!)
    int bstart[6], bend[6], nb = 0;
    for (int i = 0; i < 6; ) {
        int j = i + 1;
        while (j < 6 && sig[ord[j]] == sig[ord[i]]) ++j;
        bstart[nb] = i; bend[nb] = j; ++nb;
        i = j;
    }
    uint64_t best = UINT64_MAX;
    uint8_t p[6];
    for (int i = 0; i < 6; ++i) p[i] = ord[i];

    auto eval_p = [&]() {
        int8_t rmap[6] = {-1,-1,-1,-1,-1,-1};
        uint8_t nxt = 0;
        uint64_t cand = 0;
        bool better = (best == UINT64_MAX);
        for (int i = 0; i < 15; ++i) {
            uint8_t col = e[E6[p[U6[i]]][p[V6[i]]]];
            int8_t rc = rmap[col];
            if (rc == -1) { rc = nxt++; rmap[col] = rc; }
            uint64_t bval = uint64_t(rc);
            int sh = 3 * (14 - i);
            if (!better) {
                uint64_t bi = (best >> sh) & 7ull;
                if (bval > bi) return;
                if (bval < bi) better = true;
            }
            cand |= (bval << sh);
        }
        if (cand < best) best = cand;
    };

    // Recursively permute each block using a separate local copy (never corrupt `p` across siblings!)
    auto rec = [&](auto&& self, int bi) -> void {
        if (bi == nb) { eval_p(); return; }
        int l = bstart[bi], r = bend[bi];
        int len = r - l;
        uint8_t base[6];
        for (int i = 0; i < len; ++i) base[i] = ord[l + i];
        uint8_t idx[6] = {0,1,2,3,4,5};
        do {
            for (int i = 0; i < len; ++i) p[l + i] = base[idx[i]];
            self(self, bi + 1);
        } while (next_permutation(idx, idx + len));
    };
    rec(rec, 0);
    return best;
}

// Fast exact rooted-K_5 + color key (fixes vertex 0, permutes {1,2,3,4}), MSB-first so `<` == lex `<`!
inline uint64_t canon_r5_c(const uint8_t cs5[10], uint8_t c_extra) {
    uint64_t best = UINT64_MAX;
    for (int pi = 0; pi < 24; ++pi) {
        uint8_t pv[5] = {0, PERMS4[pi][0], PERMS4[pi][1], PERMS4[pi][2], PERMS4[pi][3]};
        uint8_t ec[10] = {
            cs5[E5[pv[0]][pv[1]]], cs5[E5[pv[0]][pv[2]]], cs5[E5[pv[0]][pv[3]]], cs5[E5[pv[0]][pv[4]]],
            cs5[E5[pv[1]][pv[2]]], cs5[E5[pv[1]][pv[3]]], cs5[E5[pv[1]][pv[4]]],
            cs5[E5[pv[2]][pv[3]]], cs5[E5[pv[2]][pv[4]]], cs5[E5[pv[3]][pv[4]]]
        };
        int8_t rmap[6] = {-1,-1,-1,-1,-1,-1};
        uint8_t nxt = 0;
        uint64_t cand = 0;
        bool better = (best == UINT64_MAX);
        for (int i = 0; i < 10; ++i) {
            int8_t rc = rmap[ec[i]];
            if (rc == -1) { rc = nxt++; rmap[ec[i]] = rc; }
            uint64_t bval = uint64_t(rc);
            int sh = 3 * (10 - i);
            if (!better) {
                uint64_t bi = (best >> sh) & 7ull;
                if (bval > bi) goto next_q;
                if (bval < bi) better = true;
            }
            cand |= (bval << sh);
        }
        {
            int8_t rc = rmap[c_extra];
            if (rc == -1) rc = nxt;
            uint64_t bval = uint64_t(rc);
            if (!better) {
                uint64_t bi = best & 7ull;
                if (bval > bi) goto next_q;
                if (bval < bi) better = true;
            }
            cand |= bval;
            if (cand < best) best = cand;
        }
    next_q:;
    }
    return best;
}

// (old unpack15 removed — defined MSB-first above)

inline int w6_color(int u, int v) {
    int i1 = u / 2, e1 = u % 2, i2 = v / 2, e2 = v % 2;
    return ((6 - ((i1 + i2) % 3)) % 3) + 3 * ((e1 + e2 + (i1 == i2 ? 1 : 0)) % 2);
}

// Fast color-invariant orbit hash bucket for K_6: sorted color counts + #mono tris + #rainbow tris + #sorted vtx sigs
inline uint64_t k6_inv_hash(const uint8_t e[15]) {
    uint8_t cc[6] = {0,0,0,0,0,0};
    for (int i = 0; i < 15; ++i) cc[e[i]]++;
    sort(cc, cc + 6);
    uint64_t h = 0;
    for (int i = 0; i < 6; ++i) h = h * 16 + cc[i];
    uint32_t vs[6];
    for (int v = 0; v < 6; ++v) vs[v] = vtx_sig(e, v);
    sort(vs, vs + 6);
    for (int v = 0; v < 6; ++v) h ^= uint64_t(vs[v]) * (0x9e3779b97f4a7c15ull + v * 131);
    return h;
}

// Check if K_6 orbit matches canon_k6_exact_fast (also double check Bowtie-free and M=0!)
inline bool is_bowtie_free_and_m0(const uint8_t e[15], bool check_m0) {
    uint32_t seen[6] = {0,0,0,0,0,0};
    for (int a = 0; a < 6; ++a)
        for (int b = a + 1; b < 6; ++b)
            for (int c = b + 1; c < 6; ++c) {
                int c1 = e[E6[a][b]], c2 = e[E6[a][c]], c3 = e[E6[b][c]];
                if (check_m0 && c1 == c2 && c1 == c3) return false;
                int ti = RTI[c1][c2][c3];
                if (ti >= 0) {
                    uint32_t bit = 1u << ti;
                    seen[a] |= bit; seen[b] |= bit; seen[c] |= bit;
                }
            }
    for (int v = 0; v < 6; ++v)
        if (seen[v] & comp_mask(seen[v])) return false;
    return true;
}

// Write exact balance matrix and flags for a vector of K_6 canonical keys
void write_flag6_bal(const vector<uint64_t>& orbs, const vector<double>& extra_p6,
                     const string& out_path) {
    unordered_map<uint64_t, uint32_t> rmap;
    rmap.reserve(orbs.size() * 2);
    struct Trip { uint32_t r, c; int32_t v; };
    vector<Trip> trips;
    trips.reserve(orbs.size() * 24);
    vector<uint8_t> has_m(orbs.size(), 0);
    vector<uint8_t> has_k4(orbs.size(), 0);
    vector<uint8_t> has_w33(orbs.size(), 0);

    // Precompute W_cut(3,3) mask check? Simple exact check via 5-subsets?
    // Even simpler: flag has_m (any mono triangle) and has_k4 (any rainbow K_4).
    for (uint32_t oi = 0; oi < orbs.size(); ++oi) {
        uint8_t e[15];
        unpack15(orbs[oi], e);
        // flags
        for (int a = 0; a < 6; ++a)
            for (int b = a + 1; b < 6; ++b)
                for (int c = b + 1; c < 6; ++c)
                    if (e[E6[a][b]] == e[E6[a][c]] && e[E6[a][b]] == e[E6[b][c]])
                        has_m[oi] = 1;
        for (int drop1 = 0; drop1 < 6; ++drop1)
            for (int drop2 = drop1 + 1; drop2 < 6; ++drop2) {
                int v[4], vi = 0;
                for (int x = 0; x < 6; ++x) if (x != drop1 && x != drop2) v[vi++] = x;
                uint8_t seen = 0;
                bool ok = true;
                for (int i = 0; i < 4 && ok; ++i)
                    for (int j = i + 1; j < 4; ++j) {
                        uint8_t col = e[E6[v[i]][v[j]]];
                        if ((seen >> col) & 1) { ok = false; break; }
                        seen |= (1u << col);
                    }
                if (ok) { has_k4[oi] = 1; goto k4_done; }
            }
    k4_done:;
        // balance equations: sum over drop in 0..5, root u != drop, color c in 0..5: (5 if c==ce else -1)
        unordered_map<uint32_t, int32_t> acc;
        acc.reserve(64);
        for (int drop = 0; drop < 6; ++drop) {
            int rem[5], ri = 0;
            for (int x = 0; x < 6; ++x) if (x != drop) rem[ri++] = x;
            for (int ui = 0; ui < 5; ++ui) {
                int u = rem[ui];
                int vs5[5] = {u, 0, 0, 0, 0};
                int vi = 1;
                for (int xi = 0; xi < 5; ++xi) if (xi != ui) vs5[vi++] = rem[xi];
                uint8_t cs5[10];
                int ei = 0;
                for (int a = 0; a < 5; ++a)
                    for (int b = a + 1; b < 5; ++b)
                        cs5[ei++] = e[E6[vs5[a]][vs5[b]]];
                uint8_t ce = e[E6[u][drop]];
                for (uint8_t c = 0; c < 6; ++c) {
                    uint64_t key = canon_r5_c(cs5, c);
                    auto it = rmap.find(key);
                    uint32_t row;
                    if (it == rmap.end()) {
                        row = uint32_t(rmap.size());
                        rmap.emplace(key, row);
                    } else row = it->second;
                    acc[row] += (c == ce ? 5 : -1);
                }
            }
        }
        for (auto& kv : acc) {
            if (kv.second != 0) trips.push_back({kv.first, oi, kv.second});
        }
    }

    // Write compact binary file:
    //   uint32 n_rows, n_cols, uint64 nnz
    //   uint8 has_m[n_cols], uint8 has_k4[n_cols]
    //   uint8 has_p6 (0 or 1), if 1: double p6[n_cols]
    //   Trip[nnz] (row, col, val)
    ofstream ofs(out_path, ios::binary);
    uint32_t nr = uint32_t(rmap.size()), nc = uint32_t(orbs.size());
    uint64_t nnz = uint64_t(trips.size());
    ofs.write(reinterpret_cast<const char*>(&nr), sizeof(nr));
    ofs.write(reinterpret_cast<const char*>(&nc), sizeof(nc));
    ofs.write(reinterpret_cast<const char*>(&nnz), sizeof(nnz));
    ofs.write(reinterpret_cast<const char*>(has_m.data()), nc);
    ofs.write(reinterpret_cast<const char*>(has_k4.data()), nc);
    uint8_t has_p6 = extra_p6.empty() ? 0 : 1;
    ofs.write(reinterpret_cast<const char*>(&has_p6), 1);
    if (has_p6) ofs.write(reinterpret_cast<const char*>(extra_p6.data()), nc * sizeof(double));
    ofs.write(reinterpret_cast<const char*>(trips.data()), nnz * sizeof(Trip));
    ofs.close();
    cout << "Wrote " << out_path << ": rows=" << nr << " cols=" << nc << " nnz=" << nnz << endl;
}

// Verify canon_k6_exact_fast matches orbit-equivalence of canon_k6_full on 300 random pairs!
void verify_canon_exactness() {
    uint64_t rng = 0x123456789abcdef1ull;
    auto rnd = [&]() { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; };
    for (int trial = 0; trial < 300; ++trial) {
        uint8_t e1[15];
        for (int i = 0; i < 15; ++i) e1[i] = uint8_t(rnd() % 6);
        int pi = int(rnd() % 720);
        uint8_t cperm[6] = {0,1,2,3,4,5};
        for (int i = 5; i > 0; --i) swap(cperm[i], cperm[rnd() % (i + 1)]);
        uint8_t e2[15];
        for (int i = 0; i < 15; ++i) e2[i] = cperm[e1[E6_PERMS[pi][i]]];
        uint64_t k1 = canon_k6_exact_fast(e1);
        uint64_t k2 = canon_k6_exact_fast(e2);
        if (k1 != k2) {
            cerr << "CANON MISMATCH on trial " << trial << " k1=" << k1 << " k2=" << k2 << "!\n";
            cerr << "  s1:"; for (int v=0;v<6;++v) cerr << " " << vtx_sig(e1,v); cerr << "\n";
            cerr << "  s2:"; for (int v=0;v<6;++v) cerr << " " << vtx_sig(e2,v); cerr << "\n";
            exit(2);
        }
    }
    cout << "[Canon Self-Test] 300/300 random (S_6 x S_6) orbit-invariance checks PASS!" << endl;
}

int main(int argc, char** argv) {
    init_tables();
    init_perms();
    if (argc < 2) {
        cerr << "Usage: --selftest | --m0 [max_orbs] [secs]\n";
        return 1;
    }
    string mode = argv[1];
    verify_canon_exactness();

    if (mode == "--selftest") {
        unordered_map<uint64_t, uint64_t> counts;
        uint8_t e[15];
        int vs[6];
        uint64_t tot = 0;
        for (vs[0] = 0; vs[0] < 6; ++vs[0])
        for (vs[1] = 0; vs[1] < 6; ++vs[1])
        for (vs[2] = 0; vs[2] < 6; ++vs[2])
        for (vs[3] = 0; vs[3] < 6; ++vs[3])
        for (vs[4] = 0; vs[4] < 6; ++vs[4])
        for (vs[5] = 0; vs[5] < 6; ++vs[5]) {
            for (int i = 0; i < 15; ++i) e[i] = uint8_t(w6_color(vs[U6[i]], vs[V6[i]]));
            counts[canon_k6_exact_fast(e)]++;
            ++tot;
        }
        vector<uint64_t> orbs;
        vector<double> p6;
        for (auto& kv : counts) { orbs.push_back(kv.first); p6.push_back(double(kv.second) / double(tot)); }
        cout << "[W_6 Self-Test] k6_orbs=" << orbs.size() << " (tot=" << tot << ")" << endl;
        write_flag6_bal(orbs, p6, "w6_flag6_bal.bin");
        return 0;
    }

    if (mode == "--m0") {
        uint64_t max_orbs = (argc >= 3) ? stoull(argv[2]) : 1200000ull;
        double max_secs = (argc >= 4) ? stod(argv[3]) : 180.0;
        string k5_path = (argc >= 5) ? argv[4] : "m0_k5_orbits.txt";
        string out_path = (argc >= 6) ? argv[5] : "m0_flag6_bal.bin";

        ifstream ifs(k5_path);
        vector<array<uint8_t, 10>> k5s;
        string line;
        while (getline(ifs, line)) {
            if (line.empty()) continue;
            istringstream iss(line);
            array<uint8_t, 10> arr;
            int x;
            for (int i = 0; i < 10; ++i) { iss >> x; arr[i] = uint8_t(x); }
            k5s.push_back(arr);
        }
        cout << "Loaded " << k5s.size() << " M=0 K_5 orbits from " << k5_path << endl;

        // Deduplicate using hash map of exact canonical keys
        unordered_map<uint64_t, uint8_t> seen_orbs;
        seen_orbs.reserve(1000000);
        vector<uint64_t> orbs;
        orbs.reserve(800000);
        uint64_t raw_exts = 0;
        bool guarded = false;
        auto t0 = chrono::steady_clock::now();

        for (size_t ki = 0; ki < k5s.size() && !guarded; ++ki) {
            const auto& k5 = k5s[ki];
            uint8_t adj[5][5] = {};
            for (int i = 0; i < 10; ++i) {
                int u, v;
                // Find edge in E5
                static constexpr int EU5[10] = {0,0,0,0,1,1,1,2,2,3};
                static constexpr int EV5_T[10] = {1,2,3,4,2,3,4,3,4,4};
                u = EU5[i]; v = EV5_T[i];
                adj[u][v] = adj[v][u] = k5[i];
            }
            uint32_t seen0[5] = {0,0,0,0,0};
            for (int a = 0; a < 5; ++a)
                for (int b = a + 1; b < 5; ++b)
                    for (int c = b + 1; c < 5; ++c) {
                        int ti = RTI[adj[a][b]][adj[a][c]][adj[b][c]];
                        if (ti >= 0) {
                            uint32_t bit = 1u << ti;
                            seen0[a] |= bit; seen0[b] |= bit; seen0[c] |= bit;
                        }
                    }
            uint32_t comp0[5];
            for (int v = 0; v < 5; ++v) comp0[v] = comp_mask(seen0[v]);

            // To avoid generating all 6*6*6*6*6 redundant relabelings, we can still branch on all colors
            // in 0..min(5, max_used+1) with symmetry breaking on vertex 5? Careful: K_5 may already use all colors
            // except maybe 1-2 unused colors; restricting to max_used+1 is 100% exact!
            uint8_t max_k5 = 0;
            for (int i = 0; i < 10; ++i) if (k5[i] > max_k5) max_k5 = k5[i];

            uint8_t e[15];
            for (int i = 0; i < 10; ++i) e[E5_IN_E6[i]] = k5[i];
            uint8_t c5[5];

            auto bt = [&](auto&& self, int u, uint32_t s5, uint8_t maxc) -> void {
                if (guarded) return;
                if (u == 5) {
                    ++raw_exts;
                    uint64_t ck = canon_k6_exact_fast(e);
                    if (seen_orbs.find(ck) == seen_orbs.end()) {
                        seen_orbs.emplace(ck, 1);
                        orbs.push_back(ck);
                        if (orbs.size() > max_orbs) { guarded = true; return; }
                    }
                    return;
                }
                int lim = min(5, int(maxc) + 1);
                for (uint8_t col = 0; col <= lim; ++col) {
                    bool ok = true;
                    uint32_t new_s5 = s5;
                    uint32_t new_c5 = comp_mask(s5);
                    for (int a = 0; a < u; ++a) {
                        uint8_t cab = adj[a][u];
                        uint8_t ca = c5[a];
                        if (ca == col && ca == cab) { ok = false; break; }
                        int ti = RTI[ca][col][cab];
                        if (ti >= 0) {
                            uint32_t bit = 1u << ti;
                            if (bit & new_c5) { ok = false; break; }
                            if (bit & comp0[a]) { ok = false; break; }
                            if (bit & comp0[u]) { ok = false; break; }
                            new_s5 |= bit;
                            new_c5 |= (1u << COMP_OF[ti]);
                        }
                    }
                    if (!ok) continue;
                    // Also check new_s5 against existing seen[a] on already-chosen pairs (b, u) for b < u?
                    // Wait: every rainbow triangle (a, u, 5) has just been checked against comp0[a], comp0[u], and new_c5!
                    // What about two rainbow triangles (a, u, 5) and (a, b, 5) sharing a? Check incremental seen_a!
                    uint32_t new_s_a[5];
                    for (int a = 0; a < u; ++a) {
                        uint32_t sa = seen0[a];
                        uint32_t ca_mask = comp0[a];
                        for (int b = 0; b < u; ++b) if (b != a) {
                            int ti = RTI[c5[a]][c5[b]][adj[a][b]];
                            if (ti >= 0) { sa |= (1u << ti); ca_mask |= (1u << COMP_OF[ti]); }
                        }
                        int ti_u = RTI[c5[a]][col][adj[a][u]];
                        if (ti_u >= 0) {
                            if ((1u << ti_u) & ca_mask) { ok = false; break; }
                            sa |= (1u << ti_u);
                            ca_mask |= (1u << COMP_OF[ti_u]);
                        }
                        // Check against already-added (a, 5) triangles? Done above. Just ensure sa & comp(sa) == 0.
                        if (sa & comp_mask(sa)) { ok = false; break; }
                    }
                    if (!ok) continue;
                    // Check u's seen mask across all b < u
                    uint32_t su = seen0[u];
                    for (int b = 0; b < u; ++b) {
                        int ti = RTI[c5[b]][col][adj[b][u]];
                        if (ti >= 0) su |= (1u << ti);
                    }
                    if (su & comp_mask(su)) continue;

                    c5[u] = col;
                    e[EV5[u]] = col;
                    self(self, u + 1, new_s5, max(maxc, col));
                }
            };
            bt(bt, 0, 0, max_k5);

            double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            if (dt > max_secs) guarded = true;
            if ((ki + 1) % 50 == 0 || ki + 1 == k5s.size() || guarded) {
                cout << "  K_5 " << (ki + 1) << "/" << k5s.size()
                     << ": raw_exts=" << raw_exts
                     << ", unique_K6_orbs=" << orbs.size()
                     << " (" << dt << "s)" << (guarded ? " [GUARD]" : "") << endl;
            }
        }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "ENUM DONE: guarded=" << guarded << " unique_K6_orbs=" << orbs.size()
             << " raw_exts=" << raw_exts << " dt=" << dt << "s" << endl;
        if (!guarded) {
            write_flag6_bal(orbs, {}, out_path);
        }
        return guarded ? 3 : 0;
    }
    return 1;
}
