// stage19_cpp_k2_flag6.cpp — Exact K_2-Rooted 4-Vertex Flag6 Incidence Builder (G = S_2 x S_5)
// Produces:
//   - w6_k2_flag6.bin : uncond flags + G-action + M_raw triplets for W_6 (34 K_6 orbits, matching w6_flag6_bal.bin!)
//   - m0_k2_flag6.bin : M=0 flags + G-action + hk_check[207352] + M_raw triplets for all 207,352 M=0 K_6 orbits
//                       (EXACT same enumeration order as stage15_cpp_flag6_m0.cpp / m0_flag6_bal.bin!)
//
// Compile: g++ -O3 -std=c++20 stage19_cpp_k2_flag6.cpp -o stage19_cpp_k2_flag6.exe
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;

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

static constexpr int U5[10] = {0,0,0,0,1,1,1,2,2,3};
static constexpr int V5[10] = {1,2,3,4,2,3,4,3,4,4};
static constexpr int E5_IN_E6[10] = {0,1,2,3,5,6,7,9,10,12};
static constexpr int EV5[5] = {4,8,11,13,14};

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

inline void unpack15(uint64_t x, uint8_t e[15]) {
    for (int i = 14; i >= 0; --i) { e[i] = uint8_t(x & 7ull); x >>= 3; }
}

inline uint32_t vtx_sig(const uint8_t e[15], int v) {
    uint8_t cnt[6] = {0,0,0,0,0,0};
    for (int u = 0; u < 6; ++u) if (u != v) cnt[e[E6[v][u]]]++;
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
    uint8_t ord[6] = {0,1,2,3,4,5};
    sort(ord, ord + 6, [&](uint8_t a, uint8_t b){ return sig[a] > sig[b]; });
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

inline int w6_color(int u, int v) {
    int i1 = u / 2, e1 = u % 2, i2 = v / 2, e2 = v % 2;
    return ((6 - ((i1 + i2) % 3)) % 3) + 3 * ((e1 + e2 + (i1 == i2 ? 1 : 0)) % 2);
}

// Flag encoding: 5 values (a0, a1, b0, b1, c23) in 0..5 -> code in 0..7775
inline int encode_flag(int a0, int a1, int b0, int b1, int c23) {
    if (make_pair(a0, a1) > make_pair(b0, b1)) {
        swap(a0, b0);
        swap(a1, b1);
    }
    return ((((a0 * 6 + a1) * 6 + b0) * 6 + b1) * 6 + c23);
}

inline bool is_m0_flag(int a0, int a1, int b0, int b1, int c23) {
    if (a0 == 0 && a1 == 0) return false;
    if (b0 == 0 && b1 == 0) return false;
    if (a0 == b0 && a0 == c23) return false;
    if (a1 == b1 && a1 == c23) return false;
    return true;
}

// 6 ordered splits of 4 vertices {w0,w1,w2,w3} into two unordered pairs
static constexpr int SPLITS4[6][4] = {
    {0, 1, 2, 3}, {0, 2, 1, 3}, {0, 3, 1, 2},
    {2, 3, 0, 1}, {1, 3, 0, 2}, {1, 2, 0, 3}
};

struct FlagSystem {
    uint32_t D;
    vector<array<uint8_t, 5>> flags;
    vector<int32_t> code_to_id;
    // 240 group elements: sw in {0,1} x pi in S_5 (on colors 1..5, fixing 0)
    vector<array<uint8_t, 6>> g_col;
    vector<uint8_t> g_sw;
    vector<uint16_t> g_perm; // 240 * D
};

FlagSystem build_flag_system(bool m0_only) {
    FlagSystem fs;
    fs.code_to_id.assign(7776, -1);
    for (int a0 = 0; a0 < 6; ++a0)
    for (int a1 = 0; a1 < 6; ++a1)
    for (int b0 = 0; b0 < 6; ++b0)
    for (int b1 = 0; b1 < 6; ++b1) {
        if (make_pair(a0, a1) > make_pair(b0, b1)) continue;
        for (int c23 = 0; c23 < 6; ++c23) {
            if (m0_only && !is_m0_flag(a0, a1, b0, b1, c23)) continue;
            int code = encode_flag(a0, a1, b0, b1, c23);
            uint32_t id = uint32_t(fs.flags.size());
            fs.code_to_id[code] = int32_t(id);
            fs.flags.push_back({uint8_t(a0), uint8_t(a1), uint8_t(b0), uint8_t(b1), uint8_t(c23)});
        }
    }
    fs.D = uint32_t(fs.flags.size());
    // Enumerate G = S_2 x S_5 in deterministic order: sw in {0,1}, next_permutation on {1,2,3,4,5}
    for (int sw = 0; sw < 2; ++sw) {
        uint8_t cp[5] = {1,2,3,4,5};
        do {
            array<uint8_t, 6> mp = {0, cp[0], cp[1], cp[2], cp[3], cp[4]};
            fs.g_col.push_back(mp);
            fs.g_sw.push_back(uint8_t(sw));
        } while (next_permutation(cp, cp + 5));
    }
    fs.g_perm.resize(240 * fs.D);
    for (uint32_t gid = 0; gid < 240; ++gid) {
        const auto& mp = fs.g_col[gid];
        int sw = fs.g_sw[gid];
        for (uint32_t fi = 0; fi < fs.D; ++fi) {
            const auto& f = fs.flags[fi];
            int a0 = mp[f[0]], a1 = mp[f[1]], b0 = mp[f[2]], b1 = mp[f[3]], c23 = mp[f[4]];
            if (sw) { swap(a0, a1); swap(b0, b1); }
            int32_t nf = fs.code_to_id[encode_flag(a0, a1, b0, b1, c23)];
            if (nf < 0) { cerr << "G-closure failed!\n"; exit(5); }
            fs.g_perm[gid * fs.D + fi] = uint16_t(nf);
        }
    }
    return fs;
}

void write_k2_bin(const string& out_path, const FlagSystem& fs,
                  const vector<uint64_t>& orbs, const vector<uint8_t>& hk_flag) {
    // Store raw pair counts (oi, f1, f2, mult) per orbit, using swap(0, c_uv) color map.
    // Total sum of mult per orbit is EXACTLY 180 (15 edges * 2 orientations * 6 ordered splits).
    // Binary format (packed tightly, 9 bytes/triplet):
    //   uint32 D, uint32 nG(=240), uint32 n_orbs, uint64 nnz
    //   uint8  hk_flag[n_orbs]
    //   uint8  g_sw[240]
    //   uint8  g_col[240*6]
    //   uint16 g_perm[240*D]
    //   records: uint32 oi, uint16 f1, uint16 f2, uint8 mult  (9 bytes each!)
    // Also check memory: for 207k orbits, write streamed in batches to stay tiny in RAM!
    ofstream ofs(out_path, ios::binary);
    uint32_t nG = 240, n_orbs = uint32_t(orbs.size());
    uint64_t nnz_placeholder = 0;
    ofs.write(reinterpret_cast<const char*>(&fs.D), 4);
    ofs.write(reinterpret_cast<const char*>(&nG), 4);
    ofs.write(reinterpret_cast<const char*>(&n_orbs), 4);
    ofs.write(reinterpret_cast<const char*>(&nnz_placeholder), 8);
    ofs.write(reinterpret_cast<const char*>(hk_flag.data()), n_orbs);
    ofs.write(reinterpret_cast<const char*>(fs.g_sw.data()), 240);
    for (int g = 0; g < 240; ++g)
        ofs.write(reinterpret_cast<const char*>(fs.g_col[g].data()), 6);
    ofs.write(reinterpret_cast<const char*>(fs.g_perm.data()), fs.g_perm.size() * sizeof(uint16_t));

    uint64_t nnz = 0;
    vector<uint8_t> buf;
    buf.reserve(9 * 256 * 1024);
    auto flush_buf = [&]() {
        if (!buf.empty()) {
            ofs.write(reinterpret_cast<const char*>(buf.data()), buf.size());
            buf.clear();
        }
    };

    for (uint32_t oi = 0; oi < n_orbs; ++oi) {
        uint8_t e[15];
        unpack15(orbs[oi], e);
        uint32_t pairs[180];
        int np = 0;
        for (int ei = 0; ei < 15; ++ei) {
            int u = U6[ei], v = V6[ei];
            uint8_t cuv = e[ei];
            // Canonical color map swapping 0 <-> cuv
            uint8_t mp[6] = {0,1,2,3,4,5};
            mp[0] = cuv; mp[cuv] = 0;
            int rem[4], ri = 0;
            for (int x = 0; x < 6; ++x) if (x != u && x != v) rem[ri++] = x;
            for (int ori = 0; ori < 2; ++ori) {
                int r0 = ori ? v : u;
                int r1 = ori ? u : v;
                for (int si = 0; si < 6; ++si) {
                    int a = rem[SPLITS4[si][0]], b = rem[SPLITS4[si][1]];
                    int c = rem[SPLITS4[si][2]], d = rem[SPLITS4[si][3]];
                    int32_t f1 = fs.code_to_id[encode_flag(mp[e[E6[r0][a]]], mp[e[E6[r1][a]]],
                                                            mp[e[E6[r0][b]]], mp[e[E6[r1][b]]],
                                                            mp[e[E6[a][b]]])];
                    int32_t f2 = fs.code_to_id[encode_flag(mp[e[E6[r0][c]]], mp[e[E6[r1][c]]],
                                                            mp[e[E6[r0][d]]], mp[e[E6[r1][d]]],
                                                            mp[e[E6[c][d]]])];
                    if (f1 < 0 || f2 < 0) {
                        cerr << "ERROR: invalid flag in oi=" << oi << endl;
                        exit(6);
                    }
                    pairs[np++] = (uint32_t(f1) << 16) | uint32_t(f2);
                }
            }
        }
        sort(pairs, pairs + np);
        for (int i = 0; i < np; ) {
            uint32_t cur = pairs[i];
            int j = i + 1;
            while (j < np && pairs[j] == cur) ++j;
            uint16_t f1 = uint16_t(cur >> 16);
            uint16_t f2 = uint16_t(cur & 0xffffu);
            uint8_t m = uint8_t(j - i);
            size_t pos = buf.size();
            buf.resize(pos + 9);
            memcpy(buf.data() + pos, &oi, 4);
            memcpy(buf.data() + pos + 4, &f1, 2);
            memcpy(buf.data() + pos + 6, &f2, 2);
            buf[pos + 8] = m;
            ++nnz;
            i = j;
        }
        if (buf.size() >= 9 * 200000) flush_buf();
    }
    flush_buf();
    // Patch nnz header
    ofs.seekp(12, ios::beg);
    ofs.write(reinterpret_cast<const char*>(&nnz), 8);
    ofs.close();
    cout << "Wrote " << out_path << ": D=" << fs.D << " n_orbs=" << n_orbs << " nnz=" << nnz << endl;
}

vector<uint8_t> compute_hk(const vector<uint64_t>& orbs) {
    vector<uint8_t> hk(orbs.size(), 0);
    for (uint32_t oi = 0; oi < orbs.size(); ++oi) {
        uint8_t e[15]; unpack15(orbs[oi], e);
        for (int d1 = 0; d1 < 6; ++d1)
            for (int d2 = d1 + 1; d2 < 6; ++d2) {
                int v[4], vi = 0;
                for (int x = 0; x < 6; ++x) if (x != d1 && x != d2) v[vi++] = x;
                uint8_t s = 0; bool ok = true;
                for (int i = 0; i < 4 && ok; ++i)
                    for (int j = i + 1; j < 4; ++j) {
                        uint8_t col = e[E6[v[i]][v[j]]];
                        if ((s >> col) & 1) { ok = false; break; }
                        s |= (1u << col);
                    }
                if (ok) { hk[oi] = 1; goto done; }
            }
    done:;
    }
    return hk;
}

int main() {
    init_tables();
    auto t0 = chrono::steady_clock::now();

    // 1. W_6 self-test (uncond flags, exact same orbit order as stage15_cpp_flag6_m0.cpp!)
    FlagSystem fs_all = build_flag_system(false);
    cout << "FlagSystem uncond: D=" << fs_all.D << endl;
    {
        unordered_map<uint64_t, uint64_t> counts6;
        uint8_t e[15]; int vs[6];
        for (vs[0] = 0; vs[0] < 6; ++vs[0])
        for (vs[1] = 0; vs[1] < 6; ++vs[1])
        for (vs[2] = 0; vs[2] < 6; ++vs[2])
        for (vs[3] = 0; vs[3] < 6; ++vs[3])
        for (vs[4] = 0; vs[4] < 6; ++vs[4])
        for (vs[5] = 0; vs[5] < 6; ++vs[5]) {
            for (int i = 0; i < 15; ++i) e[i] = uint8_t(w6_color(vs[U6[i]], vs[V6[i]]));
            counts6[canon_k6_exact_fast(e)]++;
        }
        vector<uint64_t> orbs;
        for (auto& kv : counts6) orbs.push_back(kv.first);
        write_k2_bin("w6_k2_flag6.bin", fs_all, orbs, compute_hk(orbs));
    }

    // 2. M = 0 (exact same enumeration order as stage15_cpp_flag6_m0.cpp / m0_flag6_bal.bin!)
    FlagSystem fs_m0 = build_flag_system(true);
    cout << "FlagSystem M=0: D=" << fs_m0.D << endl;
    {
        ifstream ifs("m0_k5_orbits.txt");
        vector<array<uint8_t, 10>> k5s;
        string line;
        while (getline(ifs, line)) {
            if (line.empty()) continue;
            istringstream iss(line);
            array<uint8_t, 10> arr; int x;
            for (int i = 0; i < 10; ++i) { iss >> x; arr[i] = uint8_t(x); }
            k5s.push_back(arr);
        }
        unordered_map<uint64_t, uint8_t> seen_orbs;
        seen_orbs.reserve(1000000);
        vector<uint64_t> orbs;
        orbs.reserve(800000);
        for (size_t ki = 0; ki < k5s.size(); ++ki) {
            const auto& k5 = k5s[ki];
            uint8_t adj[5][5] = {};
            for (int i = 0; i < 10; ++i) adj[U5[i]][V5[i]] = adj[V5[i]][U5[i]] = k5[i];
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
            uint8_t max_k5 = 0;
            for (int i = 0; i < 10; ++i) if (k5[i] > max_k5) max_k5 = k5[i];
            uint8_t e[15];
            for (int i = 0; i < 10; ++i) e[E5_IN_E6[i]] = k5[i];
            uint8_t c5[5];
            auto bt = [&](auto&& self, int u, uint32_t s5, uint8_t maxc) -> void {
                if (u == 5) {
                    uint64_t ck = canon_k6_exact_fast(e);
                    if (seen_orbs.find(ck) == seen_orbs.end()) {
                        seen_orbs.emplace(ck, 1);
                        orbs.push_back(ck);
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
                        if (sa & comp_mask(sa)) { ok = false; break; }
                    }
                    if (!ok) continue;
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
        }
        cout << "M=0 K_6 orbs: " << orbs.size() << endl;
        if (orbs.size() != 207352) { cerr << "ORBIT COUNT MISMATCH!\n"; return 3; }
        write_k2_bin("m0_k2_flag6.bin", fs_m0, orbs, compute_hk(orbs));
    }

    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "ALL DONE in " << dt << "s" << endl;
    return 0;
}
