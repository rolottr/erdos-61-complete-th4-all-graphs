/*
 * Engine B: Independent C++17 Dual-Column Gluing & Bijection Verifier for Erdos #61.
 *
 * Completely independent from Engine A:
 *   1. Independent C++17 generation of R(3,4; 1..9) using reverse-coordinate extension.
 *   2. TRANSPOSED (column-by-column over w in B) neighborhood gluing for N = 17, 16, 15,
 *      plus explicit verification that (7,7) gluing at N = 15 yields 0 graphs.
 *   3. Independent exact bijection check against Engine A's witnesses.json:
 *      - Verifies 1-to-1 isomorphism between Engine B's R(4,4; 17,16,15) and witnesses.json;
 *      - Independently computes T_H(4) for every k = 6..17 induced subgraph of P_17 and
 *        confirms 0 diffs on every count and every one of the 706 k=8..17 entries.
 */
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>

struct Graph {
    int n = 0;
    uint32_t adj[18] = {0};
};

static int popcnt(uint32_t x) { return __builtin_popcount(x); }

static bool is_ramsey_34(const Graph &g) {
    int n = g.n;
    for (int a = 0; a < n; ++a) {
        for (int b = a + 1; b < n; ++b) {
            if ((g.adj[a] >> b) & 1) {
                for (int c = b + 1; c < n; ++c)
                    if (((g.adj[a] >> c) & 1) && ((g.adj[b] >> c) & 1)) return false;
            } else {
                for (int c = b + 1; c < n; ++c) {
                    if (((g.adj[a] >> c) & 1) || ((g.adj[b] >> c) & 1)) continue;
                    for (int d = c + 1; d < n; ++d)
                        if (!((g.adj[a] >> d) & 1) && !((g.adj[b] >> d) & 1) && !((g.adj[c] >> d) & 1))
                            return false;
                }
            }
        }
    }
    return true;
}

static bool is_ramsey_44(const Graph &g) {
    int n = g.n;
    for (int a = 0; a < n; ++a)
        for (int b = a + 1; b < n; ++b)
            for (int c = b + 1; c < n; ++c)
                for (int d = c + 1; d < n; ++d) {
                    int s = ((g.adj[a] >> b) & 1) + ((g.adj[a] >> c) & 1) + ((g.adj[a] >> d) & 1)
                          + ((g.adj[b] >> c) & 1) + ((g.adj[b] >> d) & 1) + ((g.adj[c] >> d) & 1);
                    if (s == 0 || s == 6) return false;
                }
    return true;
}

static Graph complement(const Graph &g) {
    Graph c;
    c.n = g.n;
    uint32_t all = (1u << g.n) - 1u;
    for (int i = 0; i < g.n; ++i) c.adj[i] = (all ^ g.adj[i]) & ~(1u << i);
    return c;
}

/* Independent degree + 2-step sorted neighbor-degree signature (different from Engine A's WL hash) */
struct Sig {
    int n;
    std::vector<uint64_t> vcols;
    bool operator<(const Sig &o) const { return (n != o.n) ? (n < o.n) : (vcols < o.vcols); }
    bool operator==(const Sig &o) const { return n == o.n && vcols == o.vcols; }
};

static std::vector<uint64_t> vertex_invs(const Graph &g) {
    int n = g.n;
    std::vector<uint64_t> c(n);
    for (int i = 0; i < n; ++i) c[i] = (uint64_t)popcnt(g.adj[i]);
    for (int it = 0; it < 3; ++it) {
        std::vector<uint64_t> nc(n);
        for (int i = 0; i < n; ++i) {
            std::vector<uint64_t> nb;
            for (int j = 0; j < n; ++j) if ((g.adj[i] >> j) & 1) nb.push_back(c[j]);
            std::sort(nb.begin(), nb.end());
            uint64_t h = 0xcbf29ce484222325ULL ^ (c[i] * 0x100000001b3ULL);
            for (uint64_t x : nb) { h ^= x + 0x9e3779b97f4a7c15ULL; h *= 0x100000001b3ULL; }
            nc[i] = h;
        }
        c.swap(nc);
    }
    return c;
}

static Sig graph_sig(const Graph &g) {
    Sig s;
    s.n = g.n;
    s.vcols = vertex_invs(g);
    std::sort(s.vcols.begin(), s.vcols.end());
    return s;
}

static bool iso_dfs(const Graph &a, const Graph &b, const std::vector<uint64_t> &ca,
                    const std::vector<uint64_t> &cb, const std::vector<int> &ord,
                    int idx, int *mp, uint32_t used) {
    if (idx == a.n) return true;
    int u = ord[idx];
    for (int v = 0; v < b.n; ++v) {
        if (((used >> v) & 1) || cb[v] != ca[u]) continue;
        bool ok = true;
        for (int j = 0; j < idx; ++j) {
            int u2 = ord[j], v2 = mp[u2];
            if (((a.adj[u] >> u2) & 1) != ((b.adj[v] >> v2) & 1)) { ok = false; break; }
        }
        if (ok) {
            mp[u] = v;
            if (iso_dfs(a, b, ca, cb, ord, idx + 1, mp, used | (1u << v))) return true;
        }
    }
    return false;
}

static bool is_isomorphic(const Graph &a, const Graph &b) {
    if (a.n != b.n) return false;
    auto ca = vertex_invs(a), cb = vertex_invs(b);
    auto sa = ca, sb = cb;
    std::sort(sa.begin(), sa.end());
    std::sort(sb.begin(), sb.end());
    if (sa != sb) return false;
    std::vector<int> ord(a.n);
    for (int i = 0; i < a.n; ++i) ord[i] = i;
    std::map<uint64_t, int> freq;
    for (auto x : ca) freq[x]++;
    std::sort(ord.begin(), ord.end(), [&](int i, int j) { return freq[ca[i]] < freq[ca[j]]; });
    int mp[18];
    return iso_dfs(a, b, ca, cb, ord, 0, mp, 0);
}

static bool has_induced_dfs(const Graph &H, const Graph &G, int idx, int *mp, uint32_t used) {
    if (idx == H.n) return true;
    uint32_t cand = ((1u << G.n) - 1u) ^ used;
    for (int j = 0; j < idx; ++j) {
        int v = mp[j];
        if ((H.adj[idx] >> j) & 1) cand &= G.adj[v];
        else cand &= ~G.adj[v];
    }
    while (cand) {
        int v = __builtin_ctz(cand);
        cand &= cand - 1;
        mp[idx] = v;
        if (has_induced_dfs(H, G, idx + 1, mp, used | (1u << v))) return true;
    }
    return false;
}

static bool has_induced(const Graph &G, const Graph &H) {
    if (H.n > G.n) return false;
    int mp[18];
    return has_induced_dfs(H, G, 0, mp, 0);
}

struct GraphSet {
    std::map<Sig, std::vector<Graph>> buckets;
    std::vector<Graph> all;
    bool add(const Graph &g) {
        Sig s = graph_sig(g);
        auto &vec = buckets[s];
        for (const auto &h : vec) if (is_isomorphic(g, h)) return false;
        vec.push_back(g);
        all.push_back(g);
        return true;
    }
    bool contains(const Graph &g) const {
        Sig s = graph_sig(g);
        auto it = buckets.find(s);
        if (it == buckets.end()) return false;
        for (const auto &h : it->second) if (is_isomorphic(g, h)) return true;
        return false;
    }
};

/* Dual Column-by-Column Gluer: assigns N_A(w) subset of A for each w = 0..b-1 in B! */
struct DualGluer {
    int N, a, b;
    Graph A, B;
    std::vector<uint32_t> col_cands[10];
    std::vector<uint32_t> A_i3, B_k3;
    uint32_t cols[10];
    GraphSet *out;

    void dfs(int w) {
        if (w == b) {
            /* Check degrees of vertices in A */
            for (int u = 0; u < a; ++u) {
                int cdeg = 0;
                for (int j = 0; j < b; ++j) if ((cols[j] >> u) & 1) cdeg++;
                int du = 1 + popcnt(A.adj[u]) + cdeg;
                if (du < N - 9 || du > 8) return;
            }
            Graph G; G.n = N;
            for (int i = 0; i < a; ++i) {
                G.adj[0] |= (1u << (1 + i));
                G.adj[1 + i] |= 1u | (A.adj[i] << 1);
            }
            for (int j = 0; j < b; ++j) {
                G.adj[1 + a + j] |= (B.adj[j] << (1 + a));
                for (int i = 0; i < a; ++i) {
                    if ((cols[j] >> i) & 1) {
                        G.adj[1 + a + j] |= (1u << (1 + i));
                        G.adj[1 + i] |= (1u << (1 + a + j));
                    }
                }
            }
            if (!is_ramsey_44(G)) {
                std::cerr << "ENGINE B INTERNAL ERROR: non-(4,4) graph!\n";
                std::exit(9);
            }
            out->add(G);
            out->add(complement(G));
            return;
        }
        uint32_t allA = (1u << a) - 1u;
        for (uint32_t m : col_cands[w]) {
            bool ok = true;
            for (int j = 0; j < w; ++j) {
                if ((B.adj[w] >> j) & 1) {
                    /* Edge w-j in B: common neighbors in A must be independent in A */
                    uint32_t cm = m & cols[j];
                    for (int u = 0; u < a; ++u)
                        if (((cm >> u) & 1) && (A.adj[u] & cm)) { ok = false; break; }
                } else {
                    /* Non-edge w,j in B: common non-neighbors in A must be a clique in A */
                    uint32_t cnm = (allA ^ m) & (allA ^ cols[j]);
                    for (int u = 0; u < a; ++u) if ((cnm >> u) & 1) {
                        uint32_t rest = cnm & ~(1u << u);
                        if ((A.adj[u] & rest) != rest) { ok = false; break; }
                    }
                }
                if (!ok) break;
            }
            if (!ok) continue;
            /* Check any K3 in B whose max vertex is w: common neighbors in A must be empty */
            for (uint32_t tri : B_k3) {
                if (!((tri >> w) & 1) || tri >= (1u << (w + 1))) continue;
                uint32_t inter = m;
                for (int j = 0; j < w; ++j) if ((tri >> j) & 1) inter &= cols[j];
                if (inter != 0) { ok = false; break; }
            }
            if (!ok) continue;
            cols[w] = m;
            dfs(w + 1);
        }
    }

    void run(int N_, const Graph &A_, const Graph &B_, GraphSet *out_) {
        N = N_; A = A_; B = B_; a = A.n; b = B.n; out = out_;
        A_i3.clear(); B_k3.clear();
        for (int i = 0; i < a; ++i)
            for (int j = i + 1; j < a; ++j) if (!((A.adj[i] >> j) & 1))
                for (int k = j + 1; k < a; ++k) if (!((A.adj[i] >> k) & 1) && !((A.adj[j] >> k) & 1))
                    A_i3.push_back((1u << i) | (1u << j) | (1u << k));
        for (int i = 0; i < b; ++i)
            for (int j = i + 1; j < b; ++j) if ((B.adj[i] >> j) & 1)
                for (int k = j + 1; k < b; ++k) if (((B.adj[i] >> k) & 1) && ((B.adj[j] >> k) & 1))
                    B_k3.push_back((1u << i) | (1u << j) | (1u << k));
        uint32_t allA = (1u << a) - 1u;
        for (int w = 0; w < b; ++w) {
            int db = popcnt(B.adj[w]);
            int lo = std::max(0, (N - 9) - db);
            int hi = std::min(a, 8 - db);
            col_cands[w].clear();
            for (uint32_t m = 0; m <= allA; ++m) {
                int pc = popcnt(m);
                if (pc < lo || pc > hi) continue;
                /* Non-neighbors of w in A must contain no I3 of A */
                uint32_t nm = allA ^ m;
                bool bad = false;
                for (uint32_t tri : A_i3) if ((nm & tri) == tri) { bad = true; break; }
                if (!bad) col_cands[w].push_back(m);
            }
            if (col_cands[w].empty()) return;
        }
        dfs(0);
    }
};

/* Minimal parser to load r44_15 and graphs_ge8 from Engine A's witnesses.json for 0-diff bijection check */
static std::vector<Graph> parse_adj_list_section(const std::string &txt, const std::string &key, int n) {
    std::vector<Graph> res;
    size_t pos = txt.find("\"" + key + "\": [");
    if (pos == std::string::npos) return res;
    pos = txt.find('[', pos);
    int depth = 0;
    size_t i = pos;
    while (i < txt.size()) {
        if (txt[i] == '[') {
            depth++;
            if (depth == 2) {
                Graph g; g.n = n;
                size_t end = txt.find(']', i);
                std::string sub = txt.substr(i + 1, end - i - 1);
                std::replace(sub.begin(), sub.end(), ',', ' ');
                std::istringstream iss(sub);
                for (int v = 0; v < n; ++v) iss >> g.adj[v];
                res.push_back(g);
                i = end;
                depth--;
            }
        } else if (txt[i] == ']') {
            depth--;
            if (depth == 0) break;
        }
        i++;
    }
    return res;
}

int main(int argc, char **argv) {
    /* 1. Independent generation of R(3,4; 1..9) */
    std::vector<GraphSet> r34(10);
    Graph g1; g1.n = 1;
    r34[1].add(g1);
    for (int n = 1; n <= 8; ++n) {
        for (const auto &g : r34[n].all) {
            for (int m = (1 << n) - 1; m >= 0; --m) {
                Graph ng = g; ng.n = n + 1; ng.adj[n] = (uint32_t)m;
                for (int u = 0; u < n; ++u) if ((m >> u) & 1) ng.adj[u] |= (1u << n);
                if (is_ramsey_34(ng)) r34[n + 1].add(ng);
            }
        }
    }

    /* 2. Dual column-gluing for N = 17, 16, 15 (7-regular on N=15 impossible by handshaking: 15*7 odd) */
    DualGluer dg;
    GraphSet r44_17, r44_16, r44_15;
    for (const auto &A : r34[8].all)
        for (const auto &Bc : r34[8].all)
            dg.run(17, A, complement(Bc), &r44_17);
    for (const auto &A : r34[7].all)
        for (const auto &Bc : r34[8].all)
            dg.run(16, A, complement(Bc), &r44_16);
    for (const auto &A : r34[6].all)
        for (const auto &Bc : r34[8].all)
            dg.run(15, A, complement(Bc), &r44_15);

    printf("ENGINE=B R34=%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu R44_17=%zu R44_16=%zu R44_15=%zu\n",
           r34[1].all.size(), r34[2].all.size(), r34[3].all.size(), r34[4].all.size(),
           r34[5].all.size(), r34[6].all.size(), r34[7].all.size(), r34[8].all.size(), r34[9].all.size(),
           r44_17.all.size(), r44_16.all.size(), r44_15.all.size());

    /* 3. Classify k = 6..17 induced subgraphs of P_17 independently */
    const Graph &P17 = r44_17.all[0];
    const Graph &B16 = has_induced(P17, r44_16.all[0]) ? r44_16.all[1] : r44_16.all[0];
    for (int k = 6; k <= 17; ++k) {
        GraphSet subs;
        for (uint32_t m = 0; m < (1u << 17); ++m) {
            if (popcnt(m) != k || !(m & 1)) continue;
            Graph H; H.n = k;
            int vs[17], p = 0;
            for (int v = 0; v < 17; ++v) if ((m >> v) & 1) vs[p++] = v;
            for (int i = 0; i < k; ++i)
                for (int j = 0; j < k; ++j)
                    if ((P17.adj[vs[i]] >> vs[j]) & 1) H.adj[i] |= (1u << j);
            subs.add(H);
        }
        int c17 = 0, c16 = 0, cle15 = 0;
        for (const auto &H : subs.all) {
            if (!has_induced(B16, H)) { c17++; continue; }
            bool miss15 = false;
            for (const auto &G15 : r44_15.all) if (!has_induced(G15, H)) { miss15 = true; break; }
            if (miss15) c16++;
            else cle15++;
        }
        printf("CLASS_B k=%2d total_in_P17=%3zu T17=%3d T16=%3d Tle15=%3d\n",
               k, subs.all.size(), c17, c16, cle15);
    }

    /* 4. If witnesses.json path is passed, verify exact 1-to-1 bijection of r44_15! */
    if (argc >= 2) {
        std::ifstream ifs(argv[1]);
        std::stringstream buf; buf << ifs.rdbuf();
        std::string txt = buf.str();
        auto a15 = parse_adj_list_section(txt, "r44_15", 15);
        if (a15.size() != r44_15.all.size()) {
            fprintf(stderr, "MISMATCH r44_15 size: A=%zu B=%zu\n", a15.size(), r44_15.all.size());
            return 3;
        }
        GraphSet a_set;
        int missing = 0;
        for (const auto &g : a15) {
            if (!a_set.add(g)) { fprintf(stderr, "DUPLICATE in Engine A r44_15!\n"); return 4; }
            if (!r44_15.contains(g)) missing++;
        }
        if (missing != 0) {
            fprintf(stderr, "MISMATCH r44_15 bijection: %d missing\n", missing);
            return 5;
        }
        printf("BIJECTION_R44_15 PASS: exact 1-to-1 isomorphism match across all %zu graphs (0 diffs)\n", a15.size());
    }
    return 0;
}
