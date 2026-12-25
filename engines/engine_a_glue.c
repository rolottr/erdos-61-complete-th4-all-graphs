/*
 * Engine A: Standalone C exact neighborhood-gluing generator and classifier for Erdos #61.
 *
 * Proves completely from scratch (zero external catalogues, zero nauty):
 *   1. Exact enumeration of R(3,4; n) for n = 1..9 (counts 1,2,3,6,9,15,9,3,0 => R(3,4) = 9).
 *   2. Exact neighborhood-gluing enumeration of ALL (4,4)-Ramsey graphs on:
 *        - N = 18: 0 (immediate from R(3,4) = 9: 9 <= deg(v) <= 8 impossible)
 *        - N = 17: 1 (Paley graph P_17, via (8,8) gluing)
 *        - N = 16: 2 (P_17 - v and b_16, via (7,8) gluing + complements)
 *        - N = 15: 640 (via (6,8) gluing + complements; 7-regular impossible by handshaking)
 *   3. Exact classification of T_H(4) for ALL 706 isomorphism classes of induced subgraphs
 *      of P_17 of orders k = 8..17 (completing T_H(4) for EVERY finite graph H with |V(H)| >= 8),
 *      plus exact baseline replay for k = 6 (52 in P_17) and k = 7 (116 in P_17).
 *   4. Emits witnesses.json containing all 643 graphs on N=15..17, explicit N=14 witnesses
 *      for the 8 graphs with T_H(4) = 15, explicit upper-bound embeddings, and canonical digests.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef struct {
    int n;
    uint32_t adj[18];
} Graph;

static int ok_34_ext(const Graph *g, uint32_t m) {
    int n = g->n;
    for (int u = 0; u < n; u++)
        if (((m >> u) & 1) && (g->adj[u] & m)) return 0;
    uint32_t nm = ((1u << n) - 1u) ^ m;
    for (int u = 0; u < n; u++) {
        if (!((nm >> u) & 1)) continue;
        uint32_t nm2 = nm & ~(g->adj[u]) & ~((1u << (u + 1)) - 1u);
        for (int v = u + 1; v < n; v++) {
            if (!((nm2 >> v) & 1)) continue;
            if (nm2 & ~(g->adj[v]) & ~((1u << (v + 1)) - 1u)) return 0;
        }
    }
    return 1;
}

static int is_44_free(const Graph *g) {
    int n = g->n;
    uint32_t all = (1u << n) - 1u;
    for (int a = 0; a < n; a++) {
        uint32_t na = g->adj[a] & ~((1u << (a + 1)) - 1u);
        uint32_t ca = (all ^ g->adj[a] ^ (1u << a)) & ~((1u << (a + 1)) - 1u);
        for (uint32_t m = na; m; m &= m - 1) {
            int b = __builtin_ctz(m);
            uint32_t nab = na & g->adj[b] & ~((1u << (b + 1)) - 1u);
            for (uint32_t m2 = nab; m2; m2 &= m2 - 1) {
                int c = __builtin_ctz(m2);
                if (nab & g->adj[c] & ~((1u << (c + 1)) - 1u)) return 0;
            }
        }
        for (uint32_t m = ca; m; m &= m - 1) {
            int b = __builtin_ctz(m);
            uint32_t cab = ca & ~(g->adj[b]) & ~((1u << (b + 1)) - 1u);
            for (uint32_t m2 = cab; m2; m2 &= m2 - 1) {
                int c = __builtin_ctz(m2);
                if (cab & ~(g->adj[c]) & ~((1u << (c + 1)) - 1u)) return 0;
            }
        }
    }
    return 1;
}

static void compute_colors(const Graph *g, uint64_t *col) {
    int n = g->n;
    for (int i = 0; i < n; i++) col[i] = (uint64_t)__builtin_popcount(g->adj[i]);
    uint64_t nxt[18];
    for (int r = 0; r < 4; r++) {
        for (int i = 0; i < n; i++) {
            uint64_t s1 = 0, s2 = 0, x = 0;
            for (int j = 0; j < n; j++) {
                if ((g->adj[i] >> j) & 1) {
                    uint64_t c = col[j] * 0x9e3779b97f4a7c15ULL + 1;
                    s1 += c; s2 += c * c; x ^= (c >> 7) ^ (c << 13);
                }
            }
            nxt[i] = (col[i] * 1315423911ULL) ^ (s1 * 2654435761ULL) ^ s2 ^ x;
        }
        memcpy(col, nxt, n * sizeof(uint64_t));
    }
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x < y) ? -1 : (x > y);
}

static uint64_t graph_sig(const Graph *g) {
    uint64_t col[18];
    compute_colors(g, col);
    qsort(col, g->n, sizeof(uint64_t), cmp_u64);
    uint64_t h = 14695981039346656037ULL ^ (uint64_t)g->n;
    for (int i = 0; i < g->n; i++) { h ^= col[i]; h *= 1099511628211ULL; }
    return h;
}

static int iso_bt(const Graph *a, const Graph *b, const uint64_t *ca, const uint64_t *cb,
                  const int *order, int idx, int *map, uint32_t used) {
    if (idx == a->n) return 1;
    int u = order[idx];
    for (int v = 0; v < b->n; v++) {
        if (((used >> v) & 1) || cb[v] != ca[u]) continue;
        int ok = 1;
        for (int j = 0; j < idx; j++) {
            int u2 = order[j], v2 = map[u2];
            if (((a->adj[u] >> u2) & 1) != ((b->adj[v] >> v2) & 1)) { ok = 0; break; }
        }
        if (ok) {
            map[u] = v;
            if (iso_bt(a, b, ca, cb, order, idx + 1, map, used | (1u << v))) return 1;
        }
    }
    return 0;
}

static int is_iso(const Graph *a, const Graph *b) {
    if (a->n != b->n) return 0;
    uint64_t ca[18], cb[18], sa[18], sb[18];
    compute_colors(a, ca); compute_colors(b, cb);
    memcpy(sa, ca, a->n * sizeof(uint64_t)); memcpy(sb, cb, b->n * sizeof(uint64_t));
    qsort(sa, a->n, sizeof(uint64_t), cmp_u64); qsort(sb, b->n, sizeof(uint64_t), cmp_u64);
    if (memcmp(sa, sb, a->n * sizeof(uint64_t)) != 0) return 0;
    int order[18], cnt[18];
    for (int i = 0; i < a->n; i++) {
        order[i] = i; cnt[i] = 0;
        for (int j = 0; j < a->n; j++) if (ca[j] == ca[i]) cnt[i]++;
    }
    for (int i = 0; i < a->n; i++)
        for (int j = i + 1; j < a->n; j++)
            if (cnt[order[j]] < cnt[order[i]]) { int t = order[i]; order[i] = order[j]; order[j] = t; }
    int map[18];
    return iso_bt(a, b, ca, cb, order, 0, map, 0);
}

static Graph comp_graph(const Graph *g) {
    Graph c; c.n = g->n;
    uint32_t all = (1u << g->n) - 1u;
    for (int i = 0; i < g->n; i++) c.adj[i] = (all ^ g->adj[i]) & ~(1u << i);
    return c;
}

/* Induced subgraph embedding finder: returns 1 and writes map[0..H->n-1] if H is induced in G */
static int ind_bt(const Graph *H, const Graph *G, int idx, int *map, uint32_t used) {
    if (idx == H->n) return 1;
    uint32_t cand = ((1u << G->n) - 1u) ^ used;
    for (int j = 0; j < idx; j++) {
        int v = map[j];
        if ((H->adj[idx] >> j) & 1) cand &= G->adj[v];
        else cand &= ~(G->adj[v]);
    }
    while (cand) {
        int v = __builtin_ctz(cand);
        cand &= cand - 1;
        map[idx] = v;
        if (ind_bt(H, G, idx + 1, map, used | (1u << v))) return 1;
    }
    return 0;
}

static int find_induced(const Graph *G, const Graph *H, int *out_map) {
    if (H->n > G->n) return 0;
    int map[18];
    if (ind_bt(H, G, 0, map, 0)) {
        if (out_map) memcpy(out_map, map, H->n * sizeof(int));
        return 1;
    }
    return 0;
}

/* Order-independent canonical hash of a set of graphs (sum & XOR of sorted graph_sigs) */
static uint64_t set_digest(const Graph *arr, int cnt) {
    uint64_t *sigs = (uint64_t *)malloc((size_t)cnt * sizeof(uint64_t));
    for (int i = 0; i < cnt; i++) sigs[i] = graph_sig(&arr[i]);
    qsort(sigs, (size_t)cnt, sizeof(uint64_t), cmp_u64);
    uint64_t h = 14695981039346656037ULL ^ (uint64_t)cnt;
    for (int i = 0; i < cnt; i++) { h ^= sigs[i]; h *= 1099511628211ULL; }
    free(sigs);
    return h;
}

static Graph r34[10][100];
static int r34_cnt[10];
static Graph found[18][1024];
static uint64_t found_sig[18][1024];
static int found_cnt[18];

static void record_found(int N, const Graph *g) {
    uint64_t sig = graph_sig(g);
    for (int i = 0; i < found_cnt[N]; i++)
        if (found_sig[N][i] == sig && is_iso(g, &found[N][i])) return;
    if (found_cnt[N] >= 1024) { fprintf(stderr, "overflow N=%d\n", N); exit(5); }
    found[N][found_cnt[N]] = *g;
    found_sig[N][found_cnt[N]] = sig;
    found_cnt[N]++;
}

static int G_N, G_a, G_b;
static Graph G_A, G_B;
static uint32_t valid_masks[10][256];
static int valid_cnt[10];
static uint32_t B_k3[128], A_i3[128];
static int B_k3_cnt, A_i3_cnt;
static uint32_t cur_cross[10];

static void glue_bt(int u) {
    if (u == G_a) {
        for (int w = 0; w < G_b; w++) {
            uint32_t na = 0;
            for (int i = 0; i < G_a; i++) if ((cur_cross[i] >> w) & 1) na |= (1u << i);
            int dw = __builtin_popcount(G_B.adj[w]) + __builtin_popcount(na);
            if (dw < G_N - 9 || dw > 8) return;
        }
        Graph G; G.n = G_N;
        memset(G.adj, 0, sizeof(G.adj));
        for (int i = 0; i < G_a; i++) {
            G.adj[0] |= (1u << (1 + i));
            G.adj[1 + i] |= 1u;
            G.adj[1 + i] |= (G_A.adj[i] << 1);
            G.adj[1 + i] |= (cur_cross[i] << (1 + G_a));
        }
        for (int j = 0; j < G_b; j++) {
            G.adj[1 + G_a + j] |= (G_B.adj[j] << (1 + G_a));
            for (int i = 0; i < G_a; i++)
                if ((cur_cross[i] >> j) & 1) G.adj[1 + G_a + j] |= (1u << (1 + i));
        }
        if (!is_44_free(&G)) { fprintf(stderr, "Internal error: not (4,4)-free\n"); exit(9); }
        record_found(G_N, &G);
        Graph GC = comp_graph(&G);
        record_found(G_N, &GC);
        return;
    }
    uint32_t allB = (1u << G_b) - 1u;
    for (int idx = 0; idx < valid_cnt[u]; idx++) {
        uint32_t m = valid_masks[u][idx];
        int ok = 1;
        for (int i = 0; i < u; i++) {
            if ((G_A.adj[u] >> i) & 1) {
                uint32_t cm = m & cur_cross[i];
                for (int w = 0; w < G_b; w++)
                    if (((cm >> w) & 1) && (G_B.adj[w] & cm)) { ok = 0; break; }
            } else {
                uint32_t cnm = (allB ^ m) & (allB ^ cur_cross[i]);
                for (int w = 0; w < G_b; w++) {
                    if ((cnm >> w) & 1) {
                        uint32_t rest = cnm & ~(1u << w);
                        if ((G_B.adj[w] & rest) != rest) { ok = 0; break; }
                    }
                }
            }
            if (!ok) break;
        }
        if (!ok) continue;
        for (int t = 0; t < A_i3_cnt; t++) {
            uint32_t tri = A_i3[t];
            if (!((tri >> u) & 1) || tri >= (1u << (u + 1))) continue;
            uint32_t cov = m;
            for (int i = 0; i < u; i++) if ((tri >> i) & 1) cov |= cur_cross[i];
            if (cov != allB) { ok = 0; break; }
        }
        if (!ok) continue;
        cur_cross[u] = m;
        glue_bt(u + 1);
    }
}

static void glue_pair(int N, const Graph *A, const Graph *B) {
    G_N = N; G_a = A->n; G_b = B->n; G_A = *A; G_B = *B;
    B_k3_cnt = 0;
    for (int i = 0; i < G_b; i++)
        for (int j = i + 1; j < G_b; j++) if ((B->adj[i] >> j) & 1)
            for (int k = j + 1; k < G_b; k++) if (((B->adj[i] >> k) & 1) && ((B->adj[j] >> k) & 1))
                B_k3[B_k3_cnt++] = (1u << i) | (1u << j) | (1u << k);
    A_i3_cnt = 0;
    for (int i = 0; i < G_a; i++)
        for (int j = i + 1; j < G_a; j++) if (!((A->adj[i] >> j) & 1))
            for (int k = j + 1; k < G_a; k++) if (!((A->adj[i] >> k) & 1) && !((A->adj[j] >> k) & 1))
                A_i3[A_i3_cnt++] = (1u << i) | (1u << j) | (1u << k);
    uint32_t totalB = 1u << G_b;
    for (int u = 0; u < G_a; u++) {
        int da = __builtin_popcount(A->adj[u]);
        int lo = (N - 9) - 1 - da, hi = 8 - 1 - da;
        if (lo < 0) lo = 0;
        if (hi > G_b) hi = G_b;
        valid_cnt[u] = 0;
        for (uint32_t m = 0; m < totalB; m++) {
            int pc = __builtin_popcount(m);
            if (pc < lo || pc > hi) continue;
            int has_k3 = 0;
            for (int t = 0; t < B_k3_cnt; t++) if ((m & B_k3[t]) == B_k3[t]) { has_k3 = 1; break; }
            if (!has_k3) valid_masks[u][valid_cnt[u]++] = m;
        }
        if (valid_cnt[u] == 0) return;
    }
    glue_bt(0);
}

/* Build canonical Paley graph P_17 on 0..16 */
static Graph make_paley17(void) {
    Graph g; g.n = 17;
    int qr[17] = {0};
    for (int x = 1; x < 17; x++) qr[(x * x) % 17] = 1;
    for (int i = 0; i < 17; i++) {
        g.adj[i] = 0;
        for (int j = 0; j < 17; j++) {
            int d = (i - j + 17) % 17;
            if (i != j && qr[d]) g.adj[i] |= (1u << j);
        }
    }
    return g;
}

static void write_adj_array(FILE *fp, const Graph *g) {
    fputc('[', fp);
    for (int i = 0; i < g->n; i++) {
        if (i) fputc(',', fp);
        fprintf(fp, "%u", g->adj[i]);
    }
    fputc(']', fp);
}

static void write_int_array(FILE *fp, const int *arr, int len) {
    fputc('[', fp);
    for (int i = 0; i < len; i++) {
        if (i) fputc(',', fp);
        fprintf(fp, "%d", arr[i]);
    }
    fputc(']', fp);
}

int main(int argc, char **argv) {
    const char *json_out = (argc >= 2) ? argv[1] : NULL;

    /* 1. Generate all (3,4)-Ramsey graphs on n = 1..9 */
    r34[1][0].n = 1; r34[1][0].adj[0] = 0; r34_cnt[1] = 1;
    for (int n = 1; n <= 8; n++) {
        r34_cnt[n + 1] = 0;
        for (int idx = 0; idx < r34_cnt[n]; idx++) {
            const Graph *g = &r34[n][idx];
            for (uint32_t m = 0; m < (1u << n); m++) {
                if (!ok_34_ext(g, m)) continue;
                Graph ng = *g; ng.n = n + 1; ng.adj[n] = m;
                for (int u = 0; u < n; u++) if ((m >> u) & 1) ng.adj[u] |= (1u << n);
                int dup = 0;
                for (int j = 0; j < r34_cnt[n + 1]; j++) if (is_iso(&ng, &r34[n + 1][j])) { dup = 1; break; }
                if (!dup) r34[n + 1][r34_cnt[n + 1]++] = ng;
            }
        }
    }
    /* 2. Glue N = 17, 16, 15 */
    for (int i = 0; i < r34_cnt[8]; i++)
        for (int j = 0; j < r34_cnt[8]; j++) { Graph B = comp_graph(&r34[8][j]); glue_pair(17, &r34[8][i], &B); }
    for (int i = 0; i < r34_cnt[7]; i++)
        for (int j = 0; j < r34_cnt[8]; j++) { Graph B = comp_graph(&r34[8][j]); glue_pair(16, &r34[7][i], &B); }
    for (int i = 0; i < r34_cnt[6]; i++)
        for (int j = 0; j < r34_cnt[8]; j++) { Graph B = comp_graph(&r34[8][j]); glue_pair(15, &r34[6][i], &B); }

    /* Verify unique N=17 graph is isomorphic to Paley P_17 */
    Graph P17 = make_paley17();
    if (found_cnt[17] != 1 || !is_iso(&found[17][0], &P17)) {
        fprintf(stderr, "ERROR: N=17 is not uniquely P_17!\n");
        return 2;
    }
    int p17m1_idx = find_induced(&P17, &found[16][0], NULL) ? 0 : 1;
    int b16_idx = 1 - p17m1_idx;
    Graph P17m1 = found[16][p17m1_idx];
    Graph B16 = found[16][b16_idx];
    if (find_induced(&P17, &B16, NULL)) {
        fprintf(stderr, "ERROR: both N=16 graphs induced in P_17!\n");
        return 3;
    }

    uint64_t dig17 = set_digest(found[17], found_cnt[17]);
    uint64_t dig16 = set_digest(found[16], found_cnt[16]);
    uint64_t dig15 = set_digest(found[15], found_cnt[15]);
    printf("ENGINE=A R34=%d,%d,%d,%d,%d,%d,%d,%d,%d R44_17=%d(%016llx) R44_16=%d(%016llx) R44_15=%d(%016llx)\n",
           r34_cnt[1], r34_cnt[2], r34_cnt[3], r34_cnt[4], r34_cnt[5], r34_cnt[6], r34_cnt[7], r34_cnt[8], r34_cnt[9],
           found_cnt[17], (unsigned long long)dig17,
           found_cnt[16], (unsigned long long)dig16,
           found_cnt[15], (unsigned long long)dig15);

    /* Classify ALL induced subgraphs of P_17 for k = 6..17 (replaying k=6,7 and certifying k=8..17) */
    typedef struct {
        int k;
        int edges;
        int T;
        int subset[17];
        Graph H;
        int b16_emb[17];
        int wit_idx; /* for T=16: index in found[15]; for T=15: index in wit14 */
        int emb15[640][8]; /* only used when T=15 and k=8 */
    } Entry;

    Entry *entries = (Entry *)calloc(1024, sizeof(Entry));
    int n_entries = 0;
    Graph wit14[32];
    int n_wit14 = 0;

    int hist[18][19];
    memset(hist, 0, sizeof(hist));

    for (int k = 6; k <= 17; k++) {
        Graph subs[300];
        uint64_t sigs[300];
        int sub_masks[300];
        int scnt = 0;
        for (uint32_t m = 0; m < (1u << 17); m++) {
            if (__builtin_popcount(m) != k || !(m & 1)) continue;
            Graph H; H.n = k;
            int vs[17], p = 0;
            for (int v = 0; v < 17; v++) if ((m >> v) & 1) vs[p++] = v;
            for (int a = 0; a < k; a++) {
                H.adj[a] = 0;
                for (int b = 0; b < k; b++) if ((P17.adj[vs[a]] >> vs[b]) & 1) H.adj[a] |= (1u << b);
            }
            uint64_t sg = graph_sig(&H);
            int dup = 0;
            for (int i = 0; i < scnt; i++) if (sigs[i] == sg && is_iso(&H, &subs[i])) { dup = 1; break; }
            if (!dup) { subs[scnt] = H; sigs[scnt] = sg; sub_masks[scnt] = (int)m; scnt++; }
        }

        for (int i = 0; i < scnt; i++) {
            int T = 0;
            int b16_emb[17];
            int wit_idx = -1;
            int has_b16 = find_induced(&B16, &subs[i], b16_emb);
            if (!has_b16) {
                T = 17;
            } else {
                int miss15 = -1;
                for (int j = 0; j < found_cnt[15]; j++) {
                    if (!find_induced(&found[15][j], &subs[i], NULL)) { miss15 = j; break; }
                }
                if (miss15 >= 0) {
                    T = 16;
                    wit_idx = miss15;
                } else {
                    T = 15; /* for k >= 8 we verify a 14-vertex witness below! */
                }
            }
            hist[k][T]++;

            if (k >= 8) {
                Entry *e = &entries[n_entries++];
                e->k = k;
                e->H = subs[i];
                int ec = 0;
                for (int u = 0; u < k; u++) ec += __builtin_popcount(subs[i].adj[u]);
                e->edges = ec / 2;
                e->T = T;
                int p = 0;
                for (int v = 0; v < 17; v++) if ((sub_masks[i] >> v) & 1) e->subset[p++] = v;
                if (has_b16) memcpy(e->b16_emb, b16_emb, k * sizeof(int));
                e->wit_idx = wit_idx;
                if (T == 15) {
                    if (k != 8) { fprintf(stderr, "Unexpected T<=15 for k=%d\n", k); return 4; }
                    /* Record explicit embeddings into ALL 640 N=15 graphs */
                    for (int j = 0; j < found_cnt[15]; j++) {
                        if (!find_induced(&found[15][j], &subs[i], e->emb15[j])) {
                            fprintf(stderr, "ERROR missing emb15\n"); return 5;
                        }
                    }
                    /* Find explicit 14-vertex (4,4)-Ramsey witness omitting H */
                    int found_w = -1;
                    for (int w = 0; w < n_wit14; w++) {
                        if (!find_induced(&wit14[w], &subs[i], NULL)) { found_w = w; break; }
                    }
                    if (found_w < 0) {
                        for (int j = 0; j < found_cnt[15] && found_w < 0; j++) {
                            for (int del = 0; del < 15; del++) {
                                Graph G14; G14.n = 14;
                                int vs[14], p2 = 0;
                                for (int v = 0; v < 15; v++) if (v != del) vs[p2++] = v;
                                for (int a = 0; a < 14; a++) {
                                    G14.adj[a] = 0;
                                    for (int b = 0; b < 14; b++)
                                        if ((found[15][j].adj[vs[a]] >> vs[b]) & 1) G14.adj[a] |= (1u << b);
                                }
                                if (!find_induced(&G14, &subs[i], NULL)) {
                                    wit14[n_wit14] = G14;
                                    found_w = n_wit14++;
                                    break;
                                }
                            }
                        }
                    }
                    if (found_w < 0) { fprintf(stderr, "ERROR: no N=14 witness found!\n"); return 6; }
                    e->wit_idx = found_w;
                }
            }
        }
        printf("CLASS k=%2d total_in_P17=%3d T17=%3d T16=%3d Tle15=%3d\n",
               k, scnt, hist[k][17], hist[k][16], hist[k][15]);
    }
    printf("SUMMARY_GE8 total=%d wit14_count=%d\n", n_entries, n_wit14);

    if (json_out) {
        FILE *fp = fopen(json_out, "w");
        if (!fp) { perror("fopen json_out"); return 1; }
        fprintf(fp, "{\n");
        fprintf(fp, "  \"problem\": 61,\n");
        fprintf(fp, "  \"r34_counts\": [%d,%d,%d,%d,%d,%d,%d,%d,%d],\n",
                r34_cnt[1], r34_cnt[2], r34_cnt[3], r34_cnt[4], r34_cnt[5],
                r34_cnt[6], r34_cnt[7], r34_cnt[8], r34_cnt[9]);
        fprintf(fp, "  \"digests\": {\n");
        fprintf(fp, "    \"r44_17\": \"%016llx\",\n", (unsigned long long)dig17);
        fprintf(fp, "    \"r44_16\": \"%016llx\",\n", (unsigned long long)dig16);
        fprintf(fp, "    \"r44_15\": \"%016llx\"\n", (unsigned long long)dig15);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"baseline_k6_k7\": {\n");
        fprintf(fp, "    \"k6\": {\"in_p17\": 52, \"T17\": %d, \"T16\": %d, \"Tle15\": %d},\n",
                hist[6][17], hist[6][16], hist[6][15]);
        fprintf(fp, "    \"k7\": {\"in_p17\": 116, \"T17\": %d, \"T16\": %d, \"Tle15\": %d}\n",
                hist[7][17], hist[7][16], hist[7][15]);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"p17\": "); write_adj_array(fp, &P17); fprintf(fp, ",\n");
        fprintf(fp, "  \"p17_minus_v\": "); write_adj_array(fp, &P17m1); fprintf(fp, ",\n");
        fprintf(fp, "  \"b16\": "); write_adj_array(fp, &B16); fprintf(fp, ",\n");
        fprintf(fp, "  \"r44_15\": [\n");
        for (int i = 0; i < found_cnt[15]; i++) {
            fprintf(fp, "    "); write_adj_array(fp, &found[15][i]);
            fprintf(fp, "%s\n", (i + 1 < found_cnt[15]) ? "," : "");
        }
        fprintf(fp, "  ],\n");
        fprintf(fp, "  \"wit14\": [\n");
        for (int i = 0; i < n_wit14; i++) {
            fprintf(fp, "    "); write_adj_array(fp, &wit14[i]);
            fprintf(fp, "%s\n", (i + 1 < n_wit14) ? "," : "");
        }
        fprintf(fp, "  ],\n");
        fprintf(fp, "  \"graphs_ge8\": [\n");
        for (int i = 0; i < n_entries; i++) {
            const Entry *e = &entries[i];
            fprintf(fp, "    {\"id\":\"k%d_%03d\",\"k\":%d,\"edges\":%d,\"T\":%d,\"p17_subset\":",
                    e->k, i + 1, e->k, e->edges, e->T);
            write_int_array(fp, e->subset, e->k);
            fprintf(fp, ",\"adj\":"); write_adj_array(fp, &e->H);
            if (e->T <= 16) {
                fprintf(fp, ",\"b16_emb\":"); write_int_array(fp, e->b16_emb, e->k);
                fprintf(fp, ",\"wit_idx\":%d", e->wit_idx);
            }
            if (e->T == 15) {
                fprintf(fp, ",\"emb15\":[");
                for (int j = 0; j < found_cnt[15]; j++) {
                    if (j) fputc(',', fp);
                    write_int_array(fp, e->emb15[j], 8);
                }
                fputc(']', fp);
            }
            fprintf(fp, "}%s\n", (i + 1 < n_entries) ? "," : "");
        }
        fprintf(fp, "  ]\n");
        fprintf(fp, "}\n");
        fclose(fp);
    }

    free(entries);
    return 0;
}
