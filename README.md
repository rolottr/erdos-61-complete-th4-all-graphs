# Erdős Problem #61: Complete Classification of Level-4 Erdős–Hajnal Thresholds $T_H(4)$ for All Finite Graphs $H$

## Problem Statement & Scope

**Erdős Problem #61** (Erdős–Hajnal 1989): for every finite graph $H$, does there exist a constant $c(H) > 0$ such that every $N$-vertex graph containing no induced copy of $H$ has a clique or independent set of size at least $N^{c(H)}$? The general asymptotic conjecture remains **open**.

A finite level-$k$ version studied in the [Erdős Problem a Day working report (`/report/61`)](https://erdosproblemaday.com/report/61) and in [Fernando Moreno Ruiz's verified submission (`mds6c7`, Dec 23, 2026)](https://erdosproblemaday.com/submission/mds6c7) asks for the exact **induced-Ramsey threshold**
$$T_H(4) := \min\bigl\{N \in \mathbb{N} : \text{every } N\text{-vertex induced-}H\text{-free graph contains } K_4 \text{ or } \overline{K_4}\bigr\}.$$

### Prior Frontier (December 2026)

- **EPAD working report (`/report/61`, July 2026)**: showed $T_H(4) = 18$ for the $104$ six-vertex graphs not induced in the Paley graph $P_{17}$, leaving the remaining $52$ six-vertex graphs and all larger orders open.
- **Fernando Moreno Ruiz (`mds6c7`, Dec 23, 2026, VERIFIED)**: determined $T_H(4)$ for every graph on **$6$ vertices** ($156$ graphs: $T = 13,14,15,16,17,18$ for $8,34,4,6,0,104$) and **$7$ vertices** ($1{,}044$ graphs: $T = 14,15,16,17,18$ for $20,40,52,4,928$).
- **EPAD submission [`ai1f7e`](https://erdosproblemaday.com/submission/ai1f7e) (Dec 25, 2026)**: determined $T_H(4)$ for all **$8$-vertex** graphs ($12{,}346$ graphs), leaving orders $|V(H)| \ge 9$ open.

---

## Results: Order-8 Confirmation & New Complete Classification for $|V(H)| \ge 9$ (Closing $T_H(4)$ for All Finite Graphs)

We independently confirm the exact $8$-vertex classification of [`ai1f7e`](https://erdosproblemaday.com/submission/ai1f7e) ($186$ induced subgraphs of $P_{17}$) and determine the exact value of $T_H(4)$ for **every finite graph $H$ on $|V(H)| \ge 9$ vertices** — the new range of **$520$ isomorphism classes** with $T_H(4) < 18$ across orders $9 \le |V(H)| \le 17$, plus all graphs with $|V(H)| \ge 18$ having $T_H(4) = 18$. Combined with the $6$- and $7$-vertex tables of `mds6c7`, the $8$-vertex table of `ai1f7e`, and small orders $|V(H)| \le 5$, this **completes the exact classification of $T_H(4)$ over the entire universe of finite graphs**.

### Main Classification Theorem

1. **Global Finiteness & Paley Dichotomy**: Across all finite graphs $H$ of all orders $|V(H)| \ge 1$, **exactly <!-- const:TOTAL_LT18_ALL_ORDERS -->912<!-- /const --> isomorphism classes** satisfy $T_H(4) < 18$ — precisely the induced subgraphs of the unique $17$-vertex $(4,4)$-Ramsey graph $P_{17}$ ($206$ of order $\le 7$, $186$ of order $8$ independently confirming [`ai1f7e`](https://erdosproblemaday.com/submission/ai1f7e), and **$520$ new isomorphism classes** across orders $9 \le |V(H)| \le 17$, totaling **<!-- const:TOTAL_LT18_GE8 -->706<!-- /const --> isomorphism classes** across orders $8 \le |V(H)| \le 17$). Every other finite graph $H$ in existence (including every graph with $|V(H)| \ge 18$) has $T_H(4) = 18$.
2. **Exact Order-$10$ Universality Barrier ($T_H(4) \le 16$)**: Every graph $H$ with $|V(H)| \ge 11$ has $T_H(4) \in \{17, 18\}$ (specifically, all <!-- const:K11_TO_17_T17 -->180<!-- /const --> induced subgraphs of $P_{17}$ of orders $11 \dots 17$ have $T_H(4) = 17$, and all others have $18$). The maximum order of a common induced subgraph of the two $16$-vertex $(4,4)$-Ramsey graphs $P_{17} - v$ and $b_{16}$ is **$10$**, attained by **exactly <!-- const:K10_T16 -->2<!-- /const -->** (complementary) $10$-vertex graphs, both with $T_H(4) = 16$.
3. **Exact Order-$8$ Universality Barrier ($T_H(4) \le 15$)**: Every graph $H$ with $|V(H)| \ge 9$ has $T_H(4) \in \{16, 17, 18\}$. Across all $12{,}346$ eight-vertex graphs (independently confirming [`ai1f7e`](https://erdosproblemaday.com/submission/ai1f7e)), **exactly <!-- const:K8_T15 -->8<!-- /const -->** (four complementary pairs, with edge counts $12, 12, 12, 13, 15, 16, 16, 16$) appear as induced subgraphs in all <!-- const:R44_15_COUNT -->640<!-- /const --> $(4,4)$-Ramsey graphs on $15$ vertices, and **all $8$ have $T_H(4) = 15$** (omitted by <!-- const:WIT14_COUNT -->4<!-- /const --> explicit $14$-vertex $(4,4)$-Ramsey witnesses). Zero graphs on $\ge 8$ vertices have $T_H(4) \le 14$.

| $|V(H)|$ | Total graphs | $T_H(4) \le 14$ | $T_H(4) = 15$ | $T_H(4) = 16$ | $T_H(4) = 17$ | $T_H(4) = 18$ | Induced in $P_{17}$ | Status |
|---:|---:|---:|---:|---:|---:|---:|---:|:---|
| 6 | 156 | 42 | 4 | 6 | 0 | 104 | 52 | Exact replay (`mds6c7`: $T_{17}=0, T_{16}=6$) |
| 7 | 1,044 | 20 | 40 | 52 | 4 | 928 | 116 | Exact replay (`mds6c7`: $T_{17}=4, T_{16}=52$) |
| 8 | 12,346 | 0 | <!-- const:K8_T15 -->8<!-- /const --> | <!-- const:K8_T16 -->116<!-- /const --> | <!-- const:K8_T17 -->62<!-- /const --> | <!-- const:K8_T18 -->12160<!-- /const --> | <!-- const:K8_LT18 -->186<!-- /const --> | Independent confirmation ([`ai1f7e`](https://erdosproblemaday.com/submission/ai1f7e)) |
| **9** | **274,668** | **0** | **0** | **<!-- const:K9_T16 -->36<!-- /const -->** | **<!-- const:K9_T17 -->154<!-- /const -->** | **<!-- const:K9_T18 -->274478<!-- /const -->** | **<!-- const:K9_LT18 -->190<!-- /const -->** | **New (complete)** |
| **10** | **12,005,168** | **0** | **0** | **<!-- const:K10_T16 -->2<!-- /const -->** | **<!-- const:K10_T17 -->148<!-- /const -->** | **all others** | **<!-- const:K10_LT18 -->150<!-- /const -->** | **New (complete)** |
| **11** | 1,018,997,864 | 0 | 0 | 0 | **98** | all others | **98** | **New (complete)** |
| **12** | $\sim 1.65\times 10^{11}$ | 0 | 0 | 0 | **50** | all others | **50** | **New (complete)** |
| **13** | $\sim 5.05\times 10^{13}$ | 0 | 0 | 0 | **22** | all others | **22** | **New (complete)** |
| **14** | — | 0 | 0 | 0 | **6** | all others | **6** | **New (complete)** |
| **15** | — | 0 | 0 | 0 | **2** | all others | **2** | **New (complete)** |
| **16** | — | 0 | 0 | 0 | **1** | all others | **1** | **New (complete)** |
| **17** | — | 0 | 0 | 0 | **1** | all others | **1** | **New (complete)** |
| **$\ge 18$** | $\infty$ | 0 | 0 | 0 | 0 | **all** | 0 | **New (from $R(4,4)=18$)** |

---

## Proof Method: Zero-Catalogue Neighborhood Gluing + Exact Witness Certificates

Rather than relying on any external catalogue or enumerating all $3.43\times 10^6$ $(4,4)$-Ramsey graphs of orders $1 \dots 17$, we prove completeness of $\mathcal{R}(4,4; N)$ for $N \in \{15, 16, 17, 18\}$ **directly from scratch** via exact neighborhood gluing:

1. **Exhaustive $\mathcal{R}(3,4)$ Base ($n = 1 \dots 9$)**: Every vertex $v$ of a $(4,4)$-Ramsey graph $G$ has $N(v) \in \mathcal{R}(3,4)$ and $\overline{N}(v) \in \mathcal{R}(4,3)$. Exact vertex-by-vertex extension proves $|\mathcal{R}(3,4; 1 \dots 9)| = (1,2,3,6,9,15,9,3,0)$, establishing $R(3,4) = 9$ and hence $N - 9 \le \deg(v) \le 8$ for every vertex of every $N$-vertex $(4,4)$-Ramsey graph.
2. **Exact Classification of $\mathcal{R}(4,4; 15..18)$**:
   - $N = 18$: $9 \le \deg(v) \le 8$ is impossible, so $|\mathcal{R}(4,4; 18)| = 0$ ($R(4,4) = 18$).
   - $N = 17$: every vertex has $\deg(v) = 8$; gluing all $3 \times 3$ pairs $(A, B) \in \mathcal{R}(3,4;8) \times \mathcal{R}(4,3;8)$ yields **uniquely $P_{17}$** ($1$ graph).
   - $N = 16$: every vertex has $\deg(v) \in \{7,8\}$, so $G$ or $\overline{G}$ has a vertex of degree $7$; gluing all $9 \times 3$ pairs $(A, B) \in \mathcal{R}(3,4;7) \times \mathcal{R}(4,3;8)$ and closing under complements yields **exactly $2$ graphs** ($P_{17} - v$ and $b_{16}$).
   - $N = 15$: every vertex has $\deg(v) \in \{6,7,8\}$, and a $7$-regular graph on $15$ vertices is impossible by the Handshaking Lemma ($15 \cdot 7$ is odd), so $G$ or $\overline{G}$ has a vertex of degree $6$; gluing all $15 \times 3$ pairs $(A, B) \in \mathcal{R}(3,4;6) \times \mathcal{R}(4,3;8)$ and closing under complements yields **exactly <!-- const:R44_15_COUNT -->640<!-- /const --> graphs**.
3. **Explicit Certificates for All <!-- const:TOTAL_LT18_GE8 -->706<!-- /const --> Graphs ($k = 8 \dots 17$)**: Every entry $H$ ($k = 8 \dots 17$) in `witnesses.json` carries:
   - explicit induced embeddings into every graph of $\mathcal{R}(4,4; T_H(4))$ (<!-- const:TOTAL_EMBEDDINGS_VERIFIED -->5988<!-- /const --> total embeddings checked, including all $8 \times 640 = 5{,}120$ embeddings at $N = 15$ for the $8$ graphs with $T_H(4) = 15$), certifying the upper bound $T_H(4) \le T$;
   - an explicit $(4,4)$-Ramsey graph on $T_H(4) - 1$ vertices certified induced-$H$-free (<!-- const:TOTAL_WITNESSES_VERIFIED -->706<!-- /const --> witnesses checked), certifying the lower bound $T_H(4) \ge T$.

---

## Triple-Layer Independent Verification

1. **Layer 1 — Exact Pure-Python Stdlib Gate 0 Verifier (`verify.py`, `< 5s`)**: Zero external dependencies. Re-derives $\mathcal{R}(3,4; 1 \dots 9)$ from scratch, verifies all $643$ $(4,4)$-Ramsey graphs on $N = 15, 16, 17$ plus all <!-- const:WIT14_COUNT -->4<!-- /const --> witnesses on $N = 14$ are genuinely $(4,4)$-free and pairwise non-isomorphic, proves completeness of all $706$ $k = 8 \dots 17$ induced subgraphs of $P_{17}$ (plus $k = 1 \dots 7$ counts `1,2,4,9,22,52,116`), checks all <!-- const:TOTAL_EMBEDDINGS_VERIFIED -->5988<!-- /const --> upper-bound embeddings, runs exact backtracking induced-$H$-freeness on all <!-- const:TOTAL_WITNESSES_VERIFIED -->706<!-- /const --> lower-bound witnesses, verifies complement symmetry $T_{\overline{H}}(4) = T_H(4)$, and passes $3/3$ direction-aware planted-fault negative controls (`--self-test`).
2. **Layer 2 — Dual-Independent C vs C++17 Engines (`independent/crosscheck.py`)**:
   - **Engine A (`engines/engine_a_glue.c`, C)**: row-by-row gluing over $u \in A$, WL-signature deduplication, emits `witnesses.json`.
   - **Engine B (`engines/engine_b_dual.cpp`, C++17)**: transposed column-by-column gluing over $w \in B$, independent sorted-neighbor-tuple signature & isomorphism checker, independently proves exact 1-to-1 isomorphism bijection across all $640$ graphs in $\mathcal{R}(4,4; 15)$ and $0$ diffs across all $12$ orders $k = 6 \dots 17$.
3. **Layer 3 — Independent CaDiCaL SAT Check (`engines/sat_crosscheck.py`)**: Directly proves $R(3,4) = 9$ UNSAT, $R(4,4) = 18$ UNSAT ($0.12\,\text{s}$, zero reliance on $R(3,4)$), and AllSAT completeness of $|\mathcal{R}(4,4; 17)| = 1$ and $|\mathcal{R}(4,4; 16)| = 2$.

### Reproduction

```sh
# 1. Pure-Python stdlib Gate 0 verifier + planted-fault negative controls
python3 verify.py
python3 verify.py --self-test

# 2. Dual-independent C vs C++17 compilation & 0-diff bijection replay (~5s)
python3 independent/crosscheck.py

# 3. Optional CaDiCaL SAT verification (requires cadical on PATH)
python3 engines/sat_crosscheck.py
```

## Credits & References

- P. Erdős and A. Hajnal, *Ramsey-type theorems*, Discrete Applied Mathematics **25** (1989), 37–52.
- B. D. McKay and S. P. Radziszowski, *Subgraph counting identities and Ramsey numbers*, J. Combin. Theory Ser. B **69** (1997), 193–209.
- T. F. Bloom, [Erdős Problem #61](https://www.erdosproblems.com/61).
- Erdős Problem a Day working report [`/report/61`](https://erdosproblemaday.com/report/61) (July 2026), verified submission [`mds6c7`](https://erdosproblemaday.com/submission/mds6c7) by Fernando Moreno Ruiz (Dec 23, 2026, $6$- and $7$-vertex $T_H(4)$ tables), and submission [`ai1f7e`](https://erdosproblemaday.com/submission/ai1f7e) (Dec 25, 2026, $8$-vertex $T_H(4)$ table).
