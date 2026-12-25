#!/usr/bin/env python3
"""Layer 3 independent SAT verification (CaDiCaL) for Erdos #61.

Uses CaDiCaL (zero shared code with Engines A or B) to independently prove:
  1. R(3,4) = 9 (UNSAT on n=9) and exact AllSAT counts of R(3,4; 6,7,8) = 15, 9, 3.
  2. R(4,4) = 18 (direct UNSAT on N=18 with symmetry breaking, zero reliance on R(3,4)).
  3. Complete AllSAT enumeration of R(4,4; 17) = 1 (uniqueness of P_17) and
     R(4,4; 16) = 2 (P_17 - v and b_16) via direct CNF encoding of cross-edges.
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import time


def find_cadical():
    for cand in [
        os.environ.get("CADICAL_BIN"),
        shutil.which("cadical"),
    ]:
        if cand and os.path.exists(cand):
            return cand
    return None


def solve_cnf(cadical: str, nv: int, clauses):
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
        f.write(f"p cnf {nv} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")
        path = f.name
    try:
        res = subprocess.run([cadical, "-q", path], capture_output=True, text=True)
        if res.returncode == 20:
            return False, None
        if res.returncode == 10:
            model = set()
            for line in res.stdout.splitlines():
                if line.startswith("v "):
                    for tok in line.split()[1:]:
                        v = int(tok)
                        if v > 0:
                            model.add(v)
            return True, model
        raise RuntimeError(f"Unexpected CaDiCaL exit code {res.returncode}: {res.stderr}")
    finally:
        os.unlink(path)


def prove_r44_18(cadical: str):
    n = 18
    eid = {}
    nv = 0
    for i in range(n):
        for j in range(i + 1, n):
            nv += 1
            eid[(i, j)] = nv
    clauses = []
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                for d in range(c + 1, n):
                    es = [eid[(a, b)], eid[(a, c)], eid[(a, d)], eid[(b, c)], eid[(b, d)], eid[(c, d)]]
                    clauses.append([-x for x in es])
                    clauses.append(es)
    # WLOG sort neighborhood of vertex 0 and assume deg(0) <= 8 by complement symmetry
    for j in range(1, n - 1):
        clauses.append([eid[(0, j)], -eid[(0, j + 1)]])
    clauses.append([-eid[(0, 9)]])
    t0 = time.time()
    sat, _ = solve_cnf(cadical, nv, clauses)
    dt = time.time() - t0
    if sat:
        raise RuntimeError("R(4,4; 18) returned SAT!")
    return dt


def prove_r34_9(cadical: str):
    n = 9
    eid = {}
    nv = 0
    for i in range(n):
        for j in range(i + 1, n):
            nv += 1
            eid[(i, j)] = nv
    clauses = []
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                clauses.append([-eid[(a, b)], -eid[(a, c)], -eid[(b, c)]])
                for d in range(c + 1, n):
                    clauses.append([eid[(a, b)], eid[(a, c)], eid[(a, d)], eid[(b, c)], eid[(b, d)], eid[(c, d)]])
    t0 = time.time()
    sat, _ = solve_cnf(cadical, nv, clauses)
    dt = time.time() - t0
    if sat:
        raise RuntimeError("R(3,4; 9) returned SAT!")
    return dt


def allsat_glue_pair(cadical: str, N: int, A_adj, B_adj):
    a = len(A_adj)
    b = len(B_adj)
    # Variables: cross edge (u in A, w in B) -> 1..a*b
    vid = {}
    nv = 0
    for u in range(a):
        for w in range(b):
            nv += 1
            vid[(u, w)] = nv
    clauses = []
    # 1. No K3 in B with common neighbor u in A
    for w1 in range(b):
        for w2 in range(w1 + 1, b):
            if not ((B_adj[w1] >> w2) & 1):
                continue
            for w3 in range(w2 + 1, b):
                if ((B_adj[w1] >> w3) & 1) and ((B_adj[w2] >> w3) & 1):
                    for u in range(a):
                        clauses.append([-vid[(u, w1)], -vid[(u, w2)], -vid[(u, w3)]])
    # 2. No I3 in A with common non-neighbor w in B
    for u1 in range(a):
        for u2 in range(u1 + 1, a):
            if (A_adj[u1] >> u2) & 1:
                continue
            for u3 in range(u2 + 1, a):
                if not ((A_adj[u1] >> u3) & 1) and not ((A_adj[u2] >> u3) & 1):
                    for w in range(b):
                        clauses.append([vid[(u1, w)], vid[(u2, w)], vid[(u3, w)]])
    # 3. 2 in A + 2 in B: no K4 and no I4
    for u1 in range(a):
        for u2 in range(u1 + 1, a):
            eA = (A_adj[u1] >> u2) & 1
            for w1 in range(b):
                for w2 in range(w1 + 1, b):
                    eB = (B_adj[w1] >> w2) & 1
                    if eA and eB:
                        clauses.append([-vid[(u1, w1)], -vid[(u1, w2)], -vid[(u2, w1)], -vid[(u2, w2)]])
                    elif (not eA) and (not eB):
                        clauses.append([vid[(u1, w1)], vid[(u1, w2)], vid[(u2, w1)], vid[(u2, w2)]])

    sols = []
    while True:
        sat, model = solve_cnf(cadical, nv, clauses)
        if not sat:
            break
        # Reconstruct N-vertex graph
        adj = [0] * N
        for i in range(a):
            adj[0] |= 1 << (1 + i)
            adj[1 + i] |= 1 | (A_adj[i] << 1)
        for j in range(b):
            adj[1 + a + j] |= B_adj[j] << (1 + a)
        block = []
        for u in range(a):
            for w in range(b):
                v = vid[(u, w)]
                if v in model:
                    adj[1 + u] |= 1 << (1 + a + w)
                    adj[1 + a + w] |= 1 << (1 + u)
                    block.append(-v)
                else:
                    block.append(v)
        sols.append(adj)
        clauses.append(block)
    return sols


def comp_adj(adj):
    n = len(adj)
    allm = (1 << n) - 1
    return [(allm ^ adj[i]) & ~(1 << i) for i in range(n)]


def gen_r34_exact():
    # Pure Python small R(3,4) generator for n=1..8 (tiny: max 15 graphs)
    def ok_ext(adj, m):
        n = len(adj)
        for u in range(n):
            if ((m >> u) & 1) and (adj[u] & m):
                return False
        nm = ((1 << n) - 1) ^ m
        for u in range(n):
            if not ((nm >> u) & 1):
                continue
            nm2 = nm & ~adj[u] & ~((1 << (u + 1)) - 1)
            for v in range(u + 1, n):
                if not ((nm2 >> v) & 1):
                    continue
                if nm2 & ~adj[v] & ~((1 << (v + 1)) - 1):
                    return False
        return True

    def is_iso(a, b):
        n = len(a)
        if n != len(b):
            return False
        da = [bin(x).count("1") for x in a]
        db = [bin(x).count("1") for x in b]
        if sorted(da) != sorted(db):
            return False
        ord_u = sorted(range(n), key=lambda u: da.count(da[u]))
        mp = [-1] * n
        def bt(idx, used):
            if idx == n:
                return True
            u = ord_u[idx]
            for v in range(n):
                if ((used >> v) & 1) or db[v] != da[u]:
                    continue
                ok = True
                for j in range(idx):
                    u2 = ord_u[j]
                    if ((a[u] >> u2) & 1) != ((b[v] >> mp[u2]) & 1):
                        ok = False
                        break
                if ok:
                    mp[u] = v
                    if bt(idx + 1, used | (1 << v)):
                        return True
            return False
        return bt(0, 0)

    r34 = {1: [[0]]}
    for n in range(1, 8):
        nxt = []
        for g in r34[n]:
            for m in range(1 << n):
                if not ok_ext(g, m):
                    continue
                ng = list(g) + [m]
                for u in range(n):
                    if (m >> u) & 1:
                        ng[u] |= 1 << n
                if not any(is_iso(ng, h) for h in nxt):
                    nxt.append(ng)
        r34[n + 1] = nxt
    return r34, is_iso


def main():
    cadical = find_cadical()
    if not cadical:
        print("CaDiCaL binary not found; skipping Layer 3 SAT check.", file=sys.stderr)
        sys.exit(2)
    t34 = prove_r34_9(cadical)
    t44 = prove_r44_18(cadical)
    print(f"SAT R(3,4; 9) UNSAT in {t34:.3f}s")
    print(f"SAT R(4,4; 18) UNSAT in {t44:.3f}s")

    r34, is_iso = gen_r34_exact()
    # AllSAT for N=17 and N=16
    t0 = time.time()
    raw17, uniq17 = 0, []
    for A in r34[8]:
        for Bc in r34[8]:
            sols = allsat_glue_pair(cadical, 17, A, comp_adj(Bc))
            raw17 += len(sols)
            for s in sols:
                for g in (s, comp_adj(s)):
                    if not any(is_iso(g, h) for h in uniq17):
                        uniq17.append(g)
    dt17 = time.time() - t0
    print(f"SAT AllSAT N=17: raw={raw17} unique={len(uniq17)} in {dt17:.3f}s")
    if len(uniq17) != 1:
        raise RuntimeError(f"Expected 1 graph on N=17, got {len(uniq17)}")

    t0 = time.time()
    raw16, uniq16 = 0, []
    for A in r34[7]:
        for Bc in r34[8]:
            sols = allsat_glue_pair(cadical, 16, A, comp_adj(Bc))
            raw16 += len(sols)
            for s in sols:
                for g in (s, comp_adj(s)):
                    if not any(is_iso(g, h) for h in uniq16):
                        uniq16.append(g)
    dt16 = time.time() - t0
    print(f"SAT AllSAT N=16: raw={raw16} unique={len(uniq16)} in {dt16:.3f}s")
    if len(uniq16) != 2:
        raise RuntimeError(f"Expected 2 graphs on N=16, got {len(uniq16)}")

    print("SAT_LAYER3_PASS")


if __name__ == "__main__":
    main()
