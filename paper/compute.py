"""Hermetic exact computation for hughes-cubic-gonality-gap-4-5-draft4.

Standard library only, integer and rational arithmetic only. The mathematical
inputs are the two core edge lists below, transcribed from `coreWRaw` and
`coreXRaw` in `CubicGonalityGap45/Defs.lean`, together with the diamond-chain
rule of `diamondChainRaw`. The only file read is the declared input
`trust-boundary.json`, used solely to count which main and abstract claims
are proved in Lean. Everything printed in the manuscript
is derived from these inputs and emitted to `numbers.json` by the bundled
`Emitter` helper.

Sections of the script mirror the manuscript:
1. graph construction for W_t and X_t (simplicity, 3-regularity, connectivity);
2. Dhar burning, q-reduction, and exhaustive gonality checks;
3. fold-class firing moves (upper bounds gon <= 4 and mfgon <= 5);
4. harmonic characters J_j, K_i, g, G_1, h_a and the ChainCharSpec axioms,
   replayed for k = 1..9 diamonds in both families, plus the seed X_0;
5. exact residue tables for Steps 4(b) and 5 (valid for every k >= 4);
6. the census of connected simple cubic graphs of order n < 12;
7. Jacobian orders (Kirchhoff) and their closed forms.
"""

# Standard Library
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import json
import math
from pathlib import Path

# First Party
from ouropen_emit import Emitter

# coreWRaw: 8-vertex core H_W with ports p = 2 and q = 0.
CORE_W = (
    (0, 3), (0, 5), (3, 5), (1, 4), (1, 7), (4, 7),
    (1, 5), (2, 6), (2, 7), (3, 6), (4, 6),
)
# coreXRaw: 14-vertex core H_X with ports p = 2 and q = 13.
CORE_X = (
    (0, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 8),
    (3, 9), (4, 9), (5, 9), (1, 10), (3, 10), (4, 10),
    (0, 11), (1, 11), (7, 11), (2, 12), (5, 12), (6, 12),
    (0, 13), (6, 13),
)
# Anchors v* used in Step 4(b) (`specW`, `specX` in ChainLowerCore.lean).
ANCHOR_W = 4
ANCHOR_X = 1
# Largest family index t replayed by exhaustive Dhar search, largest t shown
# in the Jacobian table and in the prose degree-5 counts, largest t plotted in
# Figure 2B, and the largest chain length k used for the finite
# harmonic-character replay (k = 1..K_REPLAY in both families).
T_EXHAUSTIVE = 5
T_TABLE = 3
T_FIGURE = 6
K_REPLAY = 9


# ---------------------------------------------------------------------------
# 1. Graph construction
# ---------------------------------------------------------------------------

def core_order(edges):
    return max(max(e) for e in edges) + 1


def core_ports(edges):
    """Return the two degree-2 vertices of a core, checking all others are 3."""
    b = core_order(edges)
    deg = [0] * b
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    ports = [v for v in range(b) if deg[v] == 2]
    assert len(ports) == 2
    assert all(deg[v] == 3 for v in range(b) if v not in ports)
    return ports


def chain_vertices(b, i):
    """Vertices (a_i, x_i, y_i, b_i) of diamond i in a chain based at b."""
    a = b + 4 * i
    return a, a + 1, a + 2, a + 3


def build_chain(core, p, q, k):
    """Edge list of the k-diamond chain graph (`diamondChainRaw base p q k`)."""
    b = core_order(core)
    edges = list(core)
    if k == 0:
        edges.append((p, q))
    else:
        edges.append((p, b))
        edges.append((chain_vertices(b, k - 1)[3], q))
        for i in range(k):
            a, x, y, bb = chain_vertices(b, i)
            edges += [(a, x), (a, y), (x, y), (x, bb), (y, bb)]
            if i + 1 < k:
                edges.append((bb, chain_vertices(b, i + 1)[0]))
    return b + 4 * k, edges


def adjacency(n, edges):
    nbrs = [[] for _ in range(n)]
    for u, v in edges:
        nbrs[u].append(v)
        nbrs[v].append(u)
    return nbrs


def is_simple(n, edges):
    seen = set()
    for u, v in edges:
        if u == v or not (0 <= u < n and 0 <= v < n):
            return False
        key = (min(u, v), max(u, v))
        if key in seen:
            return False
        seen.add(key)
    return True


def is_connected(nbrs):
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for w in nbrs[u]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == len(nbrs)


def family_graph(name, t):
    """(n, edges, nbrs, b, p, q, k) for W_t (k = t + 1) or X_t (k = t)."""
    if name == 'W':
        core, k = CORE_W, t + 1
        lo, hi = core_ports(CORE_W)
        p, q = hi, lo          # p = 2, q = 0
    else:
        core, k = CORE_X, t
        p, q = core_ports(CORE_X)  # p = 2, q = 13
    n, edges = build_chain(core, p, q, k)
    return n, edges, adjacency(n, edges), core_order(core), p, q, k


# ---------------------------------------------------------------------------
# 2. Dhar burning, q-reduction and exhaustive gonality checks
# ---------------------------------------------------------------------------

def burn(nbrs, D, q):
    """Dhar's burning from q; returns (burnt mask, burnt-neighbour counts)."""
    n = len(nbrs)
    burnt = 1 << q
    cnt = [0] * n
    stack = [q]
    while stack:
        u = stack.pop()
        for w in nbrs[u]:
            if not (burnt >> w) & 1:
                cnt[w] += 1
                if cnt[w] > D[w]:
                    burnt |= 1 << w
                    stack.append(w)
    return burnt, cnt


def fire_unburnt(nbrs, D, burnt, cnt):
    """Fire the complement of `burnt` (a legal firing by construction)."""
    out = list(D)
    for v in range(len(nbrs)):
        if (burnt >> v) & 1:
            out[v] += sum(1 for w in nbrs[v] if not (burnt >> w) & 1)
        else:
            out[v] -= cnt[v]
    return out


def reaches(nbrs, D, q):
    """True when the effective divisor D is equivalent to an effective
    divisor with a chip on q (Dhar's algorithm)."""
    full = (1 << len(nbrs)) - 1
    D = list(D)
    while D[q] <= 0:
        burnt, cnt = burn(nbrs, D, q)
        if burnt == full:
            return False
        D = fire_unburnt(nbrs, D, burnt, cnt)
    return True


def has_pos_rank(nbrs, D):
    order = [v for v in range(len(nbrs)) if D[v] == 0]
    return all(reaches(nbrs, D, q) for q in order)


def q_reduced(nbrs, D, q):
    """The q-reduced representative of an effective divisor D."""
    full = (1 << len(nbrs)) - 1
    D = list(D)
    while True:
        burnt, cnt = burn(nbrs, [d if v != q else 0 for v, d in enumerate(D)],
                          q)
        if burnt == full:
            return tuple(D)
        D = fire_unburnt(nbrs, D, burnt, cnt)


def divisor(n, chips):
    D = [0] * n
    for v in chips:
        D[v] += 1
    return D


def exhaustive_profile(nbrs):
    """Exact counts certifying gon = 4 and mfgon = 5 on a graph.

    Three loops call the rank test. The two lower-bound searches test every
    effective degree-3 divisor (all multisets) and every 0/1 degree-4
    divisor. The uniqueness search tests every effective degree-4 divisor
    with a chip on vertex 0 and counts the distinct positive-rank linear
    equivalence classes among them (via 0-reduction). The profile records
    the number of rank tests in each loop, how many uniqueness inputs are
    0/1 (and so repeat an input of the second loop), and the number of
    distinct divisors tested.
    """
    n = len(nbrs)
    tested = set()
    eff3 = pos3 = 0
    for chips in combinations_with_replacement(range(n), 3):
        eff3 += 1
        tested.add(chips)
        pos3 += has_pos_rank(nbrs, divisor(n, chips))
    mf4 = pos_mf4 = 0
    for chips in combinations(range(n), 4):
        mf4 += 1
        tested.add(chips)
        pos_mf4 += has_pos_rank(nbrs, divisor(n, chips))
    classes = set()
    eff4_at0 = eff4_at0_mf = pos4 = 0
    for chips in combinations_with_replacement(range(n), 4):
        D = divisor(n, chips)
        if D[0] == 0:
            continue  # every positive-rank class has a member with D(0) >= 1
        eff4_at0 += 1
        eff4_at0_mf += max(D) == 1
        tested.add(chips)
        if has_pos_rank(nbrs, D):
            pos4 += 1
            classes.add(q_reduced(nbrs, D, 0))
    return {
        'eff3': eff3, 'pos3': pos3, 'mf4': mf4, 'pos_mf4': pos_mf4,
        'eff4_at0': eff4_at0, 'eff4_at0_mf': eff4_at0_mf,
        'distinct': len(tested), 'pos4_at0': pos4, 'classes4': len(classes),
    }


def count_mf_winners(nbrs, deg):
    n = len(nbrs)
    wins = total = 0
    for chips in combinations(range(n), deg):
        total += 1
        wins += has_pos_rank(nbrs, divisor(n, chips))
    return wins, total


def exact_gon_mfgon(nbrs):
    """Exact (gon, mfgon) by Dhar; WLOG a chip on vertex 0 for gon."""
    n = len(nbrs)
    gon = mfgon = None
    for d in range(1, n + 1):
        if gon is None:
            for rest in combinations_with_replacement(range(n), d - 1):
                if has_pos_rank(nbrs, divisor(n, (0,) + rest)):
                    gon = d
                    break
        if mfgon is None:
            for chips in combinations(range(n), d):
                if has_pos_rank(nbrs, divisor(n, chips)):
                    mfgon = d
                    break
        if gon is not None and mfgon is not None:
            return gon, mfgon
    raise AssertionError('unreachable')


def box_witness_check():
    """Run the Section 1 Python box verbatim, line for line as printed.

    The box hardcodes the edges of W_0 and the witness vertex 11 = b_0;
    the return value confirms they agree with family_graph('W', 0).
    """
    E = [(0,3),(0,5),(3,5),(1,4),(1,7),(4,7),
         (1,5),(2,6),(2,7),(3,6),(4,6),(2,8),
         (8,9),(8,10),(9,10),(9,11),(10,11),(11,0)]
    n = 12
    N = [[v for e in E for u, v in (e, e[::-1])
          if u == i] for i in range(n)]
    assert all(len(a) == 3 for a in N)
    def reach(D, q):     # Dhar burning from q
        while D[q] == 0:
            B, S = {q}, [q]
            while S:
                for w in N[S.pop()]:
                    b = sum(x in B for x in N[w])
                    if w not in B and b > D[w]:
                        B.add(w); S.append(w)
            if len(B) == n: return False
            D = D[:]     # fire the unburnt set
            for v in range(n):
                out = sum((x in B) != (v in B) for x in N[v])
                D[v] += out if v in B else -out
        return True
    def rank1(c):        # positive rank of sum of (v)
        D = [c.count(v) for v in range(n)]
        return all(reach(D, q) for q in range(n))
    import itertools as it
    C = it.combinations
    R = it.combinations_with_replacement
    assert rank1((0,0,2,8)) and rank1((2,3,5,8,11))
    assert not any(map(rank1, R(range(n), 3)))
    assert not any(map(rank1, C(range(n), 4)))
    n_w, edges_w = family_graph('W', 0)[:2]
    return n == n_w and ({frozenset(e) for e in E}
                         == {frozenset(e) for e in edges_w})


def moebius_ladder(n):
    """Cubic circulant Ci_n({1, n/2}) (Cenek et al. 2025, Theorem 3.5)."""
    edges = [(i, (i + 1) % n) for i in range(n)]
    edges += [(i, i + n // 2) for i in range(n // 2)]
    return adjacency(n, edges)


# ---------------------------------------------------------------------------
# 3. Fold-class firing moves
# ---------------------------------------------------------------------------

def fire(nbrs, D, S):
    """D - L(1_S): every vertex of S sends one chip along each edge leaving S."""
    out = list(D)
    for v in range(len(nbrs)):
        for u in nbrs[v]:
            out[v] -= (v in S) - (u in S)
    return out


def chain_labels(b, p, q, k):
    """Named chain vertices with the boundary conventions b_{-1} = p, a_k = q."""
    a = {i: chain_vertices(b, i)[0] for i in range(k)}
    x = {i: chain_vertices(b, i)[1] for i in range(k)}
    y = {i: chain_vertices(b, i)[2] for i in range(k)}
    bb = {i: chain_vertices(b, i)[3] for i in range(k)}
    a[k] = q
    bb[-1] = p
    return a, x, y, bb


def positions(n, b, k):
    """pos(v) = 0 on the core, 4i+1, 4i+2, 4i+2, 4i+3 on diamond i."""
    pos = [0] * n
    for i in range(k):
        a, x, y, bb = chain_vertices(b, i)
        pos[a], pos[x], pos[y], pos[bb] = 4 * i + 1, 4 * i + 2, 4 * i + 2, \
            4 * i + 3
    return pos


def cyclic_interval(pos, lo, hi):
    if lo <= hi:
        return {v for v, s in enumerate(pos) if lo <= s <= hi}
    return {v for v, s in enumerate(pos) if s >= lo or s <= hi}


def chain_fold_class(name, t):
    """Verify the generic moves S_1..S_4 and the core moves; return members."""
    n, _, nbrs, b, p, q, k = family_graph(name, t)
    pos = positions(n, b, k)
    a, x, y, bb = chain_labels(b, p, q, k)
    members = {}
    moves = 0
    if k >= 1:
        DX = {i: divisor(n, (x[i], y[i], bb[k - 1 - i], bb[k - 1 - i]))
              for i in range(k)}
        DY = {i: divisor(n, (bb[i - 1], a[i], a[k - i], a[k - i]))
              for i in range(k + 1)}
        for i in range(k):
            j = k - 1 - i
            S1 = cyclic_interval(pos, 4 * i + 2, 4 * j + 3)
            assert fire(nbrs, DX[i], S1) == DY[k - i]
            moves += 1
            if k - i != i:
                S2 = cyclic_interval(pos, 4 * i + 1, 4 * j + 3)
                assert fire(nbrs, DY[k - i], S2) == DY[i]
                moves += 1
            if i < j:
                S3 = {v for v in range(n)
                      if pos[v] <= 4 * i + 2 or pos[v] >= 4 * j + 3}
                assert fire(nbrs, DX[i], S3) == DX[j]
                moves += 1
        S4 = {v for v in range(n) if pos[v] >= 1}
        assert fire(nbrs, DY[k], S4) == DY[0]
        moves += 1
        for i in range(k):
            members[('DX', i)] = DX[i]
        for i in range(k + 1):
            members[('DY', i)] = DY[i]
    chain = {v for v in range(n) if pos[v] >= 1}
    if name == 'W':
        E1 = divisor(n, (2, 2, 3, 5))
        E2 = divisor(n, (1, 6, 6, 7))
        E3 = divisor(n, (4, 4, 4, 6))
        assert fire(nbrs, members[('DY', 0)], chain | {q}) == E1
        assert fire(nbrs, E3, {4}) == E2
        assert fire(nbrs, E2, {1, 4, 6, 7}) == E1
        moves += 3
        members.update({'E1': E1, 'E2': E2, 'E3': E3})
        mf_witness = fire(nbrs, [d + (v == q) for v, d in
                                 enumerate(members[('DY', 0)])], {q})
    else:
        M = [divisor(n, (0, 2, 2, 6)), divisor(n, (7, 11, 12, 12)),
             divisor(n, (1, 1, 5, 12)), divisor(n, (1, 5, 5, 10)),
             divisor(n, (8, 9, 10, 10))]
        steps = [{q}, {0, 2, 6, q}, {0, 2, 6, 7, 11, 12, q},
                 {0, 1, 2, 6, 7, 11, 12, q}, {0, 1, 2, 5, 6, 7, 11, 12, q}]
        start = members[('DY', 0)] if k >= 1 else divisor(n, (p, q, q, q))
        cur = start
        for target, S in zip(M, steps):
            assert fire(nbrs, cur, S | chain) == target
            cur = target
            moves += 1
        T3 = divisor(n, (3, 3, 3, 10))
        T4 = divisor(n, (4, 4, 4, 10))
        assert fire(nbrs, T3, {3}) == M[4]
        assert fire(nbrs, T4, {4}) == M[4]
        moves += 2
        for idx, D in enumerate(M):
            members[('M', idx)] = D
        members.update({'T3': T3, 'T4': T4})
        if k == 0:
            members['start'] = start
        mf_witness = fire(nbrs, [d + (v == p) for v, d in enumerate(M[0])],
                          {p})
    covered = set()
    for D in members.values():
        assert sum(D) == 4 and min(D) >= 0
        covered |= {v for v in range(n) if D[v] > 0}
    assert covered == set(range(n))
    assert sum(mf_witness) == 5 and set(mf_witness) <= {0, 1}
    return {
        'n': n, 'members': len(members), 'moves': moves,
        'mf_support': [v for v in range(n) if mf_witness[v]],
        'nbrs': nbrs, 'fold_rep': members.get(('DY', 0), start if name == 'X'
                                              else None),
        'mf_witness': mf_witness,
    }


# ---------------------------------------------------------------------------
# 4. Harmonic characters and ChainCharSpec axioms
# ---------------------------------------------------------------------------

def solve_core_potential(core, p, q):
    """Solve L_H x = 2 e_p - 2 e_q with x(p) = 0, then clear denominators.

    Returns s (the least common denominator of x), c_0 = 2s - H_v(q) and the
    integer vector H_v = s x, which satisfies L_H H_v = 2s (e_p - e_q).
    """
    b = core_order(core)
    L = [[Fraction(0)] * b for _ in range(b)]
    for u, v in core:
        L[u][u] += 1
        L[v][v] += 1
        L[u][v] -= 1
        L[v][u] -= 1
    rhs = [Fraction(0)] * b
    rhs[p], rhs[q] = Fraction(2), Fraction(-2)
    idx = [i for i in range(b) if i != p]
    m = len(idx)
    A = [[L[r][c] for c in idx] + [rhs[r]] for r in idx]
    for col in range(m):
        piv = next(r for r in range(col, m) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [val / pv for val in A[col]]
        for r in range(m):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [vr - fac * vc for vr, vc in zip(A[r], A[col])]
    x = [Fraction(0)] * b
    for i, v in enumerate(idx):
        x[v] = A[i][m]
    s = 1
    for val in x:
        s = math.lcm(s, val.denominator)
    hv = [int(val * s) for val in x]
    c0 = 2 * s - hv[q]
    return s, c0, hv


def core_laplacian(core, f):
    """Laplacian of the core graph H alone applied to f : V(H) -> Z."""
    out = [0] * core_order(core)
    for u, v in core:
        out[u] += f[u] - f[v]
        out[v] += f[v] - f[u]
    return out


def seed_x0_characters(s, c0, hv):
    """Characters on the zero-diamond seed X_0 (direct edge p-q).

    The chain character g needs k >= 1, so on X_0 the separating character
    is the core potential H_v^(X) itself, harmonic modulo N = c_0 there; the
    twin character h_a is harmonic modulo 3. Returns both flags.
    """
    n, _, nbrs, *_ = family_graph('X', 0)
    ha = [0] * n
    ha[3], ha[4] = 1, 2
    return harmonic_mod(nbrs, hv, c0), harmonic_mod(nbrs, ha, 3)


def spec_axioms(s, c0, hv, p, q):
    return (2 * s < c0 < 6 * s and c0 % (4 * s) != 0 and hv[p] == 0
            and hv[q] == 2 * s - c0 and all(-c0 < h <= 0 for h in hv)
            and len({(c0 * m) % s for m in range(-3, 4)}) == 7)


def chain_coord(n, b, k):
    C = [0] * n
    for i in range(k):
        a, x, y, bb = chain_vertices(b, i)
        C[a], C[x], C[y], C[bb] = 4 * i + 2, 4 * i + 3, 4 * i + 3, 4 * i + 4
    return C


def laplacian(nbrs, f):
    return [sum(f[v] - f[u] for u in nbrs[v]) for v in range(len(nbrs))]


def harmonic_mod(nbrs, f, mod):
    return all(val % mod == 0 for val in laplacian(nbrs, f))


def characters(name, t, s, c0, hv):
    """Return (all-harmonic flag, N, g, G1, C) for W_t or X_t (k >= 1)."""
    n, _, nbrs, b, p, q, k = family_graph(name, t)
    N = 4 * s * k + c0
    C = chain_coord(n, b, k)
    ok = True
    for j in range(k):
        _, x, y, _ = chain_vertices(b, j)
        J = [0] * n
        J[x], J[y] = 1, -1
        ok &= harmonic_mod(nbrs, J, 4)
    for i in range(k - 1):
        _, xi, yi, bi = chain_vertices(b, i)
        a1, x1, y1, _ = chain_vertices(b, i + 1)
        K = [0] * n
        K[xi], K[yi], K[x1], K[y1] = 1, -1, 1, -1
        K[bi] += 4
        K[a1] += 4
        ok &= harmonic_mod(nbrs, K, 8)
    g = [0] * n
    for v in range(n):
        if v < b:
            g[v] = 0 if v == p else N + hv[v]
        else:
            g[v] = s * C[v]
    ok &= harmonic_mod(nbrs, g, N)
    G1 = None
    if k >= 2:
        a0, x0, y0, _ = chain_vertices(b, 0)
        G1 = [4 * g[v] for v in range(n)]
        G1[x0] += N
        G1[y0] += 3 * N
        for v in (p, a0, x0):
            G1[v] += 4 * N
        ok &= harmonic_mod(nbrs, G1, 8 * N)
    if name == 'X':
        ha = [0] * n
        ha[3], ha[4] = 1, 2
        ok &= harmonic_mod(nbrs, ha, 3)
    return ok, N, g, G1, C, nbrs, b, p, q, k


def parity_lift_check(name, t, s, c0, hv):
    """Every n_b = 1 boundary-family member has G1(E0) - G1(M1) = 4N mod 8N."""
    ok, N, g, G1, C, nbrs, b, p, q, k = characters(name, t, s, c0, hv)
    n = len(nbrs)
    a, x, y, bb = chain_labels(b, p, q, k)
    M1 = divisor(n, (x[1], y[1], bb[k - 2], bb[k - 2]))
    blocks = [(8 * l + 6, (x[l], y[l])) for l in range(k)]
    blocks += [(8 * i + 10, (bb[i], a[i + 1])) for i in range(k - 1)]
    members = 0
    for base, target in (((q, a[0]), 4 * k + 2), ((p, bb[k - 1]), 4 * k + 6)):
        for cB, blk in blocks:
            if cB != target:
                continue
            E0 = divisor(n, base + blk)
            diff = sum((E0[v] - M1[v]) * G1[v] for v in range(n))
            ok &= diff % (8 * N) == 4 * N
            members += 1
    return ok and members == 2


# ---------------------------------------------------------------------------
# 5. Exact residue tables (Steps 4(b) and 5), valid for every k >= 4
# ---------------------------------------------------------------------------

def exists_k(ineqs, kmin=4, mod=1, res=0):
    """Is there an integer k >= kmin, k = res (mod `mod`), with A k + B >= 0
    for every (A, B) in `ineqs`? Exact integer reasoning, no sampling."""
    lo, hi = kmin, None
    for A, B in ineqs:
        if A == 0:
            if B < 0:
                return False
        elif A > 0:
            lo = max(lo, -((B) // A))  # ceil(-B / A)
        else:
            bound = B // (-A)          # floor(B / -A)
            hi = bound if hi is None else min(hi, bound)
    first = lo + ((res - lo) % mod)
    return hi is None or first <= hi


def residue_tables(core, p, q, anchor):
    b = core_order(core)
    s, c0, hv = solve_core_potential(core, p, q)

    def tag(u):
        """(k-coefficient, constant, H_v) of C and H_v on T_0 tags."""
        if u < b:
            return 0, 0, hv[u]
        if u == b:      # a_0, C = 2
            return 0, 2, 0
        return 4, 0, 0  # b_{k-1}, C = 4k

    tags = range(b + 2)
    paired = 0
    for w in tags:
        h = hv[anchor] + tag(w)[2]
        paired += sum((h - c0 * m) % s == 0 for m in range(-3, 4))
    hits, valid = 0, []
    for trip in combinations_with_replacement(tags, 3):
        kc0 = sum(tag(u)[0] for u in trip)
        cc0 = sum(tag(u)[1] for u in trip)
        h = hv[anchor] + sum(tag(u)[2] for u in trip)
        for m in range(-3, 4):
            if (h - c0 * m) % s:
                continue
            hits += 1
            kc = kc0 - 4 * m
            cc = cc0 + (h - c0 * m) // s
            # need 10 <= kc k + cc <= 16 k - 2 for some k >= 4
            if exists_k([(kc, cc - 10), (16 - kc, -2 - cc)]):
                valid.append((trip, m, kc, cc))
    nb1 = []
    for pair in combinations(tags, 2):
        k1, c1, h1 = tag(pair[0])
        k2, c2, h2 = tag(pair[1])
        for m in range(-3, 4):
            if (h1 + h2 - c0 * m) % s:
                continue
            kb = 8 + 4 * m - k1 - k2
            cb = 6 - c1 - c2 - (h1 + h2 - c0 * m) // s
            ok = False
            for r in range(4):
                if (kb * r + cb) % 4 != 2:
                    continue
                if exists_k([(kb, cb - 6), (8 - kb, -2 - cb)], mod=4, res=r):
                    ok = True
            if ok:
                nb1.append((pair, m, kb, cb))
    nb0 = []
    for quad in combinations(tags, 4):
        ks = sum(tag(u)[0] for u in quad)
        cs = sum(tag(u)[1] for u in quad)
        hs = sum(tag(u)[2] for u in quad)
        for m in range(-3, 4):
            if (hs - c0 * m) % s:
                continue
            dk = ks - 8 - 4 * m
            dc = cs - 6 + (hs - c0 * m) // s
            if exists_k([(dk, dc), (-dk, -dc)]):
                nb0.append((quad, m))
    return {
        'b': b, 's': s, 'c0': c0, 'hv': hv, 'paired': paired, 'hits': hits,
        'valid': valid, 'nb1': nb1, 'nb0': nb0,
    }


# ---------------------------------------------------------------------------
# 6. Census of connected simple cubic graphs with n < 12
# ---------------------------------------------------------------------------

def enum_cubic_bfs(n):
    """S_3-broken BFS enumeration matching `SmallCubic.enumCubic`."""
    patterns = [[], [(1, 2)], [(1, 2), (2, 3)], [(1, 2), (1, 3), (2, 3)]]
    leaves = []
    for pat in patterns:
        adj = [0] * n
        deg = [0] * n
        for u, v in [(0, 1), (0, 2), (0, 3)] + pat:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            deg[u] += 1
            deg[v] += 1

        def dfs(v, nxt):
            if v == n:
                if nxt == n and all(d == 3 for d in deg):
                    leaves.append(tuple(adj))
                return
            if nxt <= v:
                return
            need = 3 - deg[v]
            if need == 0:
                dfs(v + 1, nxt)
                return
            lo = 4 if v < 4 else v + 1
            old = [u for u in range(lo, nxt) if deg[u] < 3]
            for k_new in range(min(need, n - nxt) + 1):
                k_old = need - k_new
                if k_old > len(old):
                    continue
                new = list(range(nxt, nxt + k_new))
                for chosen in combinations(old, k_old):
                    nb = list(chosen) + new
                    for u in nb:
                        adj[v] |= 1 << u
                        adj[u] |= 1 << v
                        deg[v] += 1
                        deg[u] += 1
                    dfs(v + 1, nxt + k_new)
                    for u in nb:
                        adj[v] ^= 1 << u
                        adj[u] ^= 1 << v
                        deg[v] -= 1
                        deg[u] -= 1

        dfs(1, 4)
    return leaves


def vertex_invariants(n, a):
    out = []
    for v in range(n):
        nb = [u for u in range(n) if (a[v] >> u) & 1]
        tri = sum(1 for i, j in combinations(nb, 2) if (a[i] >> j) & 1)
        two = (a[nb[0]] | a[nb[1]] | a[nb[2]]) & ~(a[v] | (1 << v))
        out.append((tri, two.bit_count()))
    return out


def isomorphic(n, a1, a2):
    i1, i2 = vertex_invariants(n, a1), vertex_invariants(n, a2)
    if sorted(i1) != sorted(i2):
        return False
    order, seen = [0], {0}
    for v in order:
        for u in range(n):
            if (a1[v] >> u) & 1 and u not in seen:
                seen.add(u)
                order.append(u)
    mapping = {}

    def extend(idx):
        if idx == n:
            return True
        v = order[idx]
        for u in range(n):
            if u in mapping.values() or i2[u] != i1[v]:
                continue
            if all(((a1[v] >> w) & 1) == ((a2[u] >> mapping[w]) & 1)
                   for w in order[:idx]):
                mapping[v] = u
                if extend(idx + 1):
                    return True
                del mapping[v]
        return False

    return extend(0)


def girth(n, a):
    best = n + 1
    for r in range(n):
        dist = {r: 0}
        parent = {r: -1}
        queue = [r]
        for v in queue:
            for u in range(n):
                if not (a[v] >> u) & 1:
                    continue
                if u not in dist:
                    dist[u] = dist[v] + 1
                    parent[u] = v
                    queue.append(u)
                elif parent[v] != u:
                    best = min(best, dist[u] + dist[v] + 1)
    return best


def bipartite(n, a):
    side = {0: 0}
    queue = [0]
    for v in queue:
        for u in range(n):
            if (a[v] >> u) & 1:
                if u not in side:
                    side[u] = 1 - side[v]
                    queue.append(u)
                elif side[u] == side[v]:
                    return False
    return True


def census():
    rows = {}
    named = {}
    for n in (4, 6, 8, 10):
        leaves = enum_cubic_bfs(n)
        reps = []
        for g in leaves:
            if not any(isomorphic(n, g, r) for r in reps):
                reps.append(g)
        pairs = []
        for r in reps:
            nbrs = [[u for u in range(n) if (r[v] >> u) & 1]
                    for v in range(n)]
            assert is_connected(nbrs)
            gp = exact_gon_mfgon(nbrs)
            pairs.append(gp)
            gi, bi = girth(n, r), bipartite(n, r)
            tag = {(4, False): 'K4', (6, True): 'K33', (6, False): 'prism',
                   (8, True): 'cube'}.get((n, bi))
            if n == 10 and gi == 5:
                tag = 'petersen'
            if tag is not None:
                assert tag not in named  # each named graph is unique
                named[tag] = gp
        rows[n] = {
            'leaves': len(leaves), 'classes': len(reps),
            'g3': pairs.count((3, 3)), 'g4': pairs.count((4, 4)),
            'gaps': sum(1 for g, m in pairs if g < m),
            'max_gon': max(g for g, _ in pairs),
        }
    return rows, named


# ---------------------------------------------------------------------------
# 6b. Loopless cubic multigraphs (n <= 10) and the loop of loops L_5
# ---------------------------------------------------------------------------

def enum_cubic_multi(n):
    """BFS-canonical enumeration of connected loopless cubic multigraphs.

    Vertex v, processed in order, only adds edges to open vertices already
    discovered (labels in (v, nxt)) and to new vertices nxt, nxt+1, ...; every
    connected loopless cubic multigraph has such a labelling (BFS order).
    """
    leaves = []
    mult = [[0] * n for _ in range(n)]
    deg = [0] * n

    def add(v, u, m):
        mult[v][u] += m
        mult[u][v] += m
        deg[v] += m
        deg[u] += m

    def dfs(v, nxt):
        if v == n:
            if nxt == n and all(d == 3 for d in deg):
                leaves.append(tuple(tuple(r) for r in mult))
            return
        if nxt <= v:
            return
        old = [u for u in range(v + 1, nxt) if deg[u] < 3]

        def place_old(i, rem):
            if i == len(old):
                place_new(rem, nxt)
                return
            u = old[i]
            for m in range(min(rem, 3 - deg[u]) + 1):
                add(v, u, m)
                place_old(i + 1, rem - m)
                add(v, u, -m)

        def place_new(rem, w):
            if rem == 0:
                dfs(v + 1, w)
                return
            for m in range(1, rem + 1):
                if w >= n:
                    return
                add(v, w, m)
                place_new(rem - m, w + 1)
                add(v, w, -m)

        place_old(0, 3 - deg[v])

    dfs(0, 1)
    return leaves


def multi_signature(n, M):
    rows = [tuple(sorted(M[v])) for v in range(n)]
    return [(rows[v], tuple(sorted(rows[u] for u in range(n) if M[v][u])))
            for v in range(n)]


def multi_isomorphic(n, A, B, sa, sb):
    order, seen = [0], {0}
    for v in order:
        for u in range(n):
            if A[v][u] and u not in seen:
                seen.add(u)
                order.append(u)
    mapping, used = {}, set()

    def extend(i):
        if i == n:
            return True
        v = order[i]
        for u in range(n):
            if u in used or sa[v] != sb[u]:
                continue
            if all(A[v][w] == B[u][mapping[w]] for w in order[:i]):
                mapping[v] = u
                used.add(u)
                if extend(i + 1):
                    return True
                del mapping[v]
                used.discard(u)
        return False

    return extend(0)


def multigraph_census(orders):
    """Iso classes, simple classes and (gon, mfgon) pairs per order."""
    out = {}
    for n in orders:
        buckets = {}
        reps = []
        for M in enum_cubic_multi(n):
            sig = multi_signature(n, M)
            key = tuple(sorted(sig))
            bucket = buckets.setdefault(key, [])
            if not any(multi_isomorphic(n, M, R, sig, rs) for R, rs in bucket):
                bucket.append((M, sig))
                reps.append(M)
        pairs = []
        simple = 0
        for M in reps:
            nbrs = [[u for u in range(n) for _ in range(M[v][u])]
                    for v in range(n)]
            pairs.append(exact_gon_mfgon(nbrs))
            simple += all(x <= 1 for row in M for x in row)
        out[n] = {'classes': len(reps), 'simple': simple,
                  'gaps': sum(1 for g, m in pairs if g < m),
                  'max_gon': max(g for g, _ in pairs)}
    return out


def loop_of_loops():
    """L_5: four double edges {0,1}, {2,3}, {4,5}, {6,7} joined in a cycle by
    the single edges 1-2, 3-4, 5-6, 7-0 (Dean-Everett-Morrison, Example 5.1)."""
    n = 2 * 4
    edges = []
    for i in range(0, n, 2):
        edges += [(i, i + 1), (i, i + 1), (i + 1, (i + 2) % n)]
    return n, edges, adjacency(n, edges)


def loop_of_loops_facts():
    n, edges, nbrs = loop_of_loops()
    assert all(len(a) == 3 for a in nbrs) and is_connected(nbrs)
    gon, mfgon = exact_gon_mfgon(nbrs)
    D = divisor(n, (1, 2, 2, 2))   # one chip and three chips on edge 1-2
    target = q_reduced(nbrs, D, 0)
    members = [divisor(n, c) for c in combinations_with_replacement(range(n), 4)
               if q_reduced(nbrs, divisor(n, c), 0) == target]
    return {
        'n': n, 'edges': len(edges), 'genus': len(edges) - n + 1,
        'gon': gon, 'mfgon': mfgon, 'pos_rank': has_pos_rank(nbrs, D),
        'members': len(members),
        'mf_members': sum(1 for m in members if max(m) <= 1),
    }


# ---------------------------------------------------------------------------
# 7. Jacobian orders
# ---------------------------------------------------------------------------

def bareiss_det(mat):
    A = [list(r) for r in mat]
    m = len(A)
    sign, prev = 1, 1
    for k in range(m - 1):
        piv = next((r for r in range(k, m) if A[r][k] != 0), None)
        if piv is None:
            return 0
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                num = A[i][j] * A[k][k] - A[i][k] * A[k][j]
                assert num % prev == 0
                A[i][j] = num // prev
        prev = A[k][k]
    return sign * A[m - 1][m - 1]


def jacobian_order(nbrs):
    m = len(nbrs) - 1
    L = [[0] * m for _ in range(m)]
    for u in range(m):
        L[u][u] = len(nbrs[u])
        for v in nbrs[u]:
            if v < m:
                L[u][v] -= 1
    return bareiss_det(L)


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    e = Emitter()

    # --- 1. Graph construction -------------------------------------------
    graphs = {}
    for name in ('W', 'X'):
        for t in range(T_EXHAUSTIVE + 1):
            n, edges, nbrs, b, p, q, k = family_graph(name, t)
            e.check(f'{name}{t}_simple', is_simple(n, edges))
            e.check(f'{name}{t}_cubic', all(len(a) == 3 for a in nbrs))
            e.check(f'{name}{t}_connected', is_connected(nbrs))
            e.check(f'{name}{t}_handshake', 3 * n == 2 * len(edges))
            graphs[(name, t)] = (n, edges, nbrs)
    bW, bX = core_order(CORE_W), core_order(CORE_X)
    pW_lo, pW_hi = core_ports(CORE_W)
    pX, qX = core_ports(CORE_X)
    e.emit('core_w_order', bW, note='Order b of core H_W')
    e.emit('core_x_order', bX, note='Order b of core H_X')
    e.emit('core_w_edges', len(CORE_W), note='Edges of core H_W')
    e.emit('core_x_edges', len(CORE_X), note='Edges of core H_X')
    e.emit('port_x_q', qX, note='Port q of H_X (degree-2 vertex)')
    nW0, eW0 = graphs[('W', 0)][0], len(graphs[('W', 0)][1])
    nX0, eX0 = graphs[('X', 0)][0], len(graphs[('X', 0)][1])
    e.emit('w0_order', nW0, note='Order of W_0 (= min order with a gap)')
    e.emit('w0_edges', eW0, note='Edges of W_0')
    e.emit('x0_order', nX0, note='Order of X_0')
    e.emit('x0_edges', eX0, note='Edges of X_0')
    e.check('w_family_order', all(graphs[('W', t)][0] == nW0 + 4 * t
                                  for t in range(T_EXHAUSTIVE + 1)))
    e.check('x_family_order', all(graphs[('X', t)][0] == nX0 + 4 * t
                                  for t in range(T_EXHAUSTIVE + 1)))
    e.check('twins_x', {u for u, v in CORE_X if v == 3} == set()
            and sorted(v for u, v in CORE_X if u == 3)
            == sorted(v for u, v in CORE_X if u == 4))
    e.check('box_witness_check', box_witness_check())

    # --- 2. Exhaustive Dhar on the base graphs ---------------------------
    profiles = {}
    for key, (n, edges, nbrs) in sorted(graphs.items()):
        prof = exhaustive_profile(nbrs)
        profiles[key] = prof
        name, t = key
        e.check(f'{name}{t}_gon_ge_4', prof['pos3'] == 0)
        e.check(f'{name}{t}_mfgon_ge_5', prof['pos_mf4'] == 0)
        e.check(f'{name}{t}_unique_class4', prof['classes4'] == 1)
    pw0 = profiles[('W', 0)]
    e.emit('w0_eff3', pw0['eff3'],
           note='Effective degree-3 divisors on W_0 (all multisets)')
    e.emit('w0_mf4', pw0['mf4'], note='0/1 degree-4 divisors on W_0')
    e.emit('w0_pos4_at0', pw0['pos4_at0'],
           note='Positive-rank effective degree-4 divisors on W_0 with D(0)>=1',
           auxiliary=True)
    base_graphs = len(profiles)
    e.emit('exhaustive_graphs', base_graphs,
           note='Graphs W_0..W_5 and X_0..X_5 checked exhaustively')
    tot_eff3 = sum(p_['eff3'] for p_ in profiles.values())
    tot_mf4 = sum(p_['mf4'] for p_ in profiles.values())
    tot_uniq = sum(p_['eff4_at0'] for p_ in profiles.values())
    tot_overlap = sum(p_['eff4_at0_mf'] for p_ in profiles.values())
    tot_distinct = sum(p_['distinct'] for p_ in profiles.values())
    e.emit('lb_eff3_total', tot_eff3,
           note='Effective degree-3 divisors tested (gon >= 4 search)')
    e.emit('lb_mf4_total', tot_mf4,
           note='0/1 degree-4 divisors tested (mfgon >= 5 search)')
    e.emit('exhaustive_divisors', tot_eff3 + tot_mf4,
           note='Rank tests in the two lower-bound searches')
    e.emit('uniq_tests', tot_uniq,
           note='Effective degree-4 divisors with a chip on 0 (uniqueness)')
    e.emit('uniq_overlap', tot_overlap,
           note='Uniqueness inputs that are 0/1, repeated from the mf4 loop')
    e.emit('rank_tests_total', tot_eff3 + tot_mf4 + tot_uniq,
           note='Rank tests in all three loops')
    e.emit('rank_inputs_distinct', tot_distinct,
           note='Distinct graph/divisor inputs across the three loops')
    e.check('rank_inputs_distinct_count',
            tot_distinct == tot_eff3 + tot_mf4 + tot_uniq - tot_overlap)
    e.emit('w_t_max', T_EXHAUSTIVE, note='Largest t replayed exhaustively')
    e.emit('w_last_order', graphs[('W', T_EXHAUSTIVE)][0],
           note='Order of the last W_t replayed exhaustively',
           auxiliary=True)
    e.emit('x_last_order', graphs[('X', T_EXHAUSTIVE)][0],
           note='Order of the last X_t replayed exhaustively',
           auxiliary=True)
    e.emit('exhaustive_max_order', max(g[0] for g in graphs.values()),
           note='Largest order among exhaustively replayed graphs')

    # Positive-rank 0/1 degree-5 divisors: every plotted point of Figure 2B
    # (t = 0..T_FIGURE); the prose quotes t <= T_TABLE with totals, and the
    # figure script reads all points from numbers.json.
    mf5 = {}
    for name in ('W', 'X'):
        for t in range(T_FIGURE + 1):
            nbrs = (graphs[(name, t)][2] if (name, t) in graphs
                    else family_graph(name, t)[2])
            mf5[(name, t)] = count_mf_winners(nbrs, 5)
    for (name, t), (win, total) in sorted(mf5.items()):
        e.emit(f'{name.lower()}{t}_mf5_win', win,
               note=f'Positive-rank 0/1 degree-5 divisors on {name}_{t} '
                    '(Figure 2B point)', auxiliary=(t > T_TABLE))
        if t <= T_TABLE:
            e.emit(f'{name.lower()}{t}_mf5_tot', total,
                   note=f'All 0/1 degree-5 divisors on {name}_{t}')
    e.emit('fig_t_max', T_FIGURE, note='Largest t plotted in Figure 2B')

    # --- 3. Fold classes ---------------------------------------------------
    fold = {}
    for name in ('W', 'X'):
        for t in range(K_REPLAY):
            fold[(name, t)] = chain_fold_class(name, t)
            e.check(f'{name}{t}_fold_size',
                    fold[(name, t)]['members']
                    == (2 * t + 6 if name == 'W' else 2 * t + 8))
    for key in graphs:
        fc = fold[key]
        e.check(f'{key[0]}{key[1]}_fold_dhar',
                has_pos_rank(fc['nbrs'], fc['fold_rep'])
                and has_pos_rank(fc['nbrs'], fc['mf_witness']))
    e.emit('fold_replay_t', K_REPLAY - 1,
           note='Largest t with every fold move replayed (t = 0..8)')
    e.emit('w0_fold_size', fold[('W', 0)]['members'],
           note='Listed fold-class members on W_0')
    e.emit('x0_fold_size', fold[('X', 0)]['members'],
           note='Listed fold-class members on X_0')
    e.emit('fold_moves_total', sum(f['moves'] for f in fold.values()),
           note='Explicit subset firings replayed for t = 0..8')
    w0_mf = fold[('W', 0)]['mf_support']
    e.emit('w0_mf_last', w0_mf[-1], note='Largest vertex of W_0 mf5 witness',
           auxiliary=True)
    e.check('w0_mf_support', w0_mf[:4] == [2, 3, 5, 8])
    x1_mf = fold[('X', 1)]['mf_support']
    e.emit('x_mf_chain_vertex', x1_mf[-1],
           note='Chain vertex a_0 in the X_t mf5 witness for t >= 1',
           auxiliary=True)
    e.check('x_mf_support', fold[('X', 0)]['mf_support'] == [0, 6, 7, 12, qX]
            and x1_mf == [0, 6, 7, 12, bX])

    # --- 4. Harmonic characters ------------------------------------------
    sW, c0W, hvW = solve_core_potential(CORE_W, pW_hi, pW_lo)
    sX, c0X, hvX = solve_core_potential(CORE_X, pX, qX)
    e.check('specW_axioms', spec_axioms(sW, c0W, hvW, pW_hi, pW_lo))
    e.check('specX_axioms', spec_axioms(sX, c0X, hvX, pX, qX))
    lapW = core_laplacian(CORE_W, hvW)
    lapX = core_laplacian(CORE_X, hvX)
    e.check('core_potential_scale_W', all(
        lapW[v] == 2 * sW * ((v == pW_hi) - (v == pW_lo)) for v in range(bW)))
    e.check('core_potential_scale_X', all(
        lapX[v] == 2 * sX * ((v == pX) - (v == qX)) for v in range(bX)))
    e.emit('lapW_p', lapW[pW_hi], note='(L_H H_v)(p) = 2s on H_W')
    e.emit('lapX_p', lapX[pX], note='(L_H H_v)(p) = 2s on H_X')
    e.emit('sW', sW, note='Scale s of specW')
    e.emit('c0W', c0W, note='Offset c_0 of specW')
    e.emit('fourSW', 4 * sW, note='Slope 4s of N_W(k)')
    e.emit('sX', sX, note='Scale s of specX')
    e.emit('c0X', c0X, note='Offset c_0 of specX')
    e.emit('fourSX', 4 * sX, note='Slope 4s of N_X(k)')
    for v, h in enumerate(hvW):
        e.emit(f'hvW{v}', -h, note=f'-H_v^(W)({v})', auxiliary=(v == pW_hi))
    for v, h in enumerate(hvX):
        e.emit(f'hvX{v}', -h, note=f'-H_v^(X)({v})', auxiliary=(v == pX))
    e.emit('c0W_mod_s', c0W % sW, note='c_0 mod s for W')
    e.emit('c0X_mod_s', c0X % sX, note='c_0 mod s for X')
    e.check('gcd_W', math.gcd(c0W % sW, sW) == 1)
    e.check('gcd_X', math.gcd(c0X % sX, sX) == 1)
    e.emit('winW_t0', c0W + 2 * sW, note='Width c_0 + 2s on T_0 (W)')
    e.emit('winW_h', 2 * c0W + 2 * sW, note='Width 2c_0 + 2s (W)')
    e.emit('winX_t0', c0X + 2 * sX, note='Width c_0 + 2s on T_0 (X)')
    e.emit('winX_h', 2 * c0X + 2 * sX, note='Width 2c_0 + 2s (X)')
    kmin = 4
    e.emit('bound3W', 8 * sW + 2 * c0W + 2 * sW, note='8s + (2c_0 + 2s), W')
    e.emit('NW4', 4 * sW * kmin + c0W, note='N_W(4)')
    e.emit('bound3X', 8 * sX + 2 * c0X + 2 * sX, note='8s + (2c_0 + 2s), X')
    e.emit('NX4', 4 * sX * kmin + c0X, note='N_X(4)')
    e.check('three_step_k4', 10 * sW + 2 * c0W < 4 * sW * kmin + c0W
            and 10 * sX + 2 * c0X < 4 * sX * kmin + c0X)
    # Chain characters for k = 1..K_REPLAY diamonds in both families
    # (W_t has k = t + 1 diamonds, X_t has k = t).
    harmonic_ok = True
    parity_ok = True
    replayed = {'W': [], 'X': []}
    for k in range(1, K_REPLAY + 1):
        harmonic_ok &= characters('W', k - 1, sW, c0W, hvW)[0]
        harmonic_ok &= characters('X', k, sX, c0X, hvX)[0]
        replayed['W'].append(k)
        replayed['X'].append(k)
        if k >= kmin:
            parity_ok &= parity_lift_check('W', k - 1, sW, c0W, hvW)
            parity_ok &= parity_lift_check('X', k, sX, c0X, hvX)
    e.check('characters_harmonic', harmonic_ok)
    e.check('parity_lift_families', parity_ok)
    e.check('char_replay_common_range',
            replayed['W'] == replayed['X'] == list(range(1, K_REPLAY + 1)))
    e.emit('char_replay_k', K_REPLAY,
           note='Characters replayed for k = 1..9 in both families')
    x0_hv_ok, x0_ha_ok = seed_x0_characters(sX, c0X, hvX)
    e.check('x0_seed_hv_harmonic_mod_c0', x0_hv_ok)
    e.check('x0_seed_twin_harmonic_mod_3', x0_ha_ok)

    # --- 5. Residue tables -------------------------------------------------
    resW = residue_tables(CORE_W, pW_hi, pW_lo, ANCHOR_W)
    resX = residue_tables(CORE_X, pX, qX, ANCHOR_X)
    e.check('paired_zero', resW['paired'] == 0 and resX['paired'] == 0)
    valid = resW['valid'] + resX['valid']
    e.check('step4b_valid_form', all((r[1], r[2], r[3]) == (-2, 8, 6)
                                     for r in valid))
    e.check('step4b_w_shape', [r[0] for r in resW['valid']]
            == [(ANCHOR_W, ANCHOR_W, 6)])
    e.emit('s4b_hits_W', resW['hits'], note='Step 4(b) congruence hits, W')
    e.emit('s4b_hits_X', resX['hits'], note='Step 4(b) congruence hits, X')
    e.emit('s4b_valid_W', len(resW['valid']), note='Step 4(b) survivors, W')
    e.emit('s4b_valid_X', len(resX['valid']), note='Step 4(b) survivors, X')
    e.emit('t0_tags_W', resW['b'] + 2, note='|T_0| tags b + 2, W',
           auxiliary=True)
    e.emit('t0_tags_X', resX['b'] + 2, note='|T_0| tags b + 2, X',
           auxiliary=True)
    e.emit('s4b_triples_W', math.comb(resW['b'] + 4, 3),
           note='Unordered triples with repetition in T_0, W')
    e.emit('s4b_triples_X', math.comb(resX['b'] + 4, 3),
           note='Unordered triples with repetition in T_0, X')
    e.check('nb1_W', {(r[0], r[1]) for r in resW['nb1']}
            == {((pW_lo, resW['b']), -1), ((pW_hi, resW['b'] + 1), 0)})
    e.check('nb1_X', {(r[0], r[1]) for r in resX['nb1']}
            == {((pX, resX['b'] + 1), 0), ((qX, resX['b']), -1)} or
            {(tuple(sorted(r[0])), r[1]) for r in resX['nb1']}
            == {((qX, resX['b']), -1), ((pX, resX['b'] + 1), 0)})
    e.emit('s5_nb1_W', len(resW['nb1']), note='Step 5 boundary pairs, W')
    e.emit('s5_nb1_X', len(resX['nb1']), note='Step 5 boundary pairs, X')
    e.emit('s5_nb0_W', len(resW['nb0']), note='Step 5 core 4-sets, W')
    e.emit('s5_nb0_X', len(resX['nb0']), note='Step 5 core 4-sets, X')
    quads = sorted(r[0] for r in resX['nb0'])
    e.check('nb0_X_sets', all(set(qd) <= set(range(bX)) and 1 in qd and 5 in qd
                              and len({3, 4} & set(qd)) == 1
                              and len({8, 9} & set(qd)) == 1 for qd in quads))
    e.check('nb0_X_twin', all((qd.count(3) + 2 * qd.count(4)) % 3 != 0
                              for qd in quads))

    # --- 6. Census n < 12 --------------------------------------------------
    rows, named = census()
    e.emit_table('census_rows', '\n'.join(
        f'{n} & {r["leaves"]} & {r["classes"]} & {r["g3"]} & {r["g4"]} & '
        f'{r["gaps"]} \\\\' for n, r in sorted(rows.items())))
    tot = {key: sum(r[key] for r in rows.values())
           for key in ('leaves', 'classes', 'g3', 'g4', 'gaps')}
    e.emit_table('census_total',
                 f'Total & {tot["leaves"]} & {tot["classes"]} & {tot["g3"]} & '
                 f'{tot["g4"]} & {tot["gaps"]} \\\\')
    e.emit('census_classes', tot['classes'],
           note='Connected simple cubic graphs with n < 12')
    e.emit('census_leaves', tot['leaves'], note='Total BFS leaves, n < 12',
           auxiliary=True)
    e.emit('census_gaps', tot['gaps'], note='Gaps among them', auxiliary=True)
    e.emit('census_g3', tot['g3'], note='Graphs with (gon, mfgon) = (3, 3)',
           auxiliary=True)
    e.emit('census_g4', tot['g4'], note='Graphs with (gon, mfgon) = (4, 4)',
           auxiliary=True)
    for n, r in rows.items():
        e.emit(f'leaves_n{n}', r['leaves'], note=f'BFS leaves for n = {n}')
        e.emit(f'classes_n{n}', r['classes'], note=f'Iso classes for n = {n}')
    e.check('census_no_gap', tot['gaps'] == 0
            and all(r['max_gon'] <= 4 for r in rows.values()))
    for gname, (gg, mm) in sorted(named.items()):
        e.check(f'named_{gname}', gg == mm)
        e.emit(f'gon_{gname}', gg, note=f'gon = mfgon of {gname}')

    # --- 6b. Multigraphs and L_5 --------------------------------------------
    multi = multigraph_census((2, 4, 6, 8, 10))
    e.check('multi_simple_match',
            all(multi[n]['simple'] == rows[n]['classes'] for n in rows))
    e.check('multi_no_gap', all(r['gaps'] == 0 for r in multi.values()))
    for n, r in sorted(multi.items()):
        e.emit(f'multi_classes_n{n}', r['classes'],
               note=f'Connected loopless cubic multigraphs, n = {n}')
    e.emit('multi_classes', sum(r['classes'] for r in multi.values()),
           note='Connected loopless cubic multigraphs with n <= 10')
    e.emit('multi_nonsimple',
           sum(r['classes'] - r['simple'] for r in multi.values()),
           note='Non-simple ones among them')
    e.emit('multi_max_gon', max(r['max_gon'] for r in multi.values()),
           note='Largest gonality among them')
    l5 = loop_of_loops_facts()
    e.check('l5_facts', l5['pos_rank'] and l5['gon'] == l5['mfgon']
            and l5['mf_members'] == 0)
    e.emit('l5_order', l5['n'], note='Vertices of L_5')
    e.emit('l5_edges', l5['edges'], note='Edges of L_5 (with multiplicity)')
    e.emit('l5_genus', l5['genus'], note='Genus |E| - |V| + 1 of L_5')
    e.emit('l5_gon', l5['gon'], note='gon(L_5) = mfgon(L_5)')
    e.emit('l5_members', l5['members'],
           note='Effective members of the class of (1) + 3(2) on L_5')

    # --- 6c. Moebius ladders (cubic circulants) ------------------------------
    moebius = {m: exact_gon_mfgon(moebius_ladder(m))
               for m in range(4, 2 * (T_EXHAUSTIVE + 7) + 1, 2)}
    e.check('moebius_values', all(v == ((3, 3) if m <= 6 else (4, 4))
                                  for m, v in moebius.items()))
    e.emit('moebius_max_n', max(moebius), note='Largest Moebius ladder order')

    # --- 7. Jacobians --------------------------------------------------------
    jac_rows = []
    closed = True
    for name, s_, c0_, base, shift in (('W', sW, c0W, 4, 1),
                                       ('X', sX, c0X, 9, 0)):
        for t in range(T_TABLE + 1):
            n, edges, nbrs = graphs[(name, t)]
            jac = jacobian_order(nbrs)
            closed &= jac == base * 8 ** t * (4 * s_ * (t + shift) + c0_)
            jac_rows.append(f'${name}_{{{t}}}$ & {n} & {len(edges)} & '
                            f'{fold[(name, t)]["members"]} & '
                            f'{e_int(jac)} \\\\')
        if name == 'W':
            jac_rows.append('\\midrule')
    for name, s_, c0_, base, shift in (('W', sW, c0W, 4, 1),
                                       ('X', sX, c0X, 9, 0)):
        for t in range(K_REPLAY):
            n, _, nbrs, *_ = family_graph(name, t)
            closed &= jacobian_order(nbrs) == base * 8 ** t * (
                4 * s_ * (t + shift) + c0_)
    e.check('jacobian_closed_forms', closed)
    e.emit('jac_replay_t', K_REPLAY - 1,
           note='Closed forms checked for t = 0..8')
    e.emit_table('chain_rows', '\n'.join(jac_rows))
    e.emit('jac_w0', jacobian_order(graphs[('W', 0)][2]),
           note='|Jac(W_0)| = number of spanning trees',
           auxiliary=True)
    # --- 8. Lean share (declared input trust-boundary.json) ----------------
    tb = json.loads(Path('trust-boundary.json').read_text(encoding='utf-8'))
    main_claims = [c for c in tb['claims'] if c.get('in_main')]
    abs_claims = [c for c in tb['claims'] if c.get('in_abstract')]
    lean_tiers = ('lean_kernel',)
    e.emit_ratio('lean_main', sum(c['tier'] in lean_tiers for c in main_claims),
                 len(main_claims), note='Main results proved in Lean')
    e.emit_ratio('lean_abstract',
                 sum(c['tier'] in lean_tiers for c in abs_claims),
                 len(abs_claims), note='Abstract claims proved in Lean',
                 auxiliary=True)
    e.emit('main_count', len(main_claims), note='Number of main results')
    e.save()


def e_int(n):
    """LaTeX thousands grouping for table cells."""
    digits = str(n)
    groups = []
    while digits:
        groups.append(digits[-3:])
        digits = digits[:-3]
    return '{,}'.join(reversed(groups))


if __name__ == '__main__':
    main()
