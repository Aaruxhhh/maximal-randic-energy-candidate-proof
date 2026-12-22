"""Exhaustive square-free Sturm sequence AND 2x2-block Fraction congruence verification
across ALL 461 nodes and ALL 10,632 endpoint queries of cases.csv.
This checks spectral brackets only. Use audit.py for tree coverage and thresholds.
"""
import csv
import time
from ast import literal_eval
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError('Assertions required. Run without -O or -OO.')

T = 1 << 28
CSV_PATH = (Path(__file__).resolve().parent.parent / "certificates" / "cases.csv")

def build_rational_pair(E, B):
    s = len(B)
    deg = [sum(i in e for e in E) for i in range(s)]
    L = 3 * s + sum(u for _, _, u in B)
    l = [deg[i] + u + a for i, (a, b, u) in enumerate(B)]
    H0 = [Fraction(0)] * L
    W = [[Fraction(0)] * L for _ in range(L)]
    for i in range(s):
        H0[i] = Fraction(l[i])
    for i, j in E:
        W[i][j] = W[j][i] = Fraction(1)
    leaf = 3 * s
    for i, (a, b, u) in enumerate(B):
        f = Fraction(1) if b is None else Fraction(b, deg[i] + u + b)
        w = Fraction(l[i]) * f if f > 0 else Fraction(1)
        H0[s + i] = 2 * w
        H0[2 * s + i] = w
        W[i][s + i] = W[s + i][i] = Fraction(l[i]) * f
        W[s + i][2 * s + i] = W[2 * s + i][s + i] = w
        if u == 1:
            H0[leaf] = Fraction(1)
            W[i][leaf] = W[leaf][i] = Fraction(1)
            leaf += 1
    return H0, W

def int_prim(p):
    """Strip leading zeros and divide integer polynomial by positive gcd of coefficients."""
    i = 0
    n = len(p)
    while i < n and p[i] == 0:
        i += 1
    if i == n:
        return []
    p = p[i:]
    g = 0
    for c in p:
        g = gcd(g, abs(c))
        if g == 1:
            return p
    return [c // g for c in p] if g > 1 else p

def int_pseudo_rem(a, b):
    """Pseudo-remainder of integer polynomials a, b (b nonempty, lc(b) != 0).
    Uses positive multiplier lc(b)^(2*k) when needed so sign of remainder matches true remainder!
    Actually returns r with c * a = q * b + r where c > 0 STRICTLY!
    """
    a = int_prim(a)
    b = int_prim(b)
    db = len(b) - 1
    lb = b[0]
    lb_pos = lb > 0
    while len(a) - 1 >= db:
        da = len(a) - 1
        shift = da - db
        la = a[0]
        g = gcd(abs(la), abs(lb))
        # We want mul_a * a - mul_b * x^shift * b to cancel leading term, with mul_a > 0!
        mul_a = abs(lb) // g
        mul_b = (la // g) if lb_pos else -(la // g)
        # verify: mul_a * la - mul_b * lb == 0!
        new_a = [mul_a * c for c in a]
        for j, cb in enumerate(b):
            new_a[j] -= mul_b * cb
        a = int_prim(new_a[1:])
        if not a:
            return []
    return a

def int_poly_gcd(a, b):
    a = int_prim(a)
    b = int_prim(b)
    while b:
        a, b = b, int_pseudo_rem(a, b)
    if a and a[0] < 0:
        a = [-c for c in a]
    return a

def int_poly_exact_div(a, b):
    """Exact division a / b for integer polynomials (returns integer poly, or scaled by positive int)."""
    # Use Fraction internally since b divides a over Q and we primitive-normalize
    a = int_prim(a)
    b = int_prim(b)
    da, db = len(a) - 1, len(b) - 1
    qa = [Fraction(c) for c in a]
    qb = [Fraction(c) for c in b]
    q = [Fraction(0)] * (da - db + 1)
    for i in range(len(q)):
        coef = qa[i] / qb[0]
        q[i] = coef
        for j in range(len(qb)):
            qa[i + j] -= coef * qb[j]
    assert all(c == 0 for c in qa), "non-exact division in square-free decomposition"
    den = lcm(*(c.denominator for c in q))
    return int_prim([int(c * den) for c in q])

def int_poly_deriv(p):
    d = len(p) - 1
    if d <= 0:
        return []
    return int_prim([p[i] * (d - i) for i in range(d)])

def int_poly_eval(p, x):
    acc = 0
    for c in p:
        acc = acc * x + c
    return acc

def sign_changes(vals):
    prev = 0
    cnt = 0
    for v in vals:
        if v == 0:
            continue
        s = 1 if v > 0 else -1
        if prev != 0 and s != prev:
            cnt += 1
        prev = s
    return cnt

def build_sturm_factors(P_int):
    """Decompose integer polynomial P into square-free factors (each with its own integer Sturm chain).
    Since pseudo-rem multiplies by a STRICTLY positive integer, negated pseudo-rem preserves exact Sturm signs!
    """
    chains = []
    cur = int_prim(P_int)
    if cur and cur[0] < 0:
        cur = [-c for c in cur]
    while len(cur) > 1:
        dcur = int_poly_deriv(cur)
        g = int_poly_gcd(cur, dcur)
        sf = int_poly_exact_div(cur, g)
        if sf[0] < 0:
            sf = [-c for c in sf]
        chain = [sf, int_poly_deriv(sf)]
        while len(chain[-1]) > 1:
            r = int_pseudo_rem(chain[-2], chain[-1])
            if not r:
                break
            chain.append([-c for c in r])
        # Precompute V(+inf) for this chain
        v_inf = sign_changes([f[0] for f in chain])
        chains.append((chain, v_inf))
        cur = g
    return chains

def sturm_count_above(chains, x_int):
    total = 0
    for chain, v_inf in chains:
        v_x = sign_changes([int_poly_eval(f, x_int) for f in chain])
        total += v_x - v_inf
    return total

def charpoly_int_scaled(H0, W):
    """Compute integer polynomial P(X) with exact roots T * lambda_j(Y) via Faddeev-LeVerrier."""
    L = len(H0)
    M = [[W[i][j] / H0[i] for j in range(L)] for i in range(L)]
    Q = lcm(*(M[i][j].denominator for i in range(L) for j in range(L)))
    A = [[int(M[i][j] * Q) for j in range(L)] for i in range(L)]
    # Faddeev-LeVerrier on integer A
    c = [1]
    B = [[0] * L for _ in range(L)]
    for k in range(1, L + 1):
        N = [[(c[k - 1] if i == j else 0) for j in range(L)] for i in range(L)]
        if k > 1:
            for i in range(L):
                ai = A[i]
                ni = N[i]
                for h in range(L):
                    aih = ai[h]
                    if aih:
                        bh = B[h]
                        for j in range(L):
                            ni[j] += aih * bh[j]
        tr = 0
        for i in range(L):
            ai = A[i]
            for h in range(L):
                if ai[h]:
                    tr += ai[h] * N[h][i]
        assert tr % k == 0
        c.append(-tr // k)
        B = N
    # T^L det((Q X / T) I - A) = sum c[j] Q^{L-j} T^j X^{L-j}
    P = [c[j] * (Q ** (L - j)) * (T ** j) for j in range(L + 1)]
    return int_prim(P)

def exact_2x2_fraction_inertia(M):
    """Independent exact integer congruence (scaled by positive denominators/gcds, using 2x2 hyperbolic pivot)."""
    n = len(M)
    A = [row[:] for row in M]
    pos = 0
    while A:
        m = len(A)
        if A[0][0] != 0:
            p = A[0][0]
            if p > 0:
                pos += 1
            ap = abs(p)
            sgn = 1 if p > 0 else -1
            v = A[0][1:]
            nxt = []
            g = 0
            for i in range(1, m):
                vi = v[i - 1]
                row_i = A[i]
                if vi == 0:
                    nr = [ap * row_i[j] for j in range(1, m)]
                else:
                    nr = [ap * row_i[j] - sgn * vi * v[j - 1] for j in range(1, m)]
                for val in nr:
                    if val:
                        g = abs(val) if g == 0 else gcd(g, abs(val))
                nxt.append(nr)
            if g > 1:
                nxt = [[val // g for val in row] for row in nxt]
            A = nxt
        else:
            partner = None
            for j in range(1, m):
                if A[0][j] != 0:
                    partner = j
                    break
            if partner is None:
                A = [row[1:] for row in A[1:]]
                continue
            # Swap partner to index 1
            if partner != 1:
                A[1], A[partner] = A[partner], A[1]
                for row in A:
                    row[1], row[partner] = row[partner], row[1]
            # Top-left 2x2 block is [[0, b], [b, d]], det = -b^2 < 0 => ALWAYS 1 pos, 1 neg!
            pos += 1
            b = A[0][1]
            d = A[1][1]
            b2 = b * b  # strictly > 0!
            # Schur complement of F with respect to [[0, b], [b, d]] * b^2:
            # b^2 * F - U * [[-d, b], [b, 0]] * U^T
            # where U[i] = [A[i][0], A[i][1]]
            nxt = []
            g = 0
            for i in range(2, m):
                u0, u1 = A[i][0], A[i][1]
                w0 = -d * u0 + b * u1
                w1 = b * u0
                nr = [b2 * A[i][j] - (w0 * A[j][0] + w1 * A[j][1]) for j in range(2, m)]
                for val in nr:
                    if val:
                        g = abs(val) if g == 0 else gcd(g, abs(val))
                nxt.append(nr)
            if g > 1:
                nxt = [[val // g for val in row] for row in nxt]
            A = nxt
    return pos

def main():
    t0 = time.time()
    with CSV_PATH.open(encoding="utf-8") as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 461
    total_queries = 0
    total_chains = 0
    max_mult = 0
    for idx, r in enumerate(rows, 1):
        E = literal_eval(r["edges"])
        B = literal_eval(r["intervals"])
        roots = literal_eval(r["root_lower_endpoints"])
        H0, W = build_rational_pair(E, B)
        L = len(H0)
        assert len(roots) == L
        # Integer pencil
        mult = lcm(*(v.denominator for v in H0))
        Hint = [int(v * mult) for v in H0]
        assert all(mult % w.denominator == 0 for row in W for w in row)
        Wint = [[T * int(W[i][j] * mult) for j in range(L)] for i in range(L)]
        # Build square-free Sturm decomposition
        P = charpoly_int_scaled(H0, W)
        chains = build_sturm_factors(P)
        total_chains += len(chains)
        max_mult = max(max_mult, len(chains))
        xs = sorted(set(roots) | {x + 1 for x in roots})
        sturm_counts = {}
        inert_counts = {}
        for x in xs:
            sc = sturm_count_above(chains, x)
            M = [row[:] for row in Wint]
            for i in range(L):
                M[i][i] -= x * Hint[i]
            ic = exact_2x2_fraction_inertia(M)
            assert sc == ic, f"STURM vs 2x2-CONGRUENCE MISMATCH node {r['node']} x={x}: {sc} vs {ic}"
            sturm_counts[x] = sc
            inert_counts[x] = ic
            total_queries += 1
        for j, x in enumerate(roots):
            assert sturm_counts[x] > j >= sturm_counts[x + 1], (r["node"], j, x)
        if idx % 100 == 0 or idx == 461:
            print(f"  progress: {idx}/461 nodes, {total_queries} endpoint queries ({time.time()-t0:.1f}s)", flush=True)
    assert total_queries == 10632
    print(f"DONE: 461/461 nodes, {total_queries}/{total_queries} queries passed BOTH exact square-free Sturm AND 2x2-hyperbolic congruence! (total sq-free factors={total_chains}, max multiplicity depth={max_mult}, elapsed={time.time()-t0:.1f}s)")

if __name__ == "__main__":
    main()
