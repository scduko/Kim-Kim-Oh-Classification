"""Conway–Sloane mass of a positive definite integral Gram matrix, following Hanke's Lean
definitions (QuadFormsKB.Literature.ConwaySloane.Mass: pMassTwo, pMassOdd, stdP, stdMass), and
automorphism counts, for exploring class-number-one sublattices.  Exact rational arithmetic; the
standard mass is only needed for n = 5 here (stdMass 5 d = 1/720)."""
from fractions import Fraction as Fr
import itertools, math

def v_p(x, p):
    x = Fr(x)
    if x == 0: return 10**9
    n, d = x.numerator, x.denominator
    k = 0
    while n % p == 0: n //= p; k += 1
    while d % p == 0: d //= p; k -= 1
    return k

def unit_part(x, p):
    x = Fr(x); k = v_p(x, p)
    return x / Fr(p) ** k

def mod_unit(u, m):
    """u a p-adic unit given as a rational with denominator prime to m; its residue mod m."""
    u = Fr(u)
    return (u.numerator * pow(u.denominator, -1, m)) % m

def jordan_odd(G, p):
    """Diagonalize over Z_p (p odd): list of (exponent, unit)."""
    A = [[Fr(x) for x in row] for row in G]
    n = len(A); out = []
    idx = list(range(n))
    while idx:
        # entry of minimal valuation
        best = None
        for i in idx:
            for j in idx:
                if A[i][j] != 0 and (best is None or v_p(A[i][j], p) < best[0]):
                    best = (v_p(A[i][j], p), i, j)
        if best is None:
            raise ValueError('degenerate')
        e, i, j = best
        if v_p(A[i][i], p) != e:
            # find a diagonal of the same valuation or make one: replace e_i by e_i + e_j
            k = next((k for k in idx if v_p(A[k][k], p) == e), None)
            if k is None:
                # e_i <- e_i + e_j : new diagonal A_ii + 2A_ij + A_jj has valuation e (p odd)
                for r in range(n): A[i][r] += A[j][r]
                for r in range(n): A[r][i] += A[r][j]
            else:
                i = k
        piv = A[i][i]
        out.append((v_p(piv, p), unit_part(piv, p)))
        idx.remove(i)
        for k in idx:
            c = A[k][i] / piv
            for r in range(n): A[k][r] -= c * A[i][r]
            for r in range(n): A[r][k] -= c * A[r][i]
    return out

def is_square_unit_odd(u, p):
    r = mod_unit(u, p)
    return pow(r, (p - 1) // 2, p) == 1

def odd_symbol(G, p):
    """k -> (dim, sign)"""
    diag = jordan_odd(G, p)
    sym = {}
    for e, u in diag:
        d, prod = sym.get(e, (0, Fr(1)))
        sym[e] = (d + 1, prod * u)
    return {k: (d, 1 if is_square_unit_odd(prod, p) else -1) for k, (d, prod) in sym.items()}

def jordan_two(G):
    """Blocks over Z_2: ('sq', e, u mod 8), ('hyp', e), ('ell', e)."""
    A = [[Fr(x) for x in row] for row in G]
    n = len(A); idx = list(range(n)); out = []
    while idx:
        best = None
        for i in idx:
            for j in idx:
                if A[i][j] != 0 and (best is None or v_p(A[i][j], 2) < best[0]):
                    best = (v_p(A[i][j], 2), i, j)
        e, i, j = best
        k = next((k for k in idx if v_p(A[k][k], 2) == e), None)
        if k is not None:
            piv = A[k][k]
            out.append(('sq', e, mod_unit(unit_part(piv, 2), 8)))
            idx.remove(k)
            for m in idx:
                c = A[m][k] / piv
                for r in range(n): A[m][r] -= c * A[k][r]
                for r in range(n): A[r][m] -= c * A[r][k]
        else:
            # 2x2 block on i, j (off-diagonal of minimal valuation e, diagonals of higher valuation)
            a, b, d = A[i][i], A[i][j], A[j][j]
            det = a * d - b * b
            blk = [[a, b], [b, d]]
            idx.remove(i); idx.remove(j)
            inv = [[d / det, -b / det], [-b / det, a / det]]
            for m in idx:
                # project out span(e_i, e_j)
                ci = A[m][i] * inv[0][0] + A[m][j] * inv[1][0]
                cj = A[m][i] * inv[0][1] + A[m][j] * inv[1][1]
                for r in range(n): A[m][r] -= ci * A[i][r] + cj * A[j][r]
                for r in range(n): A[r][m] -= ci * A[r][i] + cj * A[r][j]
            # even unimodular (after scaling by 2^e) binary: hyp iff -det/4^e is a square mod 8 (= 1 mod 8)
            dd = mod_unit(unit_part(-det, 2), 8)
            out.append(('hyp', e) if dd == 1 else ('ell', e))
    return out

def jacobi_two(u):
    return 1 if u % 8 in (1, 7) else -1

def two_symbol(G):
    blocks = jordan_two(G)
    sym = {}
    for b in blocks:
        e = b[1]
        dim, sign, typ, odd = sym.get(e, (0, 1, 'II', 0))
        if b[0] == 'sq':
            sym[e] = (dim + 1, sign * jacobi_two(b[2]), 'I', (odd + b[2]) % 8)
        elif b[0] == 'hyp':
            sym[e] = (dim + 2, sign, typ, odd)
        else:
            sym[e] = (dim + 2, -sign, typ, odd)
    return sym

def lowerProd(p, m):
    r = Fr(1)
    for i in range(m): r *= 1 - Fr(1, p ** (2 * (i + 1)))
    return r

def diagFactor(p, dim, sign):
    if dim == 0: return Fr(1)
    if dim % 2 == 1: return 1 / (2 * lowerProd(p, dim // 2))
    return 1 / (2 * lowerProd(p, dim // 2 - 1) * (1 - sign * Fr(1, p ** (dim // 2))))

def crossExp(dims, N):
    return sum((k2 - k1) * dims.get(k1, 0) * dims.get(k2, 0) for k2 in range(N) for k1 in range(k2))

def pMassOdd(p, sym):
    N = max(sym) + 1
    prod = Fr(1)
    for k in range(N):
        dim, sign = sym.get(k, (0, 1))
        if dim == 0 or dim % 2 == 1: s = 1
        elif dim % 4 == 2 and p % 4 == 3: s = -sign
        else: s = sign
        prod *= diagFactor(p, dim, s)
    c = crossExp({k: v[0] for k, v in sym.items()}, N)
    return prod, c   # value = prod * sqrt(p)^c

def pMassTwo(sym):
    N = max(sym) + 1
    T = lambda k: sym.get(k, (0, 1, 'II', 0))
    half = Fr(1, 2) if T(0)[2] == 'I' else Fr(1)
    prod = half
    for k in range(N + 1):
        dim, sign, typ, odd = T(k)
        bound = (k != 0 and T(k - 1)[2] == 'I') or T(k + 1)[2] == 'I'
        t = dim // 2 if typ == 'II' else (dim - 1) // 2
        octane = (odd + (4 if sign == -1 else 0)) % 8
        if bound or octane in (2, 6): sp = (2 * t + 1, 1)
        elif octane in (3, 4, 5): sp = (2 * t, -1)
        else: sp = (2 * t, 1)
        prod *= diagFactor(2, *sp)
    c = crossExp({k: v[0] for k, v in sym.items()}, N)
    nII = sum(T(k)[0] for k in range(N) if T(k)[2] == 'II')
    nII2 = sum(1 for k in range(N) if T(k)[2] == 'I' and T(k + 1)[2] == 'I')
    return prod * Fr(2) ** (nII2 - nII), c

def stdP(p, n, d):
    s = (n + 1) // 2
    return 1 / (2 * lowerProd(p, s - 1))     # n odd

def det(G):
    n = len(G); A = [[Fr(x) for x in r] for r in G]; dt = Fr(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != 0), None)
        if piv is None: return Fr(0)
        if piv != i: A[i], A[piv] = A[piv], A[i]; dt = -dt
        dt *= A[i][i]
        for r in range(i + 1, n):
            c = A[r][i] / A[i][i]
            for k in range(i, n): A[r][k] -= c * A[i][k]
    return dt

def mass5(G):
    """Mass of a rank-5 positive definite integral Gram matrix: (rational part, power of sqrt factors)."""
    d = int(det(G)); assert len(G) == 5
    total = Fr(1, 720)
    sq = {}
    primes = [p for p in range(2, abs(2 * d) + 1) if (2 * d) % p == 0 and all(p % q for q in range(2, int(p ** .5) + 1))]
    for p in primes:
        if p == 2:
            m, c = pMassTwo(two_symbol(G))
        else:
            m, c = pMassOdd(p, odd_symbol(G, p))
        total *= m / stdP(p, 5, d)
        sq[p] = c
    # sqrt(p)^c with c even expected
    for p, c in sq.items():
        assert c % 2 == 0, (p, c)
        total *= Fr(p) ** (c // 2)
    return total

def aut_count(G, B=None):
    n = len(G)
    Q = lambda v: sum(v[i] * G[i][j] * v[j] for i in range(n) for j in range(n))
    Bf = lambda u, v: sum(u[i] * G[i][j] * v[j] for i in range(n) for j in range(n))
    # box bound from the adjugate: x_i^2 <= Q(x) * (G^-1)_ii
    Gi = [[Fr(0)] * n for _ in range(n)]
    A = [[Fr(x) for x in r] + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(G)]
    for i in range(n):
        piv = next(r for r in range(i, n) if A[r][i] != 0); A[i], A[piv] = A[piv], A[i]
        pv = A[i][i]; A[i] = [x / pv for x in A[i]]
        for r in range(n):
            if r != i:
                c = A[r][i]; A[r] = [x - c * y for x, y in zip(A[r], A[i])]
    Gi = [row[n:] for row in A]
    maxQ = max(G[i][i] for i in range(n))
    bnd = [int(math.isqrt(int(maxQ * Gi[i][i])) + 1) for i in range(n)]
    cands = [[] for _ in range(n)]
    for v in itertools.product(*[range(-b, b + 1) for b in bnd]):
        q = Q(v)
        for j in range(n):
            if q == G[j][j]: cands[j].append(v)
    cnt = 0
    def rec(cols):
        nonlocal cnt
        k = len(cols)
        if k == n: cnt += 1; return
        for v in cands[k]:
            if all(Bf(cols[i], v) == G[i][k] for i in range(k)):
                cols.append(v); rec(cols); cols.pop()
    rec([])
    return cnt

if __name__ == '__main__':
    K22 = [[1,0,0,0,0],[0,1,0,0,0],[0,0,2,0,0],[0,0,0,2,-1],[0,0,0,-1,2]]
    K3 = [[2,-1,0,0,0],[-1,2,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]]
    K9 = [[2,-1,0,0,0],[-1,2,0,0,0],[0,0,3,0,0],[0,0,0,1,0],[0,0,0,0,1]]
    for name, G in [('K3', K3), ('K9', K9), ('K22', K22)]:
        m = mass5(G); a = aut_count(G)
        print(name, 'mass', m, '|Aut|', a, '1/|Aut|', Fr(1, a), 'class number one' if m == Fr(1, a) else '')
