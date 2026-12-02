"""Data for the class number one proof of a senary lattice <1> + N of classNumberOne3 (rank 6)."""
import itertools, math, os, sys
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'cno2'))
from gen import sumI, L, LM, LV, v2, two_diag
from data import diagonalize, pdiag, detI, mm, tr, adj, Qf, Bf
from mass import two_symbol, odd_symbol, pMassTwo, pMassOdd, lowerProd
from lattices import LATS as LATS2
# zeta_{-d}(3) / pi^3 = R / sqrt(s)
ZETA = {1: (Fr(1, 32), 1, 'zeta3_1'), 2: (Fr(3, 64), 2, 'zeta3_2'), 3: (Fr(1, 18), 3, 'zeta3_3'),
        4: (Fr(1, 32), 1, 'zeta3_4'), 5: (Fr(3, 40), 5, 'zeta3_5'), 7: (Fr(4, 49), 7, 'zeta3_7')}

def diag2(g):
    """Integer T with odd det and T^T g T diagonal: 2-adic Gram-Schmidt, pivoting on a vector whose norm
    has the least 2-adic valuation 2^e among the current basis and divides (2-adically) its pairings."""
    n = len(g)
    def val2(x):
        k = 0
        while x % 2 == 0: x //= 2; k += 1
        return k
    def rank(M):
        from fractions import Fraction
        A = [[Fraction(x) for x in r] for r in M]; rk = 0
        for c in range(len(A[0])):
            pr = next((i for i in range(rk, len(A)) if A[i][c] != 0), None)
            if pr is None: continue
            A[rk], A[pr] = A[pr], A[rk]
            for i in range(len(A)):
                if i != rk and A[i][c] != 0:
                    f = A[i][c] / A[rk][c]; A[i] = [x - f * y for x, y in zip(A[i], A[rk])]
            rk += 1
        return rk
    def proj(basis, v):
        q = Qf(g, v); e = val2(q); u = q >> e
        out = []
        for w in basis:
            bb = Bf(g, w, v)
            if bb % (2 ** e): return None
            w2 = [u * x - (bb >> e) * y for x, y in zip(w, v)]
            if not any(w2): continue
            gg = 0
            for x in w2: gg = math.gcd(gg, x)
            while gg % 2 == 0: gg //= 2
            out.append([x // gg for x in w2])
        res = []
        for w in out:
            if rank(res + [w]) == len(res) + 1: res.append(w)
        return res
    def rec(basis, chosen):
        if not basis: return chosen
        k = len(basis)
        cs = []
        for co in itertools.product((0, 1, -1), repeat=k):
            if not any(co): continue
            v = [sum(c * b[i] for c, b in zip(co, basis)) for i in range(n)]
            q = Qf(g, v)
            if q: cs.append((val2(q), sum(map(abs, co)), v))
        cs.sort(key=lambda t: (t[0], t[1]))
        for _, _, v in cs[:60]:
            rest = proj(basis, v)
            if rest is None or len(rest) != k - 1: continue
            r = rec(rest, chosen + [v])
            if r: return r
        return None
    basis = [[int(i == j) for j in range(n)] for i in range(n)]
    ch = rec(basis, [])
    if not ch: return None
    T = tr(ch)
    if detI(T) % 2 == 0: return None
    return T

def stdP6(p):
    return 1 / (2 * lowerProd(p, 2))
def gen6(name):
    n2, nterm, desc, GN, A, r, efunN = next(t for t in LATS2 if t[0] == name)
    nA = len(A)
    G = [[0] * 6 for _ in range(6)]
    G[0][0] = 1
    for i in range(5):
        for j in range(5): G[i + 1][j + 1] = GN[i][j]
    efun = [efunN[i] + 1 for i in range(nA)] + [0] + [efunN[i] + 1 for i in range(nA, 5)]
    g = sumI(A, r + 1)
    for i in range(6):
        for j in range(6): assert g[i][j] == G[efun[i]][efun[j]], (name, i, j)
    d = detI(G)
    T2 = diag2(g) or two_diag(g)
    assert T2, name
    D = [mm(mm(tr(T2), g), T2)[i][i] for i in range(6)]
    Dc = []
    for x in D:
        e, u = v2(x); Dc.append(2 ** e * (u % 8))
    sym2 = {}
    for x in D:
        e, u = v2(x)
        dim, sgn, odd = sym2.get(e, (0, 1, 0))
        sym2[e] = (dim + 1, sgn * (1 if u % 8 in (1, 7) else -1), (odd + u) % 8)
    N2 = max(sym2) + 1
    blocks = [(v2(x)[0], v2(x)[1] % 8) for x in D]
    pm2, c2 = pMassTwo(two_symbol(g))
    odd = [p for p in (3, 5, 7) if d % p == 0]
    oddinfo = {}
    for p in odd:
        Tp = diagonalize(g, lambda q: q != 0, lambda T: detI(T) % p != 0, R=2, budget=200000) or pdiag(g, p)
        Dp = [mm(mm(tr(Tp), g), Tp)[i][i] for i in range(6)]
        ex = []; uu = []
        for x in Dp:
            k = 0; y = x
            while y % p == 0: y //= p; k += 1
            ex.append(k); uu.append(y)
        osym = odd_symbol(g, p)
        pmo, co = pMassOdd(p, osym)
        oddinfo[p] = (Tp, Dp, ex, uu, osym, pmo, co)
    # automorphisms of the core
    autsA = []
    if nA > 0:
        vs = list(itertools.product(range(-2, 3), repeat=nA))
        def rec(cols):
            k = len(cols)
            if k == nA: autsA.append(tr([list(c) for c in cols])); return
            for v in vs:
                if Qf(A, v) == A[k][k] and all(Bf(A, cols[i], v) == A[i][k] for i in range(k)): rec(cols + [v])
        rec([])
    nAut = len(autsA) if nA > 0 else 1
    au = 2 ** (r + 1) * math.factorial(r + 1) * nAut
    # exact mass check: (1/360) R / sqrt(s) * prod pm_p sqrt(p)^c_p / stdP_p
    R, s, zname = ZETA[d]
    rat = Fr(1, 360) * R
    sq = []
    for p, (m, c) in [(2, (pm2, c2))] + [(p, (v[5], v[6])) for p, v in oddinfo.items()]:
        rat *= m * Fr(p) ** (c // 2) / stdP6(p)
        if c % 2: sq.append(p)
    assert sq == ([s] if s > 1 else []), (name, sq, s)
    assert rat == Fr(1, au), (name, rat, au)
    return dict(name=name, nterm=nterm, desc=desc, G=G, A=A, r=r + 1, efun=efun, g=g, d=d, T2=T2, D=D, Dc=Dc,
                sym2=sym2, N2=N2, blocks=blocks, pm2=pm2, c2=c2, oddinfo=oddinfo, autsA=autsA, au=au,
                zeta=(R, s, zname))
if __name__ == '__main__':
    for nm in ['I5', 'D11112', 'D11113', 'D11122', 'I3A2', 'I3L213', 'I2L21212', 'I2L21213']:
        dd = gen6(nm)
        print(nm, 'd', dd['d'], 'au', dd['au'], 'blocks', dd['blocks'], 'c2', dd['c2'],
              {p: (v[6], v[1]) for p, v in dd['oddinfo'].items()}, flush=True)
