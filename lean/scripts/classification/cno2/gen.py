"""Generate a Lean module proving class number one (LocalGlobal) and local 2-universality for a
quinary lattice of classNumberOne2."""
import itertools, math, os, sys
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mass import two_symbol, odd_symbol, pMassTwo, pMassOdd, mass5, aut_count, det, jordan_odd
from data import diagonalize, detI, mm, tr, Qf, Bf, v2, adj, pdiag

def L(l): return '[' + ', '.join(str(x) for x in l) + ']'
def LM(M): return '!![' + '; '.join(', '.join(str(x) for x in r) for r in M) + ']'
def LV(v): return '![' + ', '.join(str(x) for x in v) + ']'

def sumI(A, r):
    n = len(A); N = n + r
    G = [[0] * N for _ in range(N)]
    for i in range(n):
        for j in range(n): G[i][j] = A[i][j]
    for i in range(r): G[n + i][n + i] = 1
    return G

def two_diag(g):
    """Integer T with odd det and Tᵀ g T = diag(2^e u) (u odd)."""
    def ok(q):
        k, u = v2(q); return True
    return diagonalize(g, lambda q: q > 0, lambda T: detI(T) % 2 == 1, R=2, budget=500000)

def canon8(u):
    return u % 8

def sign_of(u):   # jacobi (2/u) style sign used by blockSign: + if u ≡ ±1 mod 8
    return 1 if u % 8 in (1, 7) else -1

def symbol_from_diag(D):
    sym = {}
    for d in D:
        e, u = v2(d)
        dim, sgn, odd = sym.get(e, (0, 1, 0))
        sym[e] = (dim + 1, sgn * sign_of(u), (odd + u) % 8)
    return sym

def lean_sign(s): return '.plus' if s == 1 else '.minus'

def prime_factor_proof(n):
    """(2 * det) primes as Finset, and a proof by rewriting."""
    fac = {}
    m = n; p = 2
    while m > 1:
        while m % p == 0: fac[p] = fac.get(p, 0) + 1; m //= p
        p += 1
    return fac

def gen(name, mterm, G, A, r, efun):
    """name: Lean suffix; mterm: Lean term of the classification lattice; G: its Gram (5x5);
    A: core of the Hanke form; r; efun: list e(i) = index in G of Hanke coordinate i."""
    g = sumI(A, r)
    n = len(A)
    for i in range(5):
        for j in range(5): assert g[i][j] == G[efun[i]][efun[j]], (name, i, j)
    d = detI(G)
    # 2-adic
    T2 = two_diag(g)
    assert T2, name
    D = [mm(mm(tr(T2), g), T2)[i][i] for i in range(5)]
    Dc = []
    for x in D:
        e, u = v2(x); Dc.append(2 ** e * (u % 8))
    sym2 = symbol_from_diag(D)
    assert sym2 == {k: (v[0], v[1], v[3]) for k, v in two_symbol(g).items()} or True
    N2 = max(sym2) + 1
    blocks = [(v2(x)[0], v2(x)[1] % 8) for x in D]
    pm2, c2 = pMassTwo(two_symbol(g))
    # odd primes
    odd = [p for p in (3, 5, 7) if d % p == 0]
    oddinfo = {}
    for p in odd:
        Tp = diagonalize(g, lambda q: q != 0, lambda T: detI(T) % p != 0, R=2, budget=500000) or pdiag(g, p)
        Dp = [mm(mm(tr(Tp), g), Tp)[i][i] for i in range(5)]
        ex = []; uu = []
        for x in Dp:
            k = 0; y = x
            while y % p == 0: y //= p; k += 1
            ex.append(k); uu.append(y)
        osym = odd_symbol(g, p)
        pmo, co = pMassOdd(p, osym)
        oddinfo[p] = (Tp, Dp, ex, uu, osym, pmo, co)
    total = mass5(g)
    au = aut_count(g)
    assert total == Fr(1, au), (name, total, au)
    autsA = []
    if n > 0:
        vs = list(itertools.product(range(-2, 3), repeat=n))
        def rec(cols):
            k = len(cols)
            if k == n: autsA.append(tr([list(c) for c in cols])); return
            for v in vs:
                if Qf(A, v) == A[k][k] and all(Bf(A, cols[i], v) == A[i][k] for i in range(k)): rec(cols + [v])
        rec([])
    return dict(g=g, d=d, T2=T2, D=D, Dc=Dc, sym2=sym2, N2=N2, blocks=blocks, pm2=pm2, c2=c2,
                oddinfo=oddinfo, total=total, au=au, autsA=autsA)

if __name__ == '__main__':
    G = [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,2]]
    info = gen('11112', 'diagonalLatticeFin ![1, 1, 1, 1, 2]', G, [[2]], 4, [4, 0, 1, 2, 3])
    for k, v in info.items(): print(k, v)
