"""Compute the data for a class number one quinary lattice (classNumberOne2): diagonalizations at 2 and odd p,
symbols, local masses, automorphisms, local witness tables."""
import itertools, math, os, sys
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mass import two_symbol, odd_symbol, pMassTwo, pMassOdd, mass5, aut_count, det

def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def tr(A): return [list(r) for r in zip(*A)]
def detI(A): return int(det(A))

def Qf(G, v): return sum(v[i] * G[i][j] * v[j] for i in range(len(v)) for j in range(len(v)))
def Bf(G, u, v): return sum(u[i] * G[i][j] * v[j] for i in range(len(u)) for j in range(len(v)))

def vlist(G, R):
    n = len(G)
    return [v for v in itertools.product(range(-R, R + 1), repeat=n) if any(v)]

def diagonalize(G, ok, final, R=2, budget=200000):
    """DFS for pairwise orthogonal v_1..v_n with ok(Q(v_i)) and final(T), filtering candidates."""
    n = len(G)
    cands = [v for v in vlist(G, R) if ok(Qf(G, v))]
    cands.sort(key=lambda v: (sum(abs(x) for x in v), v))
    steps = [0]
    def rec(chosen, pool):
        steps[0] += 1
        if steps[0] > budget: return None
        if len(chosen) == n:
            T = tr([list(v) for v in chosen])
            return T if final(T) else None
        for idx, v in enumerate(pool):
            rest = [w for w in pool[idx + 1:] if Bf(G, v, w) == 0]
            if len(rest) < n - len(chosen) - 1: continue
            r = rec(chosen + [v], rest)
            if r: return r
        return None
    return rec([], cands)

def v2(x):
    k = 0
    while x % 2 == 0: x //= 2; k += 1
    return k, x

def two_adic(G):
    """T with odd det and Tᵀ G T = diag(2^e u), u in {1,3,5,7}."""
    def ok(q):
        k, u = v2(q)
        return u in (1, 3, 5, 7)
    target = two_symbol(G)
    def final(T):
        if detI(T) % 2 == 0: return False
        D = mm(mm(tr(T), G), T)
        return True
    T = diagonalize(G, ok, final)
    return T

def odd_adic(G, p):
    def final(T): return detI(T) % p != 0
    return diagonalize(G, lambda q: q != 0, final)

def auts(A):
    n = len(A)
    if n == 0: return [[]]
    res = []
    vs = list(itertools.product(range(-2, 3), repeat=n))
    def rec(cols):
        k = len(cols)
        if k == n:
            M = tr([list(c) for c in cols]); res.append(M); return
        for v in vs:
            if Qf(A, v) == A[k][k] and all(Bf(A, cols[i], v) == A[i][k] for i in range(k)):
                rec(cols + [v])
    rec([])
    return res

def adj(A):
    n = len(A)
    if n == 1: return [[1]]
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            m = [[A[r][c] for c in range(n) if c != j] for r in range(n) if r != i]
            out[j][i] = (-1) ** (i + j) * detI(m)
    return out

if __name__ == '__main__':
    G = [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,2,1],[0,0,0,1,3]]
    T = two_adic(G); print(T, mm(mm(tr(T), G), T))

def pdiag(G, p):
    """Odd p: integer T with p ∤ det T and Tᵀ G T diagonal (Gram–Schmidt with p-unit pivots)."""
    n = len(G)
    basis = [[1 if i == j else 0 for i in range(n)] for j in range(n)]
    chosen = []
    while basis:
        piv = None
        for v in basis:
            if Qf(G, v) % p: piv = v; break
        if piv is None:
            for a in range(len(basis)):
                for b in range(a + 1, len(basis)):
                    v = [x + y for x, y in zip(basis[a], basis[b])]
                    if Qf(G, v) % p: piv = v; break
                if piv: break
        if piv is None:   # remaining form ≡ 0 mod p: take minimal valuation
            def val(x):
                k = 0
                while x % p == 0: x //= p; k += 1
                return k
            piv = min(basis, key=lambda v: val(Qf(G, v)))
            assert len(basis) == 1, 'pdiag: non-unit pivot with several vectors left'
        q = Qf(G, piv)
        chosen.append(piv)
        nb = []
        for w in basis:
            if w is piv: continue
            w2 = [q * x - Bf(G, w, piv) * y for x, y in zip(w, piv)]
            if not any(w2): continue
            g = 0
            for x in w2: g = math.gcd(g, x)
            nb.append([x // g for x in w2])
        # keep a basis of the complement: drop dependent vectors (rank n - len(chosen))
        from fractions import Fraction
        basis = []
        rows = []
        for w in nb:
            M = rows + [w]
            if rank(M) > len(rows): rows.append(w); basis.append(w)
            if len(basis) == n - len(chosen): break
    T = tr(chosen)
    assert detI(T) % p != 0
    return T

def rank(M):
    from fractions import Fraction
    A = [[Fraction(x) for x in r] for r in M]
    rk = 0; cols = len(A[0])
    for c in range(cols):
        pr = next((i for i in range(rk, len(A)) if A[i][c] != 0), None)
        if pr is None: continue
        A[rk], A[pr] = A[pr], A[rk]
        for i in range(len(A)):
            if i != rk and A[i][c] != 0:
                f = A[i][c] / A[rk][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[rk])]
        rk += 1
    return rk
