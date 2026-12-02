import itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lattices3 import LATS3
U8 = [1, 2, 3, 5, 6, 7, 10, 14]
BLK = [(2, 1, 2), (2, 1, 4), (4, 2, 4), (4, 2, 8)]
NF3 = [(c[0], 0, c[1], 0, 0, c[2]) for c in itertools.combinations_with_replacement(U8, 3)] + \
      [(c, 0, E[0], 0, E[1], E[2]) for c in U8 for E in BLK]
def Q(G, v): return sum(v[i] * G[i][j] * v[j] for i in range(6) for j in range(6))
def Bf(G, u, v): return sum(u[i] * G[i][j] * v[j] for i in range(6) for j in range(6))
def primes_of(n):
    n = abs(n); ps = []; q = 2
    while n > 1:
        if n % q == 0:
            ps.append(q)
            while n % q == 0: n //= q
        q += 1
    return ps
def det(M):
    from fractions import Fraction as Fr
    A = [[Fr(x) for x in r] for r in M]; n = len(A); d = Fr(1)
    for i in range(n):
        p = next((r for r in range(i, n) if A[r][i] != 0), None)
        if p is None: return 0
        if p != i: A[i], A[p] = A[p], A[i]; d = -d
        d *= A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            A[r] = [x - f * y for x, y in zip(A[r], A[i])]
    return int(d)
class Data:
    def __init__(self, G, R=2, Rnf=3, maxn=21):
        import numpy as np
        self.np = np
        self.G = G
        vs = [v for v in itertools.product(range(-R, R + 1), repeat=6) if any(v)]
        vs.sort(key=lambda v: (sum(map(abs, v)), [-x for x in v]))
        self.vs = vs
        self.byq = {}
        for v in vs:
            q = Q(G, v)
            if q <= 16: self.byq.setdefault(q, []).append(v)
        allv = np.array([v for v in itertools.product(range(-Rnf, Rnf + 1), repeat=6) if any(v)], dtype=np.int64)
        Gm = np.array(G, dtype=np.int64)
        GV = allv @ Gm
        qs = (GV * allv).sum(axis=1)
        order = np.lexsort((np.abs(allv).sum(axis=1),))
        allv, GV, qs = allv[order], GV[order], qs[order]
        self.V = {}
        for q in range(1, maxn + 1):
            m = qs == q
            self.V[q] = (allv[m], GV[m])
    def rep(self, T):
        np = self.np
        a, b, c, d, e, f = T
        Va, GVa = self.V[a]; Vc, GVc = self.V[c]; Vf, GVf = self.V[f]
        for xi in range(len(Va)):
            gx = GVa[xi]
            my = (Vc @ gx) == b
            if not my.any(): continue
            mzx = (Vf @ gx) == d
            if not mzx.any(): continue
            for yi in np.nonzero(my)[0]:
                gy = GVc[yi]
                mz = mzx & ((Vf @ gy) == e)
                if mz.any():
                    zi = np.nonzero(mz)[0][0]
                    x, y, z = Va[xi], Vc[yi], Vf[zi]
                    return [[int(x[i]), int(y[i]), int(z[i])] for i in range(6)]
        return None
    def hostforms(self, avoid, want6):
        """Embeddings of hostForm α s q r (5 columns) [and a sixth orthogonal column of norm β],
        with the odd prime factors of every invariant in `avoid` (the odd primes dividing det)."""
        G = self.G
        def ok(x): return x != 0 and all(p == 2 or p in avoid for p in primes_of(x))
        n1 = self.byq.get(1, [])
        res = []
        for f1 in n1:
            for f2 in n1:
                if Bf(G, f1, f2) != 0 or f2 <= f1: continue
                r1 = [v for v in self.vs if Bf(G, f1, v) == 0 and Bf(G, f2, v) == 0]
                for f3 in r1[:300]:
                    al = Q(G, f3)
                    if not ok(al) or al > 30: continue
                    r2 = [v for v in r1 if Bf(G, f3, v) == 0]
                    for f4 in r2[:200]:
                        s = Q(G, f4)
                        if not ok(s): continue
                        for f5 in r2[:200]:
                            q = Bf(G, f4, f5); r = Q(G, f5)
                            dd = s * r - q * q
                            if dd <= 0 or not ok(dd): continue
                            cols = [f1, f2, f3, f4, f5]
                            if not want6:
                                yield (cols, (al, s, q, r)); continue
                            r3 = [v for v in r2 if Bf(G, f4, v) == 0 and Bf(G, f5, v) == 0]
                            for f6 in r3[:50]:
                                be = Q(G, f6)
                                if ok(be):
                                    yield (cols + [f6], (al, s, q, r, be)); break
def is_sq(x, p): return pow(x % p, (p - 1) // 2, p) == 1
def nonres(p): return next(e for e in range(2, p) if not is_sq(e, p))
def lattice_data(name, G):
    D = Data(G)
    d = det(G)
    detp = [p for p in primes_of(d) if p != 2]
    wit = []
    for T in NF3:
        X = D.rep(T)
        assert X, (name, T)
        wit.append([x for r in X for x in r])
    h6 = next(D.hostforms(set(detp), True), None)
    assert h6, name
    odd = {}
    for p in detp:
        e = nonres(p)
        Up = [1, e, p, p * e]
        ws = []
        for i in range(4):
            for j in range(4):
                for k in range(4):
                    X = D.rep((Up[i], 0, Up[j], 0, 0, Up[k]))
                    assert X, (name, p, Up[i], Up[j], Up[k])
                    ws.append([x for r in X for x in r])
        odd[p] = (e, ws)
    return dict(d=d, detp=detp, wit=wit, h6=h6, odd=odd)
if __name__ == '__main__':
    for name, nterm, desc, G in LATS3:
        dat = lattice_data(name, G)
        print(name, 'det', dat['d'], 'h6', dat['h6'][1], 'odd', {p: v[0] for p, v in dat['odd'].items()}, flush=True)
