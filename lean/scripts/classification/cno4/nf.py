"""2-adic normal forms of rank n (sorted orthogonal sums of units 2^e u from U8 and even blocks from
Block) and the insertion and doubling tables, as scaled permutations."""
import itertools
U8 = [1, 2, 3, 5, 6, 7, 10, 14]
BLK = [(2, 1, 2), (2, 1, 4), (4, 2, 4), (4, 2, 8)]
UNI = [(2, 1, 2), (2, 1, 4)]   # the unimodular even blocks (type of an odd-determinant split)

def forms(n):
    """Canonical forms (diag, blocks) of rank n, in the order of NF2/NF3 of TwoAdicData."""
    out = []
    for nb in range(0, n // 2 + 1):
        nd = n - 2 * nb
        for bs in itertools.combinations_with_replacement(range(len(BLK)), nb):
            for d in itertools.combinations_with_replacement(U8, nd):
                out.append((tuple(d), tuple(bs)))
    # reorder to match TwoAdicData: NF2 = diag pairs then blocks; NF3 = diag triples then c ⊥ E (c outer)
    return out

def order(n):
    fs = []
    nbmax = n // 2
    for nb in range(0, nbmax + 1):
        nd = n - 2 * nb
        grp = []
        for d in itertools.combinations_with_replacement(U8, nd):
            for bs in itertools.combinations_with_replacement(range(len(BLK)), nb):
                grp.append((tuple(d), tuple(bs)))
        fs += grp
    return fs

def matrix(f):
    d, bs = f
    n = len(d) + 2 * len(bs)
    M = [[0] * n for _ in range(n)]
    for k, c in enumerate(d): M[k][k] = c
    o = len(d)
    for t, b in enumerate(bs):
        a, x, c = BLK[b]
        M[o + 2 * t][o + 2 * t] = a; M[o + 2 * t][o + 2 * t + 1] = x
        M[o + 2 * t + 1][o + 2 * t] = x; M[o + 2 * t + 1][o + 2 * t + 1] = c
    return M

def place(items, sorted_items):
    """Distinct positions of `items` (a multiset) in `sorted_items`."""
    used = [False] * len(sorted_items); pos = []
    for it in items:
        for k, s in enumerate(sorted_items):
            if not used[k] and s == it: used[k] = True; pos.append(k); break
        else: raise ValueError
    return pos

def combine(dl, bl):
    """Coordinates of the unsorted sum (diag dl in order, blocks bl in order) in the canonical form.
    Returns (canonical form, sigma) where sigma maps unsorted coordinates to canonical ones."""
    d = tuple(sorted(dl)); bs = tuple(sorted(bl))
    pd = place(list(dl), list(d)); pb = place(list(bl), list(bs))
    return (d, bs), pd, pb

def ins1(c, f):
    """<c> ⊥ f (c at coordinate 0) inside the canonical form."""
    d, bs = f
    g, pd, pb = combine([c] + list(d), list(bs))
    nd = len(g[0])
    sigma = pd + [nd + 2 * pb[t] + e for t in range(len(bs)) for e in range(2)]
    return g, sigma

def ins2(b, f):
    """E_b ⊥ f (E_b at coordinates 0, 1) inside the canonical form."""
    d, bs = f
    g, pd, pb = combine(list(d), [b] + list(bs))
    nd = len(g[0])
    sigma = [nd + 2 * pb[0], nd + 2 * pb[0] + 1] + pd + \
        [nd + 2 * pb[t + 1] + e for t in range(len(bs)) for e in range(2)]
    return g, sigma

def half(c):
    """2c = k^2 c' with c' in U8."""
    m = 2 * c
    k = 1
    while m not in U8:
        assert m % 4 == 0; m //= 4; k *= 2
    return m, k

def hblk(b):
    a, x, c = BLK[b]
    for k in (1, 2):
        t = (2 * a // (k * k), 2 * x // (k * k), 2 * c // (k * k))
        if (2 * a) % (k * k) == 0 and (2 * x) % (k * k) == 0 and t in BLK: return BLK.index(t), k
    raise ValueError

def dbl(f):
    d, bs = f
    hd = [half(c) for c in d]; hb = [hblk(b) for b in bs]
    g, pd, pb = combine([x[0] for x in hd], [x[0] for x in hb])
    nd = len(g[0])
    sigma = pd + [nd + 2 * pb[t] + e for t in range(len(bs)) for e in range(2)]
    dv = [x[1] for x in hd] + [hb[t][1] for t in range(len(bs)) for e in range(2)]
    return g, sigma, dv

def osum1(c, M):
    n = len(M) + 1
    return [[c if (i, j) == (0, 0) else (M[i - 1][j - 1] if i and j else 0) for j in range(n)] for i in range(n)]

def osum2(E, M):
    n = len(M) + 2
    R = [[0] * n for _ in range(n)]
    for i in range(2):
        for j in range(2): R[i][j] = E[i][j]
    for i in range(len(M)):
        for j in range(len(M)): R[i + 2][j + 2] = M[i][j]
    return R

def check(F, sigma, dv, T):
    n = len(T)
    return all(dv[i] * dv[j] * F[sigma[i]][sigma[j]] == T[i][j] for i in range(n) for j in range(n))

def tables(n, NFn, NF1, NF0):
    idx = {f: k for k, f in enumerate(NFn)}
    t1 = []
    for c in U8:
        for f in NF1:
            g, s = ins1(c, f)
            assert check(matrix(g), s, [1] * n, osum1(c, matrix(f)))
            t1.append((idx[g], s))
    t2 = []
    for b in range(len(UNI)):
        for f in NF0:
            g, s = ins2(b, f)
            E = [[UNI[b][0], UNI[b][1]], [UNI[b][1], UNI[b][2]]]
            assert check(matrix(g), s, [1] * n, osum2(E, matrix(f)))
            t2.append((idx[g], s))
    td = []
    for f in NFn:
        g, s, dv = dbl(f)
        assert check(matrix(g), s, dv, [[2 * x for x in r] for r in matrix(f)])
        td.append((idx[g], s, dv))
    return t1, t2, td

NF = {k: order(k) for k in range(2, 9)}

if __name__ == '__main__':
    # consistency with TwoAdicData
    nf2 = [(a, 0, b) for a, b in itertools.combinations_with_replacement(U8, 2)] + BLK
    assert [tuple(matrix(f)[0] + matrix(f)[1][1:]) for f in NF[2]] == [x for x in nf2], 'NF2 order'
    nf3 = [(c[0], 0, c[1], 0, 0, c[2]) for c in itertools.combinations_with_replacement(U8, 3)] + \
          [(c, 0, E[0], 0, E[1], E[2]) for c in U8 for E in BLK]
    def tern(M): return (M[0][0], M[0][1], M[1][1], M[0][2], M[1][2], M[2][2])
    assert [tern(matrix(f)) for f in NF[3]] == nf3, 'NF3 order'
    for n in (4, 5):
        t1, t2, td = tables(n, NF[n], NF[n - 1], NF[n - 2])
        print(n, len(NF[n]), len(t1), len(t2), len(td))
