"""Local data and Conway-Sloane masses of the genera of E7 + A1, E6 + A2 and I8 + A1
(KimKimOh/Genus/{E7A1,E6A2,I8A1}/Mass.lean).

Coordinates: E7 and E6 are spanned by the simple roots 0..6, resp. 0..5, of QuadFormsKB's e8Data
(G = KimOh9.G); then A1 = [2], resp. A2 = [[2, -1], [-1, 2]], in the last coordinates.

* T2 (odd determinant) with T2^T g T2 a sum of 2-adic Jordan blocks: three mutually orthogonal
  copies of A = [[2, 1], [1, 2]] (pairs of roots with inner product 1) in E7, resp. E6, then
  - E7 + A1: a generator of the orthogonal complement of the three copies in E7 (norm 6) and e7,
    so T2^T g T2 = A + A + A + [6] + [2] and the 2-adic symbol is 1^{-6}_II 2^{-2}_4;
  - E6 + A2: the A2 coordinates (e6, -e7), so T2^T g T2 = A + A + A + A, symbol 1^{+8}_II;
  - I8 + A1 is diagonal already: symbol 1^{+8}_0 2^{+1}_1.
* T3 (determinant prime to 3) diagonalizing E6 + A2: four orthogonal roots of E6, an orthogonal
  pair in their complement, and e6, e6 + 2e7 in A2. The 3-adic symbol is 1^{-6} 3^{-2}.
* The masses, computed with QuadFormsKB's definitions (ConwaySloane/Mass/PMass.lean: pMassTwo,
  pMassOdd, stdP with epsilon = 0 at p = 2; StandardMass.lean: stdMass).
Prints the matrices in Lean syntax and the masses."""
from fractions import Fraction as F
import itertools
import sympy as sp

G8 = [[2, 0, -1, 0, 0, 0, 0, 0], [0, 2, 0, -1, 0, 0, 0, 0], [-1, 0, 2, -1, 0, 0, 0, 0],
      [0, -1, -1, 2, -1, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0],
      [0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, -1, 2]]


def ip(x, y):
    return sum(x[i] * G8[i][j] * y[j] for i in range(8) for j in range(8))


E = [tuple(1 if j == i else 0 for j in range(8)) for i in range(8)]
roots = set(E)
frontier = list(E)
while frontier:
    nf = []
    for x in frontier:
        for i in range(8):
            c = ip(x, E[i])
            y = tuple(x[j] - c * E[i][j] for j in range(8))
            if y not in roots:
                roots.add(y)
                nf.append(y)
    frontier = nf
assert len(roots) == 240
roots = sorted(roots, key=lambda r: (sum(abs(t) for t in r), sum(1 for t in r if t != 0), r))
roots7 = [r for r in roots if r[7] == 0]
roots6 = [r for r in roots if r[6] == 0 and r[7] == 0]
assert len(roots7) == 126 and len(roots6) == 72


def search_a2(k, chosen, cands):
    """k mutually orthogonal pairs (r, s) of roots with B(r, s) = 1."""
    if k == 0:
        return chosen
    for r in cands:
        for s in cands:
            if ip(r, s) == 1:
                new = [t for t in cands if ip(r, t) == 0 and ip(s, t) == 0]
                res = search_a2(k - 1, chosen + [(r, s)], new)
                if res:
                    return res
    return None


def search_frame(k, chosen, cands):
    if k == 0:
        return chosen
    for i, r in enumerate(cands):
        res = search_frame(k - 1, chosen + [r], [s for s in cands[i + 1:] if ip(r, s) == 0])
        if res:
            return res
    return None


def lean(M):
    return "!![" + "; ".join(", ".join(str(M[i, j]) for j in range(M.cols)) for i in range(M.rows)) + "]"


def gram(G, extra):
    """G (r x r, top-left block of G8) + extra."""
    r, e = len(G), len(extra)
    g = sp.zeros(r + e, r + e)
    for i in range(r):
        for j in range(r):
            g[i, j] = G[i][j]
    for i in range(e):
        for j in range(e):
            g[r + i, r + j] = extra[i][j]
    return g


def col(v, n):
    return list(v) + [0] * (n - len(v))


# ---------------------------------------------------------------- E7 + A1
G7 = [row[:7] for row in G8[:7]]
g71 = gram(G7, [[2]])
a2 = search_a2(3, [], roots7)
cols = []
for (r, s) in a2:
    cols += [col(r[:7], 8), col(s[:7], 8)]
# the orthogonal complement of the three copies of A in E7: a primitive integer kernel vector
C = sp.Matrix([[ip(c + [0], E[j]) for j in range(7)] for c in cols])
ns = C.nullspace()
assert len(ns) == 1
v = ns[0] * sp.ilcm(*[sp.fraction(t)[1] for t in ns[0]])
v = v / sp.igcd(*[int(t) for t in v])
cols += [list(v) + [0], col([], 7) + [1]]
T2_71 = sp.Matrix(cols).T
print("E7+A1: det T2 =", T2_71.det(), "; T2^T g T2 =", lean(T2_71.T * g71 * T2_71))
print("T2 :=", lean(T2_71))
print("g det", g71.det())

# ---------------------------------------------------------------- E6 + A2
G6 = [row[:6] for row in G8[:6]]
g62 = gram(G6, [[2, -1], [-1, 2]])
a2 = search_a2(3, [], roots6)
cols = []
for (r, s) in a2:
    cols += [col(r[:6], 8), col(s[:6], 8)]
cols += [col([], 6) + [1, 0], col([], 6) + [0, -1]]
T2_62 = sp.Matrix(cols).T
print("E6+A2: det T2 =", T2_62.det(), "; T2^T g T2 =", lean(T2_62.T * g62 * T2_62))
print("T2 :=", lean(T2_62))
frame = search_frame(4, [], [r for r in roots6 if next(t for t in r if t != 0) > 0])
best = None
box = range(-2, 3)
perp = [w for w in itertools.product(box, repeat=6)
        if any(w) and all(ip(list(w) + [0, 0], f) == 0 for f in frame)]
for w1, w2 in itertools.combinations(perp, 2):
    if ip(list(w1) + [0, 0], list(w2) + [0, 0]) != 0:
        continue
    cols = [col(f[:6], 8) for f in frame] + [col(w1, 8), col(w2, 8)]
    T = sp.Matrix(cols + [col([], 6) + [1, 0], col([], 6) + [1, 2]]).T
    d = T.det()
    if d % 3 != 0:
        key = (abs(d), sum(abs(t) for t in T))
        if best is None or key < best[0]:
            best = (key, T)
T3_62 = best[1]
D = T3_62.T * g62 * T3_62
print("det T3 =", T3_62.det(), "; T3^T g T3 =", lean(D))
print("T3 :=", lean(T3_62))
print("g det", g62.det())
diag = [D[i, i] for i in range(8)]
z = [sp.multiplicity(3, t) for t in diag]
u = [t // 3 ** e for t, e in zip(diag, z)]
for k in (0, 1):
    pr = 1
    for t, e in zip(u, z):
        if e == k:
            pr *= t
    print(f"3-adic scale 3^{k}: dim {z.count(k)}, unit product {pr}, Legendre {sp.legendre_symbol(pr % 3, 3)}")


# ---------------------------------------------------------------- the mass formula
def lowerProd(p, m):
    r = F(1)
    for i in range(m):
        r *= 1 - F(1, p ** (2 * (i + 1)))
    return r


def diagFactor(p, dim, sign):
    if dim == 0:
        return F(1)
    if dim % 2 == 1:
        return 1 / (2 * lowerProd(p, dim // 2))
    return 1 / (2 * lowerProd(p, dim // 2 - 1) * (1 - F(sign, p ** (dim // 2))))


def oddSpecies(p, f):
    dim, sign = f
    if dim == 0 or dim % 2 == 1:
        return dim, 1
    return dim, (-sign if dim % 4 == 2 and p % 4 == 3 else sign)


TRIV = (0, 1, "II", 0)


def twoSpecies(f, bound):
    dim, sign, typ, odd = f
    t = dim // 2 if typ == "II" else (dim - 1) // 2
    octane = (odd + (4 if sign == -1 else 0)) % 8
    if bound or octane in (2, 6):
        return 2 * t + 1, 1
    if octane in (3, 4, 5):
        return 2 * t, -1
    return 2 * t, 1


def crossExp(dims, N):
    return sum((k2 - k1) * dims[k1] * dims[k2] for k2 in range(N) for k1 in range(k2))


def pMassTwo(sym, N):
    """Returns (rational part, exponent of sqrt 2)."""
    s = lambda k: sym[k] if k < len(sym) else TRIV
    bound = lambda k: (k != 0 and s(k - 1)[2] == "I") or s(k + 1)[2] == "I"
    d = F(1, 2) if s(0)[2] == "I" else F(1)
    for k in range(N + 1):
        d *= diagFactor(2, *twoSpecies(s(k), bound(k)))
    nII = sum(s(k)[0] for k in range(N) if s(k)[2] == "II")
    nII1 = sum(1 for k in range(N) if s(k)[2] == "I" and s(k + 1)[2] == "I")
    c = crossExp([s(k)[0] for k in range(N)], N)
    return d * F(2) ** (nII1 - nII) * F(2) ** (c // 2), c % 2


def pMassOdd(p, sym, N):
    d = F(1)
    for k in range(N):
        d *= diagFactor(p, *oddSpecies(p, sym[k]))
    c = crossExp([f[0] for f in sym], N)
    return d * F(p) ** (c // 2), c % 2


def stdP(p, n, det):
    s = (n + 1) // 2
    eps = 0 if n % 2 == 1 or p == 2 else sp.jacobi_symbol((-1) ** s * det % p, p)
    return 1 / (2 * lowerProd(p, s - 1) * (1 - F(eps, p ** s)))


def zc(k):
    return abs(F(sp.bernoulli(2 * k))) * 2 ** (2 * k) / (2 * sp.factorial(2 * k))


# stdMass 8 d = 1/30240 * zetaD((-1)^4 d, 4) / pi^4 (stdMass_table_8); stdMass 9 = 1/43545600.
zeta1_4 = F(1, 96)                          # zetaD 1 4 / pi^4 (zetaD_one_four)
std8 = {4: F(1, 30240) * zeta1_4,           # zetaD 4 = zetaD 1 (zetaD_four_mul)
        9: F(1, 30240) * (1 - F(1, 81)) * zeta1_4}   # zetaD 9 4 = (1 - 3^-4) zetaD 1 4
m2, r = pMassTwo([(6, -1, "II", 0), (2, -1, "I", 4)], 2)
assert r == 0
mE7A1 = std8[4] * m2 / stdP(2, 8, 4)
print("pMassTwo(E7+A1) =", m2, " stdP 2 8 4 =", stdP(2, 8, 4), " mass =", mE7A1)
m2, r = pMassTwo([(8, 1, "II", 0)], 1)
m3, r3 = pMassOdd(3, [(6, -1), (2, -1)], 2)
assert r == 0 and r3 == 0
mE6A2 = std8[9] * m2 / stdP(2, 8, 9) * m3 / stdP(3, 8, 9)
print("pMassTwo(E6+A2) =", m2, " pMassOdd 3 =", m3, " stdP 3 8 9 =", stdP(3, 8, 9), " mass =", mE6A2)
m2, r = pMassTwo([(8, 1, "I", 0), (1, 1, "I", 1)], 2)
assert r == 0
mI8A1 = F(1, 43545600) * m2 / stdP(2, 9, 2)
print("pMassTwo(I8+A1) =", m2, " stdP 2 9 2 =", stdP(2, 9, 2), " mass =", mI8A1)
assert mE7A1 == F(1, 2 * 2903040)
assert mE6A2 == F(1, 12 * 103680)
assert mI8A1 == F(1, 2 * 2 ** 8 * 40320) + F(1, 2903040 * 8)
print("masses agree with 1/|Aut| (E7+A1, E6+A2) and 1/|Aut(I8+A1)| + 1/|Aut(E7+I2)|")
