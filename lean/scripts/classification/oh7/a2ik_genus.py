"""Scaled equivalences between `A₂ ⊥ I_k` and `E₇g ⊥ I_{k-6}` for k = 7, 8 (for
`KimKimOh/Genus/A2I7/Genus.lean` and `KimKimOh/Genus/A2I8/Genus.lean`).

`L = A₂ ⊥ I_k` (rank n = k + 2) has Gram matrix `gL = [[2, -1], [-1, 2]] ⊥ I_k` (the `A₂` block in
coordinates 0, 1) and `M = E₇g ⊥ I_{k-6}` has Gram matrix `gM = G8 ⊥ I_{k-6}`, where `G8 = gluedE7.gram`
is the Cartan matrix of `E₇` (coordinates 0..6, Bourbaki labelling) extended by a vector of norm 3
pairing 1 with α₇ (coordinate 6) and 0 with α₁, ..., α₆. Both have determinant 3.

For c = 2 and an odd c (3, else 5) we take a c-neighbour `N = L_v + ℤ v/c` of `L`
(`L_v = {x ∈ L : B(x, v) ≡ 0 mod c}`, `Q(v) ≡ 0 mod c²`, `B(·, v)` not ≡ 0 mod c on `L`), which is
integral of determinant 3. We compute a basis of `N` (Hermite normal form of the generators of `cN`),
LLL-reduce its Gram matrix, list the vectors of `N` of norm at most 3 (Fincke–Pohst), keep `v` if `N`
has exactly `2(k - 6)` vectors of norm 1, and backtrack over the vectors of norm 1, 2, 3 for a basis
of `N` with Gram matrix `gM` (a family with that Gram matrix spans a sublattice of determinant
3 = det N, hence all of `N`). Since `cN ⊂ L` and `cL ⊂ N`, the matrix `A` whose columns are `c` times
that basis (in the coordinates of `L`) is integral, with `Aᵀ gL A = c² gM`, and `D = c² A⁻¹` is
integral. Prints `A` and `D` as Lean literals for k = 7, 8 and both values of c.
"""
import itertools
import math
from fractions import Fraction as Fr

G8 = [[2, 0, -1, 0, 0, 0, 0, 0], [0, 2, 0, -1, 0, 0, 0, 0], [-1, 0, 2, -1, 0, 0, 0, 0],
      [0, -1, -1, 2, -1, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0],
      [0, 0, 0, 0, 0, -1, 2, 1], [0, 0, 0, 0, 0, 0, 1, 3]]


def block(A, r):
    """A ⊥ I_r."""
    a = len(A)
    return [[(A[i][j] if i < a and j < a else int(i == j)) for j in range(a + r)] for i in range(a + r)]


def mm(A, C): return [[sum(A[i][l] * C[l][j] for l in range(len(C))) for j in range(len(C[0]))] for i in range(len(A))]
def tr(A): return [list(r) for r in zip(*A)]
def bil(g, x, y): return sum(x[i] * g[i][j] * y[j] for i in range(len(g)) for j in range(len(g)) if g[i][j])


def hnf_basis(gens, n):
    """A basis (list of n integer vectors) of the full-rank lattice spanned by `gens`."""
    rows = [list(g) for g in gens]
    basis = []
    for col in range(n):
        rows = [r for r in rows if any(r)]
        piv = [r for r in rows if r[col] != 0]
        rest = [r for r in rows if r[col] == 0]
        while len(piv) > 1:
            piv.sort(key=lambda r: abs(r[col]))
            p = piv[0]
            new = [p]
            for r in piv[1:]:
                q = r[col] // p[col]
                r2 = [a - q * b for a, b in zip(r, p)]
                (new if r2[col] != 0 else rest).append(r2)
            piv = new
        assert piv, "not of full rank"
        basis.append(piv[0])
        rows = rest
    return basis


def lll(B, g, delta=Fr(3, 4)):
    """LLL reduction of the basis B (list of vectors) for the Gram matrix g."""
    B = [list(b) for b in B]
    n = len(B)

    def gso():
        Bs, mu, bn = [], [[Fr(0)] * n for _ in range(n)], []
        for i in range(n):
            v = [Fr(x) for x in B[i]]
            for j in range(i):
                mu[i][j] = bil(g, B[i], Bs[j]) / bn[j]
                v = [a - mu[i][j] * b for a, b in zip(v, Bs[j])]
            Bs.append(v)
            bn.append(bil(g, v, v))
        return Bs, mu, bn

    k = 1
    Bs, mu, bn = gso()
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                B[k] = [a - q * b for a, b in zip(B[k], B[j])]
                Bs, mu, bn = gso()
        if bn[k] >= (delta - mu[k][k - 1] ** 2) * bn[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bs, mu, bn = gso()
            k = max(k - 1, 1)
    return B


def short_vectors(G, bound):
    """All nonzero x ∈ ℤⁿ with xᵀ G x ≤ bound (Fincke–Pohst, exact arithmetic)."""
    n = len(G)
    q = [[Fr(G[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):  # q[i][i] = d_i, q[i][j] = mu_ij (j > i): xᵀGx = Σ d_i (x_i + Σ_{j>i} mu_ij x_j)²
        for j in range(i + 1, n):
            q[j][i] = q[i][j]
            q[i][j] = q[i][j] / q[i][i]
        for k in range(i + 1, n):
            for l in range(k, n):
                q[k][l] -= q[k][i] * q[i][l]
    out = []

    def rec(i, x, rem):
        if i < 0:
            if any(x): out.append(tuple(x))
            return
        c = -sum(q[i][j] * x[j] for j in range(i + 1, n))
        r = rem / q[i][i]
        s = math.isqrt(int(r) + 1) + 1
        for t in range(math.floor(c) - s, math.ceil(c) + s + 1):
            if (t - c) ** 2 <= r:
                x[i] = t
                rec(i - 1, x, rem - q[i][i] * (t - c) ** 2)
        x[i] = 0

    rec(n - 1, [0] * n, Fr(bound))
    return out


def inv(A):
    m = len(A); M = [[Fr(x) for x in r] + [Fr(int(i == j)) for j in range(m)] for i, r in enumerate(A)]
    for i in range(m):
        p = next(r for r in range(i, m) if M[r][i] != 0); M[i], M[p] = M[p], M[i]
        piv = M[i][i]; M[i] = [x / piv for x in M[i]]
        for r in range(m):
            if r != i and M[r][i] != 0:
                f = M[r][i]; M[r] = [a - f * b for a, b in zip(M[r], M[i])]
    return [r[m:] for r in M]


def det(A):
    A = [[Fr(x) for x in r] for r in A]; m = len(A); d = Fr(1)
    for i in range(m):
        p = next((r for r in range(i, m) if A[r][i] != 0), None)
        if p is None: return Fr(0)
        if p != i: A[i], A[p] = A[p], A[i]; d = -d
        d *= A[i][i]
        for r in range(i + 1, m):
            f = A[r][i] / A[i][i]
            A[r] = [a - f * b for a, b in zip(A[r], A[i])]
    return d


def candidates_v(n, c):
    """Vectors v of L, up to the signed permutations of the I_k coordinates, by increasing size."""
    out = []
    for a in itertools.product(range(-c, c + 1), repeat=2):
        for m in range(0, n - 1):
            for tail in itertools.combinations_with_replacement(range(c, 0, -1), m):
                out.append(tuple(a) + tuple(tail) + (0,) * (n - 2 - m))
    out.sort(key=lambda v: (sum(1 for t in v if t), sum(abs(t) for t in v), v))
    return out


def transfer(k, c):
    n = k + 2
    gL = block([[2, -1], [-1, 2]], k)
    gM = block(G8, k - 6)
    for v in candidates_v(n, c):
        if bil(gL, v, v) % (c * c) or all(t % c == 0 for t in v):
            continue
        w = [sum(gL[i][j] * v[j] for j in range(n)) % c for i in range(n)]  # B(e_i, v) mod c
        j0 = next((i for i in range(n) if w[i] % c != 0), None)
        if j0 is None:
            continue
        winv = pow(w[j0], -1, c)
        # generators of c L_v + ℤ v (coordinates of L)
        gens = [[c * c * int(i == j0) for i in range(n)], list(v)]
        for i in range(n):
            if i != j0:
                t = (w[i] * winv) % c
                gens.append([c * (int(l == i) - t * int(l == j0)) for l in range(n)])
        Bc = hnf_basis(gens, n)        # rows: a basis of cN
        assert abs(det(Bc)) == c ** n  # [L : cN] = c^n, i.e. det N = det L
        Bc = lll(Bc, gL)
        GN = [[bil(gL, x, y) // (c * c) for y in Bc] for x in Bc]
        assert all(bil(gL, x, y) % (c * c) == 0 for x in Bc for y in Bc)
        sv = short_vectors(GN, 3)
        cands = {1: [], 2: [], 3: []}
        for y in sv:
            cands[bil(GN, y, y)].append([sum(y[i] * Bc[i][l] for i in range(n)) for l in range(n)])
        if len(cands[1]) != 2 * (k - 6):
            continue

        def rec(cols):
            m = len(cols)
            if m == n: return cols
            for y in cands[gM[m][m]]:
                if all(bil(gL, cols[i], y) == c * c * gM[i][m] for i in range(m)):
                    r = rec(cols + [y])
                    if r: return r
            return None

        cols = rec([])
        if cols is None:
            continue
        A = tr(cols)
        assert abs(det(A)) == c ** n
        assert mm(mm(tr(A), gL), A) == [[c * c * x for x in r] for r in gM]
        D = [[x * c * c for x in r] for r in inv(A)]
        assert all(x.denominator == 1 for r in D for x in r)
        D = [[int(x) for x in r] for r in D]
        assert mm(A, D) == [[c * c * int(i == j) for j in range(n)] for i in range(n)]
        assert mm(D, A) == [[c * c * int(i == j) for j in range(n)] for i in range(n)]
        return v, A, D
    return None


def lean(A): return '!![' + '; '.join(', '.join(str(x) for x in r) for r in A) + ']'


if __name__ == '__main__':
    for k in (7, 8):
        for cs in ((2,), (3, 5)):
            for c in cs:
                res = transfer(k, c)
                if res:
                    break
            assert res, (k, cs)
            v, A, D = res
            print(f'-- k = {k}, c = {c}, v = {list(v)}')
            print(f'A{c} :=', lean(A))
            print(f'D{c} :=', lean(D), flush=True)
