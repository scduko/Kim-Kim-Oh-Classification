"""Scaled equivalences between `I₈ ⊥ A₁` and `E₇ ⊥ I₂` (for `KimKimOh/Genus/I8A1/Genus.lean`).

`L = I₈ ⊥ A₁` has Gram matrix `gL = diag(1, 1, 1, 1, 1, 1, 1, 1, 2)` and `M = E₇ ⊥ I₂` has Gram matrix
`gM = sumI G7 2` (`G7` the Cartan matrix of `E₇`, `Classification.Sufficiency7.G7`). For `c = 2` and `c = 3` we take a
`c`-neighbour `N = L_v + ℤ v/c` of `L` (`L_v = {x ∈ L : B(x, v) ≡ 0 mod c}`, `Q(v) ≡ 0 mod c²`,
`v ∉ cL`) with exactly 4 vectors of norm 1. In the genus of `L` (classes `I₈ ⊥ A₁` with 16 vectors of
norm 1 and `E₇ ⊥ I₂` with 4), such an `N` is isometric to `M`; a basis of `N` with Gram matrix `gM`
is found by backtracking over the vectors of norm 1 and 2 of `N`. Since `cN ⊂ L` and `cL ⊂ N`, the
matrix `A` whose columns are `c` times that basis (in the coordinates of `L`) is integral, with
`Aᵀ gL A = c² gM`, and `D = c² A⁻¹` is integral. Prints `A` and `D` as Lean literals for `c = 2, 3`.
"""
import itertools
from fractions import Fraction as Fr

n = 9
gL = [[(2 if i == 8 else 1) if i == j else 0 for j in range(n)] for i in range(n)]
G7 = [[2, 0, -1, 0, 0, 0, 0], [0, 2, 0, -1, 0, 0, 0], [-1, 0, 2, -1, 0, 0, 0], [0, -1, -1, 2, -1, 0, 0],
      [0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, -1, 2]]
gM = [[(G7[i][j] if i < 7 and j < 7 else (1 if i == j else 0)) for j in range(n)] for i in range(n)]


def B(u, w): return sum(u[i] * gL[i][i] * w[i] for i in range(n))


def short_vectors(bound):
    """All y ∈ ℤ⁹ with y ⬝ gL y ≤ bound."""
    out = []
    def rec(pre, rem):
        k = len(pre)
        if k == n:
            out.append(tuple(pre)); return
        w = gL[k][k]; t = 0
        while w * (t + 1) ** 2 <= rem: t += 1
        for x in range(-t, t + 1):
            rec(pre + [x], rem - w * x * x)
    rec([], bound)
    return out


def in_cN(y, v, c):
    """y ∈ c N = c L_v + ℤ v."""
    for k in range(c):
        w = [y[i] - k * v[i] for i in range(n)]
        if all(t % c == 0 for t in w):
            z = [t // c for t in w]
            if B(z, v) % c == 0: return True
    return False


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


def inv(A):
    m = len(A); M = [[Fr(x) for x in r] + [Fr(int(i == j)) for j in range(m)] for i, r in enumerate(A)]
    for i in range(m):
        p = next(r for r in range(i, m) if M[r][i] != 0); M[i], M[p] = M[p], M[i]
        piv = M[i][i]; M[i] = [x / piv for x in M[i]]
        for r in range(m):
            if r != i and M[r][i] != 0:
                f = M[r][i]; M[r] = [a - f * b for a, b in zip(M[r], M[i])]
    return [r[m:] for r in M]


def mm(A, C): return [[sum(A[i][k] * C[k][j] for k in range(len(C))) for j in range(len(C[0]))] for i in range(len(A))]
def tr(A): return [list(r) for r in zip(*A)]


def transfer(c):
    vecs = [y for y in short_vectors(2 * c * c) if B(y, y) in (c * c, 2 * c * c)]
    # v up to the signed permutations of the I₈ coordinates
    vs = [v for v in short_vectors(4 * c * c)
          if v[8] >= 0 and all(v[i] >= v[i + 1] >= 0 for i in range(7))]
    for v in sorted(vs, key=lambda v: (sum(1 for t in v if t), sum(abs(t) for t in v))):
        if B(v, v) % (c * c) or all(t % c == 0 for t in v): continue
        if all(B([int(i == j) for j in range(n)], v) % c == 0 for i in range(n)): continue
        cands = {1: [], 2: []}
        for y in vecs:
            if in_cN(y, v, c): cands[B(y, y) // (c * c)].append(y)
        if len(cands[1]) != 4: continue
        # backtracking: columns y_0..y_8 with B(y_i, y_k) = c² gM[i][k]
        def rec(cols):
            k = len(cols)
            if k == n: return cols
            for y in cands[gM[k][k]]:
                if all(B(cols[i], y) == c * c * gM[i][k] for i in range(k)):
                    r = rec(cols + [y])
                    if r: return r
            return None
        cols = rec([])
        A = tr([list(y) for y in cols])
        assert abs(det(A)) == c ** n
        assert mm(mm(tr(A), gL), A) == [[c * c * x for x in r] for r in gM]
        D = [[x * c * c for x in r] for r in inv(A)]
        assert all(x.denominator == 1 for r in D for x in r)
        D = [[int(x) for x in r] for r in D]
        assert mm(A, D) == [[c * c * int(i == j) for j in range(n)] for i in range(n)]
        return v, A, D
    raise ValueError(c)


def lean(A): return '!![' + '; '.join(', '.join(str(x) for x in r) for r in A) + ']'


if __name__ == '__main__':
    for c in (2, 3):
        v, A, D = transfer(c)
        print(f'-- c = {c}, v = {list(v)}')
        print(f'A{c} :=', lean(A))
        print(f'D{c} :=', lean(D), flush=True)
