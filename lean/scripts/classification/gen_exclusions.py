"""Generate the kernel-checked non-representation facts of KKO, Proposition 3 (n = 4, 5).

Usage: python3 -I gen_exclusions.py > KimKimOh/Classification/Candidates4/Exclusions.lean

For each of the eight lattices N of `Classification.list2` with `I₂ ⊥ N` not 4-universal, a lattice
T of rank 4 that `I₂ ⊥ N` does not represent. The Lean side checks: the literal Gram matrix of
`I₂ ⊥ N`, the certificates `G uᵢ = d eᵢ` (`u` the columns of the adjugate, `d` the determinant)
that bound the coordinates of vectors of norm at most `N`, the rows of the Gram matrices as lists,
and failed depth-first searches (`not_represents_of_searchL`). The image of the first basis vector
of T is taken up to symmetry: signed permutations of the isolated coordinates of equal norm are
isometries, and one is given for each candidate, taking it to a root (`canon`). The searches are run
here first (`search`, the same algorithm as `searchL`)."""
import io
import os
import sys
from fractions import Fraction
from itertools import product

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from leanfmt import wrap

_stdout, sys.stdout = sys.stdout, io.StringIO()   # the module is wrapped at 100 characters


def block_diag(*blocks):
    n = sum(len(b) for b in blocks)
    G = [[0] * n for _ in range(n)]
    o = 0
    for b in blocks:
        for i in range(len(b)):
            for j in range(len(b)):
                G[o + i][o + j] = b[i][j]
        o += len(b)
    return G


def det_adj(G):
    n = len(G)
    A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(G)]
    det = Fraction(1)
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            det = -det
        det *= A[c][c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    inv = [row[n:] for row in A]
    adj = [[int(det * inv[i][j]) for j in range(n)] for i in range(n)]
    return int(det), adj


def qf(G, v):
    return sum(v[i] * G[i][j] * v[j] for i in range(len(v)) for j in range(len(v)))


I = lambda k: [[int(i == j) for j in range(k)] for i in range(k)]
A2 = [[2, -1], [-1, 2]]
A4 = [[2, -1, 0, 0], [-1, 2, -1, 0], [0, -1, 2, -1], [0, 0, -1, 2]]
L213 = [[2, 1], [1, 3]]
L21212 = [[2, 1, 0], [1, 2, 1], [0, 1, 2]]
L21213 = [[2, 1, 0], [1, 2, 1], [0, 1, 3]]
D = lambda *d: [[d[i] if i == j else 0 for j in range(len(d))] for i in range(len(d))]

# (name, Lean term of N, Gram of N, Lean term of T, Gram of T)
FACTS = [
    ('11113', 'diagonalLatticeFin ![1, 1, 1, 1, 3]', D(1, 1, 1, 1, 3), 'orthogonalSumFin rootA2 bracket213', block_diag(A2, L213)),
    ('11122', 'diagonalLatticeFin ![1, 1, 1, 2, 2]', D(1, 1, 1, 2, 2), 'orthogonalSumFin rootA2 rootA2', block_diag(A2, A2)),
    ('11123', 'diagonalLatticeFin ![1, 1, 1, 2, 3]', D(1, 1, 1, 2, 3), 'orthogonalSumFin rootA2 rootA2', block_diag(A2, A2)),
    ('I3_213', 'orthogonalSumFin (standardLattice 3) bracket213', block_diag(I(3), L213), 'orthogonalSumFin rootA2 rootA2',
     block_diag(A2, A2)),
    ('112_A2', 'orthogonalSumFin (diagonalLatticeFin ![1, 1, 2]) rootA2', block_diag(D(1, 1, 2), A2), 'rootA4', A4),
    ('113_A2', 'orthogonalSumFin (diagonalLatticeFin ![1, 1, 3]) rootA2', block_diag(D(1, 1, 3), A2), 'rootA4', A4),
    ('I2_21213', 'orthogonalSumFin (standardLattice 2) bracket21213', block_diag(I(2), L21213), 'rootA4', A4),
    ('I2_21212', 'orthogonalSumFin (standardLattice 2) bracket21212', block_diag(I(2), L21212), 'rootA4', A4),
]


def lmat(M):
    return '!![' + '; '.join(', '.join(str(x) for x in r) for r in M) + ']'


def lvec(v):
    return '![' + ', '.join(str(x) for x in v) + ']'


def lsp(P):
    """`spMatrix π s` for a signed permutation matrix `P`."""
    pi = [next(i for i, x in enumerate(r) if x) for r in P]
    return f'spMatrix {pi} {[P[a][pi[a]] for a in range(len(P))]}'.replace("'", '')


def llist(M):
    return '[' + ', '.join('[' + ', '.join(str(x) for x in r) + ']' for r in M) + ']'


def search(G, T, box, roots):
    """`searchL` from each root, with the candidates for the image of `j` the box vectors of norm
    `T_jj`. Returns (found, steps)."""
    k, n = len(T), len(G)
    Gv = {v: [sum(G[a][c] * v[c] for c in range(n)) for a in range(n)] for v in box}
    lev = [[v for v in box if sum(x * y for x, y in zip(v, Gv[v])) == T[j][j]] for j in range(k)]
    steps = 0

    def go(pre):
        nonlocal steps
        j = len(pre)
        if j == k:
            return True
        for v in lev[j]:
            steps += 1
            if all(sum(x * y for x, y in zip(pre[t], Gv[v])) == T[t][j] for t in range(j)):
                if go(pre + [v]):
                    return True
        return False

    return any(go([r]) for r in roots), steps


def canon(G, v):
    """A signed permutation `P` of the isolated coordinates of equal norm with `P v` canonical
    (nonnegative and decreasing on each class), and `P v`."""
    n = len(G)
    iso = [i for i in range(n) if all(G[i][j] == 0 for j in range(n) if j != i)]
    P = [[int(a == c) for c in range(n)] for a in range(n)]
    classes = {}
    for i in iso:
        classes.setdefault(G[i][i], []).append(i)
    for idx in classes.values():
        order = sorted(idx, key=lambda i: -abs(v[i]))
        for a in idx:
            P[a][a] = 0
        for a, i in zip(idx, order):
            P[a][i] = -1 if v[i] < 0 else 1
    w = tuple(sum(P[a][c] * v[c] for c in range(n)) for a in range(n))
    return P, w


print('''-- Generated by scripts/classification/gen_exclusions.py; do not edit.
import KimKimOh.Classification.Search

/-!
# Eight non-representation facts (KKO, Proposition 3) (generated)

For eight lattices `N` of `Classification.list2`, `I₂ ⊥ N` does not represent a lattice of rank 4,
so it is not 4-universal: `A₂ ⊥ [2,1,3]` for `N = ⟨1,1,1,1,3⟩`; `A₂ ⊥ A₂` for `⟨1,1,1,2,2⟩`,
`⟨1,1,1,2,3⟩`, `I₃ ⊥ [2,1,3]`; `A₄` for `⟨1,1,2⟩ ⊥ A₂`, `⟨1,1,3⟩ ⊥ A₂`, `I₂ ⊥ [2,1,2,1,3]`,
`I₂ ⊥ A₃`. These are representation facts about the lattices, in `KimKimOh`; the candidates for
`n = 4` (`Classification.candidates_4`) use them.
-/

namespace KimKimOh

open Matrix GramLattice

/-- The root lattice `A₄`. -/
def rootA4 : GramLattice (Fin 4) :=
  ofLDL !![2, -1, 0, 0; -1, 2, -1, 0; 0, -1, 2, -1; 0, 0, -1, 2]
    !![1, -1 / 2, 0, 0; 0, 1, -2 / 3, 0; 0, 0, 1, -3 / 4; 0, 0, 0, 1]
    !![1, 1 / 2, 1 / 3, 1 / 4; 0, 1, 2 / 3, 1 / 2; 0, 0, 1, 3 / 4; 0, 0, 0, 1]
    ![2, 3 / 2, 4 / 3, 5 / 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000
''')
for name, nterm, NG, tterm, TG in FACTS:
    G = block_diag(I(2), NG)
    det, adj = det_adj(G)
    Nn = max(TG[i][i] for i in range(len(TG)))
    # box bounds: adj_ii * N < det (b+1)^2
    b = []
    for i in range(7):
        k = 0
        while not adj[i][i] * Nn < det * (k + 1) ** 2:
            k += 1
        b.append(k)
    box = list(product(*[range(-k, k + 1) for k in b]))
    lev0 = [v for v in box if qf(G, v) == TG[0][0]]
    syms = [canon(G, v)[0] for v in lev0]
    roots = sorted(set(canon(G, v)[1] for v in lev0))
    found, steps = search(G, TG, box, roots)
    assert not found, name
    print(f'''/-- `I₂ ⊥ {nterm}` does not represent `{tterm}` (box of {len(box)} vectors; {len(lev0)} candidates for the first vector, {len(roots)} up to symmetry; {steps} search steps). -/
theorem not_rep_{name} : ¬ (orthogonalSumFin (standardLattice 2) ({nterm})).Represents ({tterm}) :=
  not_represents_of_searchL _ _ {lmat(G)} (by decide +kernel)
    {lmat(TG)} (by decide +kernel) {Nn} (by decide +kernel) ![{', '.join(map(str, b))}]
    {lmat(adj)} {det} (by norm_num) (by decide +kernel) (by decide +kernel)
    {llist(G)} {llist(TG)} [{', '.join(map(str, b))}] (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [{', '.join(lsp(P) for P in syms)}]
    {llist(roots)}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
''')
print('end KimKimOh')
_text, sys.stdout = sys.stdout.getvalue(), _stdout
sys.stdout.write(wrap(_text))
