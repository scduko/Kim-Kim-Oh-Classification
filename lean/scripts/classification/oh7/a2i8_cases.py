"""Data for the sublattices of A_2 ⊥ I_8 (KimKimOh/Classification/Sufficiency7/A2I8Data.lean).

A case (d, k) is the lattice L = {x in Z^8 : x_0 + ... + x_{k-1} = 0 (mod d)}: (2, k) for 1 <= k <= 6
(D_k ⊥ I_{8-k}), (3, k) for 1 <= k <= 7, and (6, 8). For each: a basis N of L (det N = d), M = d N^{-1}
(integral, with M[i][a] = c_i [a < k] (mod d)), and an embedding F of A_2 ⊥ L into E_7g ⊥ I_7:
F^T (E_7g ⊥ I_7) F = A_2 ⊥ N^T N. F is found by a backtracking search over short vectors (on an
LLL-reduced basis, transported back to N); for (6, 8) it is built from a chain A_7 in E_7, a vector
of norm 6 completing it (searched), and A_2 in three coordinates of I_7. E_7g = gluedE7
(Classification/Lattices.lean).
Usage: python3 a2i8_cases.py > ../../../KimKimOh/Classification/Sufficiency7/A2I8Data.lean"""
import math, sys
from fractions import Fraction as Fr
import numpy as np
import sympy as sp

E7G = [[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],
       [0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,1],[0,0,0,0,0,0,1,3]]
A2 = [[2, -1], [-1, 2]]
T15 = [[(E7G[i][j] if i < 8 and j < 8 else (1 if i == j else 0)) for j in range(15)] for i in range(15)]


def short_vectors(G, bound):
    """All nonzero integer x with x^T G x <= bound (Fincke-Pohst)."""
    n = len(G)
    q = [[Fr(G[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            q[j][i] = q[i][j]; q[i][j] = q[i][j] / q[i][i]
        for k in range(i + 1, n):
            for l in range(k, n):
                q[k][l] -= q[k][i] * q[i][l]
    out, x = [], [0] * n
    def rec(i, rem):
        c = -sum(q[i][j] * x[j] for j in range(i + 1, n))
        r = math.sqrt(float(rem / q[i][i])) + 1e-9
        for t in range(math.ceil(float(c) - r), math.floor(float(c) + r) + 1):
            x[i] = t
            d = q[i][i] * (t - c) ** 2
            if d <= rem:
                if i == 0:
                    if any(x): out.append(tuple(x))
                else:
                    rec(i - 1, rem - d)
        x[i] = 0
    rec(n - 1, Fr(bound))
    return out


def ip(u, v, M): return sum(u[i] * M[i][j] * v[j] for i in range(len(u)) for j in range(len(u)) if M[i][j])
def gram(Bs, M): return [[ip(a, b, M) for b in Bs] for a in Bs]


def lll(Bs, M, delta=Fr(3, 4)):
    Bs = [list(b) for b in Bs]
    def gs():
        Gm = gram(Bs, M); k = len(Bs)
        mu = [[Fr(0)] * k for _ in range(k)]; Bn = [Fr(0)] * k
        for i in range(k):
            Bn[i] = Fr(Gm[i][i])
            for j in range(i):
                mu[i][j] = (Fr(Gm[i][j]) - sum(mu[j][l] * mu[i][l] * Bn[l] for l in range(j))) / Bn[j]
                Bn[i] -= mu[i][j] ** 2 * Bn[j]
        return mu, Bn
    k = 1
    while k < len(Bs):
        mu, Bn = gs()
        for j in range(k - 1, -1, -1):
            qq = round(mu[k][j])
            if qq:
                Bs[k] = [a - qq * b for a, b in zip(Bs[k], Bs[j])]
                mu, Bn = gs()
        if Bn[k] >= (delta - mu[k][k - 1] ** 2) * Bn[k - 1]: k += 1
        else:
            Bs[k], Bs[k - 1] = Bs[k - 1], Bs[k]; k = max(k - 1, 1)
    return Bs


def embed(Gm, T):
    Tn = np.array(T, dtype=np.int64)
    cands = np.array(short_vectors(T, max(Gm[i][i] for i in range(len(Gm)))), dtype=np.int64)
    norms = np.einsum('ij,jk,ik->i', cands, Tn, cands)
    CT = cands @ Tn
    k = len(Gm); sol = []
    order = sorted(range(k), key=lambda i: (np.sum(norms == Gm[i][i]), -Gm[i][i]))
    Go = [[Gm[a][b] for b in order] for a in order]
    def rec(i):
        if i == k: return True
        m = norms == Go[i][i]
        for j, c in enumerate(sol):
            m = m & (CT[c] @ cands.T == Go[i][j])
        for c in np.nonzero(m)[0]:
            sol.append(c)
            if rec(i + 1): return True
            sol.pop()
        return False
    assert rec(0)
    img = [None] * k
    for pos, i in enumerate(order): img[i] = [int(x) for x in cands[sol[pos]]]
    return img


def osum(G1, G2):
    a, b = len(G1), len(G2)
    return [[(G1[i][j] if i < a and j < a else (G2[i - a][j - a] if i >= a and j >= a else 0))
             for j in range(a + b)] for i in range(a + b)]


def lean(M): return '!![' + '; '.join(', '.join(str(int(x)) for x in r) for r in M) + ']'


def basis(d, k):
    cols = []
    if d == 6:
        for i in range(7):
            c = [0] * 8; c[i] = 1; c[i + 1] = -1; cols.append(c)
        cols.append([1, 1, 1, 1, 1, 1, 0, 0])
        return cols
    for i in range(k - 1):
        c = [0] * 8; c[i] = 1; c[i + 1] = -1; cols.append(c)
    c = [0] * 8; c[k - 1] = d; cols.append(c)
    for i in range(k, 8):
        c = [0] * 8; c[i] = 1; cols.append(c)
    return cols


def e7_roots():
    G7 = [r[:7] for r in E7G[:7]]
    E = [tuple(int(i == j) for j in range(7)) for i in range(7)]
    roots, fr = set(E), list(E)
    while fr:
        nf = []
        for x in fr:
            for kk in range(7):
                c = ip(x, E[kk], G7); y = list(x); y[kk] -= c; y = tuple(y)
                if y not in roots: roots.add(y); nf.append(y)
        fr = nf
    roots |= {tuple(-a for a in r) for r in roots}
    return sorted(roots), G7


def embed_m0():
    """A_2 ⊥ M_0 into E_7g ⊥ I_7: images of the A_2 basis, then of basis(6, 8)."""
    roots, G7 = e7_roots()
    chain = []
    def rec(i):
        if i == 7: return True
        for r in roots:
            if all(ip(r, chain[j], G7) == (-1 if j == i - 1 else 0) for j in range(i)):
                chain.append(r)
                if rec(i + 1): return True
                chain.pop()
        return False
    assert rec(0)
    A = [list(r) + [0] * 8 for r in chain]          # in E_7g ⊥ I_7 (15 coordinates)
    T11 = [r[:11] for r in T15[:11]]
    # u = (1,1,1,1,1,1,0,0): norm 6, u.(e_i - e_{i+1}) = [i = 5]; search in E_7g ⊥ I_3
    cands = [c for c in short_vectors(T11, 6) if ip(c, c, T11) == 6]
    want = [int(i == 5) for i in range(7)]
    u = next(c for c in cands if all(ip(list(c) + [0] * 4, A[i], T15) == want[i] for i in range(7)))
    U = list(u) + [0] * 4
    a1 = [0] * 15; a1[11] = 1; a1[12] = -1
    a2 = [0] * 15; a2[12] = 1; a2[13] = -1
    return [a1, a2] + A + [U]


def case(d, k):
    cols = basis(d, k)
    N = sp.Matrix(cols).T
    assert N.det() == d, (d, k, N.det())
    Mi = d * N.inv()
    assert all(x.is_integer for x in Mi)
    std = [1 if a < k else 0 for a in range(8)]
    c = [int(Mi[i, 0]) % d for i in range(8)]
    assert all((int(Mi[i, a]) - c[i] * std[a]) % d == 0 for i in range(8) for a in range(8))
    if d == 6:
        F = sp.Matrix(embed_m0()).T
    else:
        I8 = [[int(i == j) for j in range(8)] for i in range(8)]
        Bl = lll(cols, I8)
        U = N.solve(sp.Matrix(Bl).T)
        assert all(x.is_integer for x in U) and abs(U.det()) == 1
        img = embed(osum(A2, gram(Bl, I8)), T15)
        F = sp.Matrix(img).T * sp.diag(sp.eye(2), U).inv()
    assert all(x.is_integer for x in F)
    assert F.T * sp.Matrix(T15) * F == sp.Matrix(osum(A2, (N.T * N).tolist()))
    return N, Mi, c, F


print('-- Generated by scripts/classification/oh7/a2i8_cases.py; do not edit.')
print('''import KimKimOh.Classification.Sufficiency7.A2I8Defs

/-! The cases `(d, k)` of the sublattices of `A₂ ⊥ I₈` (generated): `L = {x ∈ ℤ⁸ : x₀ + ⋯ + x_{k−1} ≡ 0
(mod d)}` for `(2, k)`, `1 ≤ k ≤ 6`, `(3, k)`, `1 ≤ k ≤ 7`, and `(6, 8)`; a basis `nC d k` of `L`,
`mC d k = d · nC⁻¹` with `mC ≡ c ⊗ standardK k (mod d)`, and an embedding `fC d k` of `A₂ ⊥ L` into
`E₇g ⊥ I₇`. -/

open Matrix

namespace KimKimOh.Classification.Sufficiency7
''')
CASES = [(2, k) for k in range(1, 7)] + [(3, k) for k in range(1, 8)] + [(6, 8)]
for d, k in CASES:
    N, Mi, c, F = case(d, k)
    nm = f'{d}_{k}'
    print(f'/-- The basis of the case `({d}, {k})`. -/\ndef nC{nm} : Matrix (Fin 8) (Fin 8) ℤ := {lean(N.tolist())}\n')
    print(f'/-- `{d} · nC⁻¹` for the case `({d}, {k})`. -/\ndef mC{nm} : Matrix (Fin 8) (Fin 8) ℤ := {lean(Mi.tolist())}\n')
    print(f'/-- The embedding for the case `({d}, {k})`. -/\ndef fC{nm} : Matrix (Fin 15) (Fin (2 + 8)) ℤ :=\n  {lean(F.tolist())}\n')
    print(f'theorem nC_mC{nm} : nC{nm} * mC{nm} = ({d} : ℤ) • 1 := by decide +kernel\n')
    print(f'theorem mC{nm}_mod : ∀ i a, ({d} : ℤ) ∣ mC{nm} i a - ![{", ".join(map(str, c))}] i * standardK {k} a := by\n  decide +kernel\n')
    print(f'theorem fC{nm}_gram : fC{nm}ᵀ * gE7gI7 * fC{nm} = block (nC{nm}ᵀ * nC{nm}) := by decide +kernel\n')
print('end KimKimOh.Classification.Sufficiency7')
