"""Matrices for the remaining case of E_7g ⊥ I_7 (KimKimOh/Classification/Sufficiency7/Hard7Local.lean,
Hard7Two.lean, Hard7.lean).

* phi3 (9 x 8): Phi^T (A_2 ⊥ I_7) Phi = I_8 + 2J (mod 3). Columns: a backtracking search over vectors with
  entries in {-1, 0, 1}, norms = 0 and inner products = 2 (mod 3).
* nL, mL, cL, phi2, uL: L = {x in Z^8 : x_0 + ... + x_6 even} = D_7 ⊥ Z e_7 with basis nL, mL = 2 nL^{-1}
  (mL = cL ⊗ [a < 7] mod 2), and Phi (9 x 8) with Phi^T (A_2 ⊥ I_7) Phi = nL^T nL + 4 (U + U^T). Columns of
  Phi: a backtracking search over vectors with entries in {-1, 0, 1, 2}, norms mod 8 and inner products
  mod 4 those of nL.
* jA2A2, jA2E7g (15 x 11): embeddings of A_2 ⊥ (A_2 ⊥ I_7) and A_2 ⊥ (E_7g ⊥ I_1) into E_7g ⊥ I_7
  (two orthogonal copies of A_2 among the roots of E_7g; A_2 in three coordinates of I_7).
Every identity is checked here; Lean checks them again with `decide +kernel`.
Usage: python3 hard7_mats.py (prints the Lean definitions)."""
import itertools, math
from fractions import Fraction as Fr
import numpy as np
import sympy as sp

E7G = [[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],
       [0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,1],[0,0,0,0,0,0,1,3]]
A2 = [[2, -1], [-1, 2]]


def osum(G1, G2):
    a, b = len(G1), len(G2)
    return [[G1[i][j] if i < a and j < a else (G2[i - a][j - a] if i >= a and j >= a else 0)
             for j in range(a + b)] for i in range(a + b)]


def eye(k): return [[int(i == j) for j in range(k)] for i in range(k)]


T15 = osum(E7G, eye(7))
gA2I7 = osum(A2, eye(7))
gE7gI1 = osum(E7G, eye(1))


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


def lean(M):
    return '!![' + '; '.join(', '.join(str(int(x)) for x in M.row(i)) for i in range(M.rows)) + ']'


def backtrack(cands, ok, k):
    sol = []
    def rec(start):
        if len(sol) == k: return True
        for idx in range(start, len(cands)):
            if ok(cands[idx], sol):
                sol.append(cands[idx])
                if rec(idx + 1): return True
                sol.pop()
        return False
    assert rec(0)
    return sol


# phi3
cand3 = [v for v in itertools.product(range(-1, 2), repeat=9) if any(v) and ip(v, v, gA2I7) % 3 == 0]
phi3 = sp.Matrix(backtrack(cand3, lambda v, sol: all(ip(v, w, gA2I7) % 3 == 2 for w in sol), 8)).T
G3 = phi3.T * sp.Matrix(gA2I7) * phi3
assert all((G3[i, j] - (3 if i == j else 2)) % 3 == 0 for i in range(8) for j in range(8))

# L, phi2, uL
cols = []
for a in range(6):
    c = [0] * 8; c[a] = 1; c[a + 1] = -1; cols.append(c)
c = [0] * 8; c[5] = 1; c[6] = 1; cols.append(c)
c = [0] * 8; c[7] = 1; cols.append(c)
nL = sp.Matrix(cols).T
GL = nL.T * nL
mL = 2 * nL.inv()
assert all(x.is_integer for x in mL) and nL * mL == 2 * sp.eye(8)
std7 = [1] * 7 + [0]
cL = [int(mL[i, 0]) % 2 for i in range(8)]
assert all((mL[i, a] - cL[i] * std7[a]) % 2 == 0 for i in range(8) for a in range(8))
K = np.array(gA2I7)
V = np.array(list(itertools.product(range(-1, 3), repeat=9)))
Q = np.einsum('ij,jk,ik->i', V, K, V) % 8
VK = V @ K
sol2 = []
def rec2(i):
    if i == 8: return True
    m = Q == GL[i, i] % 8
    for j, s in enumerate(sol2):
        m &= ((VK[s] @ V.T) - int(GL[i, j])) % 4 == 0
    for s in np.nonzero(m)[0][:4000]:
        sol2.append(s)
        if rec2(i + 1): return True
        sol2.pop()
    return False
assert rec2(0)
phi2 = sp.Matrix([[int(x) for x in V[s]] for s in sol2]).T
E = phi2.T * sp.Matrix(gA2I7) * phi2 - GL
uL = sp.Matrix(8, 8, lambda i, j: E[i, j] // 4 if i < j else (E[i, i] // 8 if i == j else 0))
assert phi2.T * sp.Matrix(gA2I7) * phi2 == GL + 4 * (uL + uL.T)

# jA2A2, jA2E7g
roots = [v for v in short_vectors(E7G, 2) if ip(v, v, E7G) == 2]
target = osum(A2, A2)
sol = []
def rec4(i):
    if i == 4: return True
    for r in roots:
        if all(ip(r, sol[j], E7G) == target[i][j] for j in range(i)):
            sol.append(r)
            if rec4(i + 1): return True
            sol.pop()
    return False
assert rec4(0)
pad = lambda v: list(v) + [0] * (15 - len(v))
unit = lambda r: [int(x == r) for x in range(15)]
jA2A2 = sp.Matrix([pad(s) for s in sol] + [unit(8 + k) for k in range(7)]).T
assert jA2A2.T * sp.Matrix(T15) * jA2A2 == sp.Matrix(osum(A2, gA2I7))
a1 = [0] * 15; a1[8] = 1; a1[9] = -1
a2 = [0] * 15; a2[9] = 1; a2[10] = -1
jA2E7g = sp.Matrix([a1, a2] + [unit(k) for k in range(8)] + [unit(11)]).T
assert jA2E7g.T * sp.Matrix(T15) * jA2E7g == sp.Matrix(osum(A2, gE7gI1))

for name, M in [('phi3', phi3), ('nL', nL), ('mL', mL), ('phi2', phi2), ('uL', uL), ('jA2A2', jA2A2),
                ('jA2E7g', jA2E7g)]:
    print(f'{name} := {lean(M)}')
print('cL := ![' + ', '.join(map(str, cL)) + ']')
