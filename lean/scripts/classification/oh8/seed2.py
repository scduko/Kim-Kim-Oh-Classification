"""A seed at 2 for E8 + A2 (KimKimOh/Classification/Sufficiency8/Hard.lean, X2 and C2) and M0 = I9 + J9: X (10 x 9) with X^T g X = M0 mod 4 off the diagonal and
mod 8 on it, and X of rank 9 modulo 2."""
import numpy as np, random, sys
from lat import vectors, e8_plus_I
from sympy import Matrix
G = e8_plus_I(2); G[8][8] = 2; G[9][9] = 2; G[8][9] = G[9][8] = -1
V, N, Gn = vectors(G, 10)
cand = V[(N == 2) | (N == 10)]
print('candidates', len(cand))
GV = cand @ Gn
def rank2(cols):
    M = Matrix(np.array(cols).T.tolist()).applyfunc(lambda x: x % 2)
    # rank over GF(2)
    A = [[int(x) % 2 for x in row] for row in M.tolist()]
    r = 0; ncol = len(A[0])
    for c in range(ncol):
        piv = next((i for i in range(r, len(A)) if A[i][c]), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        for i in range(len(A)):
            if i != r and A[i][c]:
                A[i] = [(a + b) % 2 for a, b in zip(A[i], A[r])]
        r += 1
    return r
rng = random.Random(1)
for attempt in range(2000):
    idx = list(range(len(cand))); rng.shuffle(idx)
    cols = []
    for i in idx:
        v = cand[i]
        if all((GV[i] @ c) % 4 == 1 for c in cols):
            if rank2(cols + [v]) == len(cols) + 1:
                cols.append(v)
                if len(cols) == 9: break
    if len(cols) == 9:
        X = np.array(cols).T
        F = X.T @ np.array(G) @ X
        ok = all((F[i][i] - 2) % 8 == 0 for i in range(9)) and all((F[i][j] - 1) % 4 == 0 for i in range(9) for j in range(9) if i != j)
        print('found', attempt, ok)
        print(X.T.tolist())
        print(F.tolist())
        break
else:
    print('none')
