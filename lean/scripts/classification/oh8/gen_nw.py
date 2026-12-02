"""Embeddings of N_w = {x in D9 : x_0 + ... + x_{w-1} = 0 (mod 3)} into E8 + I6, for 2 <= w <= 9.

N_w = {x in Z^9 : c.x = 0 (mod 6)} with c_i = 1 (i < w), 3 (i >= w); basis b_0 = 6 e_0,
b_i = e_i - c_i e_0 (i >= 1), the columns of B. Prints Z (14 x 9, rows of E8 in the coordinates of
QuadFormsKB's e8Data, then I6) with Z^T (G + I6) Z = B^T B, found for an LLL-reduced basis and
transported. Usage: python3 -I gen_nw.py"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lat import lll, gram, vectors, represent, e8_plus_I
from sympy import Matrix

T = e8_plus_I(6)
V, N, Gn = vectors(T, 6)
out = {}
for w in range(2, 10):
    c = [1 if i < w else 3 for i in range(9)]
    rows = [[6] + [0] * 8] + [[-c[i]] + [int(j == i) for j in range(1, 9)] for i in range(1, 9)]
    red = lll(rows)
    U = Matrix(red) * Matrix(rows).inv()           # red = U rows
    assert all(x.q == 1 for x in U) and abs(U.det()) == 1
    F = gram(red)
    W = None
    for seed in range(1, 20):
        W = represent(F, V, N, Gn, limit=200000, tries=10, seed=seed)
        if W: break
    assert W, w
    Z = Matrix(W) * U.inv().T                      # columns: images of the rows of `rows`
    B = Matrix(rows).T
    assert all(x.q == 1 for x in Z)
    assert Z.T * Matrix(T) * Z == B.T * B
    out[w] = [[int(x) for x in Z.row(i)] for i in range(14)]
    print(w, out[w])
