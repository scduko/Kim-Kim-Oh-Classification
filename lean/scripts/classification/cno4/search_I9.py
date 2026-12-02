"""Witnesses for the senary normal forms in I9: W^T W = c^2 F with c in {1, 3}. Where I9 does not
represent F, a representation X by E8 + I1 (Gram G + [1], G the Cartan matrix of QuadFormsKB's
e8Data) gives W = V3 X, with V3 = nineV3 of QuadFormsKB (V3^T V3 = 9 (G + [1])), and c = 3.
Usage: python3 search_I9.py workers"""
import os, sys, json, time
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nf import NF, matrix
from wit import vectors, represent
HERE = os.path.dirname(os.path.abspath(__file__))
V3 = np.array([[-3, 2, 3, -2, 0, 0, 0, 0, -1], [3, 2, 0, -2, 0, 0, 0, 0, -1], [0, -1, 0, 1, 0, 0, 0, 0, -1],
               [0, 2, -3, 1, 0, 0, 0, 0, -1], [0, -1, 0, 1, 0, 0, 0, -3, -1], [0, -1, 0, 1, 0, 0, -3, 3, -1],
               [0, -1, 0, 1, 0, -3, 3, 0, -1], [0, -1, 0, 1, -3, 3, 0, 0, -1], [0, -1, 0, -2, 3, 0, 0, 0, -1]])
W8 = np.array([[1, 2, -2, 0, 0, 0, 0, 0], [-1, 2, 2, -2, 0, 0, 0, 0], [-1, 0, 0, 2, -2, 0, 0, 0],
               [-1, 0, 0, 0, 2, -2, 0, 0], [-1, 0, 0, 0, 0, 2, -2, 0], [-1, 0, 0, 0, 0, 0, 2, -2],
               [-1, 0, 0, 0, 0, 0, 0, 2], [1, 0, 0, 0, 0, 0, 0, 0]])
G8 = W8.T @ W8 // 4
GE = np.zeros((9, 9), dtype=int); GE[:8, :8] = G8; GE[8, 8] = 1
assert (V3.T @ V3 == 9 * GE).all(), 'V3'
I9 = np.eye(9, dtype=int)
DAT = {}
def init():
    DAT['I'] = vectors(I9.tolist(), 14)
    DAT['E'] = vectors(GE.tolist(), 14)
def attempt(F, key, seeds, limit, tries):
    V, N, Gn = DAT[key]
    n = len(F)
    for seed in seeds:
        for order in (list(range(n)), list(range(n))[::-1]):
            Fp = [[F[order[i]][order[j]] for j in range(n)] for i in range(n)]
            Wp = represent(Fp, V, N, Gn, limit=limit, tries=tries, seed=seed)
            if Wp is not None:
                W = [[0] * n for _ in Wp]
                for r, row in enumerate(Wp):
                    for i in range(n): W[r][order[i]] = row[i]
                return W
    return None
def work(k):
    F = matrix(NF[6][k])
    W = attempt(F, 'I', range(1, 3), 1500, 10)
    if W is not None: return k, 1, W
    X = attempt(F, 'E', range(1, 40), 4000, 30)
    if X is not None: return k, 3, (V3 @ np.array(X)).tolist()
    W = attempt(F, 'I', range(3, 40), 4000, 30)
    if W is not None: return k, 1, W
    return k, 0, None
if __name__ == '__main__':
    nw = int(sys.argv[1])
    t = time.time()
    out = [None] * len(NF[6])
    with Pool(nw, initializer=init) as pool:
        for i, (k, c, W) in enumerate(pool.imap_unordered(work, range(len(NF[6])), chunksize=1)):
            out[k] = (c, W)
            if W is None: print('FAIL', k, NF[6][k], flush=True)
            if i % 100 == 0: print(i, round(time.time() - t), sum(1 for o in out if o and o[0] == 3), flush=True)
    for k, (c, W) in enumerate(out):
        assert W is not None, k
        Wm = np.array(W)
        assert (Wm.T @ Wm == c * c * np.array(matrix(NF[6][k]))).all(), k
    json.dump(out, open(os.path.join(HERE, 'wit6_I9.json'), 'w'))
    print('done', time.time() - t, max(abs(x) for c, W in out for r in W for x in r), flush=True)
