"""Parallel witness search with progress: python3 psearch.py n NAME workers."""
import os, sys, json, time
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nf import NF, matrix
from wit import vectors, represent
from search import LATS
HERE = os.path.dirname(os.path.abspath(__file__))
G = V = N = Gn = None
NN = int(sys.argv[1]) if len(sys.argv) > 1 else 5
NAME = sys.argv[2] if len(sys.argv) > 2 else ''
def init(name):
    global G, V, N, Gn
    G = LATS[name]
    V, N, Gn = vectors(G, 14, 3)
# Found by hand: A2 = (e0 + e1, e1 + e2), <1> = e3, and (3, 2, 1, 0), (-2, 3, 0, 1) on e4..e7.
MANUAL = {(5, 'I8', ((1, 14, 14), (0,))): [[0, 0, 0, 1, 0], [0, 0, 0, 1, 1], [0, 0, 0, 0, 1],
    [1, 0, 0, 0, 0], [0, 3, -2, 0, 0], [0, 2, 3, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]}

def work(k):
    key = (NN, NAME, NF[NN][k])
    if key in MANUAL: return k, MANUAL[key]
    F = matrix(NF[NN][k])
    n = len(F)
    for seed in range(1, 50):
        for order in (list(range(n)), list(range(n))[::-1]):
            Fp = [[F[order[i]][order[j]] for j in range(n)] for i in range(n)]
            Wp = represent(Fp, V, N, Gn, limit=4000, tries=30, seed=seed)
            if Wp is not None:
                # column order[i] of W is column i of Wp
                W = [[0] * n for _ in Wp]
                for r, row in enumerate(Wp):
                    for i in range(n): W[r][order[i]] = row[i]
                return k, W
    return k, None
if __name__ == '__main__':
    name = sys.argv[2]; nw = int(sys.argv[3])
    t = time.time()
    path = os.path.join(HERE, f'wit{NN}_{name}.partial.json')
    out = json.load(open(path)) if os.path.exists(path) else [None] * len(NF[NN])
    todo = [k for k in range(len(NF[NN])) if out[k] is None]
    with Pool(nw, initializer=init, initargs=(name,)) as pool:
        for i, (k, W) in enumerate(pool.imap_unordered(work, todo, chunksize=1)):
            out[k] = W
            if W is None: print('FAIL', k, NF[NN][k], flush=True)
            if i % 100 == 0: print(i, round(time.time() - t), flush=True)
    json.dump(out, open(path, 'w'))
    assert all(W is not None for W in out)
    import numpy as np
    Gm = np.array(LATS[name])
    for k, W in enumerate(out):
        Wm = np.array(W)
        assert (Wm.T @ Gm @ Wm == np.array(matrix(NF[NN][k]))).all(), k
    json.dump(out, open(os.path.join(HERE, f'wit{NN}_{name}.json'), 'w'))
    print('done', time.time() - t, max(abs(x) for W in out for r in W for x in r), flush=True)
