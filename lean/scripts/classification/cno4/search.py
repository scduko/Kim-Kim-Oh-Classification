"""Witnesses W^T G W = F for every normal form F of rank n: python3 search.py n NAME (writes wit{n}_NAME.json)."""
import os, sys, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nf import NF, matrix
from wit import vectors, represent
LATS = {
    'I7': [[1 if i == j else 0 for j in range(7)] for i in range(7)],
    'I6A1': [[(2 if i == 6 else 1) if i == j else 0 for j in range(7)] for i in range(7)],
    'I5A2': [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0],
             [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 2, -1], [0, 0, 0, 0, 0, -1, 2]],
    'I8': [[1 if i == j else 0 for j in range(8)] for i in range(8)],
    'I9': [[1 if i == j else 0 for j in range(9)] for i in range(9)],
}
if __name__ == '__main__':
    n, name = int(sys.argv[1]), sys.argv[2]
    G = LATS[name]
    t = time.time()
    V, N, Gn = vectors(G, 14, 3)
    print(name, 'vectors', len(V), time.time() - t, flush=True)
    out = []
    for k, f in enumerate(NF[n]):
        F = matrix(f)
        W = represent(F, V, N, Gn)
        assert W is not None, (name, f)
        out.append(W)
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f'wit{n}_{name}.json'), 'w'))
    print(name, 'done', time.time() - t, max(abs(x) for W in out for r in W for x in r))
