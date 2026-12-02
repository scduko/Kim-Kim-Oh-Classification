"""Witnesses W^T W = c^2 F (c odd) in I_R, R = n + 3, for the sorted lists of pieces of rank n (the 2-adic
normal forms of ../cno4/nf.py), for gen_two_adic.py. Writes wit{n}.json.gz: [codes, columns] (c = 1)
or [codes, columns, 3].

1. c = 1: wsearch.c in I_R, over several orders of the coordinates;
2. c = 3: wsearch.c in E8 + I_{R-8} (D8+ model), x = W8^-1 y in the coordinates of QuadFormsKB's
   e8Data, then W = V (x, t) with V^T V = 9 (G + I_{R-8}) (V = nineV3 + 3 I_{R-9}).
The witnesses depend on the search limits and orders; the Lean checks verify whichever are found.
Usage: python3 search_two_adic.py n   (needs gcc)"""
import gzip, json, os, random, subprocess, sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'cno4'))
from nf import NF, matrix, U8  # noqa: E402

W8 = np.array([[1, 2, -2, 0, 0, 0, 0, 0], [-1, 2, 2, -2, 0, 0, 0, 0], [-1, 0, 0, 2, -2, 0, 0, 0],
               [-1, 0, 0, 0, 2, -2, 0, 0], [-1, 0, 0, 0, 0, 2, -2, 0], [-1, 0, 0, 0, 0, 0, 2, -2],
               [-1, 0, 0, 0, 0, 0, 0, 2], [1, 0, 0, 0, 0, 0, 0, 0]])
G8 = W8.T @ W8 // 4
V3 = np.array([[-3, 2, 3, -2, 0, 0, 0, 0, -1], [3, 2, 0, -2, 0, 0, 0, 0, -1], [0, -1, 0, 1, 0, 0, 0, 0, -1],
               [0, 2, -3, 1, 0, 0, 0, 0, -1], [0, -1, 0, 1, 0, 0, 0, -3, -1], [0, -1, 0, 1, 0, 0, -3, 3, -1],
               [0, -1, 0, 1, 0, -3, 3, 0, -1], [0, -1, 0, 1, -3, 3, 0, 0, -1], [0, -1, 0, -2, 3, 0, 0, 0, -1]])


def main(n):
    R = n + 3
    GE = np.zeros((R, R), dtype=int); GE[:8, :8] = G8
    for i in range(8, R): GE[i, i] = 1
    V = np.eye(R, dtype=int) * 3; V[:9, :9] = V3
    assert (V.T @ V == 9 * GE).all()
    W8inv = np.linalg.inv(W8)
    exe = os.path.join(HERE, 'wsearch')
    subprocess.run(['gcc', '-O2', '-o', exe, os.path.join(HERE, 'wsearch.c'), '-lm'], check=True)
    proc = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    rng = random.Random(1)

    def search(F, lim, E, WI, scale):
        orders = [sorted(range(n), key=lambda i: (-F[i][i], i)), list(range(n)), list(range(n))[::-1],
                  sorted(range(n), key=lambda i: (F[i][i], i))] + [rng.sample(range(n), n) for _ in range(8)]
        for order in orders:
            Fp = [[scale * F[a][b] for b in order] for a in order]
            proc.stdin.write(f"{R} {n} {lim} {E} {WI}\n" + " ".join(str(x) for r in Fp for x in r) + "\n")
            proc.stdin.flush()
            o = proc.stdout.readline().split()
            if o[0] == 'OK':
                Y = list(map(int, o[1:]))
                cols = [None] * n
                for i in range(n): cols[order[i]] = Y[i * R:(i + 1) * R]
                return cols
        return None

    out = []
    for f in NF[n]:
        F = matrix(f)
        codes = [U8.index(c) for c in f[0]] + [8 + b for b in f[1]]
        cols = search(F, 2000000, 0, 1, 1)
        if cols is not None:
            assert all(sum(a * b for a, b in zip(cols[i], cols[j])) == F[i][j] for i in range(n) for j in range(n))
            out.append([codes, cols]); continue
        Y = search(F, 200000000, 8, 4, 4)
        assert Y is not None, ('no witness', f)
        X = []
        for col in Y:
            x = W8inv @ np.array(col[:8]); xi = np.rint(x).astype(int)
            assert np.allclose(x, xi)
            X.append(list(map(int, xi)) + col[8:])
        Xm = np.array(X).T
        assert (Xm.T @ GE @ Xm == np.array(F)).all()
        Wc = (V @ Xm).T.tolist()
        assert all(sum(a * b for a, b in zip(Wc[i], Wc[j])) == 9 * F[i][j] for i in range(n) for j in range(n))
        out.append([codes, Wc, 3])
    json.dump(out, gzip.open(os.path.join(HERE, f'wit{n}.json.gz'), 'weight'))
    print(n, len(out), 'forms,', sum(len(e) > 2 for e in out), 'with c = 3')


if __name__ == '__main__':
    main(int(sys.argv[1]))
