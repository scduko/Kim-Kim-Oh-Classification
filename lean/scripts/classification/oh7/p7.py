"""D6 in E7: six mutually orthogonal vectors of norm 4 of E7 (rootE7 coordinates) congruent modulo 2,
the columns of P7 (P7^T G7 P7 = 4 I6, rows of P7 constant modulo 2). Then x -> P7 x / 2 maps
D6 = {x in Z^6 : sum x even} isometrically into E7."""
import itertools, numpy as np
G7 = np.array([[2, 0, -1, 0, 0, 0, 0], [0, 2, 0, -1, 0, 0, 0], [-1, 0, 2, -1, 0, 0, 0], [0, -1, -1, 2, -1, 0, 0],
               [0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, -1, 2]])
vs = [np.array(v) for v in itertools.product(range(-4, 5), repeat=7) if np.array(v) @ G7 @ np.array(v) == 4]
print('norm 4:', len(vs))
by = {}
for v in vs:
    by.setdefault(tuple(v % 2), []).append(v)
for cls, L in by.items():
    if len(L) < 12: continue
    # greedy / backtracking for 6 mutually orthogonal (up to sign) in the class
    def go(chosen, start):
        if len(chosen) == 6: return chosen
        for k in range(start, len(L)):
            v = L[k]
            if all(v @ G7 @ c == 0 for c in chosen):
                r = go(chosen + [v], k + 1)
                if r: return r
        return None
    r = go([], 0)
    if r:
        P = np.array(r).T
        assert (P.T @ G7 @ P == 4 * np.eye(6, dtype=int)).all()
        assert all(((P[i] - P[i, 0]) % 2 == 0).all() for i in range(7))
        print('P7 =', P.tolist())
        break
