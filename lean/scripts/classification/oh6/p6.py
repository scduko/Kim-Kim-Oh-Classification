"""D5 in E6: five mutually orthogonal vectors of norm 4 of E6 (rootE6 coordinates) congruent modulo 2,
the columns of P6 (P6^T G6 P6 = 4 I5, rows of P6 constant modulo 2). Then x -> P6 x / 2 maps
D5 = {x in Z^5 : sum x even} isometrically into E6 (KimKimOh/Classification/Sufficiency6/E6Rep.lean)."""
import itertools, numpy as np
G6 = np.array([[2, 0, -1, 0, 0, 0], [0, 2, 0, -1, 0, 0], [-1, 0, 2, -1, 0, 0], [0, -1, -1, 2, -1, 0],
               [0, 0, 0, -1, 2, -1], [0, 0, 0, 0, -1, 2]])
vs = [np.array(v) for v in itertools.product(range(-4, 5), repeat=6) if np.array(v) @ G6 @ np.array(v) == 4]
by = {}
for v in vs:
    by.setdefault(tuple(v % 2), []).append(v)
for cls, L in sorted(by.items()):
    def go(chosen, start):
        if len(chosen) == 5: return chosen
        for k in range(start, len(L)):
            v = L[k]
            if all(v @ G6 @ c == 0 for c in chosen):
                r = go(chosen + [v], k + 1)
                if r: return r
        return None
    r = go([], 0)
    if r:
        P = np.array(r).T
        assert (P.T @ G6 @ P == 4 * np.eye(5, dtype=int)).all()
        assert all(((P[i] - P[i, 0]) % 2 == 0).all() for i in range(6))
        print('P6 =', P.tolist()); break
