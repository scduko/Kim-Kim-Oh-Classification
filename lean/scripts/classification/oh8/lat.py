"""Small lattice helpers: LLL on a basis (rows), Gram matrices, E8."""
from fractions import Fraction
import numpy as np, sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'cno4'))
from wit import vectors, represent

def lll(B, G=None, delta=Fraction(3, 4)):
    """LLL-reduce the rows of B (integer) w.r.t. Gram G of the ambient (default identity)."""
    B = [list(map(int, r)) for r in B]
    n = len(B); d = len(B[0])
    if G is None: G = [[int(i == j) for j in range(d)] for i in range(d)]
    def ip(u, v): return sum(u[i] * G[i][j] * v[j] for i in range(d) for j in range(d) if G[i][j])
    def gs():
        Bs = []; mu = [[Fraction(0)] * n for _ in range(n)]; nb = []
        for i in range(n):
            v = [Fraction(x) for x in B[i]]
            for j in range(i):
                mu[i][j] = Fraction(ip(B[i], [0]*d) if False else 0)
                # mu_ij = <b_i, b*_j>/<b*_j,b*_j>
                num = sum(Fraction(B[i][a]) * G[a][b] * Bs[j][b] for a in range(d) for b in range(d) if G[a][b])
                mu[i][j] = num / nb[j]
                v = [v[a] - mu[i][j] * Bs[j][a] for a in range(d)]
            Bs.append(v)
            nb.append(sum(v[a] * G[a][b] * v[b] for a in range(d) for b in range(d) if G[a][b]))
        return Bs, mu, nb
    k = 1
    Bs, mu, nb = gs()
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                B[k] = [B[k][a] - q * B[j][a] for a in range(d)]
                Bs, mu, nb = gs()
        if nb[k] >= (delta - mu[k][k - 1] ** 2) * nb[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bs, mu, nb = gs()
            k = max(k - 1, 1)
    return B

def gram(B, G=None):
    B = np.array(B, dtype=np.int64)
    if G is None: return (B @ B.T).tolist()
    return (B @ np.array(G) @ B.T).tolist()

W8 = np.array([[1, 2, -2, 0, 0, 0, 0, 0], [-1, 2, 2, -2, 0, 0, 0, 0], [-1, 0, 0, 2, -2, 0, 0, 0],
               [-1, 0, 0, 0, 2, -2, 0, 0], [-1, 0, 0, 0, 0, 2, -2, 0], [-1, 0, 0, 0, 0, 0, 2, -2],
               [-1, 0, 0, 0, 0, 0, 0, 2], [1, 0, 0, 0, 0, 0, 0, 0]])
G8 = (W8.T @ W8 // 4).tolist()

def e8_plus_I(k):
    n = 8 + k
    G = [[0] * n for _ in range(n)]
    for i in range(8):
        for j in range(8): G[i][j] = G8[i][j]
    for i in range(8, n): G[i][i] = 1
    return G
