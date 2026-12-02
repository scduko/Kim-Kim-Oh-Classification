"""Exact representations W^T G W = F of 2-adic normal forms F by a lattice G (numpy search)."""
import itertools
import numpy as np

def vectors(G, maxnorm, R=None):
    """All nonzero integer vectors of G-norm at most maxnorm (Fincke-Pohst), small entries first."""
    r = len(G)
    Gn = np.array(G, dtype=np.int64)
    Gf = np.array(G, dtype=float)
    # Q(x) = sum_i q_ii (x_i + sum_{j>i} q_ij x_j)^2
    q = np.zeros((r, r))
    A = Gf.copy()
    for i in range(r):
        q[i, i] = A[i, i]
        for j in range(i + 1, r):
            q[i, j] = A[i, j] / A[i, i]
        for j in range(i + 1, r):
            for k in range(i + 1, r):
                A[j, k] -= A[i, j] * A[i, k] / A[i, i]
    out = []
    x = [0] * r
    def rec(i, rem):
        c = -sum(q[i, j] * x[j] for j in range(i + 1, r))
        span = (max(rem, 0) / q[i, i]) ** 0.5
        lo, hi = int(np.ceil(c - span - 1e-9)), int(np.floor(c + span + 1e-9))
        for v in range(lo, hi + 1):
            x[i] = v
            t = q[i, i] * (v - c) ** 2
            if t > rem + 1e-9: continue
            if i == 0: out.append(list(x))
            else: rec(i - 1, rem - t)
        x[i] = 0
    rec(r - 1, maxnorm)
    V = np.array([v for v in out if any(v)], dtype=np.int64)
    N = np.einsum('ij,jk,ik->i', V, Gn, V)
    keep = (N > 0) & (N <= maxnorm)
    V, N = V[keep], N[keep]
    order = np.lexsort((np.abs(V).sum(1), np.abs(V).max(1), (V != 0).sum(1)))
    return V[order], N[order], Gn

def represent(F, V, N, Gn, limit=20000, tries=400, seed=1):
    n = len(F)
    byn = {}
    for m in set(F[i][i] for i in range(n)):
        byn[m] = V[N == m]
    rng = np.random.default_rng(seed)
    for t in range(tries):
        if t == 0:
            perm = {m: byn[m] for m in byn}
        else:
            # random order, still biased to small entries: shuffle within the first chunk
            perm = {}
            for m in byn:
                A = byn[m]
                k = min(len(A), 64 * (t + 1))
                idx = np.concatenate([rng.permutation(k), np.arange(k, len(A))])
                perm[m] = A[idx]
        GV = {m: perm[m] @ Gn for m in perm}
        cols = []
        steps = [0]
        def rec(k):
            if k == n: return True
            cand = perm[F[k][k]]
            GVk = GV[F[k][k]]
            mask = np.ones(len(cand), dtype=bool)
            for l in range(k):
                mask &= (GVk @ cols[l]) == F[l][k]
            for idx in np.nonzero(mask)[0]:
                steps[0] += 1
                if steps[0] > limit: return False
                cols.append(cand[idx])
                if rec(k + 1): return True
                cols.pop()
                if steps[0] > limit: return False
            return False
        if rec(0):
            W = np.array(cols).T  # r x n
            assert (W.T @ Gn @ W == np.array(F)).all()
            return W.tolist()
    return None
