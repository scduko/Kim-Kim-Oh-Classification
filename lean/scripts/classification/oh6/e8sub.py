"""Data for the automorphism bounds of E7 + A1 and E6 + A2 as sublattices of E8 (coordinates of
QuadFormsKB's e8Data, G = KimOh9.G):
* P71 = [e0..e6, r0] (r0 the root orthogonal to the simple roots 0..6), det 2; adj(P71); the row
  rho = r0^T G mod 2; the column c with adj(P71) = c rho (mod 2); and 120 Weyl words w_k (lists of
  simple reflections) such that the rows rho * w_k^-1 (mod 2) are distinct.
Prints Lean literals."""
import numpy as np, sympy as sp
G = np.array([[2, 0, -1, 0, 0, 0, 0, 0], [0, 2, 0, -1, 0, 0, 0, 0], [-1, 0, 2, -1, 0, 0, 0, 0],
              [0, -1, -1, 2, -1, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0],
              [0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, -1, 2]])
def S(i):
    M = np.eye(8, dtype=int); M[i] -= G[i]; return M   # s_i x = x - (G x)_i e_i
for i in range(8):
    assert (S(i).T @ G @ S(i) == G).all() and (S(i) @ S(i) == np.eye(8)).all()
# roots
roots = {tuple(np.eye(8, dtype=int)[i]) for i in range(8)}; fr = list(roots)
while fr:
    nw = []
    for x in fr:
        for i in range(8):
            y = tuple(S(i) @ np.array(x))
            if y not in roots: roots.add(y); nw.append(y)
    fr = nw
assert len(roots) == 240
r0 = [np.array(r) for r in roots if all((G @ np.array(r))[i] == 0 for i in range(7)) and sum(r) > 0][0]
P = np.column_stack([np.eye(8, dtype=int)[:, :7], r0])
detP = round(np.linalg.det(P)); adjP = np.array(sp.Matrix(P).adjugate()).astype(int)
assert (P @ adjP == detP * np.eye(8, dtype=int)).all()
rho = (r0 @ G) % 2
print('r0', r0.tolist(), 'det P', detP)
# adj rows are multiples of rho mod 2
c = []
for row in adjP % 2:
    if not row.any(): c.append(0)
    else: assert (row == rho).all(); c.append(1)
print('c', c)
K = P.T @ G @ P
print('K', K.tolist())
# orbit of rho under rho -> rho g^-1 (g a Weyl word): BFS over words of simple reflections
from collections import deque
start = tuple(rho)
seen = {start: []}
dq = deque([start])
while dq:
    v = dq.popleft()
    for i in range(8):
        # g = s_i * g_old  => rho g^-1 = rho g_old^-1 s_i
        w = tuple((np.array(v) @ S(i)) % 2)
        if w not in seen:
            seen[w] = seen[v] + [i]; dq.append(w)
print('orbit size', len(seen))
words = list(seen.values())
def lean(M): return "!![" + "; ".join(", ".join(str(int(x)) for x in r) for r in M) + "]"
print('P71 :=', lean(P)); print('adjugateP71 :=', lean(adjP))
print('words', words[:5], max(len(w) for w in words))
import json; json.dump({'P': P.tolist(), 'adj': adjP.tolist(), 'rho': rho.tolist(), 'c': c, 'words': words}, open('e7a1sub.json', 'w'))

# Column action u -> s_i u (mod 2) on the class w = r0 mod 2: BFS tree (target, parent, reflection).
w0 = tuple(int(x) % 2 for x in r0)
order = [w0]; parent = {w0: (None, None)}
dq = deque([w0])
while dq:
    v = dq.popleft()
    for i in range(8):
        u = tuple(int(x) % 2 for x in (S(i) @ np.array(v)))
        if u not in parent:
            parent[u] = (v, i); order.append(u); dq.append(u)
print('column orbit', len(order))
idx = {v: k for k, v in enumerate(order)}
code = lambda v: sum(b << j for j, b in enumerate(v))
tree = [(code(v), (idx[parent[v][0]] if parent[v][0] is not None else 0), (parent[v][1] if parent[v][1] is not None else 0)) for v in order]
print('orbit71 :=', [t[0] for t in tree])
print('par71 :=', [t[1] for t in tree])
print('refl71 :=', [t[2] for t in tree])
