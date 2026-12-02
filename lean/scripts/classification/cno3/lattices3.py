"""The eight lattices of classNumberOne3: <1> + N for N in classNumberOne3base (Lean: orthogonalSumFin (standardLattice 1) N)."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'cno2'))
from lattices import LATS as LATS2
def bd(*blocks):
    n = sum(len(b) for b in blocks); G = [[0]*n for _ in range(n)]; o = 0
    for b in blocks:
        for i in range(len(b)):
            for j in range(len(b)): G[o+i][o+j] = b[i][j]
        o += len(b)
    return G
CNO3 = ['I5', 'D11112', 'D11113', 'D11122', 'I3A2', 'I3L213', 'I2L21212', 'I2L21213']
# (name, Lean term of N, description of <1> + N, Gram of <1> + N)
LATS3 = [(n, nterm, desc, bd([[1]], G)) for (n, nterm, desc, G, _, _, _) in LATS2 if n in CNO3]
