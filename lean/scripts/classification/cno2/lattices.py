"""The nine classNumberOne2 lattices: (name, Lean term, description, Gram as Lean indexes it, core, r, efun)."""
def bd(*blocks):
    n = sum(len(b) for b in blocks); G = [[0]*n for _ in range(n)]; o = 0
    for b in blocks:
        for i in range(len(b)):
            for j in range(len(b)): G[o+i][o+j] = b[i][j]
        o += len(b)
    return G
I = lambda k: [[1 if i == j else 0 for j in range(k)] for i in range(k)]
A2 = [[2, -1], [-1, 2]]
L213 = [[2, 1], [1, 3]]
L21212 = [[2, 1, 0], [1, 2, 1], [0, 1, 2]]
L21213 = [[2, 1, 0], [1, 2, 1], [0, 1, 3]]
diag = lambda *d: [[d[i] if i == j else 0 for j in range(len(d))] for i in range(len(d))]
LATS = [
 ('I5', 'standardLattice 5', 'I₅', I(5), [], 5, [0, 1, 2, 3, 4]),
 ('D11112', 'diagonalLatticeFin ![1, 1, 1, 1, 2]', '⟨1, 1, 1, 1, 2⟩', diag(1,1,1,1,2), [[2]], 4, [4, 0, 1, 2, 3]),
 ('D11113', 'diagonalLatticeFin ![1, 1, 1, 1, 3]', '⟨1, 1, 1, 1, 3⟩', diag(1,1,1,1,3), [[3]], 4, [4, 0, 1, 2, 3]),
 ('D11122', 'diagonalLatticeFin ![1, 1, 1, 2, 2]', '⟨1, 1, 1, 2, 2⟩', diag(1,1,1,2,2), diag(2,2), 3, [3, 4, 0, 1, 2]),
 ('D11123', 'diagonalLatticeFin ![1, 1, 1, 2, 3]', '⟨1, 1, 1, 2, 3⟩', diag(1,1,1,2,3), diag(2,3), 3, [3, 4, 0, 1, 2]),
 ('I3A2', 'orthogonalSumFin (standardLattice 3) rootA2', 'I₃ ⊥ A₂', bd(I(3), A2), A2, 3, [3, 4, 0, 1, 2]),
 ('I3L213', 'orthogonalSumFin (standardLattice 3) bracket213', 'I₃ ⊥ [2, 1, 3]', bd(I(3), L213), L213, 3, [3, 4, 0, 1, 2]),
 ('I2L21212', 'orthogonalSumFin (standardLattice 2) bracket21212', 'I₂ ⊥ [2, 1, 2, 1, 2]', bd(I(2), L21212), L21212, 2, [2, 3, 4, 0, 1]),
 ('I2L21213', 'orthogonalSumFin (standardLattice 2) bracket21213', 'I₂ ⊥ [2, 1, 2, 1, 3]', bd(I(2), L21213), L21213, 2, [2, 3, 4, 0, 1]),
]
