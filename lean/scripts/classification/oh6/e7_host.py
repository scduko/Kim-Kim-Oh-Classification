"""Data of `KimKimOh/Classification/Sufficiency6/E7Host.lean` and `KimKimOh/Genus/E6I2/Aut.lean`.

`E₇` has Cartan matrix `G7` (`Classification.Sufficiency7.G7`); `sᵢ x = x − (G7 x)ᵢ eᵢ` are the simple reflections.

* Forests (breadth-first, reflections tried in the order 0, …, 6; the Lean lists `isotropicCodes`,
  `anisotropicCodes`, `twoCodes`, `orbit61` are reproduced exactly):
  - the nonzero isotropic vectors of `E₇/3E₇` (`Q(x) = xᵀ G7 x ≡ 0`), roots `w`, `y`: 728 vectors;
  - the anisotropic vectors of `E₇/3E₇`, roots `a1d5`, `a6`, `d6`: 1458 vectors;
  - the covectors `s` modulo 2 with `s·r ≡ 1`, `r = (0, 1, 0, 0, 1, 0, 1)` the radical of `G7`
    modulo 2, acted on by `sᵢᵀ`, roots `two_A7`, `two_E6`: 64 covectors;
  - the orbit of `w = (2, 3, 4, 6, 5, 4, 3)` modulo 3: 56 vectors.
* Root data (`e7_host.json`): for each root a basis `N` of `L = {z : s·z ≡ 0 (mod p)}` (`s = G7 x`
  for `p = 3`), `M = p N⁻¹` with `M ≡ c ⊗ s (mod p)`, and an embedding: `C` (rows 0–5 into `E₆`,
  rows 6–9 into `I₄`) with `Cᵀ (E₆ ⊥ I₄) C = Nᵀ G7 N`; or `Ψ` into `⟨3⟩ ⊥ I₇` with
  `Ψᵀ (⟨3⟩ ⊥ I₇) Ψ = Nᵀ G7 N + 3E`; or `Ψᵀ (⟨3⟩ ⊥ I₇) Ψ = Nᵀ G7 N + 4 (U + Uᵀ)`. The bases are
  LLL-reduced; the embeddings were found by backtracking over short vectors (isotropic roots) and
  over vectors modulo 3 or 4 (the others). This script checks all identities and the forests.
"""
import itertools, json, os
import numpy as np

G7 = np.array([[2, 0, -1, 0, 0, 0, 0], [0, 2, 0, -1, 0, 0, 0], [-1, 0, 2, -1, 0, 0, 0], [0, -1, -1, 2, -1, 0, 0],
               [0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, -1, 2]])
G6 = G7[:6, :6]
K3 = np.diag([3, 1, 1, 1, 1, 1, 1, 1])
HE = np.zeros((10, 10), dtype=int); HE[:6, :6] = G6; HE[6:, 6:] = np.eye(4, dtype=int)
S = [np.eye(7, dtype=int) - np.outer(np.eye(7, dtype=int)[i], G7[i]) for i in range(7)]


def forest(roots, step, p):
    code = lambda x: sum(int(x[i]) * p ** i for i in range(7))
    orb = [tuple(r) for r in roots]; par = list(range(len(roots))); refl = [0] * len(roots)
    idx = {x: i for i, x in enumerate(orb)}; k = 0
    while k < len(orb):
        for i in range(7):
            z = step(i, orb[k])
            if z not in idx:
                idx[z] = len(orb); orb.append(z); par.append(k); refl.append(i)
        k += 1
    return orb, [code(x) for x in orb], par, refl


step3 = lambda i, x: tuple(int(t) % 3 for t in S[i] @ np.array(x))
step2 = lambda i, f: tuple(int(t) % 2 for t in S[i].T @ np.array(f))
q3 = lambda x: int(np.array(x) @ G7 @ np.array(x)) % 3

H = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'e7_host.json')))
for name, d in H.items():
    N, M, c = np.array(d['N']), np.array(d['mN']), np.array(d['c'])
    if 'x' in d:
        p, s = 3, G7 @ np.array(d['x'])
    else:
        p, s = 2, np.array(d['f'])
    assert (N @ M == p * np.eye(7, dtype=int)).all() and ((M - np.outer(c, s)) % p == 0).all()
    GN = N.T @ G7 @ N
    if 'C' in d:
        C = np.array(d['C']); assert (C.T @ HE @ C == GN).all()
    elif 'E' in d:
        P, E = np.array(d['Psi']), np.array(d['E']); assert (P.T @ K3 @ P == GN + 3 * E).all()
    else:
        P, U = np.array(d['Psi']), np.array(d['U']); assert (P.T @ K3 @ P == GN + 4 * (U + U.T)).all()
    print(name, 'ok')

mod = lambda v, p: tuple(int(t) % p for t in v)
iso, isoC, isoP, isoR = forest([mod(H[k]['x'], 3) for k in ('w', 'y')], step3, 3)
assert set(iso) == {x for x in itertools.product(range(3), repeat=7) if any(x) and q3(x) == 0}
ani, aniC, aniP, aniR = forest([mod(H[k]['x'], 3) for k in ('a1d5', 'a6', 'd6')], step3, 3)
assert set(ani) == {x for x in itertools.product(range(3), repeat=7) if q3(x) != 0}
r = np.array([0, 1, 0, 0, 1, 0, 1])
two, twoC, twoP, twoR = forest([mod(H[k]['f'], 2) for k in ('two_A7', 'two_E6')], step2, 2)
assert set(two) == {f for f in itertools.product(range(2), repeat=7) if int(np.array(f) @ r) % 2 == 1}
o61, o61C, o61P, o61R = forest([mod([2, 3, 4, 6, 5, 4, 3], 3)], step3, 3)
print(len(iso), len(ani), len(two), len(o61))
for nm, l in [('isotropicCodes', isoC), ('isotropicPar', isoP), ('isotropicRefl', isoR), ('anisotropicCodes', aniC), ('anisotropicPar', aniP),
              ('anisotropicRefl', aniR), ('twoCodes', twoC), ('twoPar', twoP), ('twoRefl', twoR), ('orbit61', o61C),
              ('par61', o61P), ('refl61', o61R)]:
    print(f'def {nm} : List ℕ := {l}')
