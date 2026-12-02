"""Local data and Conway–Sloane masses of the genera of A₂ ⊥ I₇ and A₂ ⊥ I₈
(KimKimOh/Genus/A2I7/Mass.lean, KimKimOh/Genus/A2I8/Mass.lean).

Coordinates: A₂ = [[2, -1], [-1, 2]] in coordinates 0, 1, then I_k (k = 7, 8) in coordinates 2..k+1;
det = 3, rank n = k + 2.

* T2 (determinant ±15, odd): the unit vectors e_{n-1}, ..., e_3, then e₁ + e₂, 3e₀ + e₁ + e₂,
  e₀ + 2e₁ - 3e₂, so T2^T g T2 = diag(1^{k-1}, 3, 15, 15) ≅ diag(1^{k-1}, 3, 7, 7) over ℤ₂
  (15 ≡ 7 mod 8). The 2-adic symbol is 1^{-9}_7 (k = 7), resp. 1^{-10}_0 (k = 8): sign + iff the
  product of the units is ±1 mod 8, oddity the sum of the units mod 8.
* T3 (determinant ±2, prime to 3): e₀, the unit vectors e₂, ..., e_{n-1}, then e₀ + 2e₁, so
  T3^T g T3 = diag(2, 1^k, 6). The 3-adic symbol is 1^{-(k+1)} 3^{-1}.
* The masses, computed with QuadFormsKB's definitions (ConwaySloane/Mass/PMass.lean: pMassTwo,
  pMassOdd, stdP with epsilon = 0 at p = 2; StandardMass.lean: stdMass 9 = 1/43545600,
  stdMass 10 d = 1/1814400 · ζ_{-d}(5)/π⁵; Table6.lean: ζ_{-3}(5)·3⁴·√3/π⁵ = 11/24, checked
  numerically here), agree with 1/|Aut(A₂ ⊥ I_k)| + 1/|Aut(E₇g ⊥ I_{k-6})|, where
  |Aut(A₂ ⊥ I_k)| = 12·2^k·k! and |Aut(E₇g ⊥ I_r)| = 2^r·r!·5806080.
Prints the intermediate values used in the Lean files.
"""
import math
from fractions import Fraction as F
import sympy as sp


def block(A, r):
    a = len(A)
    return [[(A[i][j] if i < a and j < a else int(i == j)) for j in range(a + r)] for i in range(a + r)]


def e(i, n): return [int(j == i) for j in range(n)]


# ---------------------------------------------------------------- the mass formula (QuadFormsKB conventions)
def lowerProd(p, m):
    r = F(1)
    for i in range(m):
        r *= 1 - F(1, p ** (2 * (i + 1)))
    return r


def diagFactor(p, dim, sign):
    if dim == 0:
        return F(1)
    if dim % 2 == 1:
        return 1 / (2 * lowerProd(p, dim // 2))
    return 1 / (2 * lowerProd(p, dim // 2 - 1) * (1 - F(sign, p ** (dim // 2))))


def oddSpecies(p, f):
    dim, sign = f
    if dim == 0 or dim % 2 == 1:
        return dim, 1
    return dim, (-sign if dim % 4 == 2 and p % 4 == 3 else sign)


TRIV = (0, 1, "II", 0)


def twoSpecies(f, bound):
    dim, sign, typ, odd = f
    t = dim // 2 if typ == "II" else (dim - 1) // 2
    octane = (odd + (4 if sign == -1 else 0)) % 8
    if bound or octane in (2, 6):
        return 2 * t + 1, 1
    if octane in (3, 4, 5):
        return 2 * t, -1
    return 2 * t, 1


def crossExp(dims, N):
    return sum((k2 - k1) * dims[k1] * dims[k2] for k2 in range(N) for k1 in range(k2))


def pMassTwo(sym, N):
    """Returns (diagProdTwo, rational part, exponent parity of sqrt 2)."""
    s = lambda k: sym[k] if k < len(sym) else TRIV
    bound = lambda k: (k != 0 and s(k - 1)[2] == "I") or s(k + 1)[2] == "I"
    d = F(1, 2) if s(0)[2] == "I" else F(1)
    for k in range(N + 1):
        d *= diagFactor(2, *twoSpecies(s(k), bound(k)))
    nII = sum(s(k)[0] for k in range(N) if s(k)[2] == "II")
    nII1 = sum(1 for k in range(N) if s(k)[2] == "I" and s(k + 1)[2] == "I")
    c = crossExp([s(k)[0] for k in range(N)], N)
    return d, d * F(2) ** (nII1 - nII) * F(2) ** (c // 2), c % 2


def pMassOdd(p, sym, N):
    """Returns (diagonal product, crossExp, rational part, exponent parity of sqrt p)."""
    d = F(1)
    for k in range(N):
        d *= diagFactor(p, *oddSpecies(p, sym[k]))
    c = crossExp([f[0] for f in sym], N)
    return d, c, d * F(p) ** (c // 2), c % 2


def stdP(p, n, det):
    s = (n + 1) // 2
    eps = 0 if n % 2 == 1 or p == 2 else sp.jacobi_symbol((-1) ** s * det % p, p)
    return 1 / (2 * lowerProd(p, s - 1) * (1 - F(eps, p ** s)))


# ζ_{-3}(5) (Euler factor at 2 removed: odd n only) · 3⁴ · √3 / π⁵ = 11/24 (table6_3_5)
z = sum(((1 if n % 3 == 1 else -1 if n % 3 == 2 else 0) / n ** 5) for n in range(1, 200001, 2))
assert abs(z * 81 * math.sqrt(3) / math.pi ** 5 - 11 / 24) < 1e-12
# stdMass n 3 = q / √3^e as (q, e): stdMass 10 3 = (1/1814400)·ζ_{-3}(5)/π⁵ = (1/1814400)(11/24)/(81 √3)
STD = {9: (F(1, 43545600), 0), 10: (F(1, 1814400) * F(11, 24) / 81, 1)}

for k in (7, 8):
    n = k + 2
    g = sp.Matrix(block([[2, -1], [-1, 2]], k))
    assert g.det() == 3
    # 2-adic
    T2 = sp.Matrix([e(i, n) for i in range(n - 1, 2, -1)] +
                   [[0, 1, 1] + [0] * (n - 3), [3, 1, 1] + [0] * (n - 3), [1, 2, -3] + [0] * (n - 3)]).T
    D2 = T2.T * g * T2
    assert D2 == sp.diag(*([1] * (k - 1) + [3, 15, 15])) and abs(T2.det()) == 15
    units = [D2[i, i] for i in range(n)]
    prod8 = math.prod(units) % 8
    sign2 = 1 if prod8 in (1, 7) else -1
    odd2 = sum(units) % 8
    tau = (n, sign2, "I", odd2)
    # 3-adic
    T3 = sp.Matrix([e(0, n)] + [e(i, n) for i in range(2, n)] + [[1, 2] + [0] * (n - 2)]).T
    D3 = T3.T * g * T3
    assert D3 == sp.diag(*([2] + [1] * k + [6])) and abs(T3.det()) == 2
    sig3 = [(n - 1, sp.legendre_symbol(2, 3)), (1, sp.legendre_symbol(2, 3))]
    print(f"A2 + I{k}: det T2 = {T2.det()}, 2-adic symbol {tau}; det T3 = {T3.det()}, 3-adic symbol {sig3}")
    dp2, m2, r2 = pMassTwo([tau], 1)
    dp3, c3, m3, r3 = pMassOdd(3, sig3, 2)
    assert r2 == 0
    std, rs = STD[n]
    assert rs == r3
    mass = std * m2 / stdP(2, n, 3) * m3 / stdP(3, n, 3)   # the powers of √3 cancel
    print(f"  diagProdTwo = {dp2}, pMassTwo = {m2}; odd diagonal product = {dp3}, crossExp = {c3}, "
          f"pMassOdd = {m3}{' * sqrt 3' if r3 else ''}")
    print(f"  stdP 2 {n} 3 = {stdP(2, n, 3)}, stdP 3 {n} 3 = {stdP(3, n, 3)}, mass = {mass}")
    r = k - 6
    a1, a2 = 12 * 2 ** k * math.factorial(k), 2 ** r * math.factorial(r) * 5806080
    assert mass == F(1, a1) + F(1, a2)
    print(f"  mass = 1/{a1} + 1/{a2}")
