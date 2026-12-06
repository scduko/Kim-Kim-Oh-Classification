"""Check Lemma 3.2 and enumerate the minimal sets of Theorem 1.1 of
Minimal Criteria for 3-Universality. Run with Python 3.9 or later.

For each of the four families W ⊥ K with min K ≥ t, compute the common
exceptions as in Appendix A. Use --csv PATH to write the 48 criterion sets.
The Gram code (a,b,c,u,v,w) has rows (a,u,v), (u,b,w), and (v,w,c).
"""

import argparse
import csv
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt
from typing import NamedTuple


# The six rows of Table 1, in the order used in the ancillary CSV.
COMPULSORY = ((1, 1, 1, 0, 0, 0), (1, 2, 2, 0, 0, 1), (1, 3, 3, 0, 0, 0))
A = ((1, 2, 3, 0, 0, 0), (2, 3, 3, 1, 0, 0),
     (3, 3, 3, 0, 0, 1), (3, 3, 4, 1, 1, -1))
B = ((1, 2, 3, 0, 0, 1), (2, 2, 2, 1, 0, 0), (2, 3, 3, 0, 1, 1))
C = ((1, 2, 4, 0, 0, 1), (2, 3, 3, 0, 0, 0),
     (3, 3, 4, 1, 1, 1), (3, 4, 4, 1, 1, 1))

GramCode = tuple[int, int, int, int, int, int]
Matrix = tuple[tuple[int, ...], ...]


class Family(NamedTuple):
    """A row of Lemma 3.2 with W = I_r ⊥ block and min K ≥ t."""

    name: str
    r: int
    block: Matrix
    t: int
    classes: tuple[GramCode, ...]
    # Patterns, small matrices, and exceptional matrices from Table 2.
    counts: tuple[int, int, int]


FAMILIES = (
    Family("I₄ ⊥ [2,1,4]", 4, ((2, 1), (1, 4)), 4, (COMPULSORY[2],), (63, 296, 1)),
    Family("I₃ ⊥ P₄", 3, ((2, 1, 0), (1, 2, 1), (0, 1, 4)), 4, A, (63, 296, 8)),
    Family("I₄", 4, (), 3, B, (40, 195, 8)),
    Family("I₅", 5, (), 4, C, (63, 296, 4)),
)


def gram_matrix(code):
    a, b, c, u, v, w = code
    return ((a, u, v), (u, b, w), (v, w, c))


def determinant(code):
    a, b, c, u, v, w = code
    return a*b*c + 2*u*v*w - a*w*w - b*v*v - c*u*u


def dot(x, y):
    return sum(i*j for i, j in zip(x, y))


def matvec(matrix, x):
    return tuple(dot(row, x) for row in matrix)


def patterns(t):
    """Appendix A.1. Enumerate (a,b,u,v,w) after the reduction of the input."""
    for a in range(1, t):
        for b in range(a, 5):
            for u, v in product(range(a // 2 + 1), repeat=2):
                first_w = 0 if u*v == 0 else -(b // 2)
                for w in range(first_w, b // 2 + 1):
                    yield a, b, u, v, w


def host_shells(r, block):
    """Vectors of norm at most 8 in W = I_r ⊥ block, grouped by norm."""
    size = r + len(block)
    matrix = tuple(tuple(block[i - r][j - r] if i >= r and j >= r else int(i == j)
                         for j in range(size)) for i in range(size))
    shells = [[] for _ in range(9)]
    # For these four W, (W⁻¹)_ii ≤ 1. Hence x_i² ≤ Q(x) ≤ 8 (Appendix A.4).
    for x in product(range(-2, 3), repeat=size):
        wx = matvec(matrix, x)
        norm = dot(x, wx)
        if norm <= 8:
            shells[norm].append((x, wx))
    return shells


def decreasing(entries):
    return all(x >= y for x, y in zip(entries, entries[1:]))


def second_projections(shells, b, t, r, support):
    """Yield (d,y,Wy) up to signed permutations of I_r that fix x."""
    # The component in K is zero or has norm d ≥ t.
    for d in (0, *range(t, b + 1)):
        for y, wy in shells[b - d]:
            # Within the support of x we may permute the coordinates of y.
            # On the remaining unit coordinates we may also change their signs.
            if not decreasing(y[:support]) or not decreasing(y[support:r]):
                continue
            if support < r and y[r - 1] < 0:
                continue
            yield d, y, wy


def projection_data(family):
    """Collect all (d,n,p) for each (a,b,u,v), where x,y,z lie in W,
    d = b − Q(y), n = Q(z), and p = (y,z). The residual is [d,w−p,c−n].
    """
    r, t = family.r, family.t
    shells = host_shells(r, family.block)
    data = defaultdict(set)
    for a in range(1, t):
        for x, wx in shells[a]:
            # Since a ≤ 3, signed permutations put the unit part of x in
            # the form (1,...,1,0,...,0). They preserve the block summand.
            if not decreasing(x[:r]) or x[r - 1] < 0:
                continue
            support = sum(i != 0 for i in x[:r])
            # Retain every z with an admissible pairing, including both signs
            # when its pairing with x is zero.
            zs = []
            for n, shell in enumerate(shells):
                for z, _ in shell:
                    v = dot(wx, z)
                    if 0 <= v <= a // 2:
                        zs.append((z, n, v))
            for b in range(a, 5):
                for d, y, wy in second_projections(shells, b, t, r, support):
                    u = dot(wx, y)
                    if 0 <= u <= a // 2:
                        for z, n, v in zs:
                            data[a, b, u, v].add((d, n, dot(wy, z)))
    return data


def covers_tail(t, w, entry):
    """Appendix A.2. Does this triple work for every c ≥ 8 in the pattern?"""
    d, n, p = entry
    e = w - p
    if d == 0:
        return e == 0 and 8 - n >= t
    # Completing the square bounds the residual below by (c−n−e²/d)h²
    # off the first axis. The minimum on that axis is d.
    return d >= t and d*(8 - n - t) >= e*e


@lru_cache(maxsize=None)
def allowed_residual(t, d, e, f):
    """Appendix A.3. Can two vectors in a K of minimum ≥ t have Gram [d,e,f]?"""
    delta = d*f - e*e
    if d < 0 or f < 0 or delta < 0:
        return False
    if d == e == f == 0:
        return True
    if delta == 0:
        # In rank one, R = m vvᵀ with v primitive, so gcd(d,e,f) is its
        # least positive value. This also covers a zero diagonal entry.
        return gcd(d, e, f) >= t
    if d < t or f < t:
        return False
    # Changing both signs lets us take h > 0. Completing the square gives
    # h² ≤ d(t−1)/delta for any value below t. For each h, the minimum
    # occurs at the floor or ceiling of −eh/d.
    for h in range(1, isqrt(d * (t - 1) // delta) + 1):
        lower = (-e * h) // d
        upper = -(e * h // d)
        for s in (lower, upper):
            if d*s*s + 2*e*s*h + f*h*h < t:
                return False
    return True


@lru_cache(maxsize=None)
def target_shell(code, norm):
    """All vectors of the given norm in a positive-definite ternary target."""
    a, b, c, u, v, w = code
    det = determinant(code)
    cofactors = (b*c - w*w, a*c - v*v, a*b - u*u)
    # Cauchy–Schwarz gives x_i² ≤ norm (G⁻¹)_ii = norm cofactor_ii / det.
    bounds = [isqrt(norm * cofactor // det) for cofactor in cofactors]
    matrix = gram_matrix(code)
    shell = []
    for x in product(*(range(-bound, bound + 1) for bound in bounds)):
        gx = matvec(matrix, x)
        if dot(x, gx) == norm:
            shell.append((x, gx))
    return shell


def isometric(source, target):
    """Appendix A.4. An embedding at equal determinant has index one."""
    if determinant(source) != determinant(target):
        return False
    a, b, c, u, v, w = source
    for _, gx in target_shell(target, a):
        for y, gy in target_shell(target, b):
            if dot(gx, y) != u:
                continue
            if any(dot(gx, z) == v and dot(gy, z) == w for z, _ in target_shell(target, c)):
                return True
    return False


def verify_family(family):
    """Reproduce the counts in Table 2 and identify each common exception."""
    data = projection_data(family)
    exceptions = []
    n_patterns = n_small = 0
    for a, b, u, v, w in patterns(family.t):
        entries = data[a, b, u, v]
        n_patterns += 1
        if not any(covers_tail(family.t, w, entry) for entry in entries):
            raise ValueError(f"{family.name}: no uniform witness for {(a, b, u, v, w)}")
        for c in range(b, 8):
            code = (a, b, c, u, v, w)
            # The first two leading minors are positive by the pattern bounds.
            if determinant(code) <= 0:
                continue
            n_small += 1
            if not any(allowed_residual(family.t, d, w - p, c - n) for d, n, p in entries):
                exceptions.append(code)
    counts = (n_patterns, n_small, len(exceptions))
    if counts != family.counts:
        raise ValueError(f"{family.name}: found {counts}, expected {family.counts} in Table 2")

    found = set()
    for code in exceptions:
        matches = [q for q in family.classes if isometric(code, q)]
        if len(matches) != 1:
            raise ValueError(f"{family.name}: {code} matches {matches} in Table 1")
        found.add(matches[0])
    if found != set(family.classes):
        raise ValueError(f"{family.name}: missing classes {set(family.classes) - found}")
    print(f"{family.name:13} {family.t:2} {n_patterns:9} {n_small:15} "
          f"{len(exceptions):11} {len(found):8}")


def verify_table_one():
    """Distinguish the fourteen tests and check the four minima in Appendix A.4."""
    for first, second in combinations(COMPULSORY + A + B + C, 2):
        if isometric(first, second):
            raise ValueError(f"Table 1 has isometric tests: {first} and {second}")
    for code, expected in ((A[3], 3), (B[2], 2), (C[2], 3), (C[3], 3)):
        # A basis vector realizes the smallest diagonal entry.
        minimum = next(n for n in range(1, min(code[:3]) + 1) if target_shell(code, n))
        if minimum != expected:
            raise ValueError(f"{code} has minimum {minimum}, expected {expected}")


def write_criteria_csv(path, criteria):
    with open(path, "w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(("criterion_set", "I3", "unit_plus_A2", "diagonal_1_3_3",
                         "choice_A", "choice_B", "choice_C"))
        for index, row in enumerate(criteria, 1):
            writer.writerow([index] + [" ".join(map(str, code)) for code in row])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", metavar="PATH", help="write all 48 minimal criterion sets")
    args = parser.parse_args()
    print(f"{'W':13} {'t':>2} {'Patterns':>9} {'Small matrices':>15} "
          f"{'Exceptions':>11} {'Classes':>8}")
    for family in FAMILIES:
        verify_family(family)
    verify_table_one()
    criteria = [COMPULSORY + choices for choices in product(A, B, C)]
    print(f"{len(criteria)} minimal criterion sets, each with six members")
    if args.csv:
        write_criteria_csv(args.csv, criteria)


if __name__ == "__main__":
    main()
