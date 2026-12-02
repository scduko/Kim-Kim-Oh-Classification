#!/usr/bin/env python3
"""Certificates for Lemma 3.2 of *Minimal criteria for 3-universality*.

For each of the four families `W ⊥ K` (`min K ≥ t`) this script finds

* a triple of vectors of `W` for every pattern `(a, b, u, v, w)` with `a < t`, `b ≤ 4`, valid for
  every `c ≥ 8` (the tail, condition (7) of the paper);
* for every positive-definite `Γ(a, b, c; u, v, w)` with `b ≤ c ≤ 7`, a triple whose residual
  binary matrix has rank at most one or minimum at least `t`, or an isometry with a member of the
  row;

and writes them as Lean data (`KimKimOh/UniversalityCriteria/Data.lean`). Each certificate is
checked as it is found, including the exclusion search of `UniversalityCriteria/Certificates.lean`.
With `--check` nothing is written: the script fails unless the generated text equals the committed
`Data.lean` byte for byte.

Python 3.9+, standard library only.

    python3 scripts/universality_criteria/gen_criteria.py            # write Data.lean
    python3 scripts/universality_criteria/gen_criteria.py --check    # check, compare, write nothing
"""
import argparse
import os
from itertools import product

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT, 'KimKimOh', 'UniversalityCriteria', 'Data.lean')

# Gram codes (a, b, c, u, v, w): diagonal a, b, c and upper entries u, v, w.
ROW3 = ((1, 3, 3, 0, 0, 0),)
ROW4 = ((1, 2, 3, 0, 0, 0), (2, 3, 3, 1, 0, 0), (3, 3, 3, 0, 0, 1), (3, 3, 4, 1, 1, -1))
ROW5 = ((1, 2, 3, 0, 0, 1), (2, 2, 2, 1, 0, 0), (2, 3, 3, 0, 1, 1))
ROW6 = ((1, 2, 4, 0, 0, 1), (2, 3, 3, 0, 0, 0), (3, 3, 4, 1, 1, 1), (3, 4, 4, 1, 1, 1))


def host(r, block):
    n = r + len(block)
    return [[int(i == j) if min(i, j) < r else block[i - r][j - r] for j in range(n)]
            for i in range(n)]


# name, host Gram matrix, t, row, box (bounds on the coordinates of vectors of norm at most 8)
FAMILIES = (
    ('3', host(4, ((2, 1), (1, 4))), 4, ROW3),
    ('4', host(3, ((2, 1, 0), (1, 2, 1), (0, 1, 4))), 4, ROW4),
    ('5', host(4, ()), 3, ROW5),
    ('6', host(5, ()), 4, ROW6),
)

# The probes of the exclusion search (`probes` in UniversalityCriteria/Certificates.lean).
PROBES = ((1, 0), (0, 1), (1, 1), (1, -1), (1, 2), (1, -2), (2, 1), (2, -1))
BOX = 6  # the box of `rank2MinBox`


def gram(code):
    a, b, c, u, v, w = code
    return [[a, u, v], [u, b, w], [v, w, c]]


def det(code):
    a, b, c, u, v, w = code
    return a * b * c + 2 * u * v * w - a * w * w - b * v * v - c * u * u


def dot(x, y):
    return sum(i * j for i, j in zip(x, y))


def mulvec(G, x):
    return tuple(dot(r, x) for r in G)


def shells(G, top):
    """Vectors of norm at most `top`, with their images under G, by norm."""
    out = [[] for _ in range(top + 1)]
    for x in product(range(-2, 3), repeat=len(G)):
        gx = mulvec(G, x)
        q = dot(x, gx)
        if q <= top:
            out[q].append((x, gx))
    return out


def weight(*vs):
    return (sum(abs(c) for v in vs for c in v), tuple(tuple(-c for c in v) for v in vs))


def patterns(t):
    for a in range(1, t):
        for b in range(a, 5):
            for u in range(a // 2 + 1):
                for v in range(a // 2 + 1):
                    for w in range(-(b // 2), b // 2 + 1):
                        if u * v == 0 and w < 0:
                            continue
                        yield a, b, u, v, w


def tail_ok(t, d, e, n):
    return (d == 0 and e == 0 and t + n <= 8) or (t <= d and e * e <= d * (8 - n - t))


def bin_min_box(t, d, e, f):
    """`rank2MinBox`: the form [d, e, f] is positive definite with minimum at least t."""
    delta = d * f - e * e
    if not (0 < d and 0 < delta):
        return False
    if not (t * d <= delta * (BOX + 1) ** 2 and t * f <= delta * (BOX + 1) ** 2):
        return False
    for s in range(-BOX, BOX + 1):
        for h in range(-BOX, BOX + 1):
            if (s, h) != (0, 0) and d * s * s + 2 * e * s * h + f * h * h < t:
                return False
    return True


def rank_one(t, d, e, f):
    """(m, i, j) with [d, e, f] = m (i, j)ᵀ(i, j) and m ≥ t, or None. Rank zero is (t, 0, 0)."""
    if d == e == f == 0:
        return (t, 0, 0)
    if d < 0 or f < 0 or d * f != e * e:
        return None
    for m in range(t, max(d, f) + 1):
        for i in range(0, 4):
            for j in range(-3, 4):
                if d == m * i * i and e == m * i * j and f == m * j * j:
                    return (m, i, j)
    return None


def triples(G, sh, a, b, u, v, top):
    """Triples (x, y, z) of host vectors with Q(x) = a, (x, y) = u, (x, z) = v, Q(y) ≤ b,
    Q(z) ≤ top, lightest first."""
    xs = sorted(sh[a], key=lambda p: weight(p[0]))
    for x, gx in xs:
        ys = sorted((p for q in range(b + 1) for p in sh[q] if dot(gx, p[0]) == u),
                    key=lambda p: weight(p[0]))
        zs = sorted((p for q in range(top + 1) for p in sh[q] if dot(gx, p[0]) == v),
                    key=lambda p: weight(p[0]))
        for y, gy in ys:
            for z, gz in zs:
                yield x, y, z, dot(y, gy), dot(z, gz), dot(gy, z)
        # one canonical x suffices in practice; fall through to the others if not


def find_tail(G, sh, t, pat):
    a, b, u, v, w = pat
    for x, y, z, qy, qz, p in triples(G, sh, a, b, u, v, 8):
        if tail_ok(t, b - qy, w - p, qz):
            return x, y, z
    raise ValueError(('no tail certificate', pat))


def find_small(G, sh, t, code):
    a, b, c, u, v, w = code
    best = None
    for x, y, z, qy, qz, p in triples(G, sh, a, b, u, v, c):
        d, e, f = b - qy, w - p, c - qz
        r1 = rank_one(t, d, e, f)
        if r1 is not None:
            return ('r1', x, y, z) + r1
        if best is None and bin_min_box(t, d, e, f):
            best = ('r2', x, y, z)
    return best


def find_iso(code, row):
    """An isometry X (columns), with inverse Y, from Γ(code) onto a member of the row."""
    G = gram(code)
    for k, target in enumerate(row):
        if det(target) != det(code):
            continue
        T = gram(target)
        vecs = [x for x in product(range(-3, 4), repeat=3)]
        cols = [[x for x in vecs if dot(x, mulvec(G, x)) == T[i][i]] for i in range(3)]
        for x0 in cols[0]:
            g0 = mulvec(G, x0)
            for x1 in cols[1]:
                if dot(g0, x1) != T[0][1]:
                    continue
                g1 = mulvec(G, x1)
                for x2 in cols[2]:
                    if dot(g0, x2) != T[0][2] or dot(g1, x2) != T[1][2]:
                        continue
                    X = [[x0[i], x1[i], x2[i]] for i in range(3)]
                    dX = (X[0][0] * (X[1][1] * X[2][2] - X[1][2] * X[2][1])
                          - X[0][1] * (X[1][0] * X[2][2] - X[1][2] * X[2][0])
                          + X[0][2] * (X[1][0] * X[2][1] - X[1][1] * X[2][0]))
                    assert dX in (1, -1)
                    adj = [[(X[(j + 1) % 3][(i + 1) % 3] * X[(j + 2) % 3][(i + 2) % 3]
                             - X[(j + 1) % 3][(i + 2) % 3] * X[(j + 2) % 3][(i + 1) % 3])
                            for j in range(3)] for i in range(3)]
                    Y = [[dX * adj[i][j] for j in range(3)] for i in range(3)]
                    for i in range(3):
                        for j in range(3):
                            assert sum(Y[i][p] * X[p][j] for p in range(3)) == int(i == j)
                    # columns of X, rows of Y
                    return k, [list(x0), list(x1), list(x2)], Y
    return None


def excluded(G, sh, t, code):
    """The exclusion search of `exclusionL`: every candidate triple has a bad residual."""
    a, b, c, u, v, w = code
    assert a < t
    count = 0
    for x, gx in sh[a]:
        ys = [p for q in range(b + 1) for p in sh[q] if dot(p[0], gx) == u]
        zs = [p for q in range(c + 1) for p in sh[q] if dot(p[0], gx) == v]
        for y, gy in ys:
            d = b - dot(y, gy)
            for z, gz in zs:
                e, f = w - dot(z, gy), c - dot(z, gz)
                count += 1
                if not any(q < 0 or 0 < q < t
                           for q in (d * s * s + 2 * e * s * h + f * h * h for s, h in PROBES)):
                    return None
    return count


def lean_list(v):
    return '[' + ', '.join(str(c) for c in v) + ']'


def lean_mat(M):
    return '[' + ', '.join(lean_list(r) for r in M) + ']'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true',
                        help='compare with the committed Data.lean instead of writing it')
    args = parser.parse_args()
    out = ['-- Generated by scripts/universality_criteria/gen_criteria.py; do not edit.',
           'import KimKimOh.UniversalityCriteria.Certificates', '',
           '/-!', '# Certificates for Lemma 3.2 (generated)', '',
           'For each family `W ⊥ K` (`min K ≥ t`): `gram_i` holds the rows of the Gram matrix of `W`,',
           '`rows_i` the Gram matrices of the row, `tail_i`, for every pattern `(a, b, u, v, w)`, a',
           'triple of vectors of `W` valid for all `c ≥ 8`, and `small_i` a certificate for every',
           'positive-definite `Γ(a, b, c; u, v, w)` with `b ≤ c ≤ 7`.',
           '-/', '', 'namespace KimKimOh.UniversalityCriteria', '']
    for name, G, t, row in FAMILIES:
        sh = shells(G, 8)
        tails, smalls, excs, r1s, r2s = [], [], [], 0, 0
        for pat in patterns(t):
            x, y, z = find_tail(G, sh, t, pat)
            tails.append((pat, x, y, z))
            a, b, u, v, w = pat
            for c in range(b, 8):
                code = (a, b, c, u, v, w)
                if det(code) <= 0:
                    continue
                cert = find_small(G, sh, t, code)
                if cert is None:
                    iso = find_iso(code, row)
                    if iso is None:
                        raise ValueError(('no certificate', name, code))
                    excs.append(code)
                    smalls.append((code, ('iso',) + iso))
                else:
                    r1s += cert[0] == 'r1'
                    r2s += cert[0] == 'r2'
                    smalls.append((code, cert))
        counts = [excluded(G, sh, t, code) for code in row]
        if None in counts:
            raise ValueError(('exclusion fails', name, counts))
        print(f'family {name}: {len(tails)} patterns, {len(smalls)} small matrices '
              f'({r1s} of rank ≤ 1, {r2s} of rank 2, {len(excs)} exceptions), '
              f'exclusion triples {counts}')
        out.append(f'/-- The rows of the Gram matrix of the host of family {name}. -/')
        out.append(f'def gram{name} : List (List ℤ) := {lean_mat(G)}')
        out.append('')
        out.append(f'/-- The Gram matrices of the row of family {name}. -/')
        out.append(f'def rows{name} : List (List (List ℤ)) := '
                   f'[{", ".join(lean_mat(gram(code)) for code in row)}]')
        out.append('')
        out.append(f'/-- The tail certificates of family {name}. -/')
        out.append(f'def tail{name} : List (Pattern × List ℤ × List ℤ × List ℤ) := [')
        out.append(',\n'.join(
            f'  (({", ".join(map(str, pat))}), {lean_list(x)}, {lean_list(y)}, {lean_list(z)})'
            for pat, x, y, z in tails) + ']')
        out.append('')
        out.append(f'/-- The certificates of family {name} for `c ≤ 7`. -/')
        out.append(f'def small{name} : List (Code × SCertificate) := [')
        lines = []
        for code, cert in smalls:
            key = '(' + ', '.join(map(str, code)) + ')'
            if cert[0] == 'r1':
                _, x, y, z, m, i, j = cert
                lines.append(f'  ({key}, .r1 {lean_list(x)} {lean_list(y)} {lean_list(z)} '
                             f'{m} {i} ({j}))')
            elif cert[0] == 'r2':
                _, x, y, z = cert
                lines.append(f'  ({key}, .r2 {lean_list(x)} {lean_list(y)} {lean_list(z)})')
            else:
                _, k, X, Y = cert
                lines.append(f'  ({key}, .iso {k} {lean_mat(X)} {lean_mat(Y)})')
        out.append(',\n'.join(lines) + ']')
        out.append('')
    out.append('end KimKimOh.UniversalityCriteria')
    text = '\n'.join(out) + '\n'
    if args.check:
        with open(OUT, encoding='utf-8') as stream:
            same = stream.read() == text
        print(f'{os.path.relpath(OUT, ROOT)}: ' + ('identical' if same else 'DIFFERS from the generated text'))
        if not same:
            raise SystemExit(1)
    else:
        with open(OUT, 'w', encoding='utf-8') as stream:
            stream.write(text)
        print('wrote', os.path.relpath(OUT, ROOT))


if __name__ == '__main__':
    main()
