"""Local witness tables for binaries in a quinary host G (see KimKimOh/Genus/LocalGeneric.lean)."""
import itertools

def right_inverse(cols, p):
    """Y (5 x k) with Xᵀ Y = 1 (mod p), X = [cols] (k columns)."""
    k = len(cols)
    for rows in itertools.combinations(range(5), k):
        A = [[cols[i][r] % p for r in rows] for i in range(k)]
        # invert A mod p (Gauss)
        M = [A[i][:] + [int(i == j) for j in range(k)] for i in range(k)]
        ok = True
        for c in range(k):
            piv = next((r for r in range(c, k) if M[r][c] % p), None)
            if piv is None: ok = False; break
            M[c], M[piv] = M[piv], M[c]
            inv = pow(M[c][c], -1, p)
            M[c] = [(x * inv) % p for x in M[c]]
            for r in range(k):
                if r != c and M[r][c]:
                    f = M[r][c]; M[r] = [(x - f * y) % p for x, y in zip(M[r], M[c])]
        if not ok: continue
        Ainv = [row[k:] for row in M]
        Y = [[0] * k for _ in range(5)]
        for a, r in enumerate(rows):
            Y[r] = [Ainv[a][j] for j in range(k)]
        for i in range(k):
            for j in range(k):
                assert sum(cols[i][r] * Y[r][j] for r in range(5)) % p == (1 if i == j else 0)
        return Y
    return None

def mv(G, v): return [sum(G[i][j] * v[j] for j in range(5)) for i in range(5)]

def table2(G):
    vecs = []
    for v in itertools.product(range(4), repeat=5):
        Gv = mv(G, v)
        g2 = tuple(t % 2 for t in Gv)
        if not any(g2): continue
        vecs.append((v, Gv, g2, sum(v[i] * Gv[i] for i in range(5)) % 8))
    by = {}
    for t in vecs: by.setdefault(t[3], []).append(t)
    out = []
    for a in range(8):
        for b in range(4):
            for c in range(8):
                wit = None
                for (x, Gx, gx, _) in by.get(a, []):
                    for (y, Gy, gy, _) in by.get(c, []):
                        if gy != gx and sum(x[i] * Gy[i] for i in range(5)) % 4 == b:
                            wit = (x, y, gx, gy); break
                    if wit: break
                if wit:
                    x, y, gx, gy = wit
                    Y = right_inverse([list(gx), list(gy)], 2)
                    X = [[x[i], y[i]] for i in range(5)]
                    out.append((0, [e for r in X for e in r], [e for r in Y for e in r]))
                else:
                    if a % 4 == 0 and b % 2 == 0: tag = 1
                    elif c % 4 == 0 and b % 2 == 0: tag = 2
                    elif (a + b) % 2 == 0 and (b + c) % 2 == 0 and (a + 2 * b + c) % 4 == 0: tag = 3
                    else: raise ValueError(('dyadic', a, b, c))
                    out.append((tag, [], []))
    return out

def seeds(G, p, need_zero):
    vecs = []
    for v in itertools.product(range(p), repeat=5):
        Gv = [t % p for t in mv(G, v)]
        if not any(Gv): continue
        vecs.append((v, Gv, sum(v[i] * Gv[i] for i in range(5)) % p))
    def indep(u, w): return any((u[i] * w[j] - u[j] * w[i]) % p for i in range(5) for j in range(i + 1, 5))
    out = []
    for a in range(p):
        for b in range(p):
            for c in range(p):
                if (a, b, c) == (0, 0, 0) and not need_zero:
                    out.append(([], [])); continue
                wit = None
                for (x, Gx, qa) in vecs:
                    if qa != a: continue
                    for (y, Gy, qc) in vecs:
                        if qc == c and sum(x[i] * Gy[i] for i in range(5)) % p == b and indep(Gx, Gy):
                            wit = (x, y, Gx, Gy); break
                    if wit: break
                if not wit: raise ValueError(('seed', p, a, b, c))
                x, y, Gx, Gy = wit
                Yr = right_inverse([Gx, Gy], p)
                X = [[x[i], y[i]] for i in range(5)]
                Y = [[Yr[r][j] for r in range(5)] for j in range(2)]   # 2 x 5
                out.append(([e for r in X for e in r], [e for r in Y for e in r]))
    return out

def precision(Jd, p):
    """Tagged entries for C = p C1, C1 != 0 mod p: a superlattice direction (1, l) (tag l + 1) or
    (0, 1) (tag p + 1) isotropic for C1, or a witness (tag 0) X (mod p^2), Y."""
    pp = p * p
    def Q(v): return sum(Jd[i] * v[i] * v[i] for i in range(5)) % pp
    def B(u, v): return sum(Jd[i] * u[i] * v[i] for i in range(5)) % pp
    base = [v for v in itertools.product(range(p), repeat=5) if any(v) and Q(v) % p == 0]
    shifts = [tuple(p * c if i == j else 0 for i in range(5)) for j in range(5) for c in range(p)] + [(0,) * 5]
    need = []
    out = {}
    for a in range(p):
        for b in range(p):
            for c in range(p):
                if (a, b, c) == (0, 0, 0): continue
                tag = None
                for l in range(p):
                    if (a + 2 * b * l + c * l * l) % p == 0: tag = l + 1; break
                if tag is None and c % p == 0: tag = p + 1
                if tag is not None: out[(a, b, c)] = (tag, [], [])
                else: need.append((a, b, c))
    found = {}
    if need:
        pairs = []
        for x0 in base:
            for y0 in base:
                if B(x0, y0) % p: continue
                if not any((x0[i] * y0[j] - x0[j] * y0[i]) % p for i in range(5) for j in range(i + 1, 5)): continue
                pairs.append((x0, y0))
        for (x0, y0) in pairs:
            if all(t in found for t in need): break
            for z in shifts:
                x = tuple(x0[i] + z[i] for i in range(5))
                qa = Q(x)
                for w in shifts:
                    y = tuple(y0[i] + w[i] for i in range(5))
                    qc = Q(y); qb = B(x, y)
                    key = (qa // p, qb // p, qc // p)
                    if key in need and key not in found: found[key] = (x, y)
        for t in need:
            if t not in found: raise ValueError(('precision', p, t))
            x, y = found[t]
            Y = right_inverse([list(x), list(y)], p)
            X = [[x[i], y[i]] for i in range(5)]
            out[t] = (0, [e for r in X for e in r], [e for r in Y for e in r])
    res = []
    for a in range(p):
        for b in range(p):
            for c in range(p):
                res.append(out.get((a, b, c), (0, [], [])))
    return res

if __name__ == '__main__':
    G = [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,2,0],[0,0,0,0,3]]
    t = precision([1, 1, 1, 2, 3], 3)
    print('prec ok', len(t))
    s = seeds(G, 3, False); print('seeds ok', len(s))
    w = table2(G); print('dyadic ok', len(w))
