"""Emit the Lean proof that I_m (m = n + 3) represents every form of rank n over Z_2, for n = 7, 8.

The block sums of pieces cover every rank (KimKimOh/Genus/Pieces.lean, `covers_fm`), and every block
sum is a permutation of a sorted one, so it suffices that I_m represents c^2 F, c odd, for each
sorted list of pieces of rank n (`gen n 0 n`). The witnesses come from search_two_adic.py and are read
from wit{n}.json.gz: a list of [codes, columns] or [codes, columns, c]; they are checked here again.

The sorted lists are split by their first pieces into a tree whose leaves have at most LEAF lists;
each leaf is a kernel check of packed witnesses (`good_leaf`), and each node combines its children
(`good_node`). Usage: python3 gen_two_adic.py n modules

With `pair`, the target is I_k ⊥ ⟨2⟩ (k = n + 2, `Pieces.dA`) instead of I_{n+3}: the witnesses are for
I_{k+2} with equal last two rows (`checkOneA`), read from ../oh6/wit{n}_I8A1.json.gz (n = 6).
Usage: python3 gen_two_adic.py n modules pair

With `a2`, the target is A_2 ⊥ I_k (k = n + 1, `Pieces.dB`): the witnesses are for I_{k+3} with first
three rows adding up to zero (`checkOneB`), read from ../oh7/wit{n}_A2I{n + 1}.json.gz (n = 7).
Usage: python3 gen_two_adic.py n modules a2"""
import gzip, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
OUT = os.path.join(ROOT, 'KimKimOh', 'Genus', 'TwoAdicI')
LEAF = 150
B, OFF = 19, 9
U8 = [1, 2, 3, 5, 6, 7, 10, 14]
BLK = [(2, 1, 2), (2, 1, 4), (4, 2, 4), (4, 2, 8)]


def rk(p):
    return 1 if p < 8 else 2


def gen(f, lo, r):
    """As `Pieces.generate`: the sorted lists of pieces >= lo of rank r (fuel f)."""
    if r == 0:
        return [[]]
    if f == 0:
        return []
    out = []
    for p in range(lo, 12):
        if rk(p) <= r:
            out += [[p] + t for t in gen(f - 1, p, r - rk(p))]
    return out


def pe(p, i, j):
    if p < 8:
        return U8[p]
    a, b, c = BLK[p - 8]
    return a if (i, j) == (0, 0) else c if (i, j) == (1, 1) else b


def ent(l, i, j):
    """As `Pieces.entry`."""
    for p in l:
        if i < rk(p):
            return pe(p, i, j) if j < rk(p) else 0
        if j < rk(p):
            return 0
        i -= rk(p); j -= rk(p)
    return 0


def pack(cols, c, n, m):
    digs = [c] + [x + OFF for col in cols for x in col]
    assert len(cols) == n and all(len(col) == m for col in cols)
    assert all(0 <= d < B for d in digs), 'digit range'
    return sum(d * B ** k for k, d in enumerate(digs))


def lean_list(pre):
    return '[' + ', '.join(map(str, pre)) + ']' if pre else '([] : List ℕ)'


def name(pre):
    return 't_' + '_'.join(map(str, pre)) if pre else 't_root'


def build(n, nmod, mode=''):
    pair, a2 = mode == 'pair', mode == 'a2'
    m = n + 4 if (pair or a2) else n + 3   # rows of the witnesses
    tag = f'I{n + 2}A1' if pair else f'A2I{n + 1}' if a2 else f'I{m}'
    src = (os.path.join(HERE, '..', 'oh6', f'wit{n}_I{n + 2}A1.json.gz') if pair else
           os.path.join(HERE, '..', 'oh7', f'wit{n}_A2I{n + 1}.json.gz') if a2 else
           os.path.join(HERE, f'wit{n}.json.gz'))
    data = json.load(gzip.open(src, 'rt'))
    if pair:
        tname, good, leaf, node, repthm = f'I_{n + 2} ⊥ ⟨2⟩', f'GoodA {n + 2}', 'goodA_leaf', 'goodA_node', 'represents_two_of_goodA'
        target, pairnote = f'(dA {n + 2})', ', for `I_' + str(m) + '` with equal last two rows'
        imp, wrap = 'PiecesW', ', and\nthe nodes below '
    elif a2:
        tname, good, leaf, node, repthm = f'A_2 ⊥ I_{n + 1}', f'GoodB {n + 1}', 'goodB_leaf', 'goodB_node', 'represents_two_of_goodB'
        target, pairnote = f'(dB {n + 1})', ', for `I_' + str(m) + '` with first three rows adding up to zero'
        imp, wrap = 'PiecesA2', ', and\nthe nodes below '
    else:
        tname, good, leaf, node, repthm = f'I_{m}', f'Good {m}', 'good_leaf', 'good_node', 'represents_two_of_good'
        target, pairnote = f'(1 : Matrix (Fin {m}) (Fin {m}) ℤ)', ''
        imp, wrap = 'Pieces', ', and the nodes\nbelow '
    wit = {}
    for e in data:
        codes, cols = e[0], e[1]
        c = e[2] if len(e) > 2 else 1
        assert cols is not None, codes
        assert c % 2 == 1
        for i in range(n):
            for j in range(n):
                assert sum(a * b for a, b in zip(cols[i], cols[j])) == c * c * ent(codes, i, j), codes
        if pair:
            assert all(col[m - 2] == col[m - 1] for col in cols), codes
        if a2:
            assert all(col[0] + col[1] + col[2] == 0 for col in cols), codes
        wit[tuple(codes)] = (cols, c)
    leaves, nodes = [], []

    def walk(pre, f, lo, r):
        forms = gen(f, lo, r)
        if len(forms) <= LEAF:
            xs = [pack(*wit[tuple(pre + t)], n, m) for t in forms]
            leaves.append((pre, f, lo, r, xs))
            return
        kids = []
        for p in range(lo, 12):
            if rk(p) <= r:
                walk(pre + [p], f - 1, p, r - rk(p))
                kids.append(p)
        nodes.append((pre, f, lo, r, kids))

    walk([], n, 0, n)
    assert sum(len(x[4]) for x in leaves) == len(gen(n, 0, n)) == len(data)
    # balance the leaves over the modules
    groups = [[] for _ in range(nmod)]
    load = [0] * nmod
    for lf in sorted(leaves, key=lambda x: -len(x[4])):
        k = load.index(min(load))
        groups[k].append(lf)
        load[k] += len(lf[4])
    os.makedirs(OUT, exist_ok=True)
    mods = []
    for k, grp in enumerate(groups):
        grp.sort(key=lambda x: x[0])
        mod = f'{tag}Checks{k}'
        mods.append(mod)
        with open(os.path.join(OUT, mod + '.lean'), 'w') as fh:
            fh.write(f'-- Generated by scripts/classification/oh8/gen_two_adic.py; do not edit.\n'
                     f'import KimKimOh.Genus.{imp}\n\n'
                     f'/-! Leaves {k + 1} of {nmod} of the checks that `{tname}` represents every form of rank {n}'
                     f' over `ℤ₂`: packed witnesses (base {B}, the scale, then the entries plus {OFF}),'
                     f' checked by the kernel (generated). -/\n\n'
                     f'namespace KimKimOh.TwoAdicI.{tag}\n\nopen Pieces\n\n')
            for pre, f, lo, r, xs in grp:
                d = 'd' + name(pre)[1:]
                fh.write(f'/-- The witnesses for the lists `{pre} ++ t`, `t ∈ generate {f} {lo} {r}`. -/\n'
                         f'def {d} : List ℕ := [\n  ' + ',\n  '.join(map(str, xs)) + ']\n\n')
                fh.write(f'set_option maxRecDepth 100000 in\n'
                         f'theorem {name(pre)} : ∀ t ∈ generate {f} {lo} {r}, {good} ({lean_list(pre)} ++ t) :=\n'
                         f'  {leaf} (B := {B}) (off := {OFF}) (n := {n}) (xs := {d}) (by decide +kernel)\n\n')
            fh.write(f'end KimKimOh.TwoAdicI.{tag}\n')
    with open(os.path.join(OUT, f'{tag}.lean'), 'w') as fh:
        fh.write('-- Generated by scripts/classification/oh8/gen_two_adic.py; do not edit.\n')
        for mod in mods:
            fh.write(f'import KimKimOh.Genus.TwoAdicI.{mod}\n')
        fh.write(f'''
/-!
# `{tname}` represents every form of rank {n} over `ℤ₂` (generated)

The sorted lists of pieces of rank {n} (`generate {n} 0 {n}`, {len(data)} lists) are split by their first
pieces; each leaf checks packed witnesses `W` with `Wᵀ W = c² F`, `c` odd (`{tag}Checks*`{pairnote}){wrap}combine the leaves (`{node}`). `rep_two` follows from `Pieces.{repthm}`.
-/

open Matrix

namespace KimKimOh.TwoAdicI.{tag}

open Pieces

''')
        for pre, f, lo, r, kids in nodes:  # children first (post-order)
            fh.write(f'theorem {name(pre)} : ∀ t ∈ generate {f} {lo} {r}, {good} ({lean_list(pre)} ++ t) :=\n'
                     f'  {node} (f := {f - 1}) (lo := {lo}) (r := {r - 1}) (pre := {lean_list(pre)})'
                     f' fun p h1 h2 h3 => by\n    interval_cases p\n')
            for p in range(lo, 12):
                if p in kids:
                    fh.write(f'    · exact {name(pre + [p])}\n')
                else:
                    fh.write('    · exact absurd h3 (by decide)\n')
            fh.write('\n')
        fh.write(f'''/-- **`{tname}` represents every form of rank {n} over `ℤ₂`.** -/
theorem rep_two (T : Matrix (Fin {n}) (Fin {n}) ℤ) (hT : Tᵀ = T) (hdet : T.det ≠ 0) :
    LocallyRepresents {target} T 2 :=
  {repthm} t_root T hT hdet

end KimKimOh.TwoAdicI.{tag}
''')
    print(n, 'leaves', len(leaves), 'nodes', len(nodes), 'module loads', load)


if __name__ == '__main__':
    build(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3] if len(sys.argv) > 3 else '')
