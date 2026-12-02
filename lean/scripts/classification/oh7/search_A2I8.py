"""Witnesses for `A_2 ⊥ I_{n+1}` over Z_2 (KimKimOh/Genus/TwoAdicI/A2I8*.lean, via oh8/gen_two_adic.py a2).

For each sorted list of pieces of rank n (cno4/nf.py, the same lists as `Pieces.generate n 0 n`), find
columns in Z^(n+4) with Gram matrix c^2 F (c = 1, else 3) whose first three entries add up to zero:
the search ../oh6/wsf.c with the fixed column (1, 1, 1, 0, ..., 0), so that the witnesses lie in
A_2 ⊥ I_{n+1} = {x : x_0 + x_1 + x_2 = 0}. Writes wit{n}_A2I{n+1}.json (gzip it for the generator).
Usage: cc -O2 -o wsf ../oh6/wsf.c -lm && python3 search_A2I8.py 7"""
import sys, os, json, subprocess, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'cno4'))
from nf import NF, matrix, U8
n, R = int(sys.argv[1]), int(sys.argv[1]) + 4
u = [1, 1, 1] + [0] * (R - 3)
p = subprocess.Popen(['./wsf'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
rng = random.Random(1)
def search(F, lim, scale):
    orders = [sorted(range(n), key=lambda i: (-F[i][i], i)), list(range(n)), list(range(n))[::-1],
              sorted(range(n), key=lambda i: (F[i][i], i))] + [rng.sample(range(n), n) for _ in range(8)]
    for order in orders:
        Fp = [[3] + [0] * n] + [[0] + [scale * F[a][b] for b in order] for a in order]
        p.stdin.write(f"{R} {n + 1} {lim} 0 1 1\n" + " ".join(str(x) for r in Fp for x in r) + "\n" + " ".join(map(str, u)) + "\n")
        p.stdin.flush()
        o = p.stdout.readline().split()
        if o[0] == 'OK':
            Y = list(map(int, o[1:]))
            cols = [None] * n
            for i in range(n): cols[order[i]] = Y[(i + 1) * R:(i + 2) * R]
            assert all(c[0] + c[1] + c[2] == 0 for c in cols)
            assert all(sum(a * b for a, b in zip(cols[i], cols[j])) == scale * F[i][j] for i in range(n) for j in range(n))
            return cols
    return None
out, fails = [], []
for f in NF[n]:
    F = matrix(f)
    codes = [U8.index(c) for c in f[0]] + [8 + b for b in f[1]]
    W = search(F, 2000000, 1)
    if W is not None: out.append([codes, W]); continue
    W = search(F, 50000000, 9)
    if W is not None: out.append([codes, W, 3]); continue
    fails.append(f); out.append([codes, None])
json.dump(out, open(f'wit{n}_A2I{n + 1}.json', 'w'))
print(len(out), 'fails', len(fails), fails[:10], 'c=3:', sum(len(e) > 2 for e in out))
