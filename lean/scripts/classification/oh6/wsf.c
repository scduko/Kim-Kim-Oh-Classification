/* Exact representations of a positive form F (n x n) by I_R or by E8 + I_{R-8}: columns w_0..w_{n-1}
   in Z^R with sum_k wt_k w_ik w_jk = F[i][j]. Weights: 1 on the first E coordinates (E = 0 or 8) and
   WI on the others. With E = 8 the first block is E8 in the D8+ model, scaled by 2: y = 2e, all y_k of
   one parity and sum y = 0 (mod 4); then WI = 4 and the target is 4F.
   Depth-first over the columns; each column is enumerated coordinate by coordinate with the remaining
   norm and Cauchy-Schwarz bounds on the remaining inner products. Symmetry: coordinates whose
   entries agree on all earlier columns are interchangeable (entries nonincreasing within a class),
   and outside the E8 block a coordinate on which all earlier columns vanish is nonnegative.
   Fixed columns: the first nf columns are given (they are read after F and kept); the search then
   builds the others, so the witnesses can be forced orthogonal to given vectors (e.g. (0,..,0,1,-1)
   for two equal rows, (1,1,1,0,..,0) for rows adding up to zero).
   Input (stdin), repeated: R n limit E WI nf, then F row-major, then the nf fixed columns.
   Output: "OK w..." (all columns) or "FAIL". */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>

#define MAXR 16
#define MAXN 12
static int R, n, E, WI = 1;
static long F[MAXN][MAXN];
static int W[MAXN][MAXR];
static long long nodes, limit;
static int cls[MAXN + 1][MAXR]; /* class id of coordinate k after columns < i */

static int col;            /* column being built */
static long tg[MAXN][MAXN]; /* remaining inner products of column c with earlier columns */
#define tgt tg[col]
static long sq_rest[MAXN][MAXR + 1]; /* sum_{k' >= k} W[j][k']^2 */

static int build(int k, long rem);
static int next_col(void);
#define next_col_fixed next_col

static int next_col(void) {
  if (col == n) return 1;
  /* classes after columns < col: refine cls[col-1] by W[col-1] */
  if (col == 0) for (int k = 0; k < R; k++) cls[0][k] = 0;
  else {
    for (int k = 0; k < R; k++) {
      int c = -1;
      for (int k2 = 0; k2 < k; k2++)
        if (cls[col - 1][k2] == cls[col - 1][k] && W[col - 1][k2] == W[col - 1][k]) { c = cls[col][k2]; break; }
      cls[col][k] = (c >= 0) ? c : k;
    }
  }
  for (int j = 0; j < col; j++) {
    tgt[j] = F[col][j];
    sq_rest[j][R] = 0;
    for (int k = R - 1; k >= 0; k--) sq_rest[j][k] = sq_rest[j][k + 1] + (long)(k < E ? 1 : WI) * W[j][k] * W[j][k];
  }
  return build(0, F[col][col]);
}

static int build(int k, long rem) {
  if (++nodes > limit) return 0;
  if (E && k == E) {
    long sm = 0; int par = W[col][0] & 1;
    for (int a = 0; a < E; a++) { sm += W[col][a]; if ((W[col][a] & 1) != par) return 0; }
    if (((sm % 4) + 4) % 4 != 0) return 0;
  }
  if (k == R) {
    if (rem != 0) return 0;
    for (int j = 0; j < col; j++) if (tgt[j] != 0) return 0;
    col++;
    int r = next_col();
    if (!r) col--;
    return r;
  }
  /* feasibility of remaining inner products: |tgt_j| <= sqrt(rem * sq_rest_j(k)) */
  for (int j = 0; j < col; j++) {
    double b = sqrt((double)rem * (double)sq_rest[j][k]);
    if ((double)labs(tgt[j]) > b + 1e-9) return 0;
  }
  int wk = (k < E) ? 1 : WI;
  int b = (int)floor(sqrt((double)rem / wk) + 1e-9);
  int hi = b, lo = -b;
  /* symmetry within a class: entries nonincreasing along the class */
  int prev = -1;
  for (int k2 = k - 1; k2 >= 0; k2--) if (cls[col][k2] == cls[col][k]) { prev = k2; break; }
  if (prev >= 0 && W[col][prev] < hi) hi = W[col][prev];
  /* sign symmetry: a class on which all earlier columns vanish */
  int zero = 1;
  for (int j = 0; j < col; j++) if (W[j][k] != 0) { zero = 0; break; }
  if (zero && lo < 0 && k >= E) lo = 0;
  if (lo > hi) return 0;
  for (int x = hi; x >= lo; x--) {
    long x2 = (long)wk * x * x;
    if (k < E && k > 0 && ((x - W[col][0]) & 1)) continue;
    if (x2 > rem) continue;
    W[col][k] = x;
    for (int j = 0; j < col; j++) tgt[j] -= (long)wk * x * W[j][k];
    int r = build(k + 1, rem - x2);
    for (int j = 0; j < col; j++) tgt[j] += (long)wk * x * W[j][k];
    if (r) return 1;
    if (nodes > limit) { W[col][k] = 0; return 0; }
  }
  W[col][k] = 0;
  return 0;
}

int main(void) {
  int nf;
  while (scanf("%d %d %lld %d %d %d", &R, &n, &limit, &E, &WI, &nf) == 6) {
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (scanf("%ld", &F[i][j]) != 1) return 1;
    for (int i = 0; i < n; i++) for (int k = 0; k < R; k++) W[i][k] = 0;
    for (int i = 0; i < nf; i++) for (int k = 0; k < R; k++) if (scanf("%d", &W[i][k]) != 1) return 1;
    nodes = 0;
    /* classes after the fixed columns */
    for (int k = 0; k < R; k++) cls[0][k] = 0;
    for (col = 1; col <= nf; col++)
      for (int k = 0; k < R; k++) {
        int c = -1;
        for (int k2 = 0; k2 < k; k2++)
          if (cls[col - 1][k2] == cls[col - 1][k] && W[col - 1][k2] == W[col - 1][k]) { c = cls[col][k2]; break; }
        cls[col][k] = (c >= 0) ? c : k;
      }
    col = nf;
    int ok = nf ? next_col_fixed() : next_col();
    if (ok) {
      printf("OK");
      for (int i = 0; i < n; i++) for (int k = 0; k < R; k++) printf(" %d", W[i][k]);
      printf("\n");
    } else printf("FAIL %lld\n", nodes);
    fflush(stdout);
  }
  return 0;
}
