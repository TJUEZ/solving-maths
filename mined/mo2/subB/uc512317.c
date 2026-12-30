// MO 512317: exhaustive search over all union-closed families on a ground set of at most n points (n <= 5 here).
// Adapted from uc480370.c (copied, not edited): families are generated without repetition through their
// join-irreducible sets (scan subsets S in numeric order; S may join iff S is not already in the closure).
// Every family is evaluated without and with the empty set.
//
// (1) Literal ratio  R(F) = sum_{x in U} 2^{f_x} / (|U| 2^{|F|/2})  for separating F, minimum per |U| and per
//     with/without the empty set (U = union of F).  A counterexample to "no" needs R(F) < 1.
// (2) Lattice ratio: a family containing the empty set is a lattice L (members ordered by inclusion).  For any
//     meet-dense set P of non-top elements (P must contain every meet-irreducible) the family {S_b} with
//     S_b = {a in P : b not<= a} is union-closed and separating on P, with f_a = |L| - |down(a)|, so
//     R = avg_{a in P} 2^{|L|/2 - |down(a)|}.  We take P = meet-irreducibles + the best prefix of the other
//     non-top elements sorted by weight (this is optimal).  Since every lattice with k <= n meet-irreducibles is
//     the family of some union-closed family on k <= n points, this covers ALL lattices with at most n
//     meet-irreducibles, with any number of points.
//
// usage: ./uc n [workers worker_id]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
typedef uint64_t u64;
static int n, NS, W = 1, WID = 0;
static u64 UP[64], DOWN[64];
static u64 node = 0;
static long long nfam[2], nsepfam[2], nlat = 0;
// literal ratio: [withEmpty][|U|]
static double best[2][7], bestNP[2][7];       // overall / excluding power sets
static u64 bestF[2][7][6], bestNPF[2][7][6];  // up to 6 examples
static long long bestCnt[2][7], bestNPCnt[2][7];
// lattice ratio: [|M|]
static double lbest[7], lbestNB[7];           // overall / non-Boolean lattices
static u64 lbestF[7], lbestNBF[7]; static int lbestP[7], lbestNBP[7]; static long long lbestNBCnt[7];
static const double EPS = 1e-12;

static void upd(double r, u64 G, double *b, u64 *ex, long long *cnt) {
    if (r < *b - EPS) { *b = r; *cnt = 0; }
    if (fabs(r - *b) <= EPS) { if (*cnt < 6) ex[*cnt] = G; (*cnt)++; }
}

static void evalfam(u64 G, int withE) {
    int m = __builtin_popcountll(G);
    int U = 0; u64 T = G; while (T) { int s = __builtin_ctzll(T); T &= T - 1; U |= s; }
    int k = __builtin_popcount(U); if (k == 0) return;
    nfam[withE]++;
    u64 col[8]; int f[8], c = 0; double lhs = 0;
    for (int x = 0; x < n; x++) if (U >> x & 1) { col[c] = G & UP[1 << x]; f[c] = __builtin_popcountll(col[c]); lhs += ldexp(1.0, f[c]); c++; }
    for (int i = 0; i < c; i++) for (int j = i + 1; j < c; j++) if (col[i] == col[j]) return;  // not separating
    nsepfam[withE]++;
    double r = lhs / (k * pow(2.0, m / 2.0));
    upd(r, G, &best[withE][k], bestF[withE][k], &bestCnt[withE][k]);
    if (m != (1 << k)) upd(r, G, &bestNP[withE][k], bestNPF[withE][k], &bestNPCnt[withE][k]);
}

static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return x < y ? -1 : x > y; }

static void evallat(u64 G) {   // G contains the empty set
    int m = __builtin_popcountll(G); if (m < 2) return;
    nlat++;
    int top = 0; u64 T = G; while (T) { int s = __builtin_ctzll(T); T &= T - 1; top |= s; }
    double sumM = 0; int nM = 0; double opt[64]; int no = 0;
    T = G;
    while (T) {
        int s = __builtin_ctzll(T); T &= T - 1;
        if (s == top) continue;
        int d = __builtin_popcountll(G & DOWN[s]);
        u64 A = G & UP[s] & ~(1ULL << s), TT = A; int cnt = 0;
        while (TT) { int c = __builtin_ctzll(TT); TT &= TT - 1; if ((A & DOWN[c] & ~(1ULL << c)) == 0) cnt++; }
        double w = pow(2.0, m / 2.0 - d);
        if (cnt == 1) { sumM += w; nM++; } else opt[no++] = w;
    }
    qsort(opt, no, sizeof(double), cmpd);
    double bestavg = sumM / nM, s = sumM; int bp = nM;
    for (int i = 0; i < no; i++) { s += opt[i]; double a = s / (nM + i + 1); if (a < bestavg) { bestavg = a; bp = nM + i + 1; } }
    if (bestavg < lbest[nM] - EPS) { lbest[nM] = bestavg; lbestF[nM] = G; lbestP[nM] = bp; }
    if (m < (1 << nM)) {
        if (bestavg < lbestNB[nM] - EPS) { lbestNB[nM] = bestavg; lbestNBF[nM] = G; lbestNBP[nM] = bp; lbestNBCnt[nM] = 0; }
        if (fabs(bestavg - lbestNB[nM]) <= EPS) lbestNBCnt[nM]++;
    }
}

static void check(u64 F) { evalfam(F, 0); evalfam(F | 1ULL, 1); evallat(F | 1ULL); }

static void dfs(int idx, u64 F, int depth) {
    u64 rest = (idx >= 64) ? 0 : (~F & (~0ULL << idx));
    if (NS < 64) rest &= (1ULL << NS) - 1;
    if (!rest) {
        if (depth <= 14 && WID != 0) return;
        if (F) check(F);
        return;
    }
    int S = __builtin_ctzll(rest);
    if (depth == 14) { node++; if ((int)(node % W) != WID) return; }
    dfs(S + 1, F, depth + 1);
    u64 G = F | (1ULL << S), T = F;
    while (T) { int t = __builtin_ctzll(T); T &= T - 1; G |= 1ULL << (t | S); }
    dfs(S + 1, G, depth + 1);
}

static void printfam(u64 G) {
    printf("{");
    int first = 1; u64 T = G;
    while (T) { int s = __builtin_ctzll(T); T &= T - 1; printf(first ? "{" : ",{"); first = 0; int f1 = 1; for (int x = 0; x < n; x++) if (s >> x & 1) { printf(f1 ? "%d" : ",%d", x); f1 = 0; } printf("}"); }
    printf("}");
}

int main(int argc, char **argv) {
    n = atoi(argv[1]); if (argc > 3) { W = atoi(argv[2]); WID = atoi(argv[3]); }
    if (n < 1 || n > 5) { fprintf(stderr, "n must be 1..5\n"); return 1; }
    NS = 1 << n;
    for (int d = 0; d < NS; d++) { UP[d] = DOWN[d] = 0; for (int c = 0; c < NS; c++) { if ((c & d) == d) UP[d] |= 1ULL << c; if ((c & d) == c) DOWN[d] |= 1ULL << c; } }
    for (int e = 0; e < 2; e++) for (int k = 0; k < 7; k++) { best[e][k] = bestNP[e][k] = 1e300; bestCnt[e][k] = bestNPCnt[e][k] = 0; }
    for (int k = 0; k < 7; k++) { lbest[k] = lbestNB[k] = 1e300; }
    dfs(1, 0, 0);
    printf("n=%d worker=%d/%d families(without empty)=%lld separating=%lld  families(with empty)=%lld separating=%lld  lattices_evaluated=%lld\n",
           n, WID, W, nfam[0], nsepfam[0], nfam[1], nsepfam[1], nlat);
    for (int e = 1; e >= 0; e--) for (int k = 1; k <= n; k++) {
        printf("literal %s |U|=%d: min ratio %.12f (%lld families attain it)", e ? "with-empty   " : "without-empty", k, best[e][k], bestCnt[e][k]);
        printf(" e.g. "); printfam(bestF[e][k][0]); printf("\n");
        if (bestNP[e][k] < 1e299) { printf("        non-power-set |U|=%d: min ratio %.12f (%lld) e.g. ", k, bestNP[e][k], bestNPCnt[e][k]); printfam(bestNPF[e][k][0]); printf("\n"); }
    }
    for (int k = 1; k <= n; k++) {
        if (lbest[k] < 1e299) { printf("lattice |M|=%d: min over P of avg weight %.12f, lattice ", k, lbest[k]); printfam(lbestF[k]); printf(" |P|=%d\n", lbestP[k]); }
        if (lbestNB[k] < 1e299) { printf("        non-Boolean |M|=%d: min %.12f (%lld attain), lattice ", k, lbestNB[k], lbestNBCnt[k]); printfam(lbestNBF[k]); printf(" |P|=%d\n", lbestNBP[k]); }
    }
    return 0;
}
