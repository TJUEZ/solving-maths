// MO 512317, lattice view: exhaustive generation of all finite lattices up to MAXM elements (up to isomorphism)
// and, for each, the best possible ratio over all point sets P.
//
// A union-closed family containing the empty set is a lattice L (m = |L| members, ordered by inclusion) with a
// set P of non-top elements containing every meet-irreducible; the family is S_b = {a in P : b not<= a}, it is
// separating, |U| = |P| and f_a = m - |down(a)|.  Hence  LHS/RHS = avg_{a in P} 2^{m/2 - |down(a)|}.
// Phi(L) = min over P = meet-irreducibles + best prefix of the remaining non-top elements sorted by weight.
// A counterexample to the question's "no" exists iff Phi(L) < 1 for some lattice L.
//
// Generation: removing a meet-irreducible element from a lattice leaves a lattice, so every lattice with m+1
// elements arises from one with m elements by adding an element z with a unique upper cover z* and with
// down(z) \ {z} = D, a down-set of L inside down(z*) \ {z*}.  L + z is a lattice iff
//   (J) x, y in D  =>  x v y in D or x v y = z*,
//   (M) for every x not >= z*, D cap down(x) has a largest element,
//   and D is nonempty unless z* is the bottom.
// Isomorphic copies are removed with a canonical form: colour refinement on (colour, colours below, colours
// above), then individualisation/refinement search taking the lexicographically least relabelled down-set
// matrix; when branching, only one element per twin class is tried (twins are swapped by an automorphism).
// The counts are checked against OEIS A006966.
//
// usage: ./lat MAXM
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#define MX 20
typedef uint32_t msk;

// ---------- canonical form ----------
static int CM; static msk Cdn[MX], Cup[MX]; static int Ctwinrep[MX];
static msk bestcert[MX]; static int havebest;

static int sigcmp_len;
static int sigs[MX][2 * MX + 4];
static int cmpsig(const void *a, const void *b) {
    const int *x = sigs[*(const int *)a], *y = sigs[*(const int *)b];
    for (int i = 0; i < sigcmp_len; i++) if (x[i] != y[i]) return x[i] < y[i] ? -1 : 1;
    return 0;
}
static int cmpint(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }

static int refine(int *col) {   // returns number of colours
    int m = CM, ncol = -1;
    for (;;) {
        sigcmp_len = 2 * m + 3;
        for (int x = 0; x < m; x++) {
            int *s = sigs[x], k = 0, tb[MX], nb = 0, ta[MX], na = 0;
            for (int y = 0; y < m; y++) if (y != x) { if (Cdn[x] >> y & 1) tb[nb++] = col[y]; if (Cup[x] >> y & 1) ta[na++] = col[y]; }
            qsort(tb, nb, sizeof(int), cmpint); qsort(ta, na, sizeof(int), cmpint);
            s[k++] = col[x]; s[k++] = nb; for (int i = 0; i < nb; i++) s[k++] = tb[i]; s[k++] = -1;
            for (int i = 0; i < na; i++) s[k++] = ta[i];
            while (k < sigcmp_len) s[k++] = -2;
        }
        int idx[MX]; for (int x = 0; x < m; x++) idx[x] = x;
        qsort(idx, m, sizeof(int), cmpsig);
        int nc[MX], r = 0;
        for (int i = 0; i < m; i++) { if (i > 0 && cmpsig(&idx[i - 1], &idx[i]) != 0) r++; nc[idx[i]] = r; }
        int newn = r + 1;
        for (int x = 0; x < m; x++) col[x] = nc[x];
        if (newn == ncol) return newn;
        ncol = newn;
    }
}

static void search(int *col0) {
    int col[MX]; memcpy(col, col0, sizeof(int) * CM);
    int nc = refine(col);
    int m = CM;
    if (nc == m) {
        msk cert[MX];
        for (int x = 0; x < m; x++) { msk c = 0; for (int y = 0; y < m; y++) if (Cdn[x] >> y & 1) c |= (msk)1 << col[y]; cert[col[x]] = c; }
        int better = !havebest;
        if (!better) for (int i = 0; i < m; i++) { if (cert[i] != bestcert[i]) { better = cert[i] < bestcert[i]; break; } }
        if (better) { memcpy(bestcert, cert, sizeof(msk) * m); havebest = 1; }
        return;
    }
    // first colour class with >= 2 elements
    int cnt[MX] = {0}; for (int x = 0; x < m; x++) cnt[col[x]]++;
    int c = 0; while (cnt[c] < 2) c++;
    int tried[MX], nt = 0;
    for (int x = 0; x < m; x++) if (col[x] == c) {
        int skip = 0; for (int t = 0; t < nt; t++) if (Ctwinrep[tried[t]] == Ctwinrep[x]) { skip = 1; break; }
        if (skip) continue;
        tried[nt++] = x;
        int nc2[MX]; for (int y = 0; y < m; y++) nc2[y] = 2 * col[y] + ((col[y] == c && y != x) ? 1 : 0);
        search(nc2);
    }
}

static void canon(int m, const msk *dn, msk *out) {
    CM = m;
    for (int x = 0; x < m; x++) Cdn[x] = dn[x];
    for (int x = 0; x < m; x++) { Cup[x] = 0; for (int y = 0; y < m; y++) if (dn[y] >> x & 1) Cup[x] |= (msk)1 << y; }
    for (int x = 0; x < m; x++) {
        Ctwinrep[x] = x;
        for (int y = 0; y < x; y++) if ((Cdn[x] & ~((msk)1 << x)) == (Cdn[y] & ~((msk)1 << y)) && (Cup[x] & ~((msk)1 << x)) == (Cup[y] & ~((msk)1 << y))) { Ctwinrep[x] = Ctwinrep[y]; break; }
    }
    int col[MX] = {0};
    havebest = 0; search(col);
    memcpy(out, bestcert, sizeof(msk) * m);
}

// ---------- storage per level with hash set ----------
typedef struct { int m; long long n, cap; msk *d; long long *ht; long long hcap; } Level;
static uint64_t hcert(const msk *c, int m) { uint64_t h = 1469598103934665603ULL; for (int i = 0; i < m; i++) { h ^= c[i]; h *= 1099511628211ULL; h ^= h >> 29; } return h; }
static void lvl_init(Level *L, int m) { L->m = m; L->n = 0; L->cap = 1024; L->d = malloc(L->cap * m * sizeof(msk)); L->hcap = 2048; L->ht = malloc(L->hcap * sizeof(long long)); for (long long i = 0; i < L->hcap; i++) L->ht[i] = -1; }
static int lvl_add(Level *L, const msk *c) {   // returns 1 if new
    int m = L->m;
    if (2 * (L->n + 1) > L->hcap) {
        long long nh = L->hcap * 2; long long *t = malloc(nh * sizeof(long long)); for (long long i = 0; i < nh; i++) t[i] = -1;
        for (long long i = 0; i < L->n; i++) { uint64_t h = hcert(L->d + i * m, m) & (nh - 1); while (t[h] >= 0) h = (h + 1) & (nh - 1); t[h] = i; }
        free(L->ht); L->ht = t; L->hcap = nh;
    }
    uint64_t h = hcert(c, m) & (L->hcap - 1);
    while (L->ht[h] >= 0) { if (memcmp(L->d + L->ht[h] * m, c, m * sizeof(msk)) == 0) return 0; h = (h + 1) & (L->hcap - 1); }
    if (L->n == L->cap) { L->cap *= 2; L->d = realloc(L->d, L->cap * m * sizeof(msk)); }
    memcpy(L->d + L->n * m, c, m * sizeof(msk)); L->ht[h] = L->n; L->n++;
    return 1;
}

// ---------- evaluation ----------
static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return x < y ? -1 : x > y; }
static double phi(int m, const msk *dn, int *nM, int *nP) {
    msk up[MX]; for (int x = 0; x < m; x++) { up[x] = 0; for (int y = 0; y < m; y++) if (dn[y] >> x & 1) up[x] |= (msk)1 << y; }
    double sumM = 0, opt[MX]; int cM = 0, no = 0;
    for (int x = 0; x < m; x++) {
        msk U = up[x] & ~((msk)1 << x);
        if (!U) continue;   // top
        int covers = 0; msk T = U;
        while (T) { int y = __builtin_ctz(T); T &= T - 1; if ((dn[y] & U) == ((msk)1 << y)) covers++; }
        double w = pow(2.0, m / 2.0 - __builtin_popcount(dn[x]));
        if (covers == 1) { sumM += w; cM++; } else opt[no++] = w;
    }
    qsort(opt, no, sizeof(double), cmpd);
    double best = sumM / cM, s = sumM; int bp = cM;
    for (int i = 0; i < no; i++) { s += opt[i]; double a = s / (cM + i + 1); if (a < best) { best = a; bp = cM + i + 1; } }
    *nM = cM; *nP = bp; return best;
}

static void printlat(int m, const msk *dn) {
    printf("[");
    for (int x = 0; x < m; x++) { printf(x ? " " : ""); printf("%d:{", x); int f = 1; for (int y = 0; y < m; y++) if (y != x && (dn[x] >> y & 1)) { printf(f ? "%d" : ",%d", y); f = 0; } printf("}"); }
    printf("]");
}

int main(int argc, char **argv) {
    int MAXM = atoi(argv[1]); if (MAXM < 2 || MAXM > MX) return 1;
    static const long long oeis[] = {1, 1, 1, 1, 2, 5, 15, 53, 222, 1078, 5994, 37622, 262776, 2018305, 16873364, 152233518};
    clock_t t0 = clock();
    Level cur; lvl_init(&cur, 1); { msk d0 = 1; lvl_add(&cur, &d0); }
    for (int m = 1; m < MAXM; m++) {
        Level nxt; lvl_init(&nxt, m + 1);
        long long cand = 0;
        for (long long li = 0; li < cur.n; li++) {
            const msk *dn = cur.d + li * m;
            msk up[MX]; for (int x = 0; x < m; x++) { up[x] = 0; for (int y = 0; y < m; y++) if (dn[y] >> x & 1) up[x] |= (msk)1 << y; }
            int bottom = -1; for (int x = 0; x < m; x++) if (__builtin_popcount(dn[x]) == 1) bottom = x;
            int join[MX][MX];
            for (int x = 0; x < m; x++) for (int y = 0; y < m; y++) {
                msk U = up[x] & up[y]; int j = -1; msk T = U;
                while (T) { int e = __builtin_ctz(T); T &= T - 1; if ((U & ~up[e]) == 0) { j = e; break; } }
                join[x][y] = j;
            }
            // elements sorted by size of down-set (a linear extension)
            int ord[MX], no = 0;
            for (int s = 1; s <= m; s++) for (int x = 0; x < m; x++) if (__builtin_popcount(dn[x]) == s) ord[no++] = x;
            for (int zs = 0; zs < m; zs++) {
                msk Q = dn[zs] & ~((msk)1 << zs);
                // enumerate down-sets D of L inside Q, via a stack over ord[]
                int qe[MX], nq = 0; for (int i = 0; i < m; i++) if (Q >> ord[i] & 1) qe[nq++] = ord[i];
                // iterative enumeration over 2^nq with pruning by down-closure
                // recursive lambda via explicit stack
                msk Dst[MX + 1]; int pos[MX + 1]; int depth = 0; Dst[0] = 0; pos[0] = 0;
                // simple recursion emulation: choices at each element: exclude (0) then include (1)
                int choice[MX + 1]; choice[0] = -1;
                while (depth >= 0) {
                    if (depth == nq) {
                        msk D = Dst[depth];
                        int ok = 1;
                        if (D == 0 && zs != bottom) ok = 0;
                        if (ok) { // (J)
                            msk T1 = D;
                            while (T1 && ok) { int x = __builtin_ctz(T1); T1 &= T1 - 1; msk T2 = D; while (T2) { int y = __builtin_ctz(T2); T2 &= T2 - 1; int j = join[x][y]; if (!((D >> j) & 1) && j != zs) { ok = 0; break; } } }
                        }
                        if (ok) { // (M)
                            for (int x = 0; x < m && ok; x++) {
                                if (dn[x] >> zs & 1) continue;   // x >= z*
                                msk Dx = D & dn[x]; if (!Dx) continue;
                                int has = 0; msk T = Dx; while (T) { int e = __builtin_ctz(T); T &= T - 1; if ((Dx & ~dn[e]) == 0) { has = 1; break; } }
                                if (!has) ok = 0;
                            }
                        }
                        if (ok) {
                            cand++;
                            msk nd[MX]; for (int x = 0; x < m; x++) nd[x] = dn[x] | ((dn[x] >> zs & 1) ? ((msk)1 << m) : 0);
                            nd[m] = D | ((msk)1 << m);
                            msk c[MX]; canon(m + 1, nd, c);
                            lvl_add(&nxt, c);
                        }
                        depth--; continue;
                    }
                    // advance choice at this depth
                    choice[depth]++;
                    if (choice[depth] > 1) { depth--; continue; }
                    int x = qe[depth];
                    if (choice[depth] == 0) { Dst[depth + 1] = Dst[depth]; }
                    else {
                        msk below = dn[x] & ~((msk)1 << x);
                        if ((below & ~Dst[depth]) != 0) continue;   // not down-closed
                        Dst[depth + 1] = Dst[depth] | ((msk)1 << x);
                    }
                    depth++; choice[depth] = -1;
                }
            }
        }
        // evaluate the new level
        double best = 1e300, bestNB = 1e300; long long ibest = -1, ibestNB = -1, nbelow = 0; int bM = 0, bP = 0, bMNB = 0, bPNB = 0;
        double hist[6] = {1.0001, 1.07, 1.1, 1.2, 1.5, 2.0}; long long hc[6] = {0};
        for (long long i = 0; i < nxt.n; i++) {
            int nM, nP; double v = phi(m + 1, nxt.d + i * (m + 1), &nM, &nP);
            if (v < 1 - 1e-12) nbelow++;
            for (int h = 0; h < 6; h++) if (v < hist[h]) hc[h]++;
            if (v < best) { best = v; ibest = i; bM = nM; bP = nP; }
            int boolean = (m + 1) == (1 << nM);
            if (!boolean && v < bestNB) { bestNB = v; ibestNB = i; bMNB = nM; bPNB = nP; }
        }
        printf("m=%d lattices=%lld (OEIS %lld) candidates=%lld  min Phi=%.12f (|M|=%d,|P|=%d)  min non-Boolean Phi=%.12f (|M|=%d,|P|=%d)  "
               "#Phi<1: %lld  #Phi<1.07: %lld  #<1.1: %lld  #<1.2: %lld  time=%.1fs\n",
               m + 1, nxt.n, (m + 1 < 16) ? oeis[m + 1] : -1LL, cand, best, bM, bP, bestNB, bMNB, bPNB, nbelow, hc[1], hc[2], hc[3],
               (double)(clock() - t0) / CLOCKS_PER_SEC);
        if (ibestNB >= 0) { printf("   best non-Boolean lattice (element: elements below it): "); printlat(m + 1, nxt.d + ibestNB * (m + 1)); printf("\n"); }
        fflush(stdout);
        free(cur.d); free(cur.ht); cur = nxt;
    }
    return 0;
}
