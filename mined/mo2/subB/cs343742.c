// MO 343742: for each partition lambda of n, count the conjugacy classes mu of S_n that separate lambda, i.e.
// omega_lambda(mu) != omega_nu(mu) for every nu != lambda, where omega_lambda(mu) = |C_mu| chi_lambda(mu) / chi_lambda(1).
// Within one column mu the factor |C_mu| is common, so we compare the rationals chi_lambda(mu)/dim_lambda.
//
// Character values: the column mu of the character table is the coefficient vector of p_mu in the Schur basis.
// It is built by multiplying power sums p_r (Murnaghan-Nakayama: p_r s_nu = sum over r-rim hooks added to nu of
// (-1)^height s_lambda; on the abacus with n beads this moves one bead r steps up, the sign is (-1)^(beads jumped)).
// The parts of mu are added in non-decreasing order along a trie, so every prefix product is computed once.
// All arithmetic is exact in __int128 (|chi| <= dim <= sqrt(n!) < 2^108 for n <= 50).
// Equal values are found by hashing chi * dim^{-1} mod p = 2^61-1; every residue class of size >= 2 is then
// verified exactly by cross-multiplication (__int128 for n <= 33, 256-bit beyond). Unique residue => unique value.
// Checks: sum_lambda dim^2 = n! and, for every column, sum_lambda chi^2 = z_mu (exact for n <= 33, mod 2^128 beyond).
// Threads: the trie nodes that first reach size >= n/2 are dealt out round-robin.
//
// usage: ./cs n [threads] [dumpfile]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <pthread.h>
typedef __int128 i128;
typedef unsigned __int128 u128;
typedef uint64_t u64;

static int n, NT = 1, SPLIT;
static long long np[130];
static u128 *masks[130];
static unsigned char *partsN;   // parts of partitions of n, n bytes each (zero padded)

// ---------- hash map: beta mask -> index within its size ----------
static u128 *ht_key; static int *ht_val; static u64 ht_cap;
static inline u64 hmix(u128 k) {
    u64 a = (u64)k, b = (u64)(k >> 64);
    u64 h = a * 0x9E3779B97F4A7C15ULL ^ (b + 0x632BE59BD9B4E019ULL) * 0xC2B2AE3D27D4EB4FULL;
    h ^= h >> 31; h *= 0xD6E8FEB86659FD93ULL; h ^= h >> 32; return h;
}
static void ht_put(u128 k, int v) { u64 h = hmix(k) & (ht_cap - 1); while (ht_val[h] >= 0) h = (h + 1) & (ht_cap - 1); ht_key[h] = k; ht_val[h] = v; }
static int ht_get(u128 k) { u64 h = hmix(k) & (ht_cap - 1); while (ht_val[h] >= 0) { if (ht_key[h] == k) return ht_val[h]; h = (h + 1) & (ht_cap - 1); } return -1; }

// ---------- partitions ----------
static int cur[130]; static long long cntm;
static u128 beta_of(const int *lam, int len) { u128 B = 0; for (int i = 0; i < n; i++) { int l = i < len ? lam[i] : 0; B |= (u128)1 << (l + n - 1 - i); } return B; }
static void gen(int m, int rem, int maxp, int len) {
    if (rem == 0) {
        u128 B = beta_of(cur, len);
        masks[m][cntm] = B;
        if (m == n) { for (int i = 0; i < n; i++) partsN[cntm * n + i] = i < len ? cur[i] : 0; }
        ht_put(B, (int)cntm); cntm++; return;
    }
    for (int p = rem < maxp ? rem : maxp; p >= 1; p--) { cur[len] = p; gen(m, rem - p, p, len + 1); }
}
static inline int pc128(u128 x) { return __builtin_popcountll((u64)x) + __builtin_popcountll((u64)(x >> 64)); }

// ---------- transitions T[m][r]: add an r-rim hook to each partition of m ----------
typedef struct { int *off; int *tgt; signed char *sg; } Trans;
static Trans *T[130][130];
static long long tentries = 0;
static Trans *buildT(int m, int r) {
    Trans *t = malloc(sizeof(Trans));
    long long P = np[m], cap = P * 4 + 16, ne = 0;
    t->off = malloc((P + 1) * sizeof(int)); t->tgt = malloc(cap * sizeof(int)); t->sg = malloc(cap);
    for (long long i = 0; i < P; i++) {
        t->off[i] = (int)ne; u128 B = masks[m][i];
        for (int b = 0; b + r <= 2 * n - 1; b++) {
            if (!((B >> b) & 1) || ((B >> (b + r)) & 1)) continue;
            u128 NB = B ^ ((u128)1 << b) ^ ((u128)1 << (b + r));
            u128 between = B & ((((u128)1 << (b + r)) - 1) & ~((((u128)1) << (b + 1)) - 1));
            int j = ht_get(NB);
            if (j < 0) { fprintf(stderr, "lookup failed m=%d r=%d\n", m, r); exit(1); }
            if (ne == cap) { cap *= 2; t->tgt = realloc(t->tgt, cap * sizeof(int)); t->sg = realloc(t->sg, cap); }
            t->tgt[ne] = j; t->sg[ne] = (pc128(between) & 1) ? -1 : 1; ne++;
        }
    }
    t->off[P] = (int)ne; tentries += ne; return t;
}

// ---------- modular arithmetic mod 2^61-1 ----------
static const u64 PR = 2305843009213693951ULL;
static inline u64 mulm(u64 a, u64 b) { u128 z = (u128)a * b; u64 lo = (u64)(z & PR), hi = (u64)(z >> 61); u64 s = lo + hi; if (s >= PR) s -= PR; return s; }
static inline u64 modp(i128 x) {
    int neg = x < 0; u128 a = neg ? (u128)(-x) : (u128)x;
    u64 s = (u64)(a & PR) + (u64)((a >> 61) & PR) + (u64)(a >> 122);   // < 3*2^61
    while (s >= PR) s -= PR;
    return neg && s ? PR - s : s;
}
static u64 powm(u64 a, u64 e) { u64 r = 1; while (e) { if (e & 1) r = mulm(r, a); a = mulm(a, a); e >>= 1; } return r; }

// ---------- exact a/b == c/d (b, d > 0) ----------
static void mul256(u128 x, u128 y, u64 out[4]) {
    u64 x0 = (u64)x, x1 = (u64)(x >> 64), y0 = (u64)y, y1 = (u64)(y >> 64);
    u128 p00 = (u128)x0 * y0, p01 = (u128)x0 * y1, p10 = (u128)x1 * y0, p11 = (u128)x1 * y1;
    u128 mid = (p00 >> 64) + (u64)p01 + (u64)p10;
    out[0] = (u64)p00; out[1] = (u64)mid;
    u128 hi = (mid >> 64) + (p01 >> 64) + (p10 >> 64) + (u64)p11;
    out[2] = (u64)hi; out[3] = (u64)((hi >> 64) + (p11 >> 64));
}
static int eqfrac(i128 a, i128 b, i128 c, i128 d) {
    if (a == 0 || c == 0) return a == 0 && c == 0;
    if ((a < 0) != (c < 0)) return 0;
    if (n <= 33) return a * d == c * b;
    u128 A = a < 0 ? (u128)(-a) : (u128)a, C = c < 0 ? (u128)(-c) : (u128)c;
    u64 l[4], r[4]; mul256(A, (u128)d, l); mul256(C, (u128)b, r);
    return l[0] == r[0] && l[1] == r[1] && l[2] == r[2] && l[3] == r[3];
}

// ---------- shared data ----------
static i128 *dimv; static u64 *invdim;
static u128 nfact;

// ---------- per-thread state ----------
typedef struct {
    int tid;
    i128 *buf[130]; int path[130], plen;
    long long *sepcnt; int *sep1;
    long long ncol, nuniversal, firstuniversal, falsecoll, sigfail, bestuniq, bestcol, splitctr;
    u64 *keyv; int *gid, *gsize, *grep;
    u64 *tkey; int *tval; long long *tstamp; u64 tcap;
} TS;

static void print_part(FILE *f, const unsigned char *p) {
    fprintf(f, "(");
    for (int i = 0; i < n && p[i]; i++) fprintf(f, i ? ",%d" : "%d", p[i]);
    fprintf(f, ")");
}

static void process_column(TS *S) {
    long long P = np[n]; i128 *chi = S->buf[n];
    // class id = index of mu among the partitions of n
    int mu[130]; for (int i = 0; i < S->plen; i++) mu[i] = S->path[S->plen - 1 - i];
    long long cid = ht_get(beta_of(mu, S->plen));
    S->ncol++;
    // z_mu (mod 2^128) and sum chi^2
    u128 z = 1; { int i = 0, L = S->plen; int *pa = S->path; while (i < L) { int j = i; while (j < L && pa[j] == pa[i]) j++; int a = j - i; for (int k = 1; k <= a; k++) z *= (u128)pa[i] * (u128)k; i = j; } }
    u128 s = 0; for (long long i = 0; i < P; i++) s += (u128)chi[i] * (u128)chi[i];
    if (s != z) { S->sigfail++; fprintf(stderr, "column orthogonality failed at class %lld\n", cid); }
    // group by residue
    long long ng = 0; u64 tc = S->tcap - 1;
    for (long long i = 0; i < P; i++) {
        u64 k = mulm(modp(chi[i]), invdim[i]); S->keyv[i] = k;
        u64 h = ((k * 0x9E3779B97F4A7C15ULL) >> 20) & tc;
        while (S->tstamp[h] == cid && S->tkey[h] != k) h = (h + 1) & tc;
        if (S->tstamp[h] != cid) { S->tstamp[h] = cid; S->tkey[h] = k; S->tval[h] = (int)ng; S->gsize[ng] = 0; S->grep[ng] = (int)i; ng++; }
        int g = S->tval[h]; S->gid[i] = g; S->gsize[g]++;
    }
    // exact verification of every collision
    for (long long i = 0; i < P; i++) {
        int g = S->gid[i];
        if (S->gsize[g] >= 2 && S->grep[g] != i) {
            int r = S->grep[g];
            if (!eqfrac(chi[i], dimv[i], chi[r], dimv[r])) { S->falsecoll++; fprintf(stderr, "false collision in class %lld\n", cid); }
        }
    }
    long long nuniq = 0;
    for (long long i = 0; i < P; i++) if (S->gsize[S->gid[i]] == 1) {
        nuniq++; S->sepcnt[i]++;
        if (S->sep1[i] < 0 || cid < S->sep1[i]) S->sep1[i] = (int)cid;
    }
    if (nuniq == P) { S->nuniversal++; if (S->firstuniversal < 0 || cid < S->firstuniversal) S->firstuniversal = cid; }
    if (nuniq > S->bestuniq) { S->bestuniq = nuniq; S->bestcol = cid; }
}

static void applyT(int m, int r, i128 *src, i128 *dst) {
    Trans *t = T[m][r];
    memset(dst, 0, np[m + r] * sizeof(i128));
    for (long long i = 0; i < np[m]; i++) {
        i128 v = src[i]; if (!v) continue;
        for (int e = t->off[i]; e < t->off[i + 1]; e++) { if (t->sg[e] > 0) dst[t->tgt[e]] += v; else dst[t->tgt[e]] -= v; }
    }
}

static void dfs(TS *S, int m, int maxp) {
    if (m == n) { process_column(S); return; }
    for (int r = maxp; r <= n - m; r++) {
        int rest = n - m - r;
        if (rest != 0 && rest < r) continue;
        if (m < SPLIT && m + r >= SPLIT) { long long c = S->splitctr++; if (c % NT != S->tid) continue; }
        applyT(m, r, S->buf[m], S->buf[m + r]);
        S->path[S->plen++] = r; dfs(S, m + r, r); S->plen--;
    }
}

static void *worker(void *arg) {
    TS *S = arg;
    S->buf[0][0] = 1; S->plen = 0; S->splitctr = 0;
    dfs(S, 0, 1);
    return NULL;
}

int main(int argc, char **argv) {
    n = atoi(argv[1]); NT = argc > 2 ? atoi(argv[2]) : 1;
    if (n < 1 || n > 50 || NT < 1 || NT > 16) { fprintf(stderr, "bad arguments\n"); return 1; }
    SPLIT = (n + 1) / 2;
    struct timespec w0, w1; clock_gettime(CLOCK_MONOTONIC, &w0);
    { long long q[130] = {0}; q[0] = 1; for (int k = 1; k <= n; k++) for (int m = k; m <= n; m++) q[m] += q[m - k]; for (int m = 0; m <= n; m++) np[m] = q[m]; }
    long long tot = 0; for (int m = 0; m <= n; m++) tot += np[m];
    ht_cap = 1; while (ht_cap < 2 * (u64)tot + 16) ht_cap <<= 1;
    ht_key = malloc(ht_cap * sizeof(u128)); ht_val = malloc(ht_cap * sizeof(int)); for (u64 i = 0; i < ht_cap; i++) ht_val[i] = -1;
    partsN = calloc(np[n] * n, 1);
    for (int m = 0; m <= n; m++) { masks[m] = malloc(np[m] * sizeof(u128)); cntm = 0; gen(m, m, m, 0); if (cntm != np[m]) { fprintf(stderr, "count mismatch\n"); return 1; } }
    long long P = np[n];
    nfact = 1; for (int k = 2; k <= n; k++) nfact *= (u128)k;
    // all transitions the trie can use: r <= n-m with n-m-r == 0 or >= r (and r = 1 for the dimension column)
    for (int m = 0; m < n; m++) for (int r = 1; r <= n - m; r++) { int rest = n - m - r; if (rest == 0 || rest >= r || r == 1) T[m][r] = buildT(m, r); }
    // dimensions: the column of 1^n
    {
        i128 *a = calloc(P, sizeof(i128)), *b = calloc(P, sizeof(i128)); a[0] = 1;
        for (int m = 0; m < n; m++) { applyT(m, 1, a, b); i128 *t = a; a = b; b = t; }
        dimv = a; invdim = malloc(P * sizeof(u64)); u128 s = 0;
        for (long long i = 0; i < P; i++) { if (dimv[i] <= 0) { fprintf(stderr, "bad dim\n"); return 1; } s += (u128)dimv[i] * (u128)dimv[i]; invdim[i] = powm(modp(dimv[i]), PR - 2); }
        if (s != nfact) { fprintf(stderr, "sum dim^2 != n! (mod 2^128)\n"); return 1; }
        free(b);
    }
    TS *TSs = calloc(NT, sizeof(TS)); pthread_t th[16];
    for (int t = 0; t < NT; t++) {
        TS *S = &TSs[t]; S->tid = t;
        for (int m = 0; m <= n; m++) S->buf[m] = malloc(np[m] * sizeof(i128));
        S->sepcnt = calloc(P, sizeof(long long)); S->sep1 = malloc(P * sizeof(int)); for (long long i = 0; i < P; i++) S->sep1[i] = -1;
        S->firstuniversal = -1; S->bestuniq = -1; S->bestcol = -1;
        S->keyv = malloc(P * sizeof(u64)); S->gid = malloc(P * sizeof(int)); S->gsize = malloc(P * sizeof(int)); S->grep = malloc(P * sizeof(int));
        S->tcap = 1; while (S->tcap < 4 * (u64)P) S->tcap <<= 1;
        S->tkey = malloc(S->tcap * sizeof(u64)); S->tval = malloc(S->tcap * sizeof(int)); S->tstamp = malloc(S->tcap * sizeof(long long));
        for (u64 i = 0; i < S->tcap; i++) S->tstamp[i] = -1;
        pthread_create(&th[t], NULL, worker, S);
    }
    for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
    // merge
    long long *sepcnt = calloc(P, sizeof(long long)); int *sep1 = malloc(P * sizeof(int));
    long long ncol = 0, nuniversal = 0, firstuniversal = -1, falsecoll = 0, sigfail = 0, bestuniq = -1, bestcol = -1;
    for (long long i = 0; i < P; i++) sep1[i] = -1;
    for (int t = 0; t < NT; t++) {
        TS *S = &TSs[t];
        ncol += S->ncol; nuniversal += S->nuniversal; falsecoll += S->falsecoll; sigfail += S->sigfail;
        if (S->firstuniversal >= 0 && (firstuniversal < 0 || S->firstuniversal < firstuniversal)) firstuniversal = S->firstuniversal;
        if (S->bestuniq > bestuniq) { bestuniq = S->bestuniq; bestcol = S->bestcol; }
        for (long long i = 0; i < P; i++) { sepcnt[i] += S->sepcnt[i]; if (S->sep1[i] >= 0 && (sep1[i] < 0 || S->sep1[i] < sep1[i])) sep1[i] = S->sep1[i]; }
    }
    if (ncol != P) { fprintf(stderr, "column count mismatch %lld != %lld\n", ncol, P); return 1; }
    clock_gettime(CLOCK_MONOTONIC, &w1);
    double wall = (w1.tv_sec - w0.tv_sec) + 1e-9 * (w1.tv_nsec - w0.tv_nsec);
    long long nsep0 = 0, nsep1 = 0, minsep = 1LL << 60;
    for (long long i = 0; i < P; i++) { if (sepcnt[i] == 0) nsep0++; if (sepcnt[i] == 1) nsep1++; if (sepcnt[i] < minsep) minsep = sepcnt[i]; }
    printf("n=%d partitions=%lld non_separable=%lld separable_by_exactly_one_class=%lld min_separating_classes=%lld "
           "universal_classes=%lld orthogonality_failures=%lld false_collisions=%lld threads=%d wall=%.1fs\n",
           n, P, nsep0, nsep1, minsep, nuniversal, sigfail, falsecoll, NT, wall);
    if (firstuniversal >= 0) { printf("  a universal class: "); print_part(stdout, partsN + firstuniversal * n); printf("\n"); }
    printf("  best single class separates %lld of %lld: ", bestuniq, P); print_part(stdout, partsN + bestcol * n);
    printf("   (transition entries %lld)\n", tentries);
    { int sh = 0; for (long long i = 0; i < P && sh < 6; i++) if (sepcnt[i] == minsep) {
        printf("  hardest lambda="); print_part(stdout, partsN + i * n); printf(" separating_classes=%lld, e.g. ", sepcnt[i]);
        if (sep1[i] >= 0) { print_part(stdout, partsN + (long long)sep1[i] * n); }
        printf("\n"); sh++; } }
    if (argc > 3) {
        FILE *f = fopen(argv[3], "w");
        for (long long i = 0; i < P; i++) { print_part(f, partsN + i * n); fprintf(f, " %lld\n", sepcnt[i]); }
        fclose(f);
    }
    fflush(stdout);
    return 0;
}
