// MO 512317: simulated annealing over union-closed families containing the empty set on N <= 12 points.
// Each family is scored by its lattice: Phi(L) = min over meet-dense P of avg_{a in P} 2^{m/2 - |down(a)|}
// (P = meet-irreducibles + best prefix of the other non-top members sorted by weight), which is the best
// LHS/RHS ratio over all separating union-closed families with that lattice. Boolean lattices (ratio exactly 1)
// are excluded so that the search reports the best non-Boolean value; lattices with fewer than MINM members are
// also excluded (smaller ones are covered by the exhaustive runs).
// Moves: add a set S (S = member + one point, or a random set) and close under union; or delete a
// join-irreducible member.  Restarts every RESTART steps.
// usage: ./ls N seconds seed [MINM] [MINMI]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
typedef uint64_t u64;
static int N, NS, MINM = 15, MINMI = 6;
static u64 rng_s;
static inline u64 rnd(void) { rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17; return rng_s; }
static inline double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

typedef struct { unsigned char in[4096]; int mem[4096]; int m; } Fam;

static void rebuild(Fam *F) { F->m = 0; for (int s = 0; s < NS; s++) if (F->in[s]) F->mem[F->m++] = s; }
static void add_closed(Fam *F, int S) {
    int m0 = F->m;
    for (int i = 0; i < m0; i++) F->in[F->mem[i] | S] = 1;
    rebuild(F);
}
static int is_joinirr(const Fam *F, int j) {
    if (j == 0) return 0;
    int u = 0; for (int i = 0; i < F->m; i++) { int e = F->mem[i]; if (e != j && (e & j) == e) u |= e; }
    return u != j;
}

static int cnt[4096];
static int cmpi_desc(const void *a, const void *b) { return *(const int *)b - *(const int *)a; }
// returns log2(Phi); sets nM, nP, boolean flag
static double evalphi(const Fam *F, int *nM, int *nP, int *isBool) {
    int m = F->m;
    for (int s = 0; s < NS; s++) cnt[s] = F->in[s];
    for (int i = 0; i < N; i++) for (int s = 0; s < NS; s++) if (s >> i & 1) cnt[s] += cnt[s ^ (1 << i)];
    int top = 0; for (int i = 0; i < m; i++) top |= F->mem[i];
    // candidate meet-irreducibles a_x
    int cand[16], nc = 0;
    for (int x = 0; x < N; x++) if (top >> x & 1) {
        int a = 0; for (int i = 0; i < m; i++) if (!(F->mem[i] >> x & 1)) a |= F->mem[i];
        int dup = 0; for (int k = 0; k < nc; k++) if (cand[k] == a) dup = 1;
        if (!dup) cand[nc++] = a;
    }
    static unsigned char isMI[4096]; memset(isMI, 0, NS);
    int cM = 0; long double sumM = 0;
    for (int k = 0; k < nc; k++) {
        int b = cand[k]; if (b == top) continue;
        int I = NS - 1; for (int i = 0; i < m; i++) { int c = F->mem[i]; if (c != b && (c & b) == b) I &= c; }
        int g = 0; for (int i = 0; i < m; i++) { int e = F->mem[i]; if ((e & I) == e) g |= e; }
        if (g != b) { isMI[b] = 1; cM++; sumM += exp2l((long double)m / 2 - cnt[b]); }
    }
    *nM = cM; *isBool = (cM < 31 && m == (1 << cM));
    static int dv[4096]; int no = 0;
    for (int i = 0; i < m; i++) { int b = F->mem[i]; if (b != top && !isMI[b]) dv[no++] = cnt[b]; }
    qsort(dv, no, sizeof(int), cmpi_desc);
    long double best = sumM / cM, s = sumM; int bp = cM;
    for (int i = 0; i < no; i++) { s += exp2l((long double)m / 2 - dv[i]); long double a = s / (cM + i + 1); if (a < best) { best = a; bp = cM + i + 1; } }
    *nP = bp;
    return (double)log2l(best);
}

static void printfam(const Fam *F) {
    printf("{");
    for (int i = 0; i < F->m; i++) { int s = F->mem[i]; printf(i ? ",{" : "{"); int f = 1; for (int x = 0; x < N; x++) if (s >> x & 1) { printf(f ? "%d" : ",%d", x); f = 0; } printf("}"); }
    printf("}");
}

int main(int argc, char **argv) {
    N = atoi(argv[1]); double secs = atof(argv[2]); rng_s = 0x9E3779B97F4A7C15ULL ^ (u64)atoll(argv[3]) * 0xD1B54A32D192ED03ULL;
    if (argc > 4) MINM = atoi(argv[4]);
    if (argc > 5) MINMI = atoi(argv[5]);
    if (N < 2 || N > 12) return 1;
    NS = 1 << N;
    for (int i = 0; i < 10; i++) rnd();
    Fam cur, nxt, best; memset(&cur, 0, sizeof cur); memset(&best, 0, sizeof best);
    double bestv = 1e9; int bestM = 0, bestP = 0;
    double bestByMI[16]; Fam bestFamByMI[16]; for (int k = 0; k < 16; k++) bestByMI[k] = 1e9;
    long long steps = 0, evals = 0, restarts = 0;
    const long long RESTART = 20000;
    clock_t t0 = clock();
    double curv = 1e9;
    while ((double)(clock() - t0) / CLOCKS_PER_SEC < secs) {
        if (steps % RESTART == 0) {   // random restart: empty set plus a few random sets
            memset(cur.in, 0, sizeof cur.in); cur.in[0] = 1; rebuild(&cur);
            int k = 2 + rnd() % (2 * N);
            for (int i = 0; i < k; i++) add_closed(&cur, (int)(rnd() % NS));
            int nM, nP, ib; curv = evalphi(&cur, &nM, &nP, &ib);
            if (ib || cur.m < MINM || nM < MINMI) curv = 1e9;
            restarts++;
        }
        steps++;
        double frac = (double)(steps % RESTART) / RESTART;
        double T = 0.3 * pow(0.002 / 0.3, frac);
        nxt = cur;
        double r = urand();
        if (r < 0.45) {   // add member + point
            int A = cur.mem[rnd() % cur.m], y = rnd() % N;
            if (A >> y & 1) continue;
            add_closed(&nxt, A | (1 << y));
        } else if (r < 0.55) {
            int S = (int)(rnd() % NS); if (nxt.in[S]) continue; add_closed(&nxt, S);
        } else {   // delete a join-irreducible member
            int tries = 0, j = -1;
            while (tries++ < 20) { int c = cur.mem[rnd() % cur.m]; if (is_joinirr(&cur, c)) { j = c; break; } }
            if (j < 0) continue;
            nxt.in[j] = 0; rebuild(&nxt);
        }
        int nM, nP, ib; double v = evalphi(&nxt, &nM, &nP, &ib); evals++;
        if (ib || nxt.m < MINM || nM < MINMI) v = 1e9;
        if (v < 1e8 && v < bestByMI[nM]) { bestByMI[nM] = v; bestFamByMI[nM] = nxt; }
        if (v < bestv) { bestv = v; best = nxt; bestM = nM; bestP = nP; }
        if (v <= curv || (v < 1e8 && urand() < exp(-(v - curv) / T))) { cur = nxt; curv = v; }
        else if (curv >= 1e8) { cur = nxt; curv = v; }   // drift out of excluded region
    }
    printf("N=%d seed=%s MINM=%d MINMI=%d steps=%lld evals=%lld restarts=%lld time=%.0fs\n", N, argv[3], MINM, MINMI, steps, evals, restarts, (double)(clock() - t0) / CLOCKS_PER_SEC);
    if (bestv < 1e8) {
        printf("best non-Boolean Phi=%.9f (m=%d, |M|=%d, |P|=%d)%s\n", exp2(bestv), best.m, bestM, bestP, bestv < -1e-9 ? "   *** BELOW 1 ***" : "");
        printf("  lattice as family on its points: "); printfam(&best); printf("\n");
        for (int k = 0; k < 16; k++) if (bestByMI[k] < 1e8) printf("  best with |M|=%d: Phi=%.9f (m=%d)\n", k, exp2(bestByMI[k]), bestFamByMI[k].m);
    }
    return 0;
}
