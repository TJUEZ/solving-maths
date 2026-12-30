// Exhaustive check of MathOverflow 480370 on all union-closed families over an n-point ground set (n <= 6).
// Claim: every union-closed family F with |F| > 1 has A, B in F with D = A \ B nonempty and
// D contained in at least half of the sets of F.
// A family is a 64-bit mask over the subsets of {0..n-1}. Families are generated without repetition
// through their join-irreducible sets J: scanning subsets S in numeric order, S may join J iff S is not
// already in the closure (later sets are never subsets of S, so the closure below S is final).
// Each family is checked with and without the empty set.
// usage: ./uc n workers worker_id   (prints counts; the job is split at a fixed depth of the search tree)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
static int n, NS, W, WID;
static u64 UP[64];           // UP[d]: mask of subsets containing d
static long long fam = 0, bad = 0, tight = 0, onlyBig = 0;
static int minslack = 1 << 30;
static u64 node = 0;

static int inD(u64 F, int d) { // exists A,B in F with A\B == d
    u64 As = F & UP[d];
    while (As) {
        int A = __builtin_ctzll(As); As &= As - 1;
        int want = A & ~d;
        u64 Bs = F;
        while (Bs) {
            int B = __builtin_ctzll(Bs); Bs &= Bs - 1;
            if ((A & B) == want) return 1;
        }
    }
    return 0;
}

static void check(u64 F) {
    int N = __builtin_popcountll(F);
    if (N < 2) return;
    fam++;
    int best = -(1 << 30), bestd = 0;
    for (int d = 1; d < NS; d++) {
        int c = __builtin_popcountll(F & UP[d]);
        int s = 2 * c - N;
        if (s >= 0 && s > best && inD(F, d)) { best = s; bestd = d; }
    }
    if (best < 0) {
        bad++;
        if (bad <= 20) { printf("COUNTEREXAMPLE F=%016llx\n", (unsigned long long)F); fflush(stdout); }
        return;
    }
    if (__builtin_popcount(bestd) > 1) {
        // is there also a singleton difference meeting the bound?
        int single = 0;
        for (int x = 0; x < n; x++) {
            int d = 1 << x, c = __builtin_popcountll(F & UP[d]);
            if (2 * c >= N && inD(F, d)) { single = 1; break; }
        }
        if (!single) onlyBig++;
    }
    if (best < minslack) { minslack = best; tight = 0; }
    if (best == minslack) tight++;
}

static void dfs(int idx, u64 F, int depth) {
    // find next subset index >= idx not in F
    u64 rest = (idx >= 64) ? 0 : (~F & (~0ULL << idx));
    if (NS < 64) rest &= (1ULL << NS) - 1;
    if (!rest) {
        if (depth <= 14 && WID != 0) return;  // never passed the split point: worker 0 only
        if (F) { check(F); check(F | 1ULL); }
        return;
    }
    int S = __builtin_ctzll(rest);
    if (depth == 14) {           // split point
        node++;
        if ((int)(node % W) != WID) return;
    }
    // exclude S
    dfs(S + 1, F, depth + 1);
    // include S: closure
    u64 G = F | (1ULL << S), T = F;
    while (T) { int t = __builtin_ctzll(T); T &= T - 1; G |= 1ULL << (t | S); }
    dfs(S + 1, G, depth + 1);
}

int main(int argc, char **argv) {
    n = atoi(argv[1]); W = argc > 2 ? atoi(argv[2]) : 1; WID = argc > 3 ? atoi(argv[3]) : 0;
    NS = 1 << n;
    for (int d = 0; d < NS; d++) { UP[d] = 0; for (int c = 0; c < NS; c++) if ((c & d) == d) UP[d] |= 1ULL << c; }
    dfs(1, 0, 0);
    // families counted: nonempty F (without empty set) and F+{empty}; the family {empty} alone has size 1
    printf("n=%d worker=%d/%d families_checked=%lld counterexamples=%lld minslack=%d tight=%lld only_nonsingleton=%lld\n",
           n, WID, W, fam, bad, minslack, tight, onlyBig);
    return 0;
}
