// sp501409.c -- MO 501409: check that every n in [LO, N] is S(i)+S(j)+2S(k) (i,j,k >= 1), S(k) = sum of first k primes.
// Bitset T of all S(i)+S(j) <= N; for each block of n, OR shifted copies T[n - 2S(k)] for k = 1,2,... until full.
// Usage: sp501409 LO N
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
typedef uint64_t u64;
static u64 *T; static u64 N;
static inline int getbit(u64 x) { return (T[x >> 6] >> (x & 63)) & 1; }
// extract 64 bits of T starting at bit position pos (pos may be any value >= 0, pos+63 <= N+63)
static inline u64 get64(u64 pos) {
  u64 w = pos >> 6, s = pos & 63;
  if (!s) return T[w];
  return (T[w] >> s) | (T[w + 1] << (64 - s));
}
int main(int argc, char **argv) {
  u64 LO = strtoull(argv[1], 0, 10); N = strtoull(argv[2], 0, 10);
  // primes and prefix sums
  u64 PL = 2000000; char *c = calloc(PL + 1, 1); u64 *S = malloc(sizeof(u64) * 200000); int K = 0; u64 acc = 0;
  for (u64 i = 2; i <= PL; i++) if (!c[i]) { for (u64 j = i * i; j <= PL; j += i) c[j] = 1; acc += i; if (acc > N) break; S[++K] = acc; }
  fprintf(stderr, "K=%d S[K]=%llu\n", K, (unsigned long long)S[K]);
  u64 words = (N >> 6) + 3;
  T = calloc(words, sizeof(u64));
  #pragma omp parallel for schedule(dynamic, 16)
  for (int i = 1; i <= K; i++) for (int j = 1; j <= i; j++) { u64 v = S[i] + S[j]; if (v > N) break; __atomic_fetch_or(&T[v >> 6], 1ULL << (v & 63), __ATOMIC_RELAXED); }
  fprintf(stderr, "bitset built\n");
  const u64 L = 1ULL << 20;          // block length (bits)
  u64 nblk = (N - LO) / L + 1, bad = 0, maxk = 0;
  #pragma omp parallel for schedule(dynamic, 1) reduction(+ : bad) reduction(max : maxk)
  for (u64 b = 0; b < nblk; b++) {
    u64 B = LO + b * L; if (B > N) continue;
    u64 len = (B + L - 1 <= N) ? L : (N - B + 1);
    u64 nw = (len + 63) / 64;
    u64 *A = calloc(nw, sizeof(u64));
    u64 full = 0; // number of full words
    int k;
    for (k = 1; k <= K && 2 * S[k] < B; k++) {
      u64 off = B - 2 * S[k];                    // n - 2S(k) for n = B + t  ->  off + t
      for (u64 w = 0; w < nw; w++) if (A[w] != ~0ULL) A[w] |= get64(off + 64 * w);
      if ((k & 15) == 0) { full = 0; for (u64 w = 0; w < nw; w++) if (A[w] == ~0ULL) full++; if (full == nw) break; }
    }
    if ((u64)k > maxk) maxk = k;
    // exact check of remaining bits (including the tail word and any k with 2S(k) >= B handled below)
    for (u64 t = 0; t < len; t++) {
      if ((A[t >> 6] >> (t & 63)) & 1) continue;
      u64 n = B + t; int ok = 0;
      for (int kk = 1; kk <= K && 2 * S[kk] < n; kk++) if (getbit(n - 2 * S[kk])) { ok = 1; break; }
      if (!ok) { bad++;
        #pragma omp critical
        { printf("COUNTEREXAMPLE n=%llu\n", (unsigned long long)n); fflush(stdout); }
      }
    }
    free(A);
  }
  printf("DONE LO=%llu N=%llu bad=%llu maxk=%llu\n", (unsigned long long)LO, (unsigned long long)N, (unsigned long long)bad, (unsigned long long)maxk);
  return 0;
}
