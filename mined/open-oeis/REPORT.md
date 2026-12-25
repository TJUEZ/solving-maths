# Open OEIS conjectures in formal-conjectures: triage and searches

Date: 2026-12-25. Upstream snapshot on 186: formal-conjectures@5f2098d5, `FormalConjectures/OEIS`
(275 files with a `research open` statement). Nothing was committed, pushed or posted.

## Bottom line

**No open statement was resolved.** No counterexample was found, so no Lean file was written.
What came out of the work:

* new numerical bounds for 13 statements (table below);
* two easy reductions. They show that two of the conjectures are at least as hard as classical
  open problems. Neither resolves its conjecture. Their prior work was **not** checked;
* no new misformalisation was found among the statements read closely (list below).

## Numerical searches (all on 186 with `nice`, at most 24 to 32 threads)

| Statement | What was checked | Bound reached | Result | Code |
|---|---|---|---|---|
| A245211 `conjecture` (a(n)=n only for 21) | sieve of g(n)=sum_{d\|n} d*tau(d) | n <= 1e10 | only 21 | `g245.cpp` |
| A245212 `conjecture` (a(n)=sigma(n) iff 2^k) | same sieve | n <= 1e10 | only powers of 2 | `g245.cpp` |
| A067599 `conjecture` (fixed point of the factorisation encoding) | n=m*P, P the largest prime: P(m-10)=enc(m)*10^(L+1)+1, solved by discrete log in L | all m <= 3e6, every prime length L <= 300 | none; only 399 m pass the size filter; heuristic expected count about 0.006 | `fix67599b.py` |
| A105210 `conjecture_disjoint_starting_values` | the 5 orbits (1, 393, 412, 668, 932), Pollard rho | all terms <= 4e18 (about 1600-1900 terms each; earlier record 1e8, from 1975) | no two orbits meet | `merge105210.cpp` |
| A182510 `conjecture1` (exactly 8 zeros) | direct recurrence | n <= 5e9 (values stay below 2^61) | still 8 zeros | `x182510.cpp` |
| A182510 `conjecture2` (eventually more positive terms) | same | n <= 2e10 | **#pos < #neg at about 4.56e8 indices, as late as n≈6.6e9** (minimum pos-neg = -212). This is evidence against the claim, but an "eventually" statement cannot be refuted by a finite search | `x182510b.cpp` |
| A113010 `conjecture` (fixed points of L^(digit sum)) | for each digit length L, every s with L^s of length L | L <= 20000 (n up to 10^20000) | only 1 and 32 | `f113010.py` |
| A215926 `conjecture_1`, `conjecture_2` | brute force | n <= 1e5 | holds; first 2^m at nextprime(2^m) for m <= 16. See reduction below | `a215926.cpp` |
| A067720 `prime_add_one_of_a` (8 the only exception) | sieve of k^2+1 by p = 1 mod 4 | k <= 1e9 | only k = 8 | `a67720.cpp` |
| A000224 `conjecture` (n^2 = 1 mod a(a-1) iff odd prime) | exact formula for the number of squares mod p^e (checked by brute force up to 3000) | 2 <= n <= 3e8 | no mismatch | `a224.cpp` |
| A017666 `conjecture` (a(n) practical implies n practical) | Stewart's criterion | n <= 3e8 | none. See reduction below | `a17666.cpp` |
| A182590 `conjecture` (Ordowski) | If n is composite, every prime factor of 2^d-1 (d \| n, d < n) must be 1 mod n. Smallest factor of 2^q-1 for primes q <= 1e5 (p <= 2e9), then a divisibility filter | composite odd n built from such q | 242 candidates survive the filter, but each contains a prime r with no factor of 2^r-1 <= 2e9 known, so none is decided. No pair of known Mersenne exponents (q,r) gives n=qr (needs r \| 2^(q-1)-1 and q \| 2^(r-1)-1), and no Mersenne exponent is Wieferich (n=q^2) | `sf.cpp`, `filt182590.py`, `mpair.py` |

## Reductions (simple proofs on paper, not formalised, prior work not checked)

1. **A215926 `conjecture_1`** (a(n) is 1, 3 or a power of 2).
   * Even deficient n: 3 does not divide n (6 \| n would make n non-deficient), so
     abund(3n) = (4/3) abund(n) >= (4/3)(3/2) = 2. Hence a(n) is 1, 2 or 3.
   * Odd deficient n: let k = a(n), suppose k is not a power of 2, and let 2^j be the largest power of 2 below k.
     If 2k - sigma(k) >= 2, then sigma(kn) <= sigma(k) sigma(n) gives sigma(n)/n >= k/(k-1).
     Then sigma(2^j n) = (2^(j+1)-1) sigma(n) >= 2^(j+1) n because 2^(j+1) >= k. So 2^j works
     and is smaller, a contradiction.
   * So any counterexample is an almost perfect number (sigma(k) = 2k-1) that is not a power of 2.
     Whether such numbers exist is a long-standing open problem. The conjecture follows from
     "every almost perfect number is a power of 2".
2. **A017666 `conjecture`** implies that there are **no odd multiply perfect numbers > 1**, and in
   particular no odd perfect numbers. If n > 1 is odd and n \| sigma(n), then a(n) = 1, which is
   practical, while an odd n > 1 is never practical (2 cannot be written as a sum of distinct
   divisors). So a proof would need to settle the odd perfect number problem; a disproof by search
   would need an odd multiperfect number or another sort of counterexample.

## Misformalisation check

No new misformalisation was found. Statements read closely for n = 0, natural subtraction and
division edge cases: A000009, A000142, A000166, A000224, A002385, A004290, A005132, A007918
(`conjecture1`: for prime p0 < n the term p0 + p0*d is composite, so the formal statement is
the right open question), A031157 (`luckyList n` is the exact lucky sieve below 2n+1), A087207,
A109905/08/09, A110835, A111114 (division by pi(1) = 0 only affects n = 1), A182126,
A182590, A232616, A245212, A259667. Not every file was read with this care.

**Status notes (not resolutions by us):**
* A117531 `conjecture` (a(n) < n for n > 13) has a proof sketch in an OEIS comment by Ondrej Kutal
  (Aug 22 2026): a(n) = n forces 4*prime(n)-1 to be a Heegner number. It relies on the class number
  one theorem, so it is not practical to formalise. Upstream still lists it as open.
* A056777: an OEIS comment from 2026 already reports verification up to 1e12. A063880: Eldar reports
  that 108 is the only primitive term below 1e18. Neither was searched further.

## Ranking of what remains (best next targets)

1. **A182590**: the only statement here where a counterexample could plausibly be proved in Lean
   without huge computation. For n = q*r, every prime factor of 2^n-1 has multiplicative order q, r
   or n, so it is enough to know the factorisations of 2^q-1 and 2^r-1. Next step: use the
   Cunningham tables (fetched locally) to decide the 242 surviving candidates, and extend q.
   The heuristic chance of success is low.
2. **A245211**: a proof for each fixed number of prime factors might be feasible, in the style of
   Dickson's finiteness argument. Every prime factor p of a solution satisfies
   p > tau(n) k/(k+1) (from F(p,k) >= 1 + k/((k+1)p)). A full proof does not look in reach.
3. A215926 and A017666 are blocked by classical open problems (see the reductions).
4. A105210, A182510 and A113010 cannot be decided by a finite computation, or the evidence
   strongly supports them.

## Not done / not checked

* No Palomar, GitHub code search, issue/PR or web search was run, because there was no hit to check.
  The two reductions might already be known.
* No Lean code was written (no counterexample).
* The other roughly 255 open statements were only skimmed. Most are Sun-style "a(n) > 0 for n > N"
  claims (already verified to 1e8-1e9 by their authors), infinitude claims, or asymptotics, and
  cannot be refuted by a finite search.

## Files

* `code/`: all search programs (C++ compiled with `g++ -O2 -march=native -pthread`) and
  `extract_open.py` (pulls the open statements out of the upstream files).
* On 186: `/data/workspace/wzx/mine_oeis/` (binaries, `sf.txt` = smallest factor of 2^q-1 for
  q <= 1e5, logs). Local scratch: `D:/mathwork/mine_oeis/`.
