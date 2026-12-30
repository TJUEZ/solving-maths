# Erdős 1108: search for perfect powers among sums of distinct factorials

Erdős 1108 (JSP-000919) asks whether sums of distinct factorials contain only finitely many k-th powers (and powerful numbers).
This folder has a computer search, not a proof.

## Previous search ranges (as recorded in OEIS)

- Squares (A025494): no new terms below 48! (J. E. Schoenfield, 2006; earlier below 31! by P. Jobling, 2000).
- Powerful numbers (A115645): no new terms below 10^18 (A. Eldar, 2024).
- Perfect powers (A051761): no search range stated.

## Method (`fsum.c`)

The key fact: a number x is a sum of distinct factorials from {1, …, K} exactly when every digit of x in the factorial number system is 0 or 1
(and x < (K+1)!). Allowing 0! = 1 as well means testing x and x − 1.

For each largest element n, split the other elements into a low part {0, …, K} and a high part H ⊆ {K+1, …, n−1}. For each H, let
T = n! + Σ_{i∈H} i!. The program tries every y with T ≤ y^e ≤ T + L_K, where L_K = 1 + Σ_{i≤K} i!, and tests y^e − T with the digit rule.
K is chosen so that L_K ≤ 4·sqrt(n!), so each window holds about one y. This makes the work about 2^(n−1−K) per n, roughly 2^(0.42 n),
instead of 2^n, and needs no stored table.

Checks:
- `brute.py` (plain enumeration of all 2^17 subsets of {0, …, 16}) gives the same solutions as `fsum` for e = 2, 3, 5, 7 with largest element ≤ 16.
  The only difference is the trivial sum 0! = 1, which `fsum` skips.
- `fsum` finds the known largest square 1183893² = Σ i! over {1, 2, 3, 7, …, 15}.

## Result

Run on server 186 with 64 threads: `./fsum 1 N 2 3 5 7 11 13`.

Finished 2026-12-30 for every largest element n ≤ 86, so for all sums below 87! ≈ 2.1·10^132 (about 2 hours wall time on 64 threads;
log in `run86.err`, solutions in `run86.out`). No new solutions: every e-th power with e ∈ {2, 3, 5, 7, 11, 13} that is a sum of distinct
factorials with largest element ≤ 86 already appears in the n ≤ 15 list, i.e. in OEIS A025494 / A051761. In particular, the square range
goes from 48! (2006) to 87!.

This only adds evidence for the conjecture. It proves nothing about larger numbers.

Since any y^k with k ≥ 2 is a p-th power for each prime p dividing k, this covers every exponent k that has a prime factor ≤ 13.

All other exponents (2026-12-30): `./fsum 1 70 p…` for every prime 17 ≤ p ≤ 337 (four batches, log `allp.err` on 186). Since log₂ 71! < 340,
this covers every exponent for sums with largest element ≤ 70, i.e. below 71!. Only the trivial 1 = 1! appeared. So every perfect power below 71!
that is a sum of distinct factorials is one of the known ones (OEIS A051761).
Powerful numbers are not covered: they are too dense for this window method.
