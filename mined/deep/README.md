# Deep attempts on open prize problems (started 2026-12-29)

Goal: open problems in the Justin Sun Prize list (628 open) that OpenAI's December 2026 theorems (abc with a Lean proof in `openai/math`,
`OAI.NumberTheory.ABC.Main`; Vojta and strong Bombieri–Lang; ERH; Schanuel; BSD) might settle with real extra work, as dawncx0825 did for
Erdős 672 (JSP-000546). Direct consequences are all taken (see the list at the end).

## Erdős 930 = JSP-000772 (products of r disjoint long intervals are never perfect powers)

Status: open; r = 1 is Erdős–Selfridge (1975). No December 2026 claim found.

Notes so far (r = 2, intervals I1 near a, I2 near b, lengths ≥ k, product = y^l):
- A prime p ≥ k divides at most one term of each interval, so its exponent in one term need not be a multiple of l; it is
  paired with a term of the other interval. Every such shared prime divides m' − m, which lies in a window of length |I1| + |I2| around b − a.
- abc on consecutive terms m, m + 1 gives rad(u(m)) rad(u(m+1)) ≳ m^(1 − 2/l − ε) / P_k², where u(m) is the shared-prime part and
  P_k the product of primes below k. For l = 2 this is empty, and squares are the real obstacle: [363] has infinite families for fixed small lengths.
- For l ≥ 3 the counting bounds found so far do not close: a term of I1 can itself be a prime that divides a term of I2.
- Needed: a structural idea for squares, or a restriction to l ≥ 3 with a sharper count (that would be partial and not prize-eligible).

## Erdős 1108 = JSP-000919 (finitely many k-th powers / powerful numbers among sums of distinct factorials)

Status: open; Brindza–Erdős: for a fixed number r of factorials, the largest one is bounded in terms of r. Largest known square:
1183893² = Σ i! over {1,2,3,7,…,15} (forum, 2025).
- Writing S = N! + R with R < 2 (N − 1)!, abc on (N!/g, R/g, S/g) gives nothing, because R is an arbitrary number of size about (N − 1)!.
- The difficulty is the unbounded number of terms; many-term abc (OpenAI's `sharp_higher_abc`) has a fixed number of terms and an exceptional set.
- Needed: an argument using the 2-adic or p-adic structure of factorial sums, or a sieve over the 2^N choices.
- Computation (2026-12-30, [fsum](fsum/README.md)): no e-th powers (e = 2, 3, 5, 7, 11, 13) other than the known ones below 87!; the previous square range was 48! (OEIS A025494). Uses the fact that sums of distinct factorials are exactly the numbers with factorial-base digits 0/1.

## Already taken (do not redo)

Erdős 367, 373, 393, 935, 936, 977 abc consequences; Erdős–Woods existence (850 variant); Brocard / Erdős 398 (Tariolle, Palomar, full list {4, 5, 7}).
All 252 JSP problems marked "Solved, no Lean" already have PRs that record existing Lean proofs.
