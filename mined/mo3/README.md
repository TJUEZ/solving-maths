# Third MathOverflow round: the 71 questions upstream added on 2026-12-29/30 (run of 2026-12-31)

Upstream formal-conjectures (main 384a0d0e, 2026-12-30 10:37 UTC) added **71** MathOverflow files after the snapshot used for
[mo2](../mo2/README.md). All are tagged `research open`, and none of the questions has an answer on MathOverflow (`summary.txt`: id, answer count,
title). Three parallel agents (scoutA, scoutB, scoutC) took about 20 ids each; their full reports and programs are in the subfolders.

## Result

**None of the 71 was settled by us.** No witness, no counterexample, no proof, so there is no Lean file. Searches went beyond every range we found
published; all came back empty. Two small partial results and one data set are new as far as we can tell (see below).

### Already settled by others

lefttosolve2/open-math-agents (OMA) has `proofs/mo-<id>.lean` for 11 of the 71. scoutC compared their statements with upstream's (by reading,
nothing compiled):

| id | settles upstream? |
|---|---|
| 343847, 423652, 491655 | yes, main statement and its variant are true |
| 363834, 499750 | yes, true |
| 477262 | main statement true; `variants.distinct` not settled |
| 479710 | yes (the answer is "yes") |
| 390459 | **upstream main is false** (OMA disproof); `variants.specific` is then false too, via a short bridging lemma |
| 513363 | **upstream main is false** (det M₄₀₀₇ = 0); needs small bridging lemmas (ℤ vs ℚ matrices, two nim-multiplication definitions) |
| 315341, 376778 | no: OMA proves a different claim (part (iii), resp. the known triples identity instead of runs of four) |

So 13 upstream statements in 9 files are settled by OMA's work while upstream still says `open`. That is OMA's result, not ours.

### Searches (no counterexample or witness in any of them)

| id | question | checked before | checked now | where |
|---|---|---|---|---|
| 356789 | p² = x²+2y²+3·2^z for every prime p | n ≤ 5·10⁹ (Sun, Hou) | every prime p < 10¹¹; a filtered screen (2% most likely to fail) of the primes in [10¹¹, 4·10¹¹) | scoutA/s356789 |
| 357133 | Feit–Thompson for coprime square-free p, q | p, q ≤ 2000 | q = 3 with square-free p < 10¹² (needs p ≡ 26 or 35 mod 36); odd q ≤ 101 with p ≤ 10⁶; q < p ≤ 3000 | scoutB |
| 415350 | positive solutions of x³+1 = (x−k)y³ | k ≤ 30000 | every x < 10¹⁷ (exact enumeration, validated against brute force) | scoutB |
| 501409 | every n ≥ 5340 is S(i)+S(j)+2S(k), S = sums of initial primes | 10⁹ (OEIS A387790) | every n ≤ 10¹¹ | scoutB |
| 491811, 495096 | Sun's congruences / 1/π series with Apéry numbers | — | all four statements of 491811 for 5 ≤ p ≤ 500; both series of 495096 to 80 digits (consistent, no proof) | scoutB |
| 515124 | variants of the Alaoglu–Erdős formula give highly abundant numbers | — | all values up to 7.44·10²⁷ (n ≤ 259 / 295 / 295) | scoutC/q515124 |
| 511491 | a lower bound for the n-th composite number | — | k = 3..10 for all 2 ≤ m ≤ n ≤ 3·10⁴, k = 3, 4 for n ≤ 3·10⁷, m ≤ 50; exact coefficients c₁..c₁₀ derived | scoutC/q511491 |
| 519670 | Chen-type representations of primorials | — | strong form for 4 ≤ n ≤ 29 | scoutC/q519670 |
| 214595 | 10^(2^r)+{1,3,7,9} all prime infinitely often | OMA covering route, 0.847% of r left | primes below 10⁹: best covering leaves 2.1%; stopped because OMA is ahead | scoutA/s214595 |
| 301624 | Mersenne quadratic non-residues | — | p < 2·10⁶ and all p with ord_p(2) ≤ 72; proved for p ≡ 5, 7 (mod 8) | scoutA/s301624 |

### Partial results and data

- **516850** (are there graphs on arbitrarily many vertices with exactly half of their spanning subgraphs connected?). The asker knew examples for
  n = 2, 3, 7, 8, 9, 10. scoutC found examples for **every n = 7, …, 15** (123 graphs up to isomorphism, `scoutC/g516850/all_classes.txt`,
  one graph per line `n m u1 v1 …`). Each count C(G) = 2^(m−1) was checked with exact 128-bit arithmetic; the 23 graphs with n ≥ 13 also with Python
  big integers, and the coordinator rechecked n = 13 and 15 examples with a separately written counter. No infinite family was found; the report
  explains why several natural constructions cannot work (gadget substitution, bounded degree, one-parameter families, K_{a,b} for a ≤ 14, b ≤ 3000).
- **508562** (Wagstaff numbers W(p) = (2^p+1)/3). Derived by scoutC: for a prime q ∣ W(p), p > 3, the Fermat quotient of 2 satisfies
  E(q) ≡ 3·(W/q)·p⁻¹ (mod q), and E(q) is odd exactly when ⌊(⌊3W/q²⌋ − 3)/p⌋ is odd. Hence every prime factor q > √W(p) has E(q) odd, so the
  conjecture holds whenever W(p) has such a factor (in particular when W(p) is prime or a semiprime). Checked on 63 prime factors (p < 140) by scoutC and on
  17 (p < 48) by the coordinator. We did not search the literature beyond the MathOverflow thread.
- **383481** is false under GRH (Erdős–Murty 1999: ord_p(a) > p/f(p) for almost all p), so the expected answer is "no"; unconditionally open for ε ≥ 1/2.
- **357133**: arXiv:2504.11666 remarks that Lemma 2 of Le (2012), usually cited for the case q = 3 of the prime Feit–Thompson conjecture, seems wrong; then only
  p ≢ 8 (mod 9) follows, and q = 3 is open even for primes.

Everything else (about 50 questions) is an infinitude statement, an analytic estimate or a problem already searched far beyond reach; see the three tables.

## Prior-work checks

For every id: upstream PRs and issues (only the formalization PRs), OMA statements/reductions/proofs, oneski/left-to-solve-dossiers, `gh search code
"mathoverflow_<id>"` (only upstream and a status mirror), Botnet and Palomar (nothing), OEIS where a sequence is involved.

## Files

- `ids.txt`, `summary.txt`, `fetch_mo.py`, `dump_mo.py`: the question list and the stackexchange download (the downloaded text itself is not committed).
- `scoutA/REPORT.md`, `scoutB/REPORT.md`, `scoutC/REPORT.md`: per-question tables, methods, validation and logs.
- Compute on 186: about 11 core-hours (scoutB), 90 min × 16 threads (scoutA), 80 min × 16 threads (scoutC), all under nice; no processes left running.
