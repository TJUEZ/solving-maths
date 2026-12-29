# Open MathOverflow questions added upstream on 2026-12-27/28: counterexample searches (2026-12-29)

All searches found **no counterexample**. These are evidence only; none of the questions is settled. Each script runs about a minute
(`python s<number>.py`; `ntools.py` holds factoring and an exact determinant, written here because sympy is not installed).

| Question | What was checked | Note |
|---|---|---|
| [507351](https://mathoverflow.net/questions/507351) σ₂ and primes | every n < 929,196 | The MO answer reduces a counterexample to m = σ₂(n) − n being a composite m with σ₂(m) − 1 a square (very sparse, in the OEIS). Since n < √m + 1, our range covers every listed term up to 1,915,798,072 |
| [518397](https://mathoverflow.net/questions/518397) determinant of prime blocks | blocks of length 3 to 259, exact determinant | |
| [519996](https://mathoverflow.net/questions/519996) T(T(gap)) = ∅ | every prime gap below 3,000,000 | The MO answer rewrites T through p-adic valuations |
| [470571](https://mathoverflow.net/questions/470571) J(n²+1) < J(n⁴+1) | every even n < 5,798,952 | |
| [516513](https://mathoverflow.net/questions/516513) odd primitive abundant numbers | all 557 such numbers below 3,000,000, subset sums of divisors | |
| [480370](https://mathoverflow.net/questions/480370) strengthened union-closed conjecture | **all** 4,959 nonempty union-closed families on 4 points (count matches OEIS A102896), plus 4.3 million random families on 5 to 8 points | |
| [514705](https://mathoverflow.net/questions/514705) elementary symmetric Frankl | 87,816 random families on ≤ 6 points with local search over the weights x | smallest margin found was 0 (equality), never negative |

Not searched: [518350](https://mathoverflow.net/questions/518350). It asks whether n perfect matchings of K_{n+1,n+1} always have a rainbow matching of size n,
a special case of the Aharoni–Berger conjecture; a small counterexample is unlikely.

Prior work: no GitHub issue or repository mentions these questions apart from the upstream PRs that added them.
MathOverflow (read through the public API on 2026-12-29): 480370, 514705, 516513, 518350 and 518397 have no answers; 507351 and 519996 have one partial answer each.

## Follow-up on 480370 (second run on 2026-12-29)

**Exhaustive check on 6 points.** `uc480370.c` enumerates every union-closed family on a ground set of at most 6 points, each exactly once
(through its join-irreducible sets), with and without the empty set. Counts agree with OEIS A102896: 4,943 families with at least two sets
on 4 points, 2,771,071 on 5 points and 151,947,502,883 on 6 points (= 2·(75,973,751,474 − 1) − 63). **No counterexample.** The bound is tight: on 6 points 16,860 families have no difference above exactly half, and in 14,219 families
only a difference of two or more points works (no singleton difference reaches half).
Run: `gcc -O3 -o uc uc480370.c; ./uc 6 64 w` for w = 0..63 (64 cores, the slowest worker took about 51 minutes; the work split was uneven).

**This conjecture is equivalent to Frankl's union-closed sets conjecture, so the check above adds little.**
lefttosolve2/open-math-agents already has the reduction (`reductions/mo-480370.R1.lean`, step H1 proved in Lean there; idea credited to
@alecsadl3r-eng; the singleton-difference families are the "reduced" families of Marigo and Schipani). Sketch: take the inclusion-minimal
nonempty differences A \ B. Every member of the family either contains such a difference or misses it, and two different minimal differences
are disjoint. Replacing each member by the set of minimal differences it contains gives a union-closed family with the same number of sets,
on at most as many points, in which every point is a singleton difference and has the frequency of the corresponding difference. Frankl's
conjecture for that family gives the strengthened statement. Consequently the strengthened statement already follows from the known cases of
Frankl's conjecture: ground sets of at most 12 points (Vučković–Živković, IPSI BgD Trans. 13 (2017)) and families of at most 50 sets, and
Gilmer-type constant-fraction bounds transfer to it. The MathOverflow question has no answer that says this; we did not post one
(posting needs the user's approval).
