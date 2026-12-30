# scoutA report: 20 MathOverflow questions (round 2026-12-31)

**Result: none of the 20 could be settled.** No witness and no counterexample was found, and no proof either.
The one real search, 356789, found no counterexample:
- every prime p with 5·10^9 ≤ p < 10^11 was checked completely;
- the 1.15·10^10 primes in [10^11, 4·10^11) were screened with a filter, and none was found (section 2).

Total compute used: about 90 min of 16 threads on 186, under nice.

Upstream statements: `D:/mathwork/r1231/fc/formal-conjectures-384a0d0e/FormalConjectures/Mathoverflow/<id>.lean` (main 384a0d0e).
MO text: `D:/mathwork/r1231/mo3/data/<id>.txt`.

## 0. Prior-work checks (all 20 ids)

| source | result | file |
|---|---|---|
| open-math-agents `proofs/mo-<id>.lean` | none exists for any of the 20 ids | `prior_oma.txt` |
| open-math-agents `statements/mo-<id>.lean` | exists for 16 ids (all except 229878, 301624, 321823, 356789, 446580) | `prior_oma.txt` |
| oneski/left-to-solve-dossiers | 15 dossiers, read; the relevant ones are cited in the table | `dossiers/` |
| `gh search code "mathoverflow_<id>"` | only the upstream file and `dsj1984/whatssettled-data`, a status mirror that just says "open" | `prior_codesearch.txt` |
| upstream PRs/issues | only the formalization PRs #12377–#12564; no issues | `prior_upstream.txt` |
| Botnet forum | no hits | — |
| Palomar | no relevant hits | — |
| our repo (README, `mined/**`) | none of the 20 ids appears | — |

"OMA" below means lefttosolve2/open-math-agents. Their statements, reductions and proofs live at
https://github.com/lefttosolve2/open-math-agents/tree/main (`statements/`, `reductions/`, `proofs/`).
Dossiers are at https://github.com/oneski/left-to-solve-dossiers/tree/main/dossiers.

## 1. Table

Classes: A = can be settled now; B = finitely checkable, worth a search; C = deep, open or infinite.

| id | statement (upstream form) | prior work found | class | what I did | result |
|---|---|---|---|---|---|
| 170350 | infinitely many prime pairs p<q whose sum of primes in [p,q] equals pq | OMA statement and dossier; MO comments (fedja: "will outlive any of us") | C | read | open; an infinitude claim, so no finite settlement |
| 214595 | infinitely many r with 10^(2^r)+{1,3,7,9} all prime | OMA covering route (details below the table); Rouse's MO comment | C | scanned all primes q < 10^9 for periodic obstructions (below the table) | no covering found; agrees with OMA's survivor fraction levelling off |
| 220902 | infinitely many primes (2m+1)^2−2^(2s+1), m,s ≥ 1 | OMA statement and dossier; MO comment (GH from MO: harder than Friedlander–Iwaniec) | C | read | open |
| 229878 | ∃ finite set P of primes with infinitely many prime values 2^m0·∏p^mp+1 | no OMA statement; MO comment (Rouse: no such set known) | C | checked the Lean form for degenerate P: P=∅ or {2} reduce to Fermat primes, and the map from tuples to values is finite-to-one | open; no loophole |
| 250504 | every n>1 is a prime plus a palindrome (0 counts) | OMA statement and dossier; Shallit verified to 10^7 (MO) | C | heuristic only: about 2√n/ln n representations | not searched (no realistic chance) |
| 301624 | ∀ p>3 prime ∃ prime q with 2^q−1 a non-square mod p | none (no OMA statement or dossier) | C | partial results and two small checks (below the table) | none found up to 2·10^6 and for ord ≤ 72; open |
| 302465 | ∀ n>0: n=w²+x²(1+2y²+2z²), x≠0 | OMA reductions R1/R2 with open representation leaves; A275738 verified to 10^6 | C | read | open (needs ternary forms) |
| 316298 | ∀ n>0: n=x²+y²+φ(z²), z>0 (and a variant with a prime condition) | OMA statement and dossier; Sun verified the stronger form to 10^6 (A262311) | C | noted x²+y²+k(k+1) is universal by 3 squares, but k+1 must be prime | open |
| 321823 | ten tuples (a,…,f) universal over ℕ (Sun) | none in OMA | C | read | open (needs ternary quadratic forms with congruence conditions) |
| 322271 | parity of the i-th root in ordered 3-square representations above 14617/15618/25582 | OMA R1 (squarefree case `R1.H1` open) and R2 | C | read | open |
| 326123 | n ∣ 2^n+2 ⇒ n squarefree | OMA deep reduction tree with Wieferich-type leaves; MO: a counterexample needs a new Wieferich prime, so n > 2·10^34 | C | rederived: p² ∣ n forces p Wieferich; 1093 and 3511 are excluded | open |
| 331984 | ∀ m>1 ∃ n ≤ m²−m with φ(m+n) ∣ n | OMA R2 reduces to distinct-odd-prime Goldbach (Lean-certified for m ≤ 32773) | C | families below the table | open; Goldbach-type |
| 332255 | ∀ p>5 ∃ prime q<p whose inverse mod p is a square | OMA statement and dossier; Sun verified p < 2·10^8 | C | heuristic only: failure probability about exp(−√p/ln p) | not searched |
| 356789 | ∀ prime p: p² = x²+2y²+3·2^z | Sun and Hou verified all n ≤ 5·10^9; the first failing n is 5884015571 = 7·17·49445509 (composite), A301471; no OMA statement | **B** | big search on 186 (section 2) | no counterexample below 10^11; none found by the screen in [10^11, 4·10^11) |
| 360182 | infinitely many primes x²+(x+y)y² | OMA statement and dossier; MO comment (S. Y. Xiao: Friedlander–Iwaniec methods fail here) | C | checked that no parametrisation reduces it to a linear or binary-quadratic problem | open |
| 389960 | ∀ n: n=⌊(a³+b³)/2+(c³+d³)/6⌋ with a ≥ max(b,1), c ≥ max(d,1); variant ∃(m,n) | OMA R1 (n ≤ 180 in Lean; `R1.H2` open); Sun verified 10^5 | C | estimates below the table | not searched (no realistic chance); the variant is a 4-cube Waring-type problem, open |
| 418927 | infinitely many n with φ(n) ∣ σ(n) | OMA R1: Mersenne family or ≥3 prime factors; A020492 (544768 terms below 10^14) | C | rederived: for n=2^a·p a Mersenne prime is forced | open |
| 441440 | infinitely many twin primes p ≡ 3 (mod 4); variant: TPC ⇒ all admissible classes | OMA statement and dossier | C | checked: the variant has no local obstruction and is not vacuous | open |
| 446580 | every even n>44 with 8∤n is x²+y²+z⁴+t⁴ | none in OMA; joro verified to 10^7 | C | heuristic only: about √n representations; local obstructions would already show below 10^7 | not searched |
| 461569 | ∃ n>375501 outside the listed families with digit sum of n² equal to 9 | OMA reductions; OEIS A384095: no further term below 10^40 (Chai Wah Wu, 2025) | C | checked that no other two- or three-block family exists, given the known digit-sum-4 squares | nothing new; already searched to 10^40 |

### Details behind the table

**214595 (covering congruences).**
- OMA's route, from their dossier:
  - `R1` excludes every r ≥ 2 with r ≢ 3 (mod 6), using the primes 7, 19 and 113.
  - `R1.H2.R1` adds 20 more classes; 430 of 2520 classes survive.
  - `R3` uses 605 periodic rows; about 0.847% of r survive.
- Our scan: `s214595/scan.c`. For each prime q < 10^9, it computes the eventual period P of 10^(2^r) mod q and the classes of r where q ∣ 10^(2^r)+k.
  - 4628 primes have such a class with P ≤ 2·10^5 (`hits_1e9.txt`). Examples: 19 gives r ≡ 5 (mod 6); 113 gives r ≡ 1 (mod 3).
  - For the best modulus L ≤ 3·10^6, 2.1% of r stay uncovered (`cover.py`, using all useful primes with P ∣ L).
- Structural fact: for an odd number u, only the prime factors of Φ_u(−3)·Φ_u(−7)·Φ_u(−9) can supply classes of period ord_u(2). So for each period there are only finitely many useful primes, and a random-class model predicts no finite covering.
- Not pushed further, because OMA is on the same route with better numbers.

**301624 (Mersenne non-residues).**
- Reduction: by Dirichlet, only q mod d matters, where d = ord_p(2) (q coprime to d, or q ∣ d).
- Easy partial result: for p ≡ 5, 7 (mod 8), take a prime q ≡ −1 (mod p−1). Then 2^q−1 ≡ −1/2 is a non-residue. The open cases are p ≡ 1, 3 (mod 8).
- For the weaker "any n ≥ 1" version, a counterexample would need p ≡ 1 (mod 8) and ⟨2⟩∪{0} to be a clique in the Paley graph.
- Checks (`s301624/`):
  - every prime with ord_p(2) ≤ 72 (110 primes): fine;
  - every p < 2·10^6: fine, and the smallest working q is at most 61.

**331984 (shifted totient).** Families that work:
- m a prime power: take m+n = p^(e+1);
- m−1 prime: N = 2(m−1);
- m−2 prime: N = 3(m−2).

The general N = k·p reduces to Goldbach-type conditions.

**389960 (floors of four cubes).**
- On average about 0.93·n^(1/3) representations, which is about 43 at n = 10^5.
- No local obstruction mod 7 or 9.

## 2. 356789: search for a prime p with p² ≠ x²+2y²+3·2^z

**Criterion.** m is of the form x²+2y² iff every prime ≡ 5, 7 (mod 8) divides m to an even power.

**Valid z.** We check m = p²−3·2^z for 0 ≤ z with 3·2^z < p².
- z=2 never works: m ≡ 5 (mod 8).
- z=0 can work only when p ≡ ±3 (mod 8).

**Program** `s356789/sq3.c` (C, 128-bit Montgomery arithmetic) works in two phases.
- Phase 1 certifies p as soon as one z gives m = (2 or small primes ≡ 1, 3 mod 8, all below 1024) × (1 or a base-2 strong probable prime). Such a prime cofactor is automatically ≡ 1, 3 (mod 8).
- Phase 2 handles p with no phase-1 certificate. It factors every m completely (trial division, then Pollard–Brent) and decides exactly. Primality there uses Miller–Rabin with the first 13 prime bases, which is deterministic below 3.3·10^24; all m < 10^23.
- Self-test: it reports n = 5884015571 as non-representable, which matches Sun.
- Cross-check: all 378 phase-2 decisions in a test range were confirmed by sympy `factorint`, including that no smaller z works.
- A thread-race bug in an earlier version (`sq2.c`, kept only for the record) was found by this cross-check and fixed before the real runs.

**Run 1: every prime in [5·10^9, 10^11).** 3,883,100,590 primes, which equals π(10^11)−π(5·10^9). Wall time 59 min with 16 threads under nice (`run1_summary.txt`).
- 902,926 primes went to phase 2, and all were resolved exactly.
- **No counterexample.** Together with Sun and Hou's n ≤ 5·10^9, every prime p < 10^11 has a representation.
- Caveat: phase-1 certificates rest on base-2 strong probable primes. A composite passing that test could only hide a counterexample; it can never create a false one.

**Statistics** (`stat1_hist_raw.txt`, `stat2_pairs_raw.txt`; exact counts for ~10^5 sampled primes near 10^11).
- The number of representable z per prime averages 17.4 (sd ≈ 3.5); the minimum seen was 5.
- The surviving z after the small bad primes, S, averages 29.2. Each survivor is representable with frequency ≈ 0.6.
- Independence model: P(no z works) ≈ E[0.4^S] ≈ 10^−11 per prime. The observed lower tail is about 3–4× heavier than this model, so the real rate may be 10^−11 to 10^−10.
- So the expected number of counterexamples below 10^11 is ≲ 0.4, consistent with finding none. It grows slowly with p: heuristically the property fails for infinitely many primes, just as it does for n = 5884015571.

**Run 2: filtered screen of [10^11, 4·10^11)** (`s356789/sq4.c`, threshold S ≤ 24).
- Only primes with at most 24 surviving z go through phases 1 and 2. This keeps about 4.4% of primes and about 80% of the model's counterexample mass.
- This is not a complete verification of the range.
- Wall time 22 min with 16 threads under nice (`run2_summary.txt`).
- 11,462,950,844 primes screened, which equals π(4·10^11)−π(10^11). 245,848,754 of them (2.1%) passed the filter and were checked in full; 317,971 needed exact phase 2.
- **No counterexample.**
- Caveat: S grows with p, so a fixed threshold retains less of the model mass near 4·10^11, roughly 2/3 instead of 80%.

## 3. Files

| item | path |
|---|---|
| this report | `D:/mathwork/r1231/mo3/scoutA/REPORT.md` |
| 214595 scanner, hits, covering script | `s214595/scan.c`, `hits_1e9.txt`, `cover.py`, `scan_summary.txt` |
| 356789 programs | `s356789/sq3.c` (complete search), `sq4.c` (filtered), `stat.c` and `stat2.c` (statistics) |
| 356789 logs and statistics | `s356789/run1_summary.txt`, `stat*_raw.txt` |
| 301624 scripts | `s301624/smalld.py`, `direct.py` |

Server 186 copies are under `/data/workspace/wzx/r1231/scoutA/`. No processes of mine are left running.
