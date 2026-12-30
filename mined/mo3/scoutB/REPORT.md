# scoutB report — MathOverflow batch of 2026-12-29/30 (20 ids), 2026-12-31

**Result: none of the 20 statements was settled.** None reached class A (no witness, counterexample or short proof found).
I ran four searches far beyond the published ranges (357133, 415350, 501409, plus numerical checks of 491811 and 495096); all came back negative.
Two literature findings matter:
- **357133.** The q = 3 case of the prime Feit–Thompson conjecture is usually credited to Le (2012). arXiv:2504.11666 (2025) says Le's Lemma 2 seems to contain a mistake, and that the method only gives q = 3 with p ≢ 8 (mod 9). So q = 3 is open even for primes.
- **383481.** The statement is false under GRH (Erdős–Murty 1999), so the expected answer is "no". It is not settled unconditionally.

Nothing was committed, pushed or submitted. All files are in `D:/mathwork/r1231/mo3/scoutB/` (copies of the programs in `/data/workspace/wzx/r1231/scoutB/` on 186).
All my processes on 186 are finished; I checked for leftovers at the end. Compute used: about 11 core-hours, never more than 16 threads, all under nice.

Prior-work sources checked for every id:
- upstream PRs and issues (`gh search prs/issues --repo google-deepmind/formal-conjectures <id>`): only the formalization PRs, see `prior/upstream_prs_issues.txt` and `prior/pr_bodies.txt`;
- open-math-agents statements, reductions and proofs (`oma_check.txt`, dossiers): **no proof exists for any of the 20**;
- the oneski dossiers that exist (`prior/dossier-<id>.md`, 12 of the 20);
- `gh search code "mathoverflow_<id>"` for all 20 ids: only the dsj1984/whatssettled-data index, which mirrors the upstream "research open" label (`prior/code_search.txt`);
- Botnet forum search and Palomar search on the id and on keywords: nothing (`prior/botnet.txt`, `prior/palomar_botnet_ids.txt`);
- MO text and comments (no answers);
- OEIS and web/arXiv searches as listed in the table.

## Table

| id | statement (one line) | prior work found | class | what I did | result |
|---|---|---|---|---|---|
| 173442 | θ_b := ∑ d_k b^{-k} (d_k = decimal digits of √2) is transcendental for every b > 10 | OMA reduction R1, open: every algebraic irrational has digit 10 in base 11 (dossier). Missing-digit results for algebraic numbers are not known. | C | read | open (would need a missing-digit theorem for algebraic numbers) |
| 334687 | {x : x \| f(x)} infinite, f = binary digits read in base 3; odd variant | OEIS A062845 (Skordev, Resta: terms up to ~10^16); OMA R1 with H2 open | C | read | open; the heuristic count grows like log, and no construction is known |
| 336569 | infinitely many n with ∑_{r<n} μ(r) gcd(n,r) = 0 | OMA statement; dossier (barrier: needs M(p−1)=0) | C | Wrote f(n) for the sum. Derived f(cP) = −(P−1)f(c) + ∑_{d\|c} φ(d)μ(d)M_d(cP/d−1) for a prime P > c, using Greg Martin's identity. So f(3P) = M(3P−1) − 2M_3(P−1): zeros of f generate Mertens-type families, but each new zero is still a placement problem for Mertens sums | open, no elementary family |
| 350784 | w_p = (1−1/e)p + O(√p) | OMA R1 (two open bounds) | C | read | open |
| 352195 | density of {n : n is a QNR mod p_n} is 1/2 | OMA R1 (H2 open) | C | read | open (MO comment: hopeless) |
| **357133** | no distinct coprime square-free p, q > 1 with (p^q−1)/(p−1) \| (q^p−1)/(q−1) | Asker checked p, q ≤ 2000. The prime case (Feit–Thompson) is open. q = 3 for primes is "Le 2012, PAMQ 8(3)", **but arXiv:2504.11666 Remark: Le's Lemma 2 seems wrong; only q = 3, p ≢ 8 mod 9 follows**. No OMA entry or dossier. | B | See section 357133 below | **no counterexample**: q = 3 with square-free p < 10^12; odd q ≤ 101 with p ≤ 10^6; q < p ≤ 3000 |
| 376777 | φ(n²)σ(n²) injective on n ≥ 1; σ(n²)/φ(n²) injective | Sun verified both for n ≤ 10^7; OMA reductions with 3 open leaves | C | Noted F(n) = φ(n²)σ(n²) = n⁴∏_{p^a‖n}(1−p^{−2a−1}) ∈ (n⁴/ζ(3), n⁴), so a collision m < n needs m > 0.955n. No search (expected count ≈ 0) | open |
| 378147 | a_n = 1 + ∑_{j<n} D_{2j+1}(n−j) → ∞ | OMA R2 (H1 solved, H2 sieve estimate open) | C | Rederived a_n − 1 = #{(e,t) ≥ 1 : (2et+1) \| 2(n−e)+1}. Every elementary family gives divisor counts of fixed linear forms in n (n, 2n−1, n+1, n−1, …), and all of these can be small at the same time | open |
| 383481 | ∃ ε∈(0,1), C>0: {p : ord_p(2) ≤ C p^ε} has positive relative density | OMA R1 | C | Literature: unconditionally the density is 0 for ε < 1/2 (primes with ord ≤ y divide ∏_{k≤y}(2^k−1)), and Erdős–Murty give ord_p(a) ≥ p^{1/2+o(1)} for almost all p. **Under GRH, ord_p(a) > p/f(p) for almost all p for any f → ∞ (Erdős–Murty 1999, CRM Proc. 19)**, so the density is 0 for every ε < 1 | **false under GRH**; unconditionally open for ε ≥ 1/2 |
| 388795 | C(a,b) ≤ C(1,b−a+1), counting primes (n²−n+4)/2 | OMA R3: leaves are widths {50,66,74,78,89} (with base residues mod 1020) plus subadditivity of C(1,·) for lengths ≥ 97 | C | Read. A counterexample needs an admissible constellation of about C(1,w)+1 ≈ 20 simultaneous primes, which is out of reach (like the second Hardy–Littlewood conjecture) | open |
| **415350** | ∃ x,y,k > 0, k < x, x³+1 = (x−k)y³ | castor (MO comment): no solution with k ≤ 30000. De Medts: y is not a prime power. OMA R1 reduces it to a Pell-type leaf, which is open. | B | **Complete search of all x < 10^17**, see section 415350 below | **no solution with x < 10^17** (the closest case is x = 19: 19³+1 = 20·7³, with d = 20 = x+1) |
| 439985 | non-CM E/ℚ: #E(F_p) is a square for infinitely many p | none | C | read | open |
| 444761 | every n ≥ 1 is a sum of pairwise non-dividing strict partition numbers | Sun checked n ≤ 1350; Peter Taylor checked n ≤ 4·10^7 (gist in MO comments). No OMA entry. | C | Thought about proof strategies. Summands inside one interval [T,2T) form an antichain automatically, but there are only ≈ 0.42 ln T values q(m) in [T,2T), so one window cannot cover everything. Divisibility across scales cannot be controlled. | open |
| 450161 | ∃K: ω(n!+1) ≤ K for infinitely many n (+ Ω, ≤ 2 variants) | none | C | read | open |
| 475415 | unbounded P-recursive (or D-algebraic) integer sequences take composite \|values\| infinitely often | OMA R1 (first-order case solved, H2 open) | C | read | open |
| 484381 | ∃ m≠n: \|τ(m)τ(n)\| a perfect power | Sun: \|τ(n)\| is not a perfect power for n ≤ 10^6 (Deyi Chen: 10^7), and no pair m < n ≤ 2000 works | C | Reduction: by multiplicativity, a GF(2) dependency among smooth τ(p) values would give \|τ(N)\| = square. But collecting ≈ π(B) smooth τ(p) is infeasible (τ(p) ~ p^{5.5}) | open |
| 484936 | no k,m,n with τ(k)²+τ(m)² = τ(n)² | Sun: max ≤ 10^4; Deyi Chen: x ≤ 10^5, y ≤ 10^6, z ≤ 10^7 | C | read | open |
| 491811 | Sun's mod p² congruences for ∑ a_k(x)/d^k, x ∈ {−1,2,−4}, and the p-adic integrality claims | Sun arXiv:2505.02767 Conj. 4.2 (journal version: Front. Comb. Number Theory 2 (2026)). No later proof found (arXiv and web search); no OMA entry | C | `chk491811.c`: checked **every branch of all four upstream theorems** for 5 ≤ p ≤ 500 (655 congruence checks), and the integrality parts for p ≤ 47, n ≤ 10 (310 checks) | all hold, so the formalization agrees with Sun's numerics; no counterexample, no proof |
| 495096 | two Apéry-number series for 1/π (bases 199+60√11 = (10+3√11)², 1351+780√3 = (2+√3)⁶) | no proof found (Chan–Verrill 2009 and Hemmecke–Paule–Radu, Ramanujan J. 69 (2026) give other Apéry series) | C | `chk495096.py`: both HasSum values evaluated to 80 digits, 200 terms | both identities hold numerically, so the statements are presumably true. A proof needs modular-form machinery (Sato construction) |
| **501409** | every n ≥ 5340 is S(i)+S(j)+2S(k); variant: S is an asymptotic basis of order 4 | Sun ≤ 3·10^5; **OEIS A387790: Smaran Reddy, all 5340 ≤ n ≤ 10^9 (Nov 29 2026)**; OMA R1 | B | Bitset check of every 5340 ≤ n ≤ 10^11 (`sp501409.c`). The checker reproduces exactly the 109 zeros of the OEIS b-file below 10^4 | **no counterexample for n ≤ 10^11** |

## 357133 (generalized Feit–Thompson)

The statement is ∀ p q > 1, p ≠ q, both square-free, coprime ⇒ ¬ A ∣ B, with A = (p^q−1)/(p−1) and B = (q^p−1)/(q−1).

**Reductions:**
- **q must be odd.** If q is even, then p is odd. A = 1+p+…+p^{q−1} is even and B is odd, so A ∤ B.
- **p > q.** A ∣ B forces A ≤ B, and ln x/(x−1) is decreasing.

**Heuristic.** If A is prime, then A − 1 is divisible by p, and Pr[q^p ≡ 1 (mod A)] ≈ p/(A−1) ≈ p^{2−q}. So only q = 3 gives a divergent heuristic sum: ∑ 1/(p log p) over the relevant p. All other q contribute a convergent, tiny amount.

**Family q = 3.** Here N = p²+p+1 divides (3^p−1)/2 iff 3^p ≡ 1 (mod N).

Necessary conditions:
- p ≡ 1 (mod 3) is impossible, because then 3 ∣ N.
- If a prime r divides N, then ord_r(3) divides p. This gives the small-prime sieve.
- **p ≡ 8 (mod 9).** Since 3 ∤ p, 3 must be a cube modulo every r ∣ N. Apply cubic reciprocity (the supplementary law for 3) to the primary associate −1−(p+1)ω of p−ω; the cubic symbol is multiplicative in the denominator.
- **p ≡ 3 (mod 4) for odd p.** If p is odd, 3 must be a square modulo every r ∣ N, so the Jacobi symbol (3/N) = 1.
- Together: **p mod 36 ∈ {26, 35}**.

I checked the last two conditions empirically: for every p ≡ 2 (mod 3) below 40000 with the residue property, the congruence holds (1181 cubic and 1256 quadratic cases), see `cubic_test.py`.

**Programs and runs:**
- **`ft3.c`.** Small-prime sieve plus 64/128-bit Montgomery powering. The arithmetic was checked against Python `pow`, and the sieve counts match an independent Python sieve. Run over all p < 10^11: 5.33·10^9 survivors tested, 0 hits (`logs/ft3_5_1e11.log`).
- **`ft3c.c`.** Wheel version of the same search with the mod-36 filter. Its tested counts agree with `ft3b.c` on two test ranges. Runs: 10^11 ≤ p < 3·10^11 (2.38·10^9 tested, 0 hits, `logs/ft3c_1e11_3e11.log`) and 3·10^11 ≤ p < 10^12 (8.31·10^9 tested, 0 hits, `logs/ft3c_3e11_1e12.log`). **So the q = 3 family has no solution with p < 10^12.**
- **Expected number of solutions.** An empirical estimate (counting the N-prime p) gives ≈ 0.034–0.075 per decade, about 0.45 in total for 2000 < p < 10^11 (`heur3.py`). So the family is sparse but not hopeless: we had about a 1-in-3 chance of a hit, and finding nothing is consistent with the heuristic. The decade [10^11, 10^12) added about 0.034.
- **`ftg.c` (GMP), other q.** All odd square-free q ∈ [5,101] with square-free p ≤ 10^6 coprime to q (21,164,188 pairs), and q ∈ [103,3000], p ≤ 3000 (901,911 pairs): 0 hits. A test mode without the filters reproduces Python's list of divisible pairs exactly.

## 415350 (x³+1 = (x−k)y³)

**Equivalent form.** The equation becomes x³+1 = d·y³ with 1 ≤ d < x, where d = x − k. Equivalently, d_min(x) = (x³+1)/(largest cube dividing x³+1) < x.

**Key bound.** Write a = x+1 and b = x²−x+1; then gcd(a, b) divides 3. Let w³ be the largest cube dividing b/3^{[3|b]}; every prime of w is ≡ 1 (mod 3). Then d_min ≥ b′/w³, so a solution needs 3w³ ≥ x. Also w < X^{2/3}.

**Exact enumeration (`cube415.c`):**
- **Phase A.** Depth-first search over w with w³ ≤ X. At internal nodes, candidates in the root classes mod w³ up to 3w³ are tested assuming w is maximal; this test is exact when it is and never gives false positives. At leaves, the CRT roots below X get an exact test.
- **Phase B.** Every prime ℓ ≡ 1 (mod 3) up to X^{2/3} ≈ 2.15·10^11 (4.30·10^9 primes, segmented sieve), plus prime powers with ℓ^{3e} > X. Here the only possible x is a root of t²−t+1 mod ℓ^{3e} that lies below X, and it gets an exact test.

**Validation.** I relaxed the condition to d_min < λx and compared with an independent brute force (`brute415.c`): identical hit lists for x < 10^6 and x < 2.6·10^6, for λ = 1, 2, 5, 30, 1000, 20000, 100000 (up to 990 near-solutions), see `logs/validate415.log`.

**Runs:**
- X = 10^12: 0 hits.
- X = 10^14: 0 hits.
- **X = 10^17: 0 hits** (`logs/c415_1e17.log`; 14 min on 12 threads).

Near misses: for λ = 2 the only hit below 10^6 is x = 19 (d = 20). For λ = 5 the hits are x = 2 (d = 9), x = 8 (d = 19; 8³+1 = 19·3³) and x = 19.

## 501409

**Method.** I built a bitset of all S(i)+S(j) ≤ N. For each block of 2^20 values of n, I OR in shifted copies T[n−2S(k)] until the block is full, then check any remaining n exactly.

**Runs** (each `bad=0`):

| range | time | log |
|---|---|---|
| [5340, 10^9] | 3 s | `logs/sp501409_5340_1e9.log` |
| [10^9, 10^10] | | `logs/sp501409_1e9_1e10.log` |
| [10^10, 10^11] | 5 min, 12 GB | `logs/sp501409_1e10_1e11.log` |

Every n in these ranges was covered with k ≤ 416.

**Validation.** The same program run on [1, 10^4] reproduces exactly the 109 zeros of A387790 (`logs/validate501409.log`).

## Files
- Programs: `ft3.c`, `ft3b.c`, `ft3c.c`, `ftg.c` (357133); `cube415.c`, `brute415.c` (415350); `sp501409.c`; `chk491811.c`; `chk495096.py`; `sievecheck.py`, `heur3.py`, `cubic_test.py`.
- Logs: `logs/`. Prior-work material: `prior/`.
- No Lean files: nothing reached class A.
