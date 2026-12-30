# New upstream MathOverflow statements: triage and computer searches (2026-12-30)

Upstream formal-conjectures gained **131** MathOverflow files after the snapshot 5f2098d5 of 2026-12-24 that we have on 186. The brief estimated about 45. Almost all were added on 2026-12-27/28/29; the 7 searched the day before (507351, 518397, 519996, 470571, 516513, 480370, 514705; see `mined/mo/README.md` in the repo) are skipped. This leaves **124 questions**, all tagged `research open`, all triaged below.

The statements are written directly, without `answer(sorry)`. So an explicit witness proves an `∃` statement verbatim, and a counterexample to a `∀` statement proves its negation.

MathOverflow text (question, answers, comments, read through the stackexchange API on 2026-12-30) is in `data/<id>.txt`, produced by `fetch_mo.py` and `dump_mo.py`.

## Result

**No witness and no counterexample was found for any question.** Nothing here settles a question, and there is no Lean file. The table lists the 12 questions searched; for most of them the checked range now goes well beyond what MathOverflow reports:

| Question | Statement | Previously checked (source) | Checked now | Scripts |
|---|---|---|---|---|
| 475478 | Sokal: f(s_λ) is m-positive; Stanley (variant): f(m_λ) is m-positive, where f(e_k) = e_k(x)e_k(y) | nothing reported | **every λ with \|λ\| ≤ 21**: all coefficients of f(m_λ) in the basis m_ν(x)m_ρ(y) are ≥ 0. Stanley's form implies Sokal's, so the main theorem also holds for \|λ\| ≤ 21. | `s475478.py`, `s475478p.py`, checks `check_M475478.py`, `check2_475478.py` |
| 343742 | each irrep of S_n is an eigenspace of one class sum | n ≤ 8 (asker, Maple) | **n ≤ 50**: every λ is separated by some class; no λ has only one separating class for 4 ≤ n ≤ 50 | `subB/cs343742.c`, `subB/ref343742.py` |
| 418213 | a(n−1,n) is prime | n ≤ 5·10^8 (Omielan) | **n < 10^10** | `subA/t1_fast.c`, `subA/t1_ref.c` |
| 418058 | 12n+5 = 2x²+5y²+9z²+xyz, x,y,z ≥ 0 | n ≤ 10^6 (Sun) | **n < 10^10** | `subA/t4_sieve.c`, `subA/t4_direct.c` |
| 518465 | n^(n+1)+(n+1)^(n+2) is never a perfect power for n ≥ 2 | n ≤ 200, k ≤ 1500 (asker) | **2 ≤ n ≤ 10^5, all k** (modular certificates) | `subA/t2_pow.c`, `subA/t2_gmp.c` |
| 513021 | x^z+y^y = z^x with x,z > 1 has only (2,1,3) | all values ≤ 10^4 (asker) | **z < x ≤ 2·10^6, all y** (x < z is excluded by an elementary argument on MO) | `subA/t3_xyz.c`, `subA/t3_exact.c` |
| 515132 | S(n) ∣ P(n) in the Ulam spiral iff n ∈ {18,19} | n ≤ 10^6 (asker) | **n ≤ 10^7** | `subA/t5_ulam.c`, `subA/t5_simple.c` |
| 432432 | z³+1 powerful only for z ∈ {−1,0,2,23} | \|z\| ≤ 2·10^7 (Grechuk) | **\|z\| ≤ 10^16**, see the section below | `p432432.c`, check `v432432.py` |
| 512317 | separating union-closed family with Σ2^{f_x} < \|U\|2^{\|F\|/2} | the asker's examples | every family on ≤ 5 points, every lattice with ≤ 14 elements, plus simulated annealing: the minimum ratio is exactly 1 (power sets) | `subB/uc512317.c`, `subB/lat512317.c`, `subB/ls512317.c` |
| 518324 | C(X^n,A^n)+C(Y^n,B^n) = C(Z^n,C^n), n ≥ 3 | nothing reported | ranges below, no solution | `s518324.py` |
| 518315 | the discriminant irreducibility criterion | sufficiency proved for degree ≤ 3 (and 4, per an LLM) in the comments | no reducible f with small coefficients satisfies the criterion | `s518315.py` |
| 506281 | a primitive weird number divisible by p³, p odd | none known per the asker | families 2^k p³ q and 2^k p q³, k ≤ 26: none. **Already solved elsewhere**, see below | `s506281.py` |

**Prior work.** lefttosolve2/open-math-agents already has complete Lean files for four of the 124 questions (I did not compile them):
- `proofs/mo-506281.lean` proves 506281 with an explicit primitive weird number with p ≈ 1.55·10^33 (credit @TommyMaHaoKun, "GPT 6.3 Astra").
- `proofs/mo-474015.lean` ends with an unconditional `OMA.solution`.
- `proofs/mo-52552.lean` and `proofs/mo-515601.lean` are disproofs (`¬` the upstream statement).

I checked `proofs/mo-<id>.lean` for every id. Searching by theorem name and id (GitHub code search, open-math-agents including reductions/) turned up only statement mirrors (dsj1984/whatssettled-data) and partial reductions, such as `reductions/mo-475478.R1.lean` (a hook special case) and reductions for 432432. No precedent was found for the computations above. The ranges are only compared with what MathOverflow and OEIS report: OEIS A375345 records 418213 to 10^6.

## Details of the searches

### 475478 (Sokal / Stanley m-positivity)
- **Formula.** m_λ = Σ_μ c_{λμ} e_μ with c = M^{-1}, where M_{μν} is the number of 0-1 matrices with row sums μ and column sums ν. Hence the coefficient of m_ν(x)m_ρ(y) in f(m_λ) is K^λ_{νρ} = Σ_μ c_{λμ} M_{μν} M_{μρ}, computed exactly with Python big integers.
- **Result.** For every n ≤ 21 (p(21) = 792 partitions; the n = 21 run took 1657 s on 8 processes) the minimum coefficient over all λ, ν, ρ is 0, and no coefficient is negative.
- **Why the variant suffices.** s_λ = Σ K_{λκ} m_κ with Kostka numbers ≥ 0, so Sokal's determinant inherits positivity. The Lean statements use N variables, and a coefficient of m_ν(x)m_ρ(y) is a monomial coefficient whenever ℓ(ν), ℓ(ρ) ≤ N.
- **Checks.** `check_M475478.py` verifies M by brute-force polynomial expansion (n ≤ 7). `check2_475478.py` recomputes f(m_λ) for n ≤ 5 as explicit polynomials in 2n variables, with an independent Fraction inverse.
- **n = 22** would take about 70 min on 8 processes; not run.
- **Related.** arXiv 2511.08969 (cited upstream) proves Sokal's conjecture for ribbon-like shapes.

### 432432 (z³+1 powerful)
- **Reduction.** z³+1 = t·(t² ∓ 3t + 3), with t = z+1 for z ≥ 0 and t = w−1 for z = −w ≤ −2. The gcd of the two factors divides 3. So z³+1 is powerful iff t = 3^e·M with M powerful and coprime to 3, and the second factor (divided by 3 when e ≥ 1) is powerful.
- **Enumeration.** All such t ≤ X are enumerated as a²b³ times powers of 3.
- **Powerfulness test.** The second factor has prime factors ≡ 1 (mod 6). It is trial-divided by those primes up to B with B^5 > Q. The remaining cofactor is then powerful iff it is 1, a square or a cube.
- **Result.** Up to X = 10^16 (both signs of z) the only solutions are z = 0, 2, 23 (z = −1 is excluded by t = 0). That is 2.87·10^8 values of t, each tried for both signs; see `r432432_1e16.log`. The run took 17.9 min on 16 threads; the 10^15 run took 2.6 min.
- **Not finished.** An earlier, badly load-balanced run to 10^17 was stopped after 40 minutes; the partial log `r432432_1e17.log` shows only the known solutions. Trial division to B ≈ X^(2/5) is the bottleneck.
- **Check.** `v432432.py` (direct factorisation, |z| ≤ 2·10^4) gives the same list.

### 506281 (primitive weird numbers with an odd cube)
- **Families searched.** n = 2^k p³ q (q in the window forced by n/q, n/p deficient and n abundant) and n = 2^k p q³ (q essentially forced), with p < q. p runs over all primes in (2^(k+1), 2^(k+2)] plus a small margin, which is the only range where these shapes allow p < q. Every k ≤ 26 is covered.
- **Weirdness test.** Exact: the abundance A must not be Σ t_d d over odd divisors d with 0 ≤ t_d ≤ 2^(k+1)−1.
- **Result.** Form A gives tens of thousands of primitive abundant numbers, none weird. Form B gives none for k ≤ 26.
- **Sanity checks.** 70, 2^6·137²·1931 and 2^10·2081²·129083 are recognised as primitive weird.
- **Superseded.** open-math-agents already proves the statement with a much larger witness of a different shape. Treat this section as superseded.

### 518324 (sums of binomial coefficients of n-th powers)
A term with bottom 1 is an n-th power. S is the set of terms C(X^n, A^n) with A ≥ 2. Cases:
- **TT, pT, Tp** (T1+T2 = T3; X^n + T2 = T3; T1+T2 = Z^n). Every pair of terms with X^n ≤ 10^6 (n = 3: X ≤ 100; n = 4: X ≤ 31), X^n ≤ 2.5·10^6 (n = 5: X ≤ 19) and X^n ≤ 2.1·10^6 (n = 7: X ≤ 8). Exact matching uses residues modulo three primes near 2^61. The n-th-power cases use a 24-prime residue filter with primes q ≡ 1 (mod n), q > 10^6. There were zero survivors.
- **pp and pTp** (X^n+Y^n = T; Z^n−X^n = T). Decided exactly through divisors d = X±Y of T for every term T ≤ 10^36 (50 terms for n = 3, 3 for n = 4, none for n = 5, 7).
- X^n+Y^n = Z^n is excluded by Fermat. The asker's reduction lets n be 4 or an odd prime.
- **Result:** no solution.

### 518315 (discriminant criterion)
- **Why the search is exhaustive per f.** If f = f1·f2, then g(a) = g1(a)·g2(a) with g_i(a) = f_i(|c|a)/f_i(0) ∈ ℤ. A prime |g(a)| forces f_i(|c|a) = ±f_i(0) for some i, which has only finitely many integer roots. So every admissible a is examined for each f.
- **Ranges.** All products f1·f2 with coefficients in [−3,3] and total degree ≤ 6, in [−5,5] and degree ≤ 4, and in [−1,1] and degree ≤ 8 (about 0.7 million pairs (f,a) in total).
- **Result.** No reducible f satisfies 1 < |Δ(g)| < |g(a)|/|lc g| with |g(a)| prime.

### 512317 (union-closed averaging), from subagent B
- **Exhaustive.** Every union-closed family on ≤ 5 points, with and without ∅; the counts match OEIS A102896. The minimum of LHS/RHS is exactly 1, attained only by power sets. The best others are 1.0607, 1.0607, 1.0828, 1.1325 for |U| = 2..5.
- **Lattice form.** All 19.2 million lattices with ≤ 14 elements (counts match A006966), with the optimal set of points: none below 1.
- **Annealing.** About 1.6·10^8 evaluations on 6–12 points: best ≈ (k−1)√2/k.
- **Context.** The question is the c = 2 case of a 1999 question of Duffus and Sands (Bruhn–Schaudt §6.4).
- **Not done:** the 6-point exhaustive run (estimated 4 h on 4 threads).

### 343742 (class sums of S_n), from subagent B
- **Method.** Exact character tables by Murnaghan–Nakayama in 128-bit integers. Collisions were found by hashing and then confirmed exactly.
- **Checks.** Σ dim² = n!, and column orthogonality.
- **Result.** Every λ is separable for n ≤ 50. One class separates all λ only for n ∈ {1,2,3,4,5,7}. The hardest λ still has 7777 separating classes at n = 50.
- **Independent check.** A Python program agrees up to n = 22.

### 418213, 418058, 518465, 513021, 515132, from subagent A
- **418213.** Uses Eberhard's x_m recurrence with a factor sieve. The largest number of steps before a prime is 554,021, at n = 9,718,911,502. Checksums agree with a plain gcd program on sample ranges.
- **418058.** Every pair (y,z) marks the N it represents. The hardest N found, 85,564,496,165, needed 244,159,740 (y,z) trials in the chosen order. The method agrees with a direct per-N search on n < 10^6.
- **518465.** For every prime p ≤ log2 S(n), a prime q ≡ 1 (mod p) certifies that S(n) is not a p-th power (6.26·10^9 pairs (n,p)). GMP `mpz_perfect_power_p` independently confirms n ≤ 3·10^4.
- **513021.** The candidate y comes from y ln y = ln(z^x − x^z) in double precision; candidates are then checked modulo three primes near 2^61. The run relies on a floating-point error bound (about 1e-8, against a 1e-5 tolerance). An exact GMP brute force for x, z ≤ 700 finds only (2,1,3).
- **515132.** S(n) ∣ P(n) iff S(n) is squarefree with all prime factors diagonal primes of index ≤ n. An independent P(n) mod S(n) program agrees for n ≤ 2·10^4.

## Triage of all 124 questions

"∃" means a witness would prove the upstream statement; "∀" means a counterexample would disprove it. "Not finite" means no finite computation can settle the statement as formalised: infinitude, finiteness, density, limits, irrationality, transcendence, existence of an infinite object, or a counterexample that would itself need a non-finite proof.

### 10223 — ∃ n with infinitely many n = 2q − p
Not finite (infinitude).

### 104598 — Goldbach for even n with n−1 prime (∀)
Finite counterexample in principle, but it is a special case of Goldbach, which is verified to 4·10^18. Not searched.

### 111505 — six palindromes a·n^i, i ≤ 5 (∃)
Witness search. The asker checked a, n ≤ 10^7+1. Not searched. The natural family n = 10^k+1 fails at i = 5 because C(5,2) = 10 forces carries.

### 113959 — iterating n + (largest proper divisor) − 1 reaches a prime (∀)
Not finitely refutable: a counterexample is an infinite orbit. Computed to 10^7 on MO.

### 131973 — p ∣ Σ_{k<p} k^k iff p ∈ {17,19} (∀)
A new prime would disprove it, but Carnahan already tested p ≤ 47,537,000 over several weeks. The cost is quadratic in p, so not pushed.

### 13444 — infinitely many p with p² ∣ 2^n + 3
Not finite.

### 135608 — Euler: 8n+3 = (2k−1)² + 2p (∀)
Universal. Mazur calls it unsettled; no search range is given on MO. Not searched (comparable to Goldbach-type sums).

### 144080 — liminf |n sin n| = 0
Not finite.

### 151131 — concatenated digit powers and rationality
Not finite (reals).

### 153426 — ⌊r^n⌋ prime infinitely often
Not finite.

### 17058 — binomial = factorial only in the known cases (∀)
Kuperberg sieved to n = 10^7; Nair–Shorey settle it under the explicit abc conjecture. Not searched.

### 176314 — ∃ k not of the form x⁴+y⁴−z³
Not finite: non-representability needs a proof, and there is no local obstruction.

### 177996 — runs of every length in the half-append sequence
Not finite.

### 196154 — torsion in profinite groups (two statements)
Not computational.

### 225929 — ∃ real d with ⌊d^n⌋ prime for all n
Not finite.

### 23547 — 1000 consecutive zeros in π
Infeasible.

### 243771 — q ≡ m! (mod p) with q < p prime, 2 < m < p (∀)
A counterexample is heuristically impossible: there are about p residues m! and about p/ln p small primes. Not searched.

### 258097 — {H_n} < 1/n² infinitely often
Not finite.

### 268590 — a 4-palindrome (∃)
Witness search. The asker's extensive computations (all 3-digit cases settled) and conjectured complete list of 3-palindromes make a find unlikely. Not searched.

### 278747 — computability of a/(b+c)+…
Not computational.

### 280123 — threshold for weighted quadratic primes
Not finite (∃ threshold).

### 282159 — integer sequence c_{n+1} = c_n(c_n+n+d)/n (two statements)
Not finite (an infinite object).

### 332147 — Bertrand with Legendre-symbol conditions (two ∀ statements)
Sun verified n ≤ 5·10^8. Not searched.

### 34197 — every odd prime starts a 3-term prime AP
Not finitely refutable.

### 343742 — class sums of S_n
Searched: no counterexample for n ≤ 50 (see above).

### 346842 — finite-order GL(n,ℤ) matrices conjugate to {−1,0,1} matrices (∀)
Known for n ≤ 4. A counterexample needs a proof of non-conjugacy. Not searched.

### 366273 — Alkan's x²(x−1) sums (two statements)
Not finite: non-representability with unbounded integer variables, and infinitude.

### 370047 — odd x with σ(σ(x²)) = 2xσ(x) (∃)
Witness search. Alekseyev found none below 10^10. Pushing further needs factoring σ(x²), which is too costly here. Not searched.

### 383413 — transcendence and irrationality of prime series
Not finite.

### 383495 — x^n − x − 1 irreducible mod some p < n(n+3)/2 (∀)
Checked to n = 500 (OEIS A223934). Heuristically, failures can only occur for small n: each prime has a 1/n chance and there are about n/(4 ln n) expected successes. Not pushed.

### 394457 — equal point counts of two elliptic curves at some prime
Not finitely refutable.

### 400686 — Σ 1/ord_p(2)² converges
Not finite.

### 403391 — twin Mersenne exponent pairs
Depends on unknown Mersenne primes. Not searchable.

### 405593 — Erdős polynomials irreducible (∀)
Checked to n = 232 (Peter Taylor). Pushing further needs polynomial factorisation; not done.

### 418058 — 12n+5 = 2x²+5y²+9z²+xyz
Searched: true for n < 10^10.

### 418213 — a(n−1,n) prime
Searched: true for n < 10^10.

### 419523 — algebraic Σ_{n∈A} 1/n!
Not finite.

### 421739 — primes from concatenating x and x+1
Not finite.

### 432432 — z³+1 powerful (∃)
Searched: nothing new for |z| ≤ 10^16.

### 432878 — two-variable polynomial detecting non-squares (∃)
Not a finite check: a candidate polynomial would need a proof.

### 433862 — GPF race f₁(n) = f₃(n) for some n ≥ 6 (∃)
Witness search. Checked to 3·10^10 by the asker; the gap grows like n^0.81. Not pushed.

### 434093 — Keller for arbitrary unit cubes, n ≤ 7
Not computational.

### 435628 — infinitely many [k,k+99] with 2–23 primes
Not finite.

### 441001 — F_{m+n} − F_n prime for some n
Not finitely refutable.

### 445553 — infinitely many triples with c > F(abc)
Not finite.

### 446469 — x²+y²+z⁴+t⁴ (two ∀ statements)
Checked to 10^8 (Baruch). Representations grow quickly, so not pushed.

### 450397 — inverse Galois problem for maximal unramified extensions
Not computational.

### 450483 — rational z³−z = x⁴+y⁴ ≠ 0 (∃)
Witness search. Grechuk's search for small solutions found nothing; no bound is reported. Not searched. A useful filter: every odd prime p ≢ 1 (mod 8) must divide TZ(Z−T)(Z+T) to a power ≡ 0 (mod 4).

### 452005 — infinitely many cyclic numbers 2^n+1
Not finite.

### 458309 — a semiprime between n² and (n+1)² (∀)
The accepted answer covers almost-primes only. Not searched.

### 459516 — three consecutive interior binomial coefficients (∃)
Witness search. This reduces to chained near-collisions, which Blokhuis–Brouwer–de Weger conjecture they have all listed. Not searched.

### 462321 — 5n+1 orbit of 7 tends to ∞
Not finite.

### 46444 — group-perfect n > 1 (∃)
Would need group counts gnu(n). Not searched.

### 469155 — proportion of primes (value)
Not finite.

### 470376 — Hex edge templates for every row
Not finite.

### 473077 — 7n+1 orbit of 7 tends to ∞
Not finite.

### 474015 — small cube roots of 2 mod split primes
Not finite. Already proved in open-math-agents (`proofs/mo-474015.lean`, theorem `OMA.solution`).

### 475478 — Sokal / Stanley
Searched: no negative coefficient for |λ| ≤ 21.

### 480766 — infinitely many solutions of x⁴+y³+z²+1 = 0
Not finite.

### 481127 — all primitive solutions of 2x⁵+3y⁵ = 5z⁵ (value)
Not settleable by search.

### 484996 — irrational with two recurrent digits in every base (two statements)
Not finite.

### 497117 — ⌊1.5^n⌋ inequality (∀)
This is Waring's ‖(3/2)^n‖ condition, verified to n = 471,600,000 (Kubina–Wunderlich). Not pushed.

### 497324 — infinitely many q with gcd(ord_q 2, ord_q 3) = 1
Not finite.

### 500007 — non-Wieferich primes in progressions (two statements)
Not finite.

### 50071 — arbitrarily long runs of primes by prepending
Not finite.

### 501247 — prime gaps at power-of-two indices (two statements)
Not finitely refutable or not finite.

### 501356 — Sun's square-indexed prime sums (∀ with explicit thresholds; ∃ N variant)
Sun verified n ≤ 250000. Not pushed: easy, but there is no reason to expect a failure.

### 501545 — s(n) = p_{n+1} and Conjecture B (two ∀ statements)
Conjecture A verified to n = 10^7 (Lin, cited by Sun). Not pushed.

### 503219 — 2^{−1−it} + 3^{−1−it} + 5^{−1−it} ≠ 0
Not finite.

### 506281 — primitive weird numbers with an odd cube (∃)
Searched (see above). Already proved in open-math-agents (`proofs/mo-506281.lean`).

### 506664 — infinitely many ternary rational triples
Not finite.

### 508497 — multiplicative-order dichotomies (two statements)
Not finite.

### 509519 — no consecutive maximal prime gaps beyond p = 3 (∀)
The known maximal gaps up to 2^64 contain no other pair. Nothing to add.

### 509588 — infinitely many n(n+1) with initial-segment prime factors
Not finite.

### 509684 — infinitely many composite Weiming numbers
Not finite.

### 509919 — finitely many n = Σ d_i²
Not finite (finiteness).

### 510668 — Σ |sin n|^n / n irrational
Not finite.

### 510795 — basin densities
Not finite.

### 511070 — a prime in (x − 2e^{−γ}(ln x)², x] (∀)
From the published table of maximal prime gaps below 2^64 (not rechecked here), every maximal gap p → q satisfies q − p < 2e^{−γ}(ln q)². The largest known ratio g/(ln p)² for p > 7 is about 0.92, against 2e^{−γ} ≈ 1.12, and I spot-checked the small gaps. So there is no counterexample below about 2^64. Not searched separately.

### 511361 — p and p−2n prime with 2n < p < 4n (∀)
Checked to 10^6 (asker). Goldbach-type; not pushed.

### 511399 — a triple with six square values of (a₁x+1)(a₂x+1)(a₃x+1) (∃)
Dujella's Problem 1.5; experts have searched extensively with Magma. Not searched.

### 512119 — polynomials of degree and height M prime at 1..M (∀ M ∃ f)
A counterexample needs exhaustive non-existence for some M. The counts grow (asker, M ≤ 10). Not searched.

### 512244 — infinitely many primes with quadratic orthomorphisms
Not finite.

### 512317 — union-closed averaging (∃)
Searched: no family below ratio 1 (see above).

### 512367 — x^{x^n} y^{y^n} = z^{z^n}, n ≥ 2 (∃)
Witness search. This is equivalent to x^x y^y = z^z with all three perfect n-th powers. Ko's family is excluded (Bloom's MO answer), and Erdős conjectured Ko's family is complete. Not searched.

### 513021 — x^z + y^y = z^x
Searched: only (2,1,3) for x ≤ 2·10^6.

### 513151 — infinitely many squarefree a_n
Not finite.

### 514686 — degree of α_n
Not a finite check.

### 515025 — sums of three bounded-gap primes
Not finite.

### 515053 — w⁵+x⁵+y⁵+z⁵ = 1, |wxyz| > 1 (∃)
Exhaustive to 1.45·10^6 (Braun, arXiv 2603.05549). Not pushed.

### 515132 — Ulam spiral
Searched: n ≤ 10^7.

### 515444 — irreducible characteristic polynomials of shifted Pascal matrices (∀)
Checked to n = 100. Would need factoring; not pushed.

### 515540 — a_n < 1 infinitely often (two statements)
Not finite.

### 515573 — sums of two numbers with equal totient
Not finite (∃ N₀).

### 515601 — numerical lipogram
Not computational. open-math-agents has a disproof (`proofs/mo-515601.lean`).

### 515749 — Heron beanstalks finite
Not finitely refutable.

### 515784 — pinwheel squares (∃)
Exhaustive to 15×15 (Vepir, 9 h on 32 threads). Not pushed.

### 516043 — equal finite sums of n^{−√2} (∃)
Would contradict Schanuel. Not searched.

### 516457 — 5 is never the least restless prime (∀)
A counterexample needs a prime ≥ 7 that is Wieferich to both bases 2 and 3; none is known. Not searched.

### 516465 — unbounded diagonal in the 2-d city
Not finite.

### 516565 — four-light generators (∀ p)
Checked to p ≤ 269 (asker). With C(p,4) candidates and a positive density of primitive elements, a counterexample is heuristically excluded. Not searched.

### 516812 — near-repunit primes in every base
Not finitely refutable.

### 516938 — no deficient Ore harmonic number > 1 (∀)
All 10,000 terms of A001599 (up to 6.4·10^19) checked by the asker; H ≤ 300 by Goto–Shibata. Not pushed.

### 518031 — P(n) ∣ Q(n) on [0, bound] implies P ∣ Q (∀)
Not searched. A counterexample would need values like lcm(1..B) inside coefficients bounded by about B, which looks impossible.

### 518055 — dense Sidon sets of primes
Not finite.

### 518195 — Σ sin ψ(n)/n converges
Not finite.

### 518315 — discriminant criterion
Searched: no counterexample with small coefficients.

### 518324 — binomial sums of n-th powers
Searched: no solution.

### 518350 — rainbow matching of size n in n perfect matchings of K_{n+1,n+1} (∃ counterexample)
A special case of Aharoni–Berger; a small counterexample is unlikely. Not searched (same decision as the previous run).

### 518420 — P⁺(2^n p_n + 1) > p_n (∀)
Checked to n ≤ 10^5 in an MO comment. A counterexample needs 2^n p_n + 1 to be p_n-smooth. Not pushed.

### 518465 — n^(n+1)+(n+1)^(n+2) a perfect power
Searched: none for 2 ≤ n ≤ 10^5.

### 519616 — density of {n : n−1 is a sum of distinct divisors} (two statements)
Not finite.

### 519638 — partition of {1/n : n ≥ 4} into additive triples
Not finite (an infinite object).

### 519682 — transcendence of a series
Not finite.

### 519687 — binary digit frequency of √2 exists
Not finite.

### 519774 — finishing matrices of non-isomorphic graphs (∃)
McKay checked all graphs on ≤ 11 vertices and regular graphs on 12–14. Not pushed.

### 519803 — A371065 continues forever
Not finite.

### 519838 — infinitely many non-Wieferich primes with primitive root 2
Not finite.

### 519878 — iterating n + P(n) − p(n) reaches a prime power
Not finitely refutable. The asker checked n ≤ 10^6.

### 519913 — Pythagorean areas as sums of two congruent primes (∀)
A counterexample needs proofs of non-congruence. Not searched.

### 519933 — magic squares with a structured line (∀)
Orders 3–9 settled by the asker. Order 10 needs enumerating partitions of [1,100] into admissible 10-sets plus orthogonality; too heavy for this run. Not searched.

### 519995 — rowmotion orbit polynomials determine λ up to transpose (∀)
Exhaustive to 100 cells (asker). Not pushed.

### 52552 — finite group with trivial H_1..H_N is trivial (∃ N)
Not computational. open-math-agents has a disproof (`proofs/mo-52552.lean`).

### 84797 — infinitely many square differences of Fibonacci numbers
Not finite.

## Files

- **Here:** fetch_mo.py, dump_mo.py, data/; s475478.py, s475478p.py, check_M475478.py, check2_475478.py; s506281.py; s518324.py with log r518324.log; s518315.py with logs r518315_*.log; p432432.c, v432432.py.
- **subA/:** subagent A (418213, 518465, 513021, 418058, 515132): sources and logs/.
- **subB/:** subagent B (343742, 512317): sources and results/.
- **On 186:** server copies and logs are in /data/workspace/wzx/mo2/ (r475478*.log, r506281.log, r432432_*.log, subA/, subB/).
