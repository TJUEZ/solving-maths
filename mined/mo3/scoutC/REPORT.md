# scoutC report (2026-12-31)

Nothing in my list of 20 was settled. Two partial results:
- **516850**: verified graphs exist for every n = 7, 8, …, 15. Before this, examples were known only for n = 2, 3, 7–10. I found no
  proof that the set is infinite.
- **508562**: I proved a criterion for when the Euler quotient of a factor of W(p) is odd. It does not settle the question.

The extra task (11 open-math-agents proofs) settles 13 upstream statements across 9 ids: 10 true and 3 false (details in section 1).
The proofs do not settle 315341 or 376778, nor `477262.variants.distinct`.

## 1. Extra task: open-math-agents `proofs/mo-<id>.lean` vs upstream statements (read only, nothing compiled)

Files are in `oma/` (stmt-<id>.lean = their statement, proof-<id>.lean = their proof).

| id | OMA statement vs upstream | OMA result | settles upstream? |
|---|---|---|---|
| 315341 | OMA states part (iii): the number of permutations with k²+π(k)² prime is a square. Upstream deliberately leaves (iii) out. Its statements are `mathoverflow_315341` (k²+kπ(k)+π(k)² prime for all n≥1) and `.variants.sum_of_squares` (n≠7). | proof of (iii) (bipartite structure, so count = |Match|²) | **No.** It is a different claim. |
| 343847 | OMA `main` = upstream `mathoverflow_343847` ∧ `.variants.fermat_quotient`. The congruence notions agree: `0 ≤ padicValRat p ((x-y)/p^3)` ⟺ `∃ z, ¬p∣z.den ∧ x-y = p^3 z`. Also `Icc 1 (p-1)` = `Ico 1 p`. | proof (follows Guo-Shuai Mao) | **Yes, both are true.** |
| 363834 | OMA uses `[Fintype G]`, `Odd (Fintype.card G)`, `f : Fin A.card ≃ A`. Upstream uses `[Finite G]`, `Odd (Nat.card G)`, an injective `a` with values in A. These are equivalent. | proof (Kourovka notebook solution 21.130) | **Yes, true.** |
| 376778 | OMA states the Fibonacci identities F₂ₙF₂ₙ₊₂ = F₂ₙ₊₁²−1 and F₂ₙ₊₁²−1 = F₂ₙ₋₁F₂ₙ₊₃−2. This is the known "infinitely many triples" remark. Upstream asks for infinitely many runs of **four**. | proof of the identities | **No.** It is weaker/different. |
| 390459 | OMA `main`: rational a..f with (a,b,c)≠0, integer-valued, `∀ n:ℤ, 0<n ↔ ∃x y k, P+2^k=n`. This is equivalent to upstream `mathoverflow_390459`: totalDegree 2 ⟺ (a,b,c)≠0, and the ℚ-set equality ⟺ the ℤ form because all values are integers. | **disproof** (`OMA.disproof : ¬ main`) | **Yes: upstream main is FALSE.** As a corollary `.variants.specific` is also FALSE. Reason: P = x(3x+1)/2+y(7y+1)/2 is integer-valued and ≥ 0, so if `specific` held it would be a witness for main. This needs a short bridging lemma. |
| 423652 | OMA `main` = upstream main ∧ `.variants.second`. The products agree. The sign `if (x+3)%8=0 then 1 else -1` equals `(-1)^((x+3)/4).natAbs` when x≡1 (mod 4). `x%4=1` ⟺ `Int.ModEq 4 x 1`. | proof | **Yes, both are true.** |
| 477262 | OMA: every r>1 is a finite product (a list, repetitions allowed) of (n+1)/n with 2n practical. This gives upstream main (`Subsemigroup.closure generators = {r>1}`; the ⊆ direction is trivial). OMA's `Practical` matches `Nat.IsPractical` for positive 2n. | proof | **Main: yes.** `.variants.distinct` (distinct factors): **no.** |
| 479710 | OMA proves `Tendsto (s(n)/n) → 1/2` (in fact normality of the EM sequence). Its EM definition (indexed by end position) matches upstream's (indexed by start position: e = j+l, same "most recent occurrence", same complemented bit). This implies upstream `liminf oneDensity = limsup oneDensity`, since dividing by n or by n+1 gives the same limit. | proof | **Yes (answer "yes").** |
| 491655 | OMA `main` = upstream main ∧ `.variants.weighted`. Here `Odd p` matches `p ≠ 2`, and `a n` built via an ℕ-cast has the same value. | proof | **Yes, both are true.** |
| 499750 | Identical apart from `p ≠ 2` vs `Odd p`, which are the same for primes. | proof (Granville–Ramaré + certificates) | **Yes, true.** |
| 513363 | OMA's first conjunct is the same as upstream's first conjunct. OMA uses ℚ matrices and upstream uses ℤ (the dets are zero together). The two `nimMul` definitions are equal (`Fin a` vs `a' < a`). | **disproof** using only `det M_4007 = 0` (1162 ≤ 4007 ≤ 65538) | **Yes: upstream main is FALSE.** Needs the ℤ/ℚ and nimMul bridging lemmas. |

## 2. My 20 questions

Classes: A = settleable now; B = finitely checkable; C = deep/open/infinite.

Prior work checked for every id:
- open-math-agents statements, proofs and reductions (git trees plus contents probes);
- oneski dossiers;
- `gh search code "mathoverflow_<id>"`, which finds only the upstream file and the dsj1984/whatssettled-data mirror (status "open");
- upstream PRs and issues, which contain only the formalization PRs #12355–#12558, no proofs;
- Botnet forum search (empty);
- MO answers (none; see data/summary.txt).

| id | statement (one line) | prior work | class | what I did | result |
|---|---|---|---|---|---|
| 316456 | sums Σ_{k=m}^{n} 1/(p_k−1) over distinct segments are pairwise distinct | formalization PR #12415. Sun verified up to 2500; OEIS A261993 | C | read. It reduces to "no two disjoint segments with equal sums", an Erdős–Niven-type problem with no p-adic handle | open |
| 503916 | the orbit of n>1 with gcd(n,k)=1 under f_k(n)=n+k(D(n)−1) reaches a prime | PR #12366 only | C | read. Composite orbits strictly increase, so a counterexample would be an infinite orbit, which a computer cannot certify | open |
| 503999 | the only palindromic products of ≥3 consecutive primes are 1001, 5005, 323323 | OMA statement (k=3 only), reductions R1/R2/R1.H2.R1 (split at 10^29, open leaves), dossier. Asker searched N<10^27 (k=3) and k≤1000; a comment covers primes < 2·10^7, k≤50 | C | read | open (heuristically finite, not provable by search) |
| 505893 | N(x) ~ x^{3/4} sign changes of Q(x)−x/ζ(2) | PR only | C | read | open |
| 508114 | infinitely many primitive x+y=z in prime powers | OMA reduction R1 (to {p : p+2 or p+4 prime} infinite, open) + dossier. Sawin: the version with two powers of 2 is known via an admissible tuple; a single 2^a is harder | C | read | open |
| 508562 | for every odd prime p, W(p)=(2^p+1)/3 has a prime factor q with E(q) odd | Alekseyev (MO comment): verified p<2000 except 27 p with incomplete factorizations | C | **Proved a criterion**, see §4. A counterexample needs a full factorization of W(p) with every prime factor < √W(p) | no settle; useful reduction |
| 509304 | the Hausdorff dimension of the Apollonian gasket is irrational | OMA statement + dossier (no progress) | C | read | open |
| 509408 | for coprime 1<x<y there is a prime nx+my with n ≤ ⌈ln²y⌉, m ≤ ⌈ln²x⌉ | PR only. Asker checked primes x≤1e5, y≤1e8 | C | read. x=2 is the strong Cramér conjecture (Wojowu). Composite x reduces to primes in short APs (e.g. x=4,6 leave a single class) | open |
| 511491 | lower bound A_{⌊n/m⌋} − A_n/m ≥ (n/m)S_k(n,m) − S_k(2,2) + 1 for all k≥3 | PR only | B→C | Derived c₁..c₁₀ exactly: 1, 2, 4, 19/2, 95/3, 1763/12, 17091/20, 175591/30, 14484509/315, 114176077/280. Checked k=3..10 for all 2≤m≤n≤3·10⁴, and k=3,4 for n≤3·10⁷, m≤50 (`q511491/`) | **No counterexample.** Smallest margin besides the equality case (2,2): 5.67 at (n,m)=(3,2) for k=3; ≥17.0 for n>3·10⁴. A Lean proof or disproof is infeasible: `IsAsymptoticCoefficients` needs PNT with an error term |
| 511759 | ω(a_n) ≫ log n for almost all n (linear recurrences) | PR only. A comment says it implies open compositeness statements | C | read | open |
| 514174 | infinitely many n with every prime factor of 3·2ⁿ−1 ≡ ±1 (mod 8) | PR only | C | read | open |
| 515124 | Φ_i(n) (three Alaoglu–Erdős variants) is highly abundant for every n≥1 | PR only | B | Computed Φ_i(n) exactly (60-digit floors). Compared with the complete list of the first 10000 HA numbers (OEIS A002093 b-file, up to 7.44·10²⁷) | **All HA** for Φ₀: n≤259 and Φ₁, Φ₂: n≤295. No counterexample. Larger n needs an HA test beyond the list |
| 515697 | A ∣ H_A ⟹ A is a monomial | asker: proved when 2d+1 is a prime power; computed d≤572 | C | read | open |
| 515701 | dyadic average of F² ~ full-period variance | PR only | C | read | open |
| 515771 | k^k mod p for 2≤k≤2.2·p(p−1)/φ(p−1)·ln p covers ℤ/p | asker: 2.1 fails at p=2126249 | C (B-low) | Heuristic failure probability ≈ p^{-1.2}, so a counterexample beyond the asker's range is unlikely. Not searched | open |
| 516368 | P(n) < n²+n−s₂(n) for n≥10 | asker checked n≤10⁷ | C | read (implies Oppermann) | open |
| 516850 | infinitely many n have a graph on n vertices with exactly half of its spanning subgraphs connected | PR #12369 only. Asker: counts 0,1,1,0,0,0,1,1,2,12 for n=1..10 | C (data) | see §3 | **graphs found for every n=7..15** (verified exactly two ways); no infinitude proof |
| 518076 | Bombieri–Vinogradov-type level of distribution for x²+y⁴ primes | PR only | C | read | open |
| 518167 | a cube cut into p≥5 congruent convex pieces must be cut into slabs | PR only | C | read | open |
| 519670 | strong form: primes q,r>p_n with 1 < P_n − qr < p_{n+1}² | PR only | C | Checked the strong form for 4≤n≤29: found t, q, r for each (`q519670/strong_29.txt`) | no counterexample (∀n is not checkable) |

## 3. 516850 in detail

**Upstream statement.** `{n | ∃ G : SimpleGraph (Fin n), 2·#{H ≤ G, H.Connected} = #{H ≤ G}}.Infinite`.

**Key reformulation.** Let C(G) be the number of connected spanning subgraphs and m = |E|. For connected G with n≥2 we have 0 < C(G) < 2^m. So "exactly half" ⟺ **2^{m−1} ∣ C(G)**, which is a purely 2-adic condition. Equivalently, the Tutte evaluation satisfies T_G(1,2) = 2^{m−1}.

### Tools (all in `g516850/`)

- `conncount.c`: exact C(G) with 128-bit integers. It uses a subset DP over vertex sets containing vertex 0 (O(3^{n−1})), with c(S) = 2^{e(S)} − Σ_{0∈T⊊S} c(T)·2^{e(S∖T)}.
- `extsearch.c`: one-vertex extensions. For a base graph G on n₀ vertices it gives C(G+v_N) **for all 2^{n₀} neighbourhoods N at once**:
  - formula: C(G+v_N) = Σ_U W(U)·2^{|N∖U|}, with W(U) = F(U)·2^{e(V∖U)} and F(U) = Σ_{H⊆E(G[U])} (−1)^{c(H)};
  - recursion: F(U) = −Σ_{min U∈T⊆U} conn(T)·F(U∖T);
  - cost: one O(3^{n₀}) pass plus an O(n₀2^{n₀}) transform; arithmetic is exact mod 2^61−1, with doubles used as a screen.
- `ext2search.c`: two new vertices u, v with neighbourhoods A, B, with or without the edge uv. All 4^{n₀} pairs at once.
  - formula: C = T1 − T2 (no uv) or 2T1 − T2 (with uv);
  - T1(A,B) = Σ_U W(U)·2^{|A∖U|+|B∖U|};
  - T2(A,B) = Σ_{(U1,U2,U3)} 2^{e(U1)+e(U2)}·F₂(U3)·2^{|A∩U2|+|B∩U1|}, where F₂(U) = Σ_H (−2)^{c(H)};
  - computed with base-4 transforms. About 40× more candidates per CPU-second than the one-vertex search at n=14.
- `dedupe.py` merges hits up to isomorphism (networkx). `pycheck.py` is an independent Python big-integer recount.

### Verification

- The searches reproduce the asker's exhaustive counts: 1, 1, 2 classes for n=7, 8, 9. For n=10 I found 11 of the 12 classes.
- Every class in `g516850/all_classes.txt` was rechecked by `conncount` (128-bit, result C = 2^{m−1}; see `all_classes_verified.txt`).
- The 23 classes with n≥13 were also rechecked by `pycheck.py` (Python big integers): 23/23 OK.
- The n=7 example was also checked by brute force over all 2^13 subsets (C = 4096).

### Graphs found (isomorphism classes; lower bounds except n≤9)

| n | classes found | m range |
|---|---|---|
| 7 | 1 | 13 |
| 8 | 1 | 16 |
| 9 | 2 | 19–20 |
| 10 | 11 | 22–26 |
| 11 | 58 | 24–29 |
| 12 | 27 | 27–31 |
| 13 | 10 | 31–34 |
| 14 | 11 | 34–39 |
| 15 | 2 | 39 |

Edge lists are in `g516850/all_classes.txt`, one graph per line: `n m u1 v1 u2 v2 …`, 0-based.

The first n=15 example (m=39, C = 2^38 = 274877906944) has these edges:
0-3 0-4 0-8 0-10 0-11 1-3 1-4 1-6 1-7 1-9 2-4 2-8 2-11 3-7 3-10 3-12 4-5 4-6 5-6 5-10 5-11 6-7 6-9 7-10 7-11 8-12 9-10 9-12 10-11 1-13 3-13 7-13 0-14 1-14 2-14 6-14 9-14 11-14 12-14.

Typical shape at n=13..15: a sparse base (edge density about 0.33–0.42) plus two "hub" vertices of degree 5–8. This shape is partly an artefact of the two-vertex search.
Structure of all 123 classes:
- every class with n≥9 is non-planar (n=7 and n=8 are planar);
- vertex connectivity is 2, 3 or 4, and always equals the minimum degree;
- maximum degree is 4–9.

### What I tried towards infinitude (all negative)

1. **Self-similar substitution.** Replacing a sub-network by an equivalent one with more vertices is impossible for k-terminal gadgets of any k. The hole matrix is nonnegative with column sums < 1 as soon as there is an internal vertex, so it has no fixed point. This extends the coordinator's 2-terminal argument.
2. **Bounded-degree families have R → 0.** This holds for any transfer-matrix or bounded-width family, because every vertex is isolated with probability ≥ 2^{−Δ}. So an infinite family needs degrees ≈ log₂ n (expected number of isolated vertices ≈ ln 2).
3. **"Hub + b twins" families G(H,S,b).** For a base H with b vertices all joined to S:
   - exact formula: R = Σ_σ μ(σ,1̂)·2^{−cut_H(σ)}·(Σ_{B∈σ}(2^{|B∩S|}−1)/2^{|S|})^b;
   - this is an exponential polynomial in b, so a Skolem/2-adic argument gives only finitely many b for each (H, S).
   - **Complete bipartite** K_{a,b} and complete split graphs K_a ∨ K̄_b: a≤14, b≤3000 checked exactly. Only K_2 and K_3 work.
4. **Standard families never reach 1/2 except at the triangle.** Checked: fans, wheels, ladders, prisms, K_{2,k}(+e), double fans (+e), P_k², C_k².
   - Fans have unusually small denominators (eigenvalues 2±√2 with product 2; numerators 7, 41, 239, 1393, 8119, …), but R → 0.
   - Small-denominator 2-connected pieces exist: the fan F₄ (R=3/8), two 6-vertex graphs with R=1/4, and a 5-vertex 2-terminal network with (a,b)=(3/8,1/8). An infinite supply of such pieces with growing size would be needed. It runs into point 1 or into the original problem.
5. **One-vertex extensions of solutions.** None of the 72 solutions with n≤11 extends to a solution on n+1 vertices (checked all neighbourhoods).
   No solution has an edge e for which R(G−e) has a small denominator: the minimum over edges of the 2-exponent of the denominator is ≥ 7 for all 122 classes found by then.
   So the network G−e is never equivalent to a short gadget such as the 2-path (1/4, 1/2), and the trick "swap a gadget for an equivalent larger one"
   cannot be fed from known solutions.
6. **2-adic group actions.** A 2-group acting on vertices has order ≤ 2^{n−1}, far below the 2^{m−1} ≈ 2^{(n log n)/2} needed. Natural edge-toggling actions (cosets of a hyperplane) only work for K_2.

**Conclusion for 516850.** Class C. The data strongly suggest that solutions exist for every n ≥ 7 (the counts grow), but I have no proof and no generalisable pattern.

## 4. 508562: parity criterion (my derivation; no precedent found in the MO thread)

Let p>3 be prime and q a prime factor of W = W(p) = (2^p+1)/3. Then ord_q(2) = 2p, so q ≡ 1 (mod 2p).

Write 2^{2p} = 1 + qt with t = 3(2^p−1)W/q, and u = (q−1)/(2p). Then 2^{q−1} ≡ 1 + uqt (mod q²). This gives

  **E(q) = (3·(W/q)·p^{−1}) mod q**,

  and **E(q) is odd ⟺ ⌊(⌊3W/q²⌋ − 3)/p⌋ is odd**.

The parity step uses W ≡ q ≡ 1 (mod p) and reduces x = (B + jq)/p mod 2.

Consequences:
- Every prime factor q > √W(p) has E(q) odd. So Q1 holds whenever W(p) is a prime, a semiprime, or more generally has a prime factor above √W(p).
- For a prime W(p) = q: E(q) = q − 3(q−1)/p. This proves the identity n(−W(n)+E(W(n))) + 3φ(W(n)) = 0 conjectured in MO 483951 (it is not in upstream).
- A counterexample needs W(p) with all prime factors below √W(p) and all of them with even ⌊(⌊3W/q²⌋−3)/p⌋. That requires a complete factorization into ≥3 large factors, which is infeasible.

Checked numerically on all 63 prime factors of W(p) for 5≤p<140: 0 mismatches (`q508562/criterion.py`, `criterion_out.txt`).

## 5. Files

- `oma/`: OMA statement and proof files for the extra task.
- `prior/`: tree listings, dossiers, search outputs.
- `g516850/`: C/Python sources, `all_classes.txt` (graphs), `all_classes_verified.txt`.
- `q511491/`: coefficient derivation (`coeffs.py`), checker (`ineq.c`), log (`ineq_big.txt`).
- `q515124/`: `phi.py`, `check_ha.py`, OEIS b002093.
- `q508562/`: `criterion.py`.
- `q519670/`: `strong.py`.

Remote copies are in /data/workspace/wzx/r1231/scoutC/ on 186. All my processes there were killed at 06:17 (server time).
Compute used: about 80 minutes wall at ≤16 threads under nice for the 516850 searches, plus a few minutes for the other checks.

Total: 123 isomorphism classes for n=7..15, all with C(G) = 2^{m−1} confirmed by `conncount`; the 23 with n≥13 were also confirmed by `pycheck.py`.
The asker's own n=8 and n=9 examples were also re-verified (C = 2^15 and 2^19).
