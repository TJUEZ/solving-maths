# Mining solved-but-`sorry` statements in formal-conjectures (everything except `ErdosProblems/`)

> **Correction (2026-12-24):** WOWII 28 and 128 are called free below. That is wrong: GurdjieffTrader/lean-aportes
> had public proofs from 2026-12-18. See REPORT2.md.

Date: 2026-12-24. Nothing here has been committed, pushed or posted.

## Result

Two upstream statements are now proved in Lean. Both are disproofs of Graffiti.pc conjectures from
"Written on the Wall II", each by an explicit small graph:

| Upstream theorem (google-deepmind/formal-conjectures `main`) | File here | Counterexample |
|---|---|---|
| `WrittenOnTheWallII.GraphConjecture128.conjecture128` | `WOWII128.lean` | double star on 6 vertices; every edge meets a centre, so matching number ≤ 2 < 3 = min(freq δ, freq σ, Δ(Y)) |
| `WrittenOnTheWallII.GraphConjecture28.conjecture28` | `WOWII28.lean` | 8 vertices made of two K4's plus 4 cross edges; b(G) ≤ 4 (≤ 2 vertices per clique), dist_min(A) ≥ 3, dist_min(M) ≥ 2, so 3 + 2^{1/4} > 4 |

Each proof is written by hand: explicit walks/adjacency, an injectivity argument for matchings, and
a pigeonhole on 2-colourings for induced bipartite subgraphs. `decide` is used only for small
finite checks: degrees on `Fin 6`/`Fin 8`, adjacency tables, and a 6-element multiset equality.
There is no brute-force enumeration.

### Compile and axioms (server 186: Lean 4.33.1, Mathlib v4.33.1, formal-conjectures@9097e2f9)

```
scp WOWII128.lean WOWII28.lean 186:/data/workspace/wzx/math/work/mined_other/
ssh 186 'cd /data/workspace/wzx/math/pkgs/formal_conjectures && . ../../env.sh && \
  nice lake env lean ../../work/mined_other/WOWII128.lean && \
  nice lake env lean ../../work/mined_other/WOWII28.lean'
```
Output (about 10 s and 8 s):
```
'WrittenOnTheWallII.GraphConjecture128.conjecture128' depends on axioms: [propext, Classical.choice, Quot.sound]
'WrittenOnTheWallII.GraphConjecture28.conjecture28' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Neither file contains `sorry`, `native_decide`, `admit` or a new `axiom`.

### How the statement was matched to upstream (caveat)

The two `GraphConjecture{28,128}.lean` files exist only on upstream `main`, which uses Lean
v4.36.0. They are not in the 186 snapshot (9097e2f9), so the `example : type_of% @Upstream.x := …`
trick could not be used: 186 has no internet and cannot build `main`. Instead:

* Each theorem is stated in the same namespace (`WrittenOnTheWallII.GraphConjectureNN`, `open
  SimpleGraph`, plus `open scoped Classical in` for 28, exactly as upstream). The statement text
  is copied verbatim. A script check confirms it is identical to upstream after normalising
  whitespace (`scripts/` and the commands in this report).
* Every definition the statements use (`degreeSequence`, `matchingNumber`, `SimpleGraph.b`,
  `largestInducedBipartiteSubgraphSize`) was diffed between the 186 snapshot and upstream `main`.
  The only differences are an import path rename (`Mathlib.Data.Real.Basic` →
  `Mathlib.Basic.Real.Basic`) and a proof-internal `simp` lemma name. The definitions are the same.
  `minDegree`, `maxDegree` and `dist` come from Mathlib.
* Porting to `main` (Lean 4.36) may need small lemma renames, such as the deprecated
  `Set.mem_setOf_eq`. Those proof steps have not been compiled against `main`.

### Prior-work check for the two proved statements

* Upstream `main` (tarball downloaded 2026-12-24): both are still `sorry` with no `formal_proof`
  attribute.
* None of the 1,999 open upstream PRs mention `GraphConjecture128`/`GraphConjecture28` in title
  or body. A GitHub issue/PR search (open and closed) for `GraphConjecture128`, `GraphConjecture28`
  and `conjecture28` returns 0 results.
* Palomar registry: a full dump of 4,255 entries (28,029 theorem names) contains neither theorem.
  There are many other WOWII entries, e.g. PALOMAR-2026-12-23-000111 and -000061, so this area is
  being worked on actively.
* plby/lean-proofs `data/sources.yaml` has no WOWII entries.

## Method

1. **Snapshot scan** (186, 9097e2f9): 1,114 `@[category research solved …]` declarations outside
   `ErdosProblems/`; 1,031 have a `sorry` body (`solved.json`, `names.txt`). 398 of these already
   carry a `formal_proof using …` attribute (`untaken.txt` lists the rest).
2. **Upstream `main`** moves very fast, so the scan was repeated on a fresh `main` tarball:
   1,557 solved declarations; 1,442 with `sorry`; **531 without a `formal_proof` attribute**
   (`solved_main.json`, `untaken_main.txt`). Example: `HyperperfectNumber`, `RefactorableNumber`
   and `LeinsterGroup` were unannotated on 186 but have Palomar links on `main`.
3. **Open PRs:** all 1,999 open PRs (title and body) were downloaded and matched by theorem name
   plus file stem. That leaves 395 statements with no PR mention (`prmatch.json`,
   `free_main.txt`). Examples of claims found this way: R(3,3) = 6 (#7574 and issue #7573),
   R(3,4)/R(3,5)/R(4,4) and a non-abelian Leinster group (#6953, #7660), A217703 (ii) (#8531),
   A261876 (#9586), Hadamard `first_cases` (#8711).
4. **Palomar:** the full registry dump was matched by name (`palomar_match.json`; for OEIS files
   the plain-name matches are false positives). Further statements turned out to be taken:
   PropertyB m(3)=7 and the m(5) bounds, UniformForests `spanning_tree`, ArtinTits `spherical`,
   LogRank `lovett`, WOWII 3/6/60/62/87/88/90/95/104/105/110/132/210/214/401a/447b, and others.
5. **Triage** of the remainder by hand (table below).

## Triage table (shortlist; the full machine lists are in the JSON/TXT files)

Status key: **TAKEN** = a formal proof is linked upstream, claimed in an open PR, or in Palomar.
**free** = no prior proof found in any of the four sources.

| Candidate | Status / prior work | Tractability assessment |
|---|---|---|
| WOWII `conjecture128` | free → **PROVED here** | 6-vertex counterexample |
| WOWII `conjecture28` | free → **PROVED here** | 8-vertex counterexample, two K4's |
| WOWII `conjecture21` | free | 10 vertices. Needs b = 7 (every 8-subset is non-bipartite) and exact distances from the periphery (avg 95/27). Feasible, but needs exact eccentricities and BFS-style distance lower bounds. **Top remaining** |
| WOWII `conjecture107` | free | 10 vertices. Needs α ≥ 6 (easy), max dist_even = 5 and avg_B = 2, so exact distances and periphery. **Top remaining** |
| WOWII `conjecture26` | free | 163 vertices (two cliques of 82/81). b ≤ 4 by the clique argument used for 28; needs ≥ 82 distinct degrees (closed-form degrees) and 82^{1/4} > 3. Feasible but bookkeeping-heavy. **Top remaining** |
| WOWII `conjecture22` | free | 42-vertex graph; needs the exact average distance (718/287) and the periphery. Heavy distance bookkeeping |
| WOWII `conjecture193`, `conjecture202` | free | 18-vertex graph; must prove it has **no Hamiltonian path** and compute vertex connectivity / λ. Hard in Lean |
| WOWII `conjecture204`, `conjecture212` | free | Hamiltonian-path non-existence as above. Hard |
| R(3,3)=6, R(3,4)=9, R(3,5)=14, R(4,4)=18 (`Wikipedia/RamseyNumbers`) | TAKEN: PRs #7574, #6953, #7660 | Elementary; this was my first pick until the PR scan |
| R(3,6)=18, R(6,6) ≥ 102, R(5,5) ≥ 43 | TAKEN (Palomar links on `main`) | — |
| R(3,7..9), R(4,5)=25, R(5,5) ≤ 46, R(6,6) upper | free | Need massive computer search. Infeasible without `native_decide` |
| `Wikipedia/HyperperfectNumber.two_hyperperfect_characterization` | TAKEN (Palomar link on `main`) | Pratt certificates for a 30-digit prime; feasible |
| `Wikipedia/RefactorableNumber` (Zelinsky, Kennedy–Cooper) | TAKEN (Palomar) | — |
| `Wikipedia/LeinsterGroup` (abelian iff, non-abelian example) | TAKEN (Palomar / #6953) | — |
| `Wikipedia/PropertyB` m(3)=7, m(5) bounds | TAKEN (Palomar) | m(4)=23 is free but needs computer search |
| `Wikipedia/Hadamard.first_cases` (668 ≤ …) | TAKEN (#8711) | Hadamard matrices of every order < 668 |
| `Wikipedia/AgohGiuga` digit-length bounds | free (other parts taken) | Rests on large computations (≥ 13,000 digits). Infeasible |
| `Wikipedia/Mills` irrational / `mem_Ioo` | free | Irrationality is a recent research result (K. Saito, 2024) that uses deep prime-gap input; the 10-digit bounds need primality of huge numbers. Infeasible |
| `Wikipedia/CollatzConjecture` (≤ 2^71, cycle length bound) | free | Massive computation. Infeasible |
| `Wikipedia/SnakeInTheBox` small dims | free | Exhaustive hypercube search. Infeasible in the kernel |
| `Wikipedia/MarkovNumbers.le_ten_pow_500000` | free | Massive computation |
| `Wikipedia/DescartesNumber` (3 items) | free | Deep computational number theory |
| `Wikipedia/CarmichaelTotient` (n < 10^{10^10}) | free | Massive computation |
| `Wikipedia/Firoozbakht.firoozbakht_conjecture_consequence` | free | Conditional analytic statement; needs prime-gap / log estimates for all n > 3, including small-n checks. Medium-hard |
| `Wikipedia/CubicPathwidth`, `TuzaConjecture`, `UnionClosed`, `MoserWorm`, … | free | Research-level proofs |
| `OEIS/217703.conjecture_2` (a(81935) > 0) | TAKEN (#8531; Mishra–Senthilkumar repo) | Kernel evaluation of a 2.4M-bit recurrence; heavy |
| `OEIS/261876.conjecture_2` (a(69383) = 1) | TAKEN (#9586) | ~18M kernel checks |
| `OEIS/105720` (n = 111008771), `OEIS/114216` (n = 78493252), `OEIS/232616` (n = 550172) | free | Explicit counterexamples, but each needs ~10^7–10^8 primes or residues evaluated in the kernel. Infeasible without `native_decide` |
| `OEIS/212496` conj. 1/2/4/5 | free | No explicit witness is known (conj. 2's witness is n ≈ 7·10^14). Needs Mossinghoff–Trudgian analytic theory |
| `OEIS/218585` 3/4, `OEIS/109074`, `OEIS/287616`, `OEIS/261680`, `OEIS/1818.conjecture2`, `OEIS/247824.conjecture_2` | free | Not examined in depth: statements depend on long sequence definitions. Worth a second look |
| `OEIS/38552` (Stark–Heegner) | free | Deep (class number one) |
| `Other/EvenOddLatinSquares` small orders, prime±1 | free | Counts of order-8 Latin squares (5.5·10^19). Infeasible; prime±1 are research results |
| `Other/UniformForests` `card_le_eight`, `factor_two`, `complete` | free | Exhaustive over all graphs ≤ 8 vertices, or research results |
| `Other/SandsSauerWoodrow.two_colours` | free | Classical theorem (Sands–Sauer–Woodrow 1982); proof by minimal counterexample. Medium-hard but elementary. **Candidate** |
| `Kourovka/*`, `Mathoverflow/31809`, `HilbertProblems/*`, `Paper/*`, `Arxiv/*`, `Books/*`, `GreensOpenProblems/*`, `OptimizationConstants/*` | mostly free | Research-level (deep group theory, analysis, additive combinatorics) |

## Unfinished / suggestions

* Next easiest free targets: WOWII 21 and 107 (10 vertices each) and WOWII 26 (two-clique
  argument as in 28). They need a reusable "exact distance in a small explicit graph" lemma
  (upper bound by a walk; lower bound by excluding short walks, as `three_le_dist_four_five` does
  in `WOWII28.lean`).
* `Other/SandsSauerWoodrow.two_colours` is a classical elementary theorem with no prior
  formalisation found. It is a reasonable medium-size project.
* Before submitting anything, re-check open PRs and Palomar: dozens of WOWII statements were
  claimed in the past two weeks.

## Files

* `WOWII128.lean`, `WOWII28.lean`: finished proofs, also at
  `/data/workspace/wzx/math/work/mined_other/` on 186.
* `solved.json` / `names.txt` / `untaken.txt`: scan of the 186 snapshot.
* `solved_main.json` / `untaken_main.txt`: scan of upstream `main`.
* `prmatch.json`, `free_main.txt`: cross-match with the 1,999 open PRs.
* `palomar_match.json`: cross-match with the Palomar dump.
* `scripts/extract.py`, `scripts/prmatch.py`, `scripts/palomar_dump.py`: the scripts used.
  Large raw data (upstream tarball, PR JSON, Palomar dump) is in `D:\mathwork\`.
