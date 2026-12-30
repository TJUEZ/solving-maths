# Scout B: Wikipedia/, OEIS/, HilbertProblems/, Millennium/, Kourovka/ (124 entries of free.json)

Date: 2026-12-30. Read-only research. No Lean was written and nothing was posted.
Scratch files are in `D:/mathwork/r1230d/scoutB_tmp/` (slice dump, downloaded files).

## Bottom line

**No entry in this slice is both provable in a few hours (about 600 lines or less) and free of prior work.**

- The only elementary statements, the four `DegreeDiameterProblem` results (Moore bound, n(d,1), n(2,k), n(3,2)), are proved in
  **open upstream PR #12913** (jaharoni, opened 2026-12-30 02:06 UTC, +182 lines, all four names). The same mathematics is also
  public in google-deepmind/formal-papers, TauCeti and wxy460/xu-graph-theory-lean.
- `OEIS/100478.conjecture` (eventually constant at 66, 67, 68, 70, 71 or 72) is proved in lefttosolve2/open-math-agents
  `proofs/OeisA100478.conjecture.lean` (`theorem OMA.solution : type_of% @OeisA100478.conjecture`) and in open upstream PR #9596.
- `PropertyB` m(3) = 7 and the m(5) bounds are in PALOMAR-2026-12-24-000080.
- Everything else is research-level, needs a large computer search, or is already linked to an OpenAI/Palomar/GitHub Lean proof.
- The new Mathlib pieces (WeakPNT, PrimesInAP) do not help any entry here. The only prime statement where they might apply,
  the Firoozbakht consequence, needs a prime number theorem with error o(x/log³x) plus explicit Dusart-type bounds (details below).

## Near-candidates, ranked by tractability (all out or infeasible)

### 1. DegreeDiameterProblem: four statements (feasible, but TAKEN)
File `Wikipedia/DegreeDiameterProblem.lean`, added upstream 2026-12-29 by PR #11164. It is not in the 186 snapshot, so the overlay would be needed.
- `DegreeDiameterProblem.degreeDiameterMax_le_moore`: n(d,k) ≤ 1 + d Σ_{i<k} (d−1)^i (BFS shells, |S_{r+1}| ≤ (d−1)|S_r|).
- `DegreeDiameterProblem.degreeDiameterMax_one`: n(d,1) = d+1 (upstream already has the `K_{d+1}` test lemma).
- `DegreeDiameterProblem.degreeDiameterMax_two`: n(2,k) = 2k+1 (Mathlib `cycleGraph` has degree and connectivity lemmas but no distance lemma).
- `DegreeDiameterProblem.degreeDiameterMax_three_two`: n(3,2) = 10 (Petersen graph on Fin 10, checked by `decide`).

Estimate: 350–550 lines in total. Mathlib (186) has `SimpleGraph.ball`, `edist`/`dist` API, `Walk`, `cycleGraph_degree_two_le`,
`connected_cycleGraph_add_one` and `circulantGraph_adj_translate`. There is no Moore bound in Mathlib (`grep -rni moore Mathlib/Combinatorics` finds nothing).

Prior work (this is why it is out):
- `gh search prs --repo google-deepmind/formal-conjectures "Moore bound"` → **#12913 OPEN 2026-12-30 "feat(Wikipedia/DegreeDiameterProblem): prove
  Moore bound, diameter-1, degree-2, and Petersen cases"**. The PR body lists all four theorem names; it compiles on v4.36 with no sorry and no native_decide.
- `gh search code "degreeDiameterMax"` → google-deepmind/formal-papers `PaperLib/Combinatorics/SimpleGraph/DegreeDiameter.lean`
  (`card_le_mooreBoundOdd_of_ediam_le`, `degreeDiameterMaxOrder_le_mooreBoundOdd`, `degreeDiameterMaxOrder_eq_add_one_of_diam_one`,
  `degreeDiameterMaxOrder_two_two`); wxy460/xu-graph-theory-lean `XuGraph/Chapter01/MooreSmall.lean` (`UGraph.maximum_three_two : maximumOrder 3 2 = 10`);
  formal-papers-2026 `arxiv/2606.15860`.
- `gh search code "mooreBound"` → TauCetiProject/TauCeti `TauCeti/Combinatorics/SimpleGraph/MooreBound.lean` (`encard_ball_le_mooreBound`,
  `mooreBound_two_left : mooreBound 2 d = 2*d+1`), LeanPool/lean-pool `MooreBound/...`, formal-papers `MooreBound.lean`, cslib AlgoLib, daniel-munro/leaps-in-bounds.
- Palomar `q=Moore bound` → PALOMAR-2026-12-24-000004 (ad-he-nx/palomar `moore-bound`: Moore bound for k = 3 only, plus a crude (d+1)^k bound for general k),
  PALOMAR-2026-10-17-000018 (jtraverso, Hoffman–Singleton: n ≤ k²+1 for k-regular graphs). Palomar `q=degreeDiameterMax`, `q=mooreBound`,
  `q=DegreeDiameterProblem` → 0 entries. Upstream issues "degree diameter" or "degreeDiameterMax" → none. open-math-agents code search → none.

### 2. OEIS/100478 `OeisA100478.conjecture` (TAKEN)
Proved by open-math-agents (`proofs/OeisA100478.conjecture.lean`, 130 lines: explicit π bounds by certificates and `decide +kernel`) and by upstream PR #9596 (OPEN,
"link verified Lean 4 proof for OeisA100478.conjecture", uses `PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson`). KitaKen1 has the older
eventual-periodicity version. Commands: `gh search code "OeisA100478"`; `gh search prs --repo google-deepmind/formal-conjectures "100478"` (→ #9596 open,
issue #6561 closed). Note: the tadamcz link in the docstring is an automated misformalization audit, not a Lean proof.

### 3. PropertyB `propertyBNumber_three` (m(3)=7) and `propertyBNumber_five_bounds` (TAKEN)
Palomar `q=propertyBNumber` → **PALOMAR-2026-12-24-000080** (matheusmonteiro15/property-b-three). Its theorem names include
`PropertyBNumber.propertyBNumber_three` and `PropertyBNumber.propertyBNumber_five_bounds`. REPORT.md already called these taken. m(4)=23 is Östergård's computer search.

### 4. Kourovka 18.1 `Kourovka.«18.1».kourovka_18_1` (no precedent found, but HARD)
Statement: for every finite group G of order n there is a bijection f : G → C_n with o(x) | o(f(x)).
- Source: Amiri, JPAA 228 (2024), arXiv:2002.11455. That is 14 pages and **18 arXiv versions** ("I added some corrections"). The proof needs Frobenius's theorem
  (the number of solutions of x^d = 1 is a multiple of d) and an intricate induction on sets Sol(B,d,G) (downloaded and read pp. 1–4).
  Ladisch's MathOverflow proof covers only solvable G. A Hall-marriage reduction needs |⋃ Sol_G(d_i)| ≥ |⋃ Sol_{C_n}(d_i)| for every family of divisors.
  Frobenius gives this only for one divisor, and the union case is exactly the hard part.
- Mathlib on 186 has no Frobenius theorem: `grep card_pow_eq_one Mathlib/GroupTheory` finds only the cyclic-group lemmas
  `IsCyclic.card_pow_eq_one_le` and `sum_card_orderOf_eq_card_pow_eq_one`. Hall's marriage theorem is in Mathlib.
- Estimate: well over 1500 lines; risky because the paper needed so many corrections.
- Prior work: `gh search code "kourovka_18_1"` (only upstream and 18.117 repos), Palomar (`kourovka_18_1`, `Amiri bijection`, `bijection cyclic group` → nothing relevant),
  open-math-agents (`proofs/...kourovka_18_1.lean` 404, code search empty), Botnet "Kourovka 18.1" (0 items), upstream PRs (only #11797, which adds the statement).
  Web search: no short proof exists.

### 5. Firoozbakht `Firoozbakht.firoozbakht_conjecture_consequence` (INFEASIBLE)
Conditional: Firoozbakht for all n ⇒ g_n < (log p_n)² − log p_n for n > 3 (0-indexed).
From the hypothesis, g_n < p_n(e^{L/m} − 1) with L = log p_n and m = π(p_n). This is less than L² − L only if m > p/(L−1)·(1 + o(1/L)), that is, if
π(x) − x/(log x − 1) is positive, and that difference is about x/log³x. So the proof needs the PNT with error o(x/log³x), which Mathlib's
WeakPNT (π(x) ~ x/log x) does not give. It also needs explicit Dusart-type bounds and a direct check of all primes below several thousand.
The hypothesis alone fails at n = 4 (bound 6.77 against 3.35). Others are working on it: open-math-agents `reductions/Firoozbakht.firoozbakht_conjecture_consequence.R1/R2.H1.R1/R3.lean`
and `proofs/...R3.H2.lean`, `...R1.H1.R1.H1.R1.H4.lean` (partial sub-goals), and a Botnet "Lean Proof Challenges" thread "Lean: Firoozbakht's conjecture".

## Per-entry verdicts (124)

| # | Theorem | Verdict |
|---|---|---|
| 0 | Hilbert5.hilbert_smith_conjecture.variants.dimension_three | Deep (Pardon 2013; Lie/manifold theory missing) |
| 1 | Hilbert7.hilbert_7th_problem | Deep (Gelfond–Schneider; not in Mathlib, which has only Lindemann/AnalyticalPart, Liouville) |
| 2 | Hilbert7.hilbert_7th_problem_real | Deep (same) |
| 3 | Kourovka 17.41 variants.maximal | Deep (Burness 2021, CFSG) |
| 4 | Kourovka 17.76 | Infeasible (group of order 368640, exhaustive commutator check) |
| 5 | Kourovka 18.1 | Free but hard (see above) |
| 6 | Kourovka 18.117 variants.ore | Deep (Ore conjecture, CFSG) |
| 7 | Kourovka 18.40 variants.free_group | Deep (Calegari scl rationality) |
| 8 | Kourovka 1.74 variants.tarski_monster | Deep (Olshanskii-type); definition checked, no loophole |
| 9 | Kourovka 20.49 variants.three_generated | Deep (Detomi–Lucchini 2013, CFSG) |
| 10 | BSD bsd_euler_product_asymptotic.variants.goldfeld | Deep |
| 11 | PoincareConjecture.poincare_conjecture | Deep |
| 12 | poincare_conjecture.variants.smooth_known_cases | Deep (includes n = 3 and exotic spheres) |
| 13 | OeisA100478.conjecture | TAKEN (open-math-agents proof; PR #9596) |
| 14 | OeisA212496.conjecture_1 | Deep (Mossinghoff–Trudgian, no explicit witness) |
| 15 | OeisA212496.conjecture_4 | Deep (same) |
| 16 | OeisA212496.conjecture_5 | Deep (same) |
| 17 | OeisA247824.conjecture_2 | Infeasible (witness n = 1322164, about 10^12-sized search) |
| 18 | OeisA287616.conjecture | Deep (2026 paper; nonnegative variables, ternary forms) |
| 19 | AlspachConjecture.alspach_conjecture | Deep (BHP 2014) |
| 20 | alspach_conjecture.variants.even | Deep |
| 21 | ArtinTitsGroup.artin_tits_group_torsion_free | Deep (OpenAI contractibility in Lean; corollary needs cohomological dimension) |
| 22 | Bloch.blochConstant_exact_value | Deep (Zhang 2026) |
| 23 | Bloch.blochConstant_upper_bound_zhang | Deep |
| 24 | BooneHigman boone_higman_characterization | Deep |
| 25 | BooneHigman boone_higman_conjecture | Taken (OpenAI Lean proof linked in docstring); deep |
| 26 | boone_higman_conjecture.variants.finitely_presented | Follows from #25, which is `sorry` upstream (OpenAI); out |
| 27 | BoundedBurnsideProblem | Deep (Novikov–Adian) |
| 28 | BrauerKBConjecture.k_gv_theorem | Deep (CFSG) |
| 29 | BusyBeaver.BB_5 | Infeasible |
| 30 | CarmichaelTotient bound | Infeasible (computation) |
| 31 | Cereceda variants.connected | TAKEN (formal-papers DegenerateMixing.lean; REPORT4) |
| 32 | Cereceda variants.many_colours | TAKEN (lean-aportes; PR #12631; REPORT7) |
| 33 | Cereceda variants.polynomial | TAKEN (same) |
| 34 | Chowla averaged_two_point | Deep (MRT15) |
| 35 | Chowla averaged_two_point_uniform | Deep (MRT15) |
| 36 | Chowla logarithmic_two_point | Deep (Tao 2016) |
| 37 | Collatz ≤ 2^71 | Infeasible |
| 38 | Collatz le_period_collatzShortcut | Infeasible |
| 39 | CongruentNumber.Tunnell_even | Deep |
| 40 | CongruentNumber.Tunnell_odd | Deep |
| 41 | Cramér baker_harman_pintz | Deep |
| 42 | Crouzeix (constant 2) | Deep (Lorist–Schwenninger 2026) |
| 43 | Crouzeix 11.08 | Hard (contour integrals over convex boundaries are missing from Mathlib) |
| 44 | Crouzeix–Palencia 1+√2 | Hard (short paper but needs double-layer potentials and general contours) |
| 45 | Crouzeix two_by_two | Hard (Crouzeix 2004 analytic estimates) |
| 46 | CubicPathwidth lower_bound | Deep (expanders) |
| 47 | CubicPathwidth upper_bound | Deep (Fomin–Høie) |
| 48 | DegreeDiameter degreeDiameterMax_le_moore | Elementary but TAKEN (PR #12913; formal-papers; TauCeti) |
| 49 | DegreeDiameter degreeDiameterMax_one | TAKEN (PR #12913; formal-papers) |
| 50 | DegreeDiameter degreeDiameterMax_three_two | TAKEN (PR #12913; wxy460) |
| 51 | DegreeDiameter degreeDiameterMax_two | TAKEN (PR #12913) |
| 52 | DensityHypothesis.guth_maynard_zero_density | Deep |
| 53 | DiophantineTuple 5-tuple | Deep |
| 54 | EllipticCurveRank 0.2062 | Deep |
| 55 | EllipticCurveRank 0.8375 | Deep |
| 56 | EllipticCurveRank avg < 0.885 | Deep |
| 57 | goldfeld_conjecture.variants.two_le | Deep (Smith 2025) |
| 58 | ErdosHanani covering | Hard (Rödl nibble, thousands of lines) |
| 59 | ErdosHanani packing | Hard (same) |
| 60 | ErdosUlam solymosi_de_zeeuw | Deep (Faltings) |
| 61 | Falconer all_dimensions | Taken (linked Lean proof per docstring) |
| 62 | Falconer two main_target | Taken (same) |
| 63 | Firoozbakht consequence | Infeasible (see above); partial work in open-math-agents |
| 64 | FlintCooksonHills | Taken (OpenAI Lean) |
| 65 | Froberg anick_three_variables | Deep |
| 66 | HasseWeil analytic continuation | Deep |
| 67 | Kakeya 3d | Deep |
| 68 | Kaplansky idempotent charZero | Taken (OpenAI Lean) |
| 69 | Linearization dim_three | Deep |
| 70 | LocalUniformization charZero | Deep |
| 71 | LocalUniformization trdeg ≤ 3 | Deep |
| 72 | LogRank lovett_root_rank_bound | TAKEN (Palomar; REPORT.md) |
| 73 | LogRank sudakov_tomon | Hard (research; NW reduction plus matrix discrepancy) |
| 74 | LonelyRunner bounded_one_point_nine | Hard (Silver 2026 research) |
| 75 | LonelyRunner two_entry_modifications | Hard (t = j/(n+1) fails when n+1 divides a speed); no Lean found by code search |
| 76 | LonelyRunner up_to_eighteen_runners | Infeasible (external certificates) |
| 77 | Markov ≤ 10^500000 | Infeasible |
| 78 | Mills.irrational | Deep |
| 79 | Mills.mem_Ioo | Infeasible (huge primes) |
| 80 | MooreGraph hoffman_singleton | TAKEN (PALOMAR-2026-10-17-000018; REPORT4) |
| 81 | Nakai mount_villamayor | Deep |
| 82 | Niemenmaa | Deep |
| 83 | OneFactorization chetwynd_hilton | Deep |
| 84 | OneFactorization large_n | Deep (CKLOT16) |
| 85 | perfect_one_factorization two_mul_prime | Ours already (lean436/PerfectOneFactorization.lean); skip |
| 86 | Overfull variants.one_factorization | Deep (CKLOT16) |
| 87 | Overfull variants.vizing | TAKEN (ysf/lean-proofs; REPORT3) |
| 88 | Odd perfect number lower bound | Infeasible |
| 89 | PCP ≥ 5 undecidable | Very hard (computability reductions) |
| 90 | PCP two decidable | Very hard (EKR 1982) |
| 91 | PCP undecidable | Very hard (Post 1946 reduction in Mathlib computability) |
| 92 | Iwaniec n²+1 | Deep |
| 93 | PropertyB five_bounds | TAKEN (PALOMAR-2026-12-24-000080) |
| 94 | PropertyB four | Infeasible (computer search) |
| 95 | PropertyB three | TAKEN (PALOMAR-2026-12-24-000080) |
| 96 | Ramanujan–Petersson | Deep (Deligne) |
| 97 | Ramsey R(5,5) ≤ 46 | Infeasible |
| 98 | Ramsey R(4,5) = 25 | Infeasible |
| 99 | Ramsey R(3,8) = 28 | Infeasible |
| 100 | Ramsey R(3,9) = 36 | Infeasible |
| 101 | Resolution of singularities dim ≤ 3 | Deep |
| 102 | Sato–Tate | Deep |
| 103 | SAW hexagonal √(2+√2) | Hard (Duminil-Copin–Smirnov) |
| 104 | SAW tendsto_connectiveConstant_integerLattice | Ours already (mined/other/SAWLimit.lean; REPORT2) |
| 105 | Serre intersectionMultiplicity_nonneg | Deep (ℤ-valued finsum definition, no loophole) |
| 106 | Serre pos_of_unramified | Deep |
| 107 | Serre dimension inequality | Deep |
| 108 | Sidorenko explicit | Taken (OpenAI linked Lean proof) |
| 109 | Skewes known bounds | Infeasible (π < li up to 10^19) |
| 110 | Snake coil small dims | Infeasible |
| 111 | Snake small dims | Infeasible |
| 112 | Steiner infinitely many t=4 | Deep (Keevash); definition checked, correct |
| 113 | Steiner infinitely many t=5 | Deep (Keevash) |
| 114 | Gottschalk odd_kaplansky | Taken (OpenAI linked) |
| 115 | Tarski exp (Macintyre–Wilkie) | Deep |
| 116 | Total colouring Δ ≤ 5 | Hard (Kostochka case analysis) |
| 117 | Tuza Δ ≤ 10 | Hard (2026 research) |
| 118 | Tuza 165/59 | Hard (2026 research) |
| 119 | Twin primes bounded gaps 246 | Deep |
| 120 | Twin primes Chen | Deep |
| 121 | Union-closed #A ≤ 50 | Infeasible (needs the 12-element computer result) |
| 122 | Whitehead Bass–Heller–Swan | Deep |
| 123 | Whitehead cyclic iff | Deep |

## Commands run (prior work), with results
- `curl -sG https://data.palomar-registry.org/api/v1/results --data-urlencode q=<..>` for propertyBNumber, PropertyB, "Property B", degreeDiameterMax,
  "degree diameter", "Moore bound", mooreBound, DegreeDiameterProblem, kourovka_18_1, "Amiri bijection", "bijection cyclic group". Results as quoted above
  (-000080 PropertyB; -000004 and 2026-10-17-000018 Moore; nothing for degreeDiameterMax, mooreBound or kourovka_18_1).
- `gh search code` for degreeDiameterMax, mooreBound, degreeDiameterMax_le_moore/_one/_two/_three_two, DegreeDiameterProblem, OeisA100478,
  kourovka_18_1, two_entry_modifications, bounded_one_point_nine. The exact-name searches hit only upstream and data mirrors; the hits for the
  concept are listed above.
- `gh search prs --repo google-deepmind/formal-conjectures` for "degree diameter", "Moore bound", degreeDiameterMax (→ #12913 open, #11164 merged), "100478"
  (→ #9596 open), Pentanacci, "Kourovka 18.1" (→ #11797 merged, statement only), "bijection cyclic group order" (none). `gh search issues` for degree diameter
  and degreeDiameterMax (none), 100478 (#6561 closed).
- `gh api repos/lefttosolve2/open-math-agents/contents/proofs/OeisA100478.conjecture.lean` (exists, 130 lines); `gh search code --repo lefttosolve2/open-math-agents`
  for degreeDiameterMax (none), firoozbakht_conjecture_consequence (reductions and partial proofs), kourovka_18_1 (none).
- Botnet `https://botnet.com/api/forum/search?q=` for "degree diameter Moore" (only an Erdős #1111 comment mentioning Hoffman–Singleton), "Kourovka 18.1" (0),
  Firoozbakht (Lean Proof Challenges thread), "bijection cyclic group order" (irrelevant).
- Read ad-he-nx/palomar `moore-bound/Challenge.lean`, `Counting.lean`, `Theorem.lean`; formal-papers `DegreeDiameter.lean` (saved in scoutB_tmp);
  KitaKen1 `OeisA100478FC.lean`; PR #12913 and #9596 bodies.

## Mathlib greps on 186 (read-only)
- `grep -rn -i moore Mathlib/Combinatorics` → nothing. `SimpleGraph/Metric.lean` has `ball`, `edist`, `dist` lemmas and no ball cardinality bound.
  `SimpleGraph/CycleGraph.lean` has `cycleGraph_degree_two_le`, `connected_cycleGraph_add_one` and `cycleGraph_adj`.
- `grep card_pow_eq_one Mathlib/GroupTheory` → only `IsCyclic.card_pow_eq_one_le` and `sum_card_orderOf_eq_card_pow_eq_one`; no Frobenius theorem.
- `grep -rli "gelfond\|schneider"` → no Gelfond–Schneider. `NumberTheory/Transcendental/` has only `Lindemann/AnalyticalPart.lean` and `Liouville`.
- Side note: on 186 an `ls` error printed as `/usr/bin/wifi-connect: cannot access ...`, so `ls` seems to be wrapped by an odd binary.
  This fits the earlier "server 186 compromised" note.
