# Scout A2: free.json entries `ErdosProblems/<N>.lean` with N ≥ 500 (100 entries)

Date 2026-12-30. Read-only. Nothing posted anywhere. Fresh upstream source: D:/mathwork/r1230d/fc (2026-12-30).

## Bottom line

Nothing in this slice is both clearly feasible within a few hours and unclaimed. Every statement I found to have a
short elementary proof already has a public Lean proof or an open upstream PR:
908 `continuous` (PR #12671), 697 `delta_lt` (PR #9161, Palomar link PR #11732), 1076 `four` (lean-aportes),
1076 main (plby), 576 `lower_bound` (PR #12636), 811 `axenovich_clemen` / `cliques` (PRs #12627 / #12443),
1172 Erdős–Rado instance (PR #12440), 1120 `exists_path` (lean-aportes), 784 pos/neg (plby), 593 graph cases (PRs #9621, #12635),
909 `one` (PR #12625), and 644 `r_eq_four` / `r_eq_five` (lefttosolve2/open-math-agents, exact values proved under other names).
Already ours: 552 Parsons, 1134 seed one, 1039 roots of unity.

The only unclaimed piece with a finite, purely combinatorial statement is the **odd-k case of 644 `r_eq_six`**
(f(k,6) ≤ k for odd k). Its proof is not known to me (EFKT92 is not accessible online); see candidate 1.

## Ranked candidates

### 1. `Erdos644.erdos_644.variants.r_eq_six` (FormalConjectures/ErdosProblems/644.lean) — speculative
Statement: for k ≥ 2, `Hypergraph.subfamilyTransversalBound k 6 2 = k`. In words: if every 6 sets of a family of k-sets can be
hit by 2 points, then the whole family can be hit by k points, and k is best possible.

What is public (open-math-agents `proofs/Erdos644.erdos_644.parts.ii.R1.H1.R2.H3.lean`, 162 lines, no sorry/native_decide/axiom,
proving the asymptotic hypothesis f(k,6) ~ k of their parts.ii reduction):
- `six_lower`: k ≤ f(k,6) for k > 0 (complete k-graph on 2k−1 points; my own check: each point lies in ≥ 3 of 6 covering
  cliques of size k−1, so 3(2k−1) > 6(k−1)).
- `six_upper`: f(k,6) ≤ 2⌈k/2⌉ (split A and B into halves; one of the four unions A_i ∪ B_j is a transversal, else
  A, B and the four witnesses are 6 edges with no 2-cover). This equals k only for even k.

Missing: f(k,6) ≤ k for odd k ≥ 3. With the halves split as (m, m−1), m = (k+1)/2, three of the four unions have size ≤ k;
the bad case forces every edge to have ≥ m points in A or ≥ m points in B, and the obvious fixes still give k+1.
I did not find the finishing argument. Sanity check: random search over 3000 τ-critical 3-uniform families with τ ≥ 4 on 7–8 points
found no family with the 6-wise 2-cover property (consistent with f(3,6) = 3).
Mathlib/upstream pieces: only Finset combinatorics; upstream lemmas `le_subfamilyTransversalBound_of_completeUniform`,
`le_subfamilyTransversalBound_of_witness`, `subfamilyTransversalBound_le_add_one` (fresh Extremal.lean).
**Build note:** the 186 snapshot has an older 644.lean (no r_eq_* variants) and an Extremal.lean of 110 lines with the same
definition but none of these lemmas; overlay both fresh files (same imports; fresh Extremal.lean is 454 lines).
Size: 300–600 lines if a proof of the odd case is found; risk HIGH (no proof in hand).
Prior work: no proof of the odd case found (commands below). The even case and lower bound are public (OMA, Apache-2.0, so `six_lower` and `six_upper` can be reused with attribution).

### 2. `Erdos809.erdos_809.variants.burr_erdos_graham_sos` — low value
Statement: for k ≥ 3, χ_S(n, ⌊n²/4⌋+1, C_{2k+1}) ≥ c n² eventually. It is a two-line corollary of
Asad-Shahab/erdos-809-lean `Erdos809.FormalConjecturesBridge.full` (∀ k ≥ 3, ~ n²/8). No direct proof of this name found
(code search: only upstream and data mirrors). But that repository is 407 Lean files / 26 MB on Lean 4.35.0-rc2 with mirrored
definitions, so it would have to be ported to compile against upstream on 186. No new mathematics.

### 3. `Erdos644.erdos_644.variants.r_eq_four` / `r_eq_five` — math and Lean already public
OMA proves the exact values f(k,4) = k + (k+1)/2 (= (3k+1)/2) and f(k,5) = k + (k+3)/4 (= (5k+3)/4) inside
`...parts.ii.R1.H1.R2.H1.lean` (239 lines) and `...R2.H2.lean` (391 lines). Only a bridge to the upstream names is missing.
By the rules these are out. (I had independently found the r=4 proof: A ∪ (X∩B) for an edge X missing A with |X∩B| ≤ ⌈k/2⌉,
else A ∪ any ⌊k/2⌋ points of B; lower bound from the complete k-graph on ⌈5k/2⌉−1 points via "4 sets of size m cover all
pairs of an n-set only if 3n ≤ 5m", which I brute-forced to be exact for n ≤ 9.)

## Formalization notes
- 644: erdosproblems.com and its forum state f(k,4) = ⌊3k/2⌋ and f(k,5) = ⌊5k/4⌋. The floor is wrong for odd k:
  the complete 3-graph on 7 points has τ = 5 and every 4 edges have a 2-cover, so f(3,4) ≥ 5 > ⌊9/2⌋. Upstream's
  ceilings (3k+1)/2 and (5k+3)/4 agree with brute force and with OMA's proofs.
- 602 `two_sets` is fully proved upstream; free.json lists it because the extractor matched "no `sorry`" in a comment.
- 848 `erdos_848` states ∀ N, while Sawhney solved only large N (the statement as written is not "solved").
- 1119 and 919 are independent of ZFC (per docstrings); 1127 main is equivalent to `kunen` given merged `erdos_hajnal`.
- 985 main and `sqrt_bound` rely on GRH (docstring cites [Al26] proving GRH); nothing of this in Mathlib.
- 961 `erdos_upper_bound` forces primes in every interval [x, x + 1.5x/log x] (intervals inside (k, 2k]), i.e. an error term
  beyond Mathlib's PNT; allaunthefox/LeftToSolve-Storage's reduction takes Ingham's prime-gap theorem as a hypothesis.
- 1070 parts.ii: the Dúcz–Varga certificate needs ~500,000 linear inequalities (bbeatrix's Lean uses native_decide).

## Prior-work commands run (2026-12-30) and results
Upstream PR sweep (one query per problem number of the slice):
`gh search prs --repo google-deepmind/formal-conjectures "ErdosProblems/<N>" --limit 40 --json number,title,state,createdAt`
filtered for prove/proof/link/palomar. Hits used above: 908 #12671, #11726; 697 #9161, #8737, #11732, #11208;
1076 #11765; 576 #12636; 811 #12443, #12627; 1172 #12440; 784 #7587; 593 #9621, #12635; 909 #12625; 956 #12634;
620 #9460; 809 #12628; 1208 #12638; 638 #12430; 644 only #10604 (statements) and #7359 (finiteness).
Issues: `gh search issues ... "644"` → #10602 (statement plan only), #849.

For 644 (main candidate):
- `gh search code "erdos_644"` → upstream + OMA parts.i/parts.ii files only.
- `gh search code "erdos_644.variants.r_eq_six"`, `"...r_eq_four"`, `"...r_eq_five"`, `"seven_eighths_upper_bound"`, `"four_m_lower_bound"`
  → upstream + dsj1984/whatssettled-data mirrors only.
- `gh search code "subfamilyTransversalBound"` / `"subfamilyTransversalBound k 4"` → upstream, OMA, audit mirrors; led to the OMA files above.
- `gh api repos/lefttosolve2/open-math-agents/contents/proofs/Erdos644.erdos_644.variants.r_eq_{four,five,six}.lean` → 404 (all three);
  `.../reductions/Erdos644.erdos_644.variants.r_eq_four.R1.lean` → 404.
- Read OMA `proofs/Erdos644.erdos_644.parts.ii.R1.H1.R2.H{1,2,3}.lean` (0 sorry, 0 native_decide, 0 axiom decls): exact r=4, exact r=5,
  r=6 only k ≤ f ≤ 2⌈k/2⌉.
- Palomar `curl -sG https://data.palomar-registry.org/api/v1/results --data-urlencode q=...` for 644, Erdos644, transversal,
  Fon-Der-Flaass, subfamilyTransversalBound → nothing relevant (FDF hit is the Turán (3,4) construction).
- Repo searches: plby/lean-proofs, tomato414941/truth-mines, GurdjieffTrader/lean-aportes ("644", "subfamilyTransversalBound") → none;
  google-deepmind org ("subfamilyTransversalBound", "Fon-Der-Flaass") → only formal-papers FonDerFlaass.lean (Turán (3,4), unrelated).
- Forum `curl -sL https://www.erdosproblems.com/forum/thread/644` → one comment (OEIS matching, floor formulas), no proofs.
- Botnet `curl -s "https://botnet.com/api/forum/search?q=Erdos%20644"` → kickoff/status threads about the open f(k,7) question only.

For the eliminated elementary ones (beyond the PRs above):
- 1076: `gh search code "erdos_1076"` → lean-aportes BrownErdosSosFour/Solution.lean (four), ThreeTriples (five), plby Erdos1076.lean
  (`not_erdos_1076`); Palomar q=1076 → only PALOMAR-2026-12-24-000045 (five).
- 1120: `gh search code "erdos_1120.variants.exists_path"` → lean-aportes Erdos1120/Solution.lean.
- 809: `gh api repos/Asad-Shahab/erdos-809-lean/contents/Erdos809/Verification/FormalConjecturesBridge.lean` (theorem `full`);
  `gh search code "burr_erdos_graham_sos"` → upstream + mirrors only.
- 1070: forum thread 1070 → bbeatrix/unit-distance-graph-independence-ratio (native_decide, ~15 min build).
- 961: `gh search code "erdos_961.variants.erdos_upper_bound"` → allaunthefox reduction with Ingham as hypothesis H2.
- open-math-agents listing D:/mathwork/r1230d/proofs.json (truncated at 100,000 entries, but all `Erdos*` names are inside the range)
  searched for every problem number of the slice.

## Per-entry verdicts (100)
| file | theorem | verdict |
|---|---|---|
| 1011.lean | `Erdos1011.erdos_1011.variants.five_upper` | DEEP/COMPUTATIONAL: no triangle-free 5-chromatic graph on 22/23/24 vertices with >72/80/88 edges (Goedgebeur enumeration); not decide-able |
| 1015.lean | `Erdos1015.erdos_1015` | DEEP: Burr–Erdős–Spencer Ramsey partition result |
| 1039.lean | `Erdos1039.erdos_1039.variants.roots_of_unity` | OURS (lean436/Erdos1039RootsOfUnity.lean); KitaKen1 precedent |
| 1039.lean | `Erdos1039.erdos_1039.variants.pommerenke` | DEEP: Pommerenke 1/(2e n^2) uses potential theory / Bernstein-type inequality on lemniscates; no elementary route found; no public proof found |
| 1039.lean | `Erdos1039.erdos_1039.variants.klr` | DEEP: KLR25 |
| 1045.lean | `Erdos1045.erdos_1045.variants.pommerenke` | TAKEN (spiderduckpig/erdos-1045-lean, REPORT7); Palomar PR #11473 for `even` |
| 1057.lean | `Erdos1057.erdos_1057.variants.agp_lower_bound` | DEEP: AGP Carmichael lower bound |
| 1057.lean | `Erdos1057.erdos_1057.variants.harman_lower_bound` | DEEP |
| 1057.lean | `Erdos1057.erdos_1057.variants.lichtman_lower_bound` | DEEP |
| 1070.lean | `Erdos1070.erdos_1070.parts.ii` | INFEASIBLE: Dúcz–Varga graph needs ~500,000 linear inequalities (bbeatrix/unit-distance-graph-independence-ratio uses native_decide); OMA has R-decomposition |
| 1070.lean | `Erdos1070.erdos_1070.variants.matolcsi_ruzsa_varga_zsamboki` | INFEASIBLE: follows from parts.ii (same big certificate) |
| 1076.lean | `Erdos1076.erdos_1076` | TAKEN: plby/lean-proofs src/latest/ErdosProblems/Erdos1076.lean `not_erdos_1076` (775 lines); also follows from variants.five (Palomar 2026-12-24-000045) |
| 1076.lean | `Erdos1076.erdos_1076.variants.four` | TAKEN: GurdjieffTrader/lean-aportes LeanAportes/BrownErdosSosFour/Solution.lean (elementary: linear 3-graphs + x+y+z≡0 mod n) |
| 1076.lean | `Erdos1076.erdos_1076.variants.up_to` | DEEP: Bohman–Warnke / GKLO (left 2026-12-30) |
| 1081.lean | `Erdos1081.erdos_1081.variants.blomer_granville` | DEEP |
| 1088.lean | `Erdos1088.erdos_1088.variants.sqrt_bound` | DEEP (left 2026-12-30, REPORT9) |
| 1095.lean | `Erdos1095.erdos_1095.variants.lower_solved` | DEEP: Konyagin exp(c log^2 k); closed bulk PRs #2502/#2809/#3325 claimed it (not credible) |
| 1100.lean | `Erdos1100.erdos_1100.variants.normal_order` | DEEP: Erdős–Tenenbaum normal order |
| 1110.lean | `Erdos1110.erdos_1110.parts.ii` | DEEP: needs Yu–Chen 2022 for general (p,q) |
| 1117.lean | `Erdos1117.erdos_1117.part.a` | TAKEN (cadamcat Palomar 2026-11-06-000007, REPORT7) |
| 1118.lean | `Erdos1118.erdos_1118.variants.best_possible` | DEEP: entire-function construction (Camera) |
| 1119.lean | `Erdos1119.erdos_1119` | UNPROVABLE: independent of ZFC (docstring) |
| 1120.lean | `Erdos1120.erdos_1120.variants.exists_path` | TAKEN: GurdjieffTrader/lean-aportes LeanAportes/Erdos1120/Solution.lean |
| 1127.lean | `Erdos1127.erdos_1127` | DEEP: reduces exactly to variants.kunen (the ¬CH direction is erdos_hajnal, merged PR #10141) |
| 1127.lean | `Erdos1127.erdos_1127.variants.kunen` | DEEP: Kunen's CH construction in R^n (n=1 PR #10142, n=2 Palomar davies) |
| 1134.lean | `Erdos1134.erdos_1134.variants.klarner_seed_one` | OURS (lean436/Erdos1134SeedOne.lean, 2026-12-30) |
| 1144.lean | `Erdos1144.erdos_1144.variants.atherfold` | DEEP: random multiplicative functions |
| 1155.lean | `Erdos1155.erdos_1155.variants.bfl15` | DEEP: triangle-removal process |
| 1162.lean | `Erdos1162.erdos_1162.variants.roney_dougal_tracey` | DEEP: subgroup counting in S_n |
| 1162.lean | `Erdos1162.erdos_1162.variants.roney_dougal_tracey_bounds` | DEEP |
| 1172.lean | `Erdos1172.erdos_rado_binary_instance` | TAKEN: open upstream PR #12440 proves it (Erdős–Rado under GCH) |
| 1182.lean | `Erdos1182.erdos_1182.variants.small_values` | INFEASIBLE: R(K3,G) for all connected G on ≤12 vertices (computer search); OMA has many R-decomposition files |
| 1208.lean | `Erdos1208.erdos_1208.variants.planar_exponent` | TAKEN: PR #12638 links LPZ26 proof |
| 1208.lean | `Erdos1208.erdos_1208.variants.lower_bound_cfghuz` | DEEP: incidence bounds for spheres in R^d |
| 1208.lean | `Erdos1208.erdos_1208.lower_bound` | DEEP: d=2 needs CFR26; d≥3 follows from cfghuz (unproved) |
| 1208.lean | `Erdos1208.erdos_1208.variants.upper_bound_plane_lpz` | TAKEN: PR #12638 |
| 504.lean | `Erdos504.erdos_504.variants.sendov` | DEEP: Sendov's full determination |
| 509.lean | `Erdos509.erdos_509.variants.Pommerenke_bound` | DEEP: 2.59 via capacity theory; closed bulk PRs #2676/#3198 (not credible) |
| 552.lean | `Erdos552.erdos_552.variants.parsons_prime_power_sq_succ` | OURS (lean436/ParsonsC4Star.lean) |
| 556.lean | `Erdos556.erdos_556.variants.benevides_skokan_large_even` | DEEP: regularity; OMA working (R-files) |
| 576.lean | `Erdos576.erdos_576.variants.lower_bound` | TAKEN: open PR #12636 links a proof (C4-free polarity graph route) |
| 576.lean | `Erdos576.erdos_576.variants.upper_bound` | DEEP-ish: Erdős–Simonovits n^{8/5} (long) |
| 576.lean | `Erdos576.erdos_576.variants.sudakov_tomon` | DEEP |
| 580.lean | `Erdos580.erdos_580.variants.ajtai_komlos_szemeredi` | DEEP |
| 580.lean | `Erdos580.erdos_580.variants.zhao` | DEEP |
| 585.lean | `Erdos585.erdos_585.variants.lower_bound` | DEEP: Pyber–Rödl–Szemerédi |
| 585.lean | `Erdos585.erdos_585.variants.upper_bound` | DEEP: CJMM24 |
| 587.lean | `Erdos587.erdos_587.variants.nguyen_vu` | DEEP (closed bulk PRs; plby link PR #11726 for 587) |
| 589.lean | `Erdos589.erdos_589.variants.sublinear` | DEEP: density Hales–Jewett |
| 589.lean | `Erdos589.erdos_589.variants.balogh_solymosi` | DEEP |
| 593.lean | `Erdos593.erdos_593.variants.graph_case_bipartite_obligatory` | TAKEN: open PR #9621 links an axiom-clean Lean 4.36 proof |
| 593.lean | `Erdos593.erdos_593.variants.graph_case_no_odd_cycle` | TAKEN: open PR #12635 (MelQiao/lean-proofs Erdos593Odd) |
| 602.lean | `Erdos602.erdos_602.variants.two_sets` | NOT A TARGET: already proved upstream; free.json false positive (the 'sorry' match is the comment text 'no `sorry`') |
| 606.lean | `Erdos606.erdos_606` | TAKEN: plby/lean-proofs Erdos606.lean (REPORT7) |
| 606.lean | `Erdos606.erdos_606.variants.interval` | TAKEN-ish: follows from plby's large-n classification + choosing c large (REPORT7) |
| 620.lean | `Erdos620.erdos_620.variants.upper_mubayi_verstraete` | TAKEN: open PR #9460 links a proof |
| 631.lean | `Erdos631.erdos_631.parts.i` | DEEP: Thomassen 5-choosability needs planarity theory |
| 631.lean | `Erdos631.erdos_631.parts.ii` | INFEASIBLE: Voigt/Gutner explicit planar graph, list-colouring check |
| 633.lean | `Erdos633.isCuttable_iff_isSquare_of_linearIndependent` | DEEP (Soifer/Laczkovich); open PR #8642 'prove IsCuttable.sq' |
| 638.lean | `Erdos638.erdos_638.variants.subgraph_closed.{u}` | TAKEN: AItoBit Lean bridge linked in docstring (Star Fleet Math) |
| 644.lean | `Erdos644.erdos_644.variants.r_eq_four` | TAKEN (math+Lean): OMA proofs/Erdos644.erdos_644.parts.ii.R1.H1.R2.H1.lean proves f(k,4)=k+(k+1)/2 exactly (239 lines); only a name bridge missing |
| 644.lean | `Erdos644.erdos_644.variants.r_eq_five` | TAKEN (math+Lean): OMA ...R1.H1.R2.H2.lean five_upper/five_lower give f(k,5)=k+(k+3)/4 exactly (391 lines) |
| 644.lean | `Erdos644.erdos_644.variants.r_eq_six` | CANDIDATE (partial): OMA ...R1.H1.R2.H3.lean proves k ≤ f(k,6) ≤ 2⌈k/2⌉, i.e. exact only for EVEN k; odd-k upper bound f(k,6) ≤ k is not public; proof not found (EFKT92 inaccessible) |
| 644.lean | `Erdos644.erdos_644.variants.seven_eighths_upper_bound` | HARD: FKW99 upper bound, source inaccessible |
| 644.lean | `Erdos644.erdos_644.variants.four_m_lower_bound` | HARD: FKW99 construction (complete hypergraph fails: Fano blow-up covers) |
| 687.lean | `Erdos687.erdos_687.variants.fgkmt` | DEEP: Ford–Green–Konyagin–Maynard–Tao |
| 697.lean | `Erdos697.erdos_697.variants.delta_lt` | TAKEN: open PR #9161 proves density_exists+delta_lt; PR #11732 links Palomar 2026-12-24-000047 (elementary: periodic set + harmonic sum) |
| 722.lean | `Erdos722.erdos_722` | DEEP: Keevash designs |
| 723.lean | `Erdos723.erdos_723.variants.leq_11` | INFEASIBLE: order 10 needs Lam's computer search |
| 743.lean | `Erdos743.erdos_743.variants.bounded_degree` | DEEP: JKKO19 |
| 784.lean | `Erdos784.erdos_784_pos` | TAKEN: plby/lean-proofs (PR #7587 links commit 8822f7dd) |
| 784.lean | `Erdos784.erdos_784_neg` | TAKEN: plby/lean-proofs (PR #7587) |
| 809.lean | `Erdos809.erdos_809.variants.burr_erdos_graham_sos` | LOW VALUE: trivial corollary of Asad-Shahab/erdos-809-lean `full` (all k≥3, ~n^2/8); repo is 407 files/26 MB on Lean 4.35-rc2 |
| 809.lean | `Erdos809.erdos_809.variants.bucic_chen_ma` | TAKEN: Asad-Shahab bridge (linked in docstring) |
| 809.lean | `Erdos809.erdos_809.variants.seven_cycle` | TAKEN: Asad-Shahab bridge (linked in docstring) |
| 809.lean | `Erdos809.erdos_809.variants.five_cycle` | TAKEN: open PR #12628 links the exact five-cycle bound |
| 811.lean | `Erdos811.erdos_811.variants.axenovich_clemen` | TAKEN: open PR #12627 links the construction |
| 811.lean | `Erdos811.erdos_811.variants.cliques` | TAKEN: open PR #12443 proves it |
| 821.lean | `Erdos821.erdos_821.variants.lichtman` | DEEP |
| 827.lean | `Erdos827.erdos_827.variants.n_five_le` | HARD geometry (MaRo15); OMA has ~40 R-decomposition files in progress |
| 848.lean | `Erdos848.erdos_848` | MISMATCH/OPEN: statement is ∀ N but Sawhney solved only large N; closed bulk PRs |
| 855.lean | `Erdos855.erdos_855.variants.riemann_hypothesis` | DEEP (conditional analytic) |
| 855.lean | `Erdos855.erdos_855.variants.riemann_hypothesis_exceptions` | DEEP (conditional analytic) |
| 908.lean | `Erdos908.erdos_908` | TAKEN: plby proof linked by open PR #11726 (Laczkovich) |
| 908.lean | `Erdos908.erdos_908.variants.continuous` | TAKEN: open PR #12671 proves it (elementary, docstring proof) |
| 909.lean | `Erdos909.erdos_909` | DEEP: Anderson–Keisler dimension theory |
| 909.lean | `Erdos909.erdos_909.variants.one` | TAKEN: open PR #12625 (REPORT7) |
| 919.lean | `Erdos919.erdos_919` | UNPROVABLE: independent of ZFC |
| 941.lean | `Erdos941.erdos_941` | DEEP: Heath-Brown |
| 950.lean | `Erdos950.erdos_950.variants.debruijn_erdos_turan` | HARD: second half needs sieve upper bounds for prime pairs; OMA has R-files |
| 956.lean | `Erdos956.erdos_956.variants.erdos_pach_upper` | TAKEN: open PR #12634 links proof |
| 961.lean | `Erdos961.erdos_961.variants.erdos_upper_bound` | DEEP: needs prime gaps < 3x/log x (Ingham-type), beyond Mathlib's PNT; allaunthefox reduction uses Ingham as hypothesis |
| 961.lean | `Erdos961.erdos_961.variants.jutila_ramachandra_shorey_upper_bound` | DEEP |
| 977.lean | `Erdos977.erdos_977.variants.stewart` | DEEP: linear forms in logarithms |
| 980.lean | `Erdos980.erdos_980` | DEEP: Elliott |
| 985.lean | `Erdos985.erdos_985` | DEEP: needs GRH (docstring cites [Al26]); not in Mathlib |
| 985.lean | `Erdos985.erdos_985.variants.sqrt_bound` | DEEP: GRH |
| 985.lean | `Erdos985.erdos_985.variants.two_three_five_primitive_root` | DEEP: Heath-Brown |
| 986.lean | `Erdos986.erdos_986.variants.log_exponent_five` | TAKEN: OpenAI Lean proof / Palomar (PR #11312) |
| 986.lean | `Erdos986.erdos_986.variants.log_exponent_ge_six` | TAKEN: OpenAI Lean proof / Palomar |