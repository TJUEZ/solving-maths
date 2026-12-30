# Scout C report (2026-12-30): GreensOpenProblems, Paper, Other, Arxiv, OpenQuantumProblems, OptimizationConstants, WrittenOnTheWallII

Slice: 141 entries of `free.json` (Green 35, Paper 31, Other 20, Arxiv 19, OQP 13, OptimizationConstants 12, WOWII 11).
Read-only work: nothing was compiled, nothing was posted, the git repo was not touched.

## Bottom line

None of the 141 entries is both provable in a few hours and free of public Lean precedent.

* The one easy target is `Green8.green_8.variants.qualitative`, the qualitative arithmetic removal lemma for Schur triples. It takes about 350–450 lines on top of Mathlib's `triangle_removal`.
  The same lemma, packaged slightly differently, is already public in Lean: the private lemma `schur_removal` in
  ChironTheCentaur/formal-conjectures-proofs `FormalConjecturesProofs/Erdos748CameronErdosFC.lean` (commit 41a7b33a, 2026-12-06), part of Palomar entry PALOMAR-2026-12-15-000015 (Erdős 748).
  No proof of the upstream statement itself was found. This is the Green 89 situation again: the mathematics is not first.
* The best-looking easy entry, `KoldobskyDiscreteSlicing.koldobsky_discrete_slicing_lower_bound` (cross-polytope, about 200 lines), is taken.
  Open upstream PR #12640 (MelQiao, 2026-12-27) links a proof, and KiwiLean R193 has another.
* Two entries with no precedent at all are multi-day projects: `Constant55a.c55a_lower_bound` and `c55a_upper_bound_first`. In Lean `sInf ∅ = 0`, so even the "trivial" lower bound needs a linear acyclic-edge-colouring bound, proved by entropy compression or the local lemma.
* Lesson: `free.json` was not filtered against upstream PRs. I downloaded the newest 7000 upstream PRs (#3896–#13043, titles and bodies) to
  `D:/mathwork/r1230d/scoutC_prdump/p*.jsonl` (format `[number, state, merged_at, title, body]`, with matcher `prgrep.py` and output `prhits.txt`).
  About 30 of my 141 entries are linked by open PRs, mostly MelQiao's "link …" series of 2026-12-27 and Palomar link PRs. The other scouts may want to rerun `prgrep.py` on their slices.

## Ranked candidates

### 1. `Green8.green_8.variants.qualitative` (file `GreensOpenProblems/8.lean`, new since the 186 snapshot, so build it with the overlay)

**Statement.** For every η > 0 there is ε > 0 such that, for every N ≥ 1 and every A ⊆ {1,…,N}: if A has at most εN² ordered Schur triples (x, y, x+y ∈ A, x = y allowed),
then deleting at most ηN elements makes A sum-free. Formally `∀ η > 0, ∃ ε > 0, RemovalBound ε η`, where `minDeletions A = #A − max{#B : B ⊆ A, schurCount B = 0}`.

**Proof route** (Green 2005, Cor. 1.6; Král'–Serra–Vena). Let L = 2N+1 and A' ⊆ ZMod L be the image of A; there is no wrap-around because a+b ≤ 2N < L.
Use Mathlib's tripartite graph `SimpleGraph.TripartiteFromTriangles.graph t` on ZMod L ⊕ ZMod L ⊕ ZMod L, with
t = {(x,y,z) | y−x ∈ A', z−y ∈ A', z−x ∈ A'}.
1. Every triangle comes from t, by `graph_triple` and the `in₀₁_iff`… lemmas. So #triangles ≤ #t ≤ L·schurCount A ≤ L·εN² < τ(δ)·(3L)³, where ε := τ(δ) = `triangleRemovalBound δ`.
   Do not use Mathlib's `NoAccidental`/`cliqueFinset_eq_map`: Mathlib's `NoAccidental` is the edge-disjoint "cheat" version and fails for this t.
2. `triangle_removal` gives a triangle-free G' ≤ G with #E(G) − #E(G') < δ(3L)².
3. For each label a and each pair of parts (01, 12, 02), count the removed edges (x, x+a). Call a "bad" if some count is ≥ L/3. Then #bad·L/3 ≤ #removed, so #bad < 27δL ≤ 81δN; take δ = η/81.
4. A \ bad is sum-free. For a, b, a+b ∉ bad, fewer than L of the L triangles (x, x+a, x+a+b) lose an edge, so one survives in G'. That contradicts `CliqueFree 3`.
   Finally `schurCount_eq_zero_iff` (in the upstream file) and `Finset.le_sup` give minDeletions A ≤ #bad ≤ ηN.

**Mathlib pieces (checked on 186, `/data/workspace/wzx/math436/pkgs/mathlib`):**
- `Combinatorics/SimpleGraph/Triangle/Removal.lean`: `triangleRemovalBound`, `triangleRemovalBound_pos`, and
  `triangle_removal (hG : #(G.cliqueFinset 3) < triangleRemovalBound ε * card α ^ 3) : ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj, (#G.edgeFinset - #G'.edgeFinset : ℝ) < ε * (card α ^ 2 : ℕ) ∧ G'.CliqueFree 3`.
- `Combinatorics/SimpleGraph/Triangle/Tripartite.lean`: `graph`, `in₀₁_iff` … `in₂₁_iff`, `graph.instDecidableRelAdj`, `graph_triple`, `toTriangle_is3Clique`.
- Mathlib has no arithmetic removal lemma itself (grep "removal" lists only the triangle files and Corner/Roth).

**Size:** 350–450 lines self-contained, or 120–200 lines if Chiron's Apache-2.0 `schur_removal` is adapted with attribution.
Their route is the same: a tripartite Cayley graph on `ZMod (2n+1) × Fin 3` and Mathlib `triangle_removal`.

**Prior work: the same mathematics is already in Lean; no proof of this statement was found.**
`schur_removal` reads
`∀ η > 0, ∃ δ > 0, ∀ n ≥ 1, ∀ C ⊆ Icc 1 n, #schurPairs C < δ n² → ∃ C' ⊆ C, IsSumFree C' ∧ #(C \ C') ≤ η n`, where
`schurPairs C = (C ×ˢ C).filter (·.1 + ·.2 ∈ C)` is the same set as `schurCount`. The upstream statement follows in about 30 lines (ε = δ/2). The file has no `sorry`.
Checks and results:
- Upstream PRs: local scan of PRs #3896–#13043 found only #9164 (adds the file) and #12442 (proves `behrend_lower`).
  `gh search prs --repo google-deepmind/formal-conjectures "Green 8"` / `"Schur triples"` / `"sum-free removal"` returned only #9164, #12442 and #6127 (Erdős 895). `gh search issues … "Green 8"` and `"green_8"` returned nothing.
- open-math-agents: `gh api repos/lefttosolve2/open-math-agents/contents/proofs/Green8.green_8.variants.qualitative.lean` → 404 (fox_tower also 404).
  `gh search code "repo:lefttosolve2/open-math-agents green_8"` / `Green8` returned only Green82–88 files.
- GitHub code search: `schurCount` → only upstream plus unrelated openai/math MatrixSigning files. `RemovalBound` → upstream, Mathlib, unrelated.
  `green_8`, `green_8.variants.qualitative`, `Green8.green_8` → upstream and the dsj1984/whatssettled-data mirror (status only, no proof link).
  `math/0310476` and `0804.4847` → no Lean hits (TauCeti's blueprint lists the KSV removal lemma as "planned"). `"removal lemma Schur language:Lean"` → upstream only.
  Chiron's file was found through `IsSumFree` in upstream ErdosProblems/748.lean plus code-search hit `ChironTheCentaur/formal-conjectures-proofs FormalConjecturesProofs/Erdos748CameronErdosFC.lean`.
- Palomar (`curl -sG https://data.palomar-registry.org/api/v1/results --data-urlencode q=…`): `Green8`, `minDeletions`, `Kral Serra Vena` → 0.
  `green_8`, `Green's Open Problem 8`, `Problem 8 Green` → only Green 12/13/56/38 entries. `Schur triples`, `sum-free`, `removal lemma` → unrelated.
  `arithmetic removal` → PALOMAR-2026-11-07-000005, which is for F_p^n vector spaces only. `Erdos748` → PALOMAR-2026-12-15-000015 (ChironTheCentaur), which contains `schur_removal`.
- truth-mines, plby/lean-proofs, lean-aportes, grenadeComing trees: no Green8, removal or sum-free files. Botnet search ("Green problem 8", "removal lemma", "Schur triples", "sum-free", "green_8"): nothing relevant.

### 2. `Constant55a.c55a_lower_bound` and `Constant55a.c55a_upper_bound_first` (file `OptimizationConstants/55a.lean`, new since the snapshot)

**Statements.** C55a = sInf {c | ∃ o = o(d), ∀ finite G, χ'_a(G) ≤ c·Δ(G) + o(Δ(G))}. The targets are 1 ≤ C55a and C55a ≤ 16.

**Upstream subtlety:** the docstring calls 1 ≤ C55a "trivial", via stars. In Lean `sInf ∅ = 0`, so it also needs the set to be nonempty, i.e. some linear bound χ'_a ≤ cΔ + o(Δ).
That is Alon–McDiarmid–Reed (local lemma, 64Δ) or entropy compression. Mathlib has no local lemma (grep: nothing).
google-deepmind/formal-papers-2023 `arxiv/2305.01948` has acyclic-colouring infrastructure (bichromatic paths, recolouring), but its bound ⌈(k+1)/2·Δ⌉+1 for k-degenerate graphs is quadratic in Δ for general graphs.

**Proof route:** crude entropy compression with K = 5Δ colours.
- Algorithm: colour the least uncoloured edge e with the j-th free colour (L = 3Δ choices). If this creates a bichromatic cycle of length 2k, uncolour e and the next 2k−3 cycle edges, keeping the last two, which retain both colours.
- The record is the step type plus the path, at most Δ^(2k−2) possibilities per cycle event. The colour sets at each time are determined by the record, and colours can be recovered backwards, so the map from choice sequences to (records, final state) is injective.
- Counting with weight y = 2Δ gives #records ≤ ((8/3)Δ)^t < (3Δ)^t. Hence χ'_a ≤ 5Δ, so C55a ≤ 5 ≤ 16, and 1 ≤ C55a via stars.
- `c55a_le_4` needs Esperet–Parreau's finer version (4(Δ−1)).

**Size:** about 1500–2500 lines (algorithm, invariant, backward reconstruction, record counting, conversion to upstream `IsAcyclicEdgeColouring`). Not a few-hours job.

**Prior work: none found.** No upstream PR mentions 55a (local scan). Palomar `acyclic chromatic index`, `acyclic edge coloring`, `Constant55a`, `c55a`, `entropy compression`, `Esperet` → nothing relevant.
Code search `c55a_lower_bound`, `Constant55a` → upstream and the mirror only. `acyclicChromaticIndex` → upstream and formal-papers (degenerate graphs only). `Esperet Parreau acyclic` → nothing.

### 3. `Constant10b.grothendieck_set_bounded` (not recommended)

An elementary self-contained proof exists, about 400–600 lines:
- Write ⟨x,y⟩ = E[conj(X) Y] with X = Σ x_k ε_k and random signs ε ∈ {±1}^n, using finite averages. The fourth moment gives E|X|⁴ ≤ 3|x|⁴.
- Truncate at M = 6. Then the tail has L² norm ≤ 1/3.
- For fixed matrix size m the set is bounded by m². Bootstrapping K_m ≤ M² + 2·(1/3)·K_m gives K_m ≤ 108, uniformly in m.

**Prior work:** PALOMAR-2026-12-19-000141 (G. Du, repo math-optimization-problems/c10b-complex-grothendieck-constant) proves, for any m, n, complex A with polydisk norm ≤ M, and vectors of norm ≤ 1 in any complex inner product space, that ‖Σ A_ij⟨u_i,v_j⟩‖ ≤ 1.4048966·M.
That implies this statement and `c10b_upper_bound` in a few lines; open PR #12892 links it to `c10b_upper_bound`. Out by the rules.

### Dropped after a closer look
- `koldobsky_discrete_slicing_lower_bound`: K = B₁ⁿ, using |K∩y^⊥∩ℤⁿ| ≤ |K∩ℤⁿ| and Mathlib `MeasureTheory.volume_sum_rpow_lt_one`, about 200 lines. **Taken:** PR #12640 (MelQiao/lean-proofs `Koldobsky/Solution/KoldobskyLower.lean`) and aadrianvv/kiwi-math-slopdrop `R193DiscreteSlicingLower.lean`.
- `Arxiv.«2604.22375».isRegular_preimage_of_isVPLOver_of_not_isSymmetric`: taken by a Palomar entry (author R. S. Waleed); its theorem names include it and Conjecture 1.
- WOWII 431a (both readings): PALOMAR-2026-12-15-000025.
- `Green13 shi_dong`: PALOMAR-2026-12-25-000063.
- `EnomotoOta k_eq_one` and `OQP18 qubit_binegativity`: grenadeComing/formal-conjectures-proofs.
- `CSS le_gamma`: implied by PALOMAR-2026-12-24-000170 (β ≤ 0.8616γ).
- `cubic_counterexample`: the lower bound γ ≥ 16 is a 2^20-case enumeration.

## Upstream oddities (for the coordinator; we post nothing)
- `RiemannHypothesis.{robin,lagarias,li,beurling_nyman}_criterion_rhs` are tagged `research solved` but are equivalent to RH; Li's λ_n tsum is summable, so there is no loophole.
  `weil_positivity_criterion_rhs` has an unconditional Lean proof (QuantQJ, PR #10730), which suggests the Weil definitions are too weak.
- The "trivial" `c55a_lower_bound` and all `C14` lower bounds need the defining set to be nonempty, because `sInf ∅ = 0`. For C14 that means Gödel incompleteness together with Con(ZFC) in Lean.
  `c10b_lower_bound` likewise needs `BddAbove`.

## Per-entry verdicts (all 141)
| # | file | theorem | verdict |
|---|---|---|---|
| 0 | Arxiv/1103.3808/MultipleErgodicAverages.lean | `Arxiv.«1103.3808».problem_11.parts.ii` | deep: Krause-Mirek-Tao pointwise polynomial ergodic theorem |
| 1 | Arxiv/1103.3808/MultipleErgodicAverages.lean | `Arxiv.«1103.3808».problem_11.variants.double_recurrence` | deep: Bourgain double recurrence |
| 2 | Arxiv/1906.10420/Domination.lean | `Arxiv.«1906.10420».cubic_counterexample` | infeasible: gamma>=16 needs 2^20-case enumeration or 893k-node certificate (arXiv 2609.10783); no native_decide |
| 3 | Arxiv/2001.02665/RingelConjecture.lean | `Arxiv.«2001.02665».kotzig_conjecture_large` | deep: Montgomery-Pokrovskiy-Sudakov |
| 4 | Arxiv/2001.02665/RingelConjecture.lean | `Arxiv.«2001.02665».ringel_conjecture_large` | deep: Montgomery-Pokrovskiy-Sudakov |
| 5 | Arxiv/2005.02797/ZeroPermanent.lean | `Arxiv.«2005.02797».vu_permanent.variants.exponential` | deep: Hunter-Kwan-Sauermann |
| 6 | Arxiv/2104.00502/BarkerSequence.lean | `Arxiv.«2104.00502».barker_conjecture.variants.even` | taken: OpenAI openai/math ComparatorChallenges/EvenBarker; upstream PR #9405 |
| 7 | Arxiv/2208.14736/ZariskiCancellation.lean | `Arxiv.«2208.14736».zariski_cancellation_problem.variants.explicit` | taken: OpenAI linked Lean proof (statement of that proof) |
| 8 | Arxiv/2211.15847/PeriodicTilingConjecture.lean | `Arxiv.«2211.15847».periodic_tiling_conjecture` | taken: OpenAI Lean proof (PeriodicTilingThree) |
| 9 | Arxiv/2211.15847/PeriodicTilingConjecture.lean | `Arxiv.«2211.15847».periodic_tiling_conjecture.variants.dim_le_two` | taken: OpenAI Lean proof includes d<=2 (minimality part) |
| 10 | Arxiv/2211.15847/PeriodicTilingConjecture.lean | `Arxiv.«2211.15847».periodic_tiling_conjecture.variants.dim_three` | taken: OpenAI Lean proof |
| 11 | Arxiv/2211.15847/PeriodicTilingConjecture.lean | `Arxiv.«2211.15847».periodic_tiling_conjecture.variants.euclidean_dim_three` | taken: OpenAI Lean proof |
| 12 | Arxiv/2211.15847/PeriodicTilingConjecture.lean | `Arxiv.«2211.15847».periodic_tiling_conjecture.variants.openai` | taken: statement of OpenAI's Lean proof |
| 13 | Arxiv/2604.22375/VisiblyPushdownGroups.lean | `Arxiv.«2604.22375».isRegular_preimage_of_isVPLOver_of_not_isSymmetric` | taken: Palomar entry by R. S. Waleed lists Arxiv2604_22375.isRegular_preimage_of_isVPLOver_of_not_isSymmetric (and Conjecture 1) |
| 14 | Arxiv/2605.02731/DeanCycles.lean | `Arxiv.«2605.02731».dean_conjecture.variants.six_le` | deep: Luo-Ma-Zhao 2026 |
| 15 | Arxiv/2608.12783/ArithmeticInvariants.lean | `Arxiv.«2608.12783».shi_conjecture` | deep: CFSG |
| 16 | Arxiv/math.0301027/FiniteGenerationOfCohomology.lean | `HopfAlgebraCohomology.cohomologyRing_finiteType_of_isCocomm` | deep: Friedlander-Suslin |
| 17 | Arxiv/math.0301027/FiniteGenerationOfCohomology.lean | `HopfAlgebraCohomology.cohomology_finite_of_isCocomm` | deep: Friedlander-Suslin |
| 18 | Arxiv/math.0608009/DixmierConjecture.lean | `Arxiv.«math.0608009».dixmier_conjecture.variants.poisson_implication` | deep: reduction mod p, Azumaya Weyl algebras |
| 19 | GreensOpenProblems/11.lean | `Green11.green_11_i` | deep: [AS25]+[Le23] density increment |
| 20 | GreensOpenProblems/11.lean | `Green11.green_11_i.variants.iterated_log` | deep: [PSS23] |
| 21 | GreensOpenProblems/11.lean | `Green11.green_11_ii.variants.tao_teravainen` | deep: [TT21] |
| 22 | GreensOpenProblems/13.lean | `Green13.green_13.variants.shi_dong` | taken: PALOMAR-2026-12-25-000063; upstream PR #12800 |
| 23 | GreensOpenProblems/14.lean | `Green14.W_3_14` | infeasible: exact van der Waerden value, SAT-scale upper bound |
| 24 | GreensOpenProblems/14.lean | `Green14.W_3_15` | infeasible: SAT-scale |
| 25 | GreensOpenProblems/14.lean | `Green14.W_3_16` | infeasible: SAT-scale |
| 26 | GreensOpenProblems/14.lean | `Green14.W_3_17` | infeasible: SAT-scale |
| 27 | GreensOpenProblems/14.lean | `Green14.W_3_18` | infeasible: SAT-scale |
| 28 | GreensOpenProblems/14.lean | `Green14.W_3_19` | infeasible: SAT-scale |
| 29 | GreensOpenProblems/14.lean | `Green14.W_3_20` | infeasible: FPGA SAT (Kouril) |
| 30 | GreensOpenProblems/20.lean | `Green20.green_20.variants.jaber_liu_lovett_ostuni_sawhney` | deep |
| 31 | GreensOpenProblems/20.lean | `Green20.green_20.variants.peluse` | deep |
| 32 | GreensOpenProblems/46.lean | `Green46.green_46.variants.lower` | deep: Ford-Green-Konyagin(-Maynard-Tao) long gaps |
| 33 | GreensOpenProblems/5.lean | `Green5.green_5.variants.kedlaya` | deep: CFSG |
| 34 | GreensOpenProblems/56.lean | `Green56.green_56.variants.s_two_char_two` | taken: PALOMAR-2026-12-24-000266; upstream PR #12799 |
| 35 | GreensOpenProblems/56.lean | `Green56.green_56.variants.s_two_odd_char` | deep: GGMT24 inverse theorem |
| 36 | GreensOpenProblems/78.lean | `Green78.green_78` | deep: Jing-Tran-Zhang 2023 |
| 37 | GreensOpenProblems/78.lean | `Green78.green_78.variants.jing_tran` | taken: upstream PR #12630 links a proof |
| 38 | GreensOpenProblems/8.lean | `Green8.green_8.variants.fox_tower` | infeasible: needs Fox's removal lemma (tower height O(log 1/eps)); Mathlib triangleRemovalBound has tower height poly(1/eps) |
| 39 | GreensOpenProblems/8.lean | `Green8.green_8.variants.qualitative` | FEASIBLE (~350-450 lines via Mathlib triangle_removal) BUT same mathematics already in Lean: ChironTheCentaur private lemma schur_removal (PALOMAR-2026-12-15-000015). See candidate 1 |
| 40 | GreensOpenProblems/80.lean | `Green80.green_80.variants.qualitative` | deep: Breuillard-Green-Tao |
| 41 | GreensOpenProblems/89.lean | `Green89.green_89.variants.exponential` | taken: upstream PR #12632 links a proof |
| 42 | GreensOpenProblems/89.lean | `Green89.green_89.variants.majority_lower_bound` | ours: lean436/Green89Majority.lean (2026-12-27) |
| 43 | GreensOpenProblems/90.lean | `Green90.green_90.variants.construction` | taken: truth-mines #875; upstream PR #12629 |
| 44 | GreensOpenProblems/90.lean | `Green90.green_90.variants.obstruction` | taken: truth-mines #875; upstream PR #12629 |
| 45 | GreensOpenProblems/91.lean | `Green91.green_91.variants.all_friendly` | deep: Minzer-Sah-Sawhney (conditional on numerics) |
| 46 | GreensOpenProblems/93.lean | `Green93.green_93.variants.bskk_small` | deep: Bary-Soroker-Koukoulopoulos-Kozma |
| 47 | GreensOpenProblems/94.lean | `Green94.green_94.variants.dyadic_affine_avoidance` | taken: statement of OpenAI's linked Lean proof (DyadicAvoidance); PR #7733 |
| 48 | GreensOpenProblems/97.lean | `Green97.green_97.variants.bowtell_keevash` | deep |
| 49 | GreensOpenProblems/97.lean | `Green97.green_97.variants.simkin` | deep |
| 50 | GreensOpenProblems/98.lean | `Green98.green_98.variants.birch` | deep: Birch's theorem |
| 51 | GreensOpenProblems/98.lean | `Green98.green_98.variants.cubic_ten` | deep: BBGW26 |
| 52 | GreensOpenProblems/98.lean | `Green98.green_98.variants.heath_brown` | deep: Heath-Brown 14 variables |
| 53 | GreensOpenProblems/98.lean | `Green98.green_98.variants.wooley` | deep |
| 54 | OpenQuantumProblems/13.lean | `OpenQuantumProblem13.mutuallyUnbiasedBases_dim6_bounds.variants.upper_five_orthonormalBasis` | taken: OpenAI MUBSix Lean proof; PR #7723 |
| 55 | OpenQuantumProblems/18.lean | `OpenQuantumProblem18.qubit_binegativity` | taken: grenadeComing/formal-conjectures-proofs QubitBinegativity.lean (+Palomar folder) |
| 56 | OpenQuantumProblems/34.lean | `OpenQuantumProblem34.oqp_34.variants.four_binary_settings` | taken: two Lean formalizations cited in the upstream module docstring |
| 57 | OpenQuantumProblems/34.lean | `OpenQuantumProblem34.oqp_34.variants.two_binary_settings` | deep: Tarski-Seidenberg (not in Mathlib) + Masanes |
| 58 | OpenQuantumProblems/35.lean | `OpenQuantumProblem35.ame_4_exists_of_odd` | taken: upstream issue #9943 / PR #9944 (REPORT7) |
| 59 | OpenQuantumProblems/38.lean | `OpenQuantumProblem38.ppt_squared_conjecture` | taken: PALOMAR-2026-12-25-000080; PR #12804 |
| 60 | OpenQuantumProblems/38.lean | `OpenQuantumProblem38.ppt_squared_conjecture.variants.dim_ten` | infeasible for us: OpenAI 10x10 Choi construction (heavy exact PSD checks); possibly covered by PALOMAR-2026-12-25-000080 |
| 61 | OpenQuantumProblems/38.lean | `OpenQuantumProblem38.ppt_squared_conjecture.variants.dim_three` | deep: Christandl-Mueller-Hermes-Wolf, Chen-Yang-Tang |
| 62 | OpenQuantumProblems/38.lean | `OpenQuantumProblem38.ppt_squared_conjecture.variants.dim_twenty_one` | infeasible for us: OpenAI construction |
| 63 | OpenQuantumProblems/45.lean | `OpenQuantumProblem45.catalytic_entropy` | deep: Wilming 2022 |
| 64 | OpenQuantumProblems/45.lean | `OpenQuantumProblem45.catalytic_entropy.variants.converse` | deep |
| 65 | OpenQuantumProblems/6.lean | `OpenQuantumProblem6.exists_non_monomial_nice_error_basis` | hard: must rule out every unitary conjugation to monomial form for an explicit nice error basis (KR03); likely >600 lines |
| 66 | OpenQuantumProblems/6.lean | `OpenQuantumProblem6.is_every_nice_error_basis_shift_and_multiply` | hard: as above |
| 67 | OptimizationConstants/10b.lean | `Constant10b.c10b_lower_bound` | infeasible: needs GFL26 explicit configuration with certified polydisk norm; also needs BddAbove (sSup of unbounded set is 0) |
| 68 | OptimizationConstants/10b.lean | `Constant10b.c10b_upper_bound` | taken: PALOMAR-2026-12-19-000141 (G. Du, constant 1.4048966); PR #12892 |
| 69 | OptimizationConstants/10b.lean | `Constant10b.grothendieck_set_bounded` | follows in a few lines from PALOMAR-2026-12-19-000141; own elementary proof possible (~400-600 lines) but out by the rules. See candidate 3 |
| 70 | OptimizationConstants/14.lean | `Constant14.c14_ge_4` | infeasible: sInf of empty set is 0, so needs an independent machine (Goedel + Con(ZFC) inside Lean) |
| 71 | OptimizationConstants/14.lean | `Constant14.c14_ge_5` | infeasible: as above |
| 72 | OptimizationConstants/14.lean | `Constant14.c14_le_7910` | infeasible: Yedidia-Aaronson machine |
| 73 | OptimizationConstants/14.lean | `Constant14.c14_lower_bound` | infeasible: as c14_ge_4 (+BB(5)) |
| 74 | OptimizationConstants/55a.lean | `Constant55a.c55a_le_3_569` | hard: Fialho-de Lima-Procacci refined entropy compression |
| 75 | OptimizationConstants/55a.lean | `Constant55a.c55a_le_4` | big: Esperet-Parreau entropy compression 4(Delta-1); no precedent found |
| 76 | OptimizationConstants/55a.lean | `Constant55a.c55a_lower_bound` | NOT trivial in Lean: sInf of empty set is 0, so needs a linear upper bound (LLL or entropy compression); no precedent found. See candidate 2 |
| 77 | OptimizationConstants/55a.lean | `Constant55a.c55a_upper_bound` | hard: KLS2026 (3.142) |
| 78 | OptimizationConstants/55a.lean | `Constant55a.c55a_upper_bound_first` | big: any chi'_a <= 16 Delta + o(Delta) bound; crude entropy compression gives 5 Delta; no precedent found. See candidate 2 |
| 79 | Other/BorodinKostochkaConjecture.lean | `BorodinKostochkaConjecture.borodin_kostochka_conjecture.variants.claw_free` | deep: Cranston-Rabern |
| 80 | Other/BorodinKostochkaConjecture.lean | `BorodinKostochkaConjecture.borodin_kostochka_conjecture.variants.large_degree` | deep |
| 81 | Other/BorodinKostochkaConjecture.lean | `BorodinKostochkaConjecture.borodin_kostochka_conjecture.variants.reed` | deep: Reed 1999 |
| 82 | Other/ChudnovskySeymourSullivan.lean | `ChudnovskySeymourSullivan.chudnovsky_seymour_sullivan.variants.le_gamma` | taken in substance: follows from PALOMAR-2026-12-24-000170 (beta <= 0.8616 gamma, CKLS15) |
| 83 | Other/EvenOddLatinSquares.lean | `EvenOddLatinSquares.alon_tarsi.variants.const_diag_prime` | taken (REPORT6: open-math-agents / lean-aportes files) |
| 84 | Other/EvenOddLatinSquares.lean | `EvenOddLatinSquares.alon_tarsi.variants.prime_add_one` | taken (REPORT6) |
| 85 | Other/EvenOddLatinSquares.lean | `EvenOddLatinSquares.alon_tarsi.variants.prime_sub_one` | taken (REPORT6) |
| 86 | Other/EvenOddLatinSquares.lean | `EvenOddLatinSquares.alon_tarsi.variants.small_orders` | infeasible: order-8 counts (5.5e19 squares) |
| 87 | Other/KahnPermanentConjecture.lean | `KahnPermanentConjecture.kahn_permanent_conjecture.variants.char_three` | taken (REPORT6: open-math-agents reductions) |
| 88 | Other/KahnPermanentConjecture.lean | `KahnPermanentConjecture.kahn_permanent_conjecture.variants.half` | taken (REPORT6: lean-aportes PermanentRank) |
| 89 | Other/KahnPermanentConjecture.lean | `KahnPermanentConjecture.kahn_permanent_conjecture.variants.three_quarters` | taken (REPORT6: lean-aportes PermanentRank) |
| 90 | Other/RuskeySavage.lean | `RuskeySavage.ruskey_savage.variants.five_directions` | infeasible: computer-assisted (FH26) |
| 91 | Other/RuskeySavage.lean | `RuskeySavage.ruskey_savage.variants.le_five` | infeasible: n=5 needs computer search; no native_decide |
| 92 | Other/RuskeySavage.lean | `RuskeySavage.ruskey_savage.variants.long_cycle` | hard: hypercube cycle constructions (FM25 Thm 6), likely >600 lines |
| 93 | Other/SandsSauerWoodrow.lean | `SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours_at_each_vertex` | ours (SSW3), not first (open-math-agents, gdyan2022) |
| 94 | Other/ThomassenLineGraphConjecture.lean | `ThomassenLineGraphConjecture.thomassen_line_graph_conjecture.variants.five_connected_minDegree_six` | deep: Kaiser-Vrana |
| 95 | Other/UniformForests.lean | `UniformForests.uniform_forests_negative_association.variants.card_le_eight` | infeasible: all graphs on <=8 vertices |
| 96 | Other/UniformForests.lean | `UniformForests.uniform_forests_negative_association.variants.complete` | deep (St11) |
| 97 | Other/UniformForests.lean | `UniformForests.uniform_forests_negative_association.variants.factor_two` | deep: Braenden-Huh Lorentzian polynomials |
| 98 | Other/WoodallConjecture.lean | `WoodallConjecture.woodall_conjecture.variants.lucchesi_younger` | hard: Lucchesi-Younger min-max theorem, far over 600 lines |
| 99 | Paper/AcyclicEdgeColoringConjecture.lean | `AcyclicEdgeColoringConjecture.acyclic_edge_coloring_conjecture.variants.maxDegree_le_three` | ours (AcyclicEdgeDeg3) |
| 100 | Paper/AuslanderReiten.lean | `AuslanderReiten.auslander_reiten.variants.explicit` | taken: OpenAI linked Lean proof; PR #7726 |
| 101 | Paper/BollobasEldridgeCatlinConjecture.lean | `BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n` | deep: Csaba-Shokoufandeh-Szemeredi (regularity) |
| 102 | Paper/ConjugacyClassSizes.lean | `ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable` | hard: Zhang 1994 / Knoerr-Lempken-Thielcke 1995, long group theory |
| 103 | Paper/DavenportConstantRankThree.lean | `DavenportConstantRankThree.davenport_constant_rank_three.variants.prime_power` | taken (REPORT4/5) |
| 104 | Paper/DavenportConstantRankThree.lean | `DavenportConstantRankThree.davenport_constant_rank_three.variants.rank_two` | taken (REPORT5); PR #12637 |
| 105 | Paper/DeGiorgi.lean | `DeGiorgi.DeGiorgi_four` | deep |
| 106 | Paper/EnomotoOtaConjecture.lean | `EnomotoOtaConjecture.enomoto_ota_conjecture.variants.k_eq_one` | taken: grenadeComing/formal-conjectures-proofs EnomotoOtaKEqOne.lean |
| 107 | Paper/EnomotoOtaConjecture.lean | `EnomotoOtaConjecture.enomoto_ota_conjecture.variants.large_n` | deep: CHMS14 |
| 108 | Paper/HotSpots.lean | `HotSpots.hot_spots_conjecture.variants.convex_high_dim` | deep: de Dios Pont 2024 (formalization looked honest) |
| 109 | Paper/HotSpots.lean | `HotSpots.hot_spots_conjecture.variants.triangle` | deep: Judge-Mondal |
| 110 | Paper/IndependentSpanningTrees.lean | `IndependentSpanningTrees.independent_spanning_trees.variants.le_four` | hard: k=4 is Curran-Lee-Yu |
| 111 | Paper/KaplanskyUInvariant.lean | `KaplanskyUInvariant.u_invariant_values.variants.karpenko` | deep |
| 112 | Paper/KaplanskyUInvariant.lean | `KaplanskyUInvariant.u_invariant_values.variants.nine` | deep: Izhboldin |
| 113 | Paper/KaplanskyUInvariant.lean | `KaplanskyUInvariant.u_invariant_values.variants.two_pow_add_one` | deep: Vishik |
| 114 | Paper/KoldobskyDiscreteSlicing.lean | `KoldobskyDiscreteSlicing.koldobsky_discrete_slicing_freyer_henk` | taken: PR #12640 (MelQiao) + KiwiLean R193 (stronger) |
| 115 | Paper/KoldobskyDiscreteSlicing.lean | `KoldobskyDiscreteSlicing.koldobsky_discrete_slicing_lower_bound` | taken: PR #12640 (MelQiao/lean-proofs KoldobskyLower.lean) + KiwiLean R193DiscreteSlicingLower; would have been ~200 lines |
| 116 | Paper/LatinSquare.lean | `LatinSquare.oddOrderLeq9LatinSquareTransversal` | infeasible: enumeration of orders 7 and 9 |
| 117 | Paper/NLSCritical.lean | `NLSCritical.NLS_apriori` | deep |
| 118 | Paper/PartitionParity.lean | `PartitionParity.bellaiche_nicolas.odd_explicit` | deep |
| 119 | Paper/PartitionParity.lean | `PartitionParity.ono_swaminathan.odd_bound` | deep |
| 120 | Paper/PartitionParity.lean | `PartitionParity.ono_swaminathan.quadratic` | deep |
| 121 | Paper/PosaSeymourConjecture.lean | `PosaSeymourConjecture.posa_seymour_conjecture.variants.large_n` | deep: Komlos-Sarkozy-Szemeredi |
| 122 | Paper/PosaSeymourConjecture.lean | `PosaSeymourConjecture.posa_seymour_conjecture.variants.posa_large` | deep: Chau-DeBiasio-Kierstead |
| 123 | Paper/RiemannHypothesisEquivalents.lean | `RiemannHypothesis.beurling_nyman_criterion_rhs` | equivalent to RH; the 'research solved' tag on the _rhs statement looks like an upstream mislabel |
| 124 | Paper/RiemannHypothesisEquivalents.lean | `RiemannHypothesis.lagarias_criterion_rhs` | equivalent to RH (mislabelled solved upstream) |
| 125 | Paper/RiemannHypothesisEquivalents.lean | `RiemannHypothesis.li_criterion_rhs` | equivalent to RH; lambda_n is a legitimate summable tsum, no loophole (mislabelled) |
| 126 | Paper/RiemannHypothesisEquivalents.lean | `RiemannHypothesis.robin_criterion_rhs` | equivalent to RH (mislabelled solved upstream) |
| 127 | Paper/RiemannHypothesisEquivalents.lean | `RiemannHypothesis.weil_positivity_criterion_rhs` | taken: QuantQJ/weil-gaussian-lean unconditional proof, PR #10730 (points to a loophole in the upstream definitions) |
| 128 | Paper/SampleCompression.lean | `SampleCompression.sample_compression_conjecture.variants.exponential` | hard: Moran-Yehudayoff (VC eps-approximations + minimax) |
| 129 | Paper/ShelahSpencerZeroOneLaw.lean | `ShelahSpencerZeroOneLaw.zeroOne_rational` | deep |
| 130 | WrittenOnTheWallII/GraphConjecture104.lean | `WrittenOnTheWallII.GraphConjecture104.conjecture104` | taken: lean-aportes WOWII/Conj104; PR #11489 |
| 131 | WrittenOnTheWallII/GraphConjecture105.lean | `WrittenOnTheWallII.GraphConjecture105.conjecture105` | taken: lean-aportes; PR #11489 |
| 132 | WrittenOnTheWallII/GraphConjecture107.lean | `WrittenOnTheWallII.GraphConjecture107.conjecture107` | taken: lean-aportes; ysf PR #11208 |
| 133 | WrittenOnTheWallII/GraphConjecture110.lean | `WrittenOnTheWallII.GraphConjecture110.conjecture110` | taken: lean-aportes; PR #11489 |
| 134 | WrittenOnTheWallII/GraphConjecture202.lean | `WrittenOnTheWallII.GraphConjecture202.conjecture202` | taken: lean-aportes |
| 135 | WrittenOnTheWallII/GraphConjecture21.lean | `WrittenOnTheWallII.GraphConjecture21.conjecture21` | taken: lean-aportes; PR #12441 |
| 136 | WrittenOnTheWallII/GraphConjecture326.lean | `WrittenOnTheWallII.GraphConjecture326.conjecture326` | ours (WOWII326); lean-aportes earlier |
| 137 | WrittenOnTheWallII/GraphConjecture431a.lean | `WrittenOnTheWallII.GraphConjecture431a.conjecture431a` | taken: PALOMAR-2026-12-15-000025 (both readings) |
| 138 | WrittenOnTheWallII/GraphConjecture431a.lean | `WrittenOnTheWallII.GraphConjecture431a.conjecture431a.variants.min_value` | taken: PALOMAR-2026-12-15-000025 |
| 139 | WrittenOnTheWallII/GraphConjecture447b.lean | `WrittenOnTheWallII.GraphConjecture447b.conjecture447b` | taken: lean-aportes; PR #11489 |
| 140 | WrittenOnTheWallII/GraphConjecture95.lean | `WrittenOnTheWallII.GraphConjecture95.conjecture95` | taken: lean-aportes; PR #11489 |
