# Report 13 (2027-01-01, second run of the day)

## State at the start

- origin/main = 2c52a9a (`git pull --ff-only` worked). That commit (from another session of the owner) links the Palomar entry
  PALOMAR-2027-01-01-000009 and upstream PR #13342 for the Ballantine–Beck–Merca proof, so Palomar is registering again.
- `monitor/monitor.py`: no changes; 122 solved-without-Lean Erdős problems, all touched by others; 0 candidates.
- Palomar: our Erdős 644 submission `6ausxvs0x9eg` is still `awaiting-review` (review not started). Registry revision 4782.
- Upstream formal-conjectures: 21 commits after dbc1e9c8 (the last one seen in REPORT12), all merged 2026-12-31 16:56:55–16:58:08 UTC,
  up to 374e25f3, which is still the head of `main`.

## Category choice

Kimberling (a): still no new idea after the runs of 12-26 and 12-31, so by the task rule this run does (b)/(c). The statements added
upstream in the 21 new commits were triaged first, as in REPORT12.

| `research solved` statement with `sorry` (new or changed in the 21 commits) | Verdict |
|---|---|
| `WrittenOnTheWallII...conjecture389a.variants.floor` (refutation) | taken: Palomar link PALOMAR-2026-12-15-000020 in the docstring |
| `Hilbert17thProblemHomogenousPoly_degree_two` (category `textbook`) | taken: a pinned Lean proof (AItoBit) is linked in the docstring |
| `Erdos257.erdos_257.variants.finite_prime_weighted_support`, `arbitrary_weight_mixed_support` (and the older `tsum_top`, `summable_reciprocal_support`) | taken: Palomar PALOMAR-2026-09-25-000009 / wcook04 links |
| `Erdos263` perturbation variants (`harmonic_floor_all_real`, `log2_perturbation_all_real`, ...) | taken: Palomar / GitHub links |
| `Erdos263.erdos_263.variants.doubly_exponential_all_but_countable` (Koizumi 2025, older statement) | taken: open-math-agents `proofs/Erdos263.erdos_263.variants.doubly_exponential_all_but_countable.lean`. (We found a short proof idea before seeing this: the tail sums determine the sequence once `b_n - 1/r_n` is within 1/2 of 1, so each rational sum has countably many representing sequences. Not pursued.) |
| `Erdos712.erdos_712.variants.graph_case`, `graph_case_div_sq` (Turán, older statements) | taken: open-math-agents proofs |
| `Erdos437.erdos_437` | taken: plby link; `erdos_437.variants.tao` is deep analytic number theory |
| `Erdos81.erdos_81` (chordal clique partitions) | the linked Lean proof is conditional on external inputs (Vizing, Häggkvist–Janssen); a full proof is far too large for one run |
| `Arxiv.«1701.08900».second_moment`, `second_moment_one_extra_worker` (Pittel / Atashbar, random stable matchings) | deep probability, out of reach |
| `Arxiv.«2310.04164».cilleruelo_lcm_quadratic` (Cilleruelo's theorem) | deep analytic number theory, out of reach |
| `Arxiv.«2602.02349».minimum_surface_box_unique.variants.ge_three` | taken: Palomar PALOMAR-2026-12-25-000241 |
| `OpenQuantumProblem30.oqp_30`, `oqp_30.variants.dim_ge_three` (Haagerup–Musat 2011) | deep (factorizable maps, von Neumann algebras), out of reach |
| **`OpenQuantumProblem30.oqp_30.variants.exact_fails_dim_three`** (Landau–Streater 1993) | **proved here** |
| **`SoltesProblem.soltes_problem.variants.dense`** (Knor–Majstorović–Škrekovski 2018) | **proved here** (by a sub-agent from our outline, checked by us) |
| **`OpenQuantumProblem30.oqp_30.variants.qubit_exact`** (Landau–Streater 1993) | **proved here** (by a sub-agent from our outline, checked by us) |

## Open Quantum Problem 30, d = 3: a doubly stochastic channel that is not mixed-unitary

File: [lean436/OQP30Dim3.lean](../../lean436/OQP30Dim3.lean) (236 lines). The example is the Werner–Holevo channel
Φ(X) = (tr X · 1 − Xᵀ)/2 on M₃(ℂ).

1. Trace-preserving and unital: tr Φ(X) = (3 tr X − tr X)/2, Φ(1) = (3·1 − 1)/2.
2. Completely positive (upstream: Choi matrix PSD). The Choi matrix is (1 − F)/2 with F the swap of the two factors, so
   (Choi · x)(p) = (x(p) − x(Fp))/2 and, reindexing by the involution F, x* Choi x = ¼ Σ_p |x(p) − x(Fp)|² ≥ 0.
3. Not mixed-unitary. Let L(Ψ) = Σ_{i,a} (Ψ(E_ii)_{aa} + Ψ(E_ia)_{ai}) (the trace of the Choi matrix against 1 + F; L is ℂ-linear).
   Then L(Φ) = 3 − 3 = 0, while Re L(Ad_U) = ½ Σ_{i,a} |U_ai + U_ia|² ≥ 0. If Φ = Σ_j p_j Ad_{U_j}, some p_j > 0, so U_j + U_jᵀ = 0.
   A 3 × 3 antisymmetric matrix has det U = det Uᵀ = det(−U) = −det U = 0, so U_j is not unitary. Contradiction.
   This is the usual reason the example works (the Choi matrix lives on the antisymmetric subspace, so every Kraus operator is
   antisymmetric, hence singular in odd dimension), written with an explicit linear functional; no extreme-point theory is used.

## Open Quantum Problem 30, d = 2: every doubly stochastic qubit channel is mixed-unitary

File: [lean436/OQP30Qubit.lean](../../lean436/OQP30Qubit.lean) (277 lines). Magic-basis proof (outline by the coordinator, checked
numerically first; Lean by a sub-agent in about an hour; read and recompiled by the coordinator):
1. J = Choi(T) is PSD; trace preservation and unitality say both partial traces of J are the identity.
2. Q₀..Q₃ = 1, iσ_x, iσ_y, iσ_z (as 2 × 2 matrices [[0,i],[i,0]], [[0,1],[−1,0]], [[i,0],[0,−i]]); M has columns vec(Q_k), and M Mᴴ = 2·1.
   For real r, (Σ r_k Q_k)(Σ r_k Q_k)ᴴ = (Σ r_k²)·1, so a real unit vector r gives a unitary Σ r_k Q_k.
3. G = Mᴴ J M is real (`G_im`, a 16-entry computation using the Hermitian relations and the six partial-trace equations) and PSD,
   and M G Mᴴ = 4 J, tr G = 2 tr J = 4.
4. The real spectral theorem gives Re G = R diag(λ) Rᵀ, λ ≥ 0, Σ λ = 4; so J = Σ_s (λ_s/4) vec(U_s) vec(U_s)ᴴ with
   U_s = Σ_k R_ks Q_k unitary, and T = Σ_s (λ_s/4) Ad_{U_s} because a linear map is determined by its Choi matrix.
Step 3 is the standard fact that a two-qubit operator whose marginals are both multiples of the identity is real in the magic basis.
We did not compare the argument with Landau and Streater's paper.

## Šoltés's problem: dense graphs have no Šoltés vertex

File: [lean436/SoltesDense.lean](../../lean436/SoltesDense.lean) (114 lines). If n ≤ 2δ (n vertices, minimum degree δ):
1. two distinct non-adjacent vertices have ≥ 2 common neighbours (|N(x) ∪ N(y)| ≤ n − 2), so after deleting v they still have one,
   and every distance between the other vertices is unchanged (0, 1 or 2 in both graphs);
2. the unordered pairs of G − v embed into those of G with the same distances, and the pair {v, u} is missing and has positive
   distance, so W(G − v) < W(G).

Written by a sub-agent from this outline in about 25 minutes; the coordinator read it line by line and recompiled it.
Šoltés's problem itself (is C₁₁ the only Šoltés graph?) is still open.

## Checks

- 186 (Lean 4.36.0): the two upstream statement files (verbatim, from upstream 374e25f3) were compiled into the overlay `work/ov`
  (`FormalConjectures/Paper/SoltesProblem`, `FormalConjectures/OpenQuantumProblems/30`); then `check_overlay.sh SoltesDense OQP30Dim3 OQP30Qubit`:
  all three exit 0 (5 s, 8 s, 12 s), no errors, no warnings, `#print axioms` gives `[propext, Classical.choice, Quot.sound]`, and
  `example : type_of% @<upstream theorem> := @<our theorem>` checks each statement. No `sorry`, `native_decide`, `axiom`, `set_option`.
- Independent check: GitHub Actions workflow [verify-0101.yml](../../.github/workflows/verify-0101.yml) compiles the proofs against the
  unmodified upstream files at 374e25f3. Run [53113784325](https://github.com/TJUEZ/solving-maths/actions/runs/53113784325) (commit ca81831):
  success for SoltesDense and OQP30Dim3; run [53115044257](https://github.com/TJUEZ/solving-maths/actions/runs/53115044257)
  (commit 5a384d8, 2027-01-01 08:46 UTC): success for all three, each `depends on axioms: [propext, Classical.choice, Quot.sound]`.

## Prior work (checked 2027-01-01, twice: before starting and just before publishing)

No earlier Lean proof found ("未发现先例", not "first"):
- upstream: only the formalization PRs (#12899 Šoltés, #12724 OQP 30) and request issues (#12898, #3447); no proof PR, no `formal_proof` link;
- GitHub code search: `exact_fails_dim_three`, `OpenQuantumProblem30`, `oqp_30`, `qubit_exact`, `IsMixedUnitary`, `IsSoltesVertex`,
  `soltes_problem`, "Soltes" (Lean), "Werner-Holevo" (Lean), "mixed unitary" (Lean): nothing relevant besides the upstream files.
  BhavJain07/open-problems-results has Šoltés files (C₁₁ certificates, distance lemmas) but not the dense variant;
  google-deepmind/formal-papers-2020 (arXiv 2012.10959) has mixed-unitary channels but no non-mixed-unitary example;
  LeanPool/lean-pool `RandomUnitaryChannel.lean` states explicitly that neither Landau–Streater claim is proved there;
  LionSR/QICLean and leanprover-community/physlib (Pauli channels, qubit normal forms): not there;
- open-math-agents `proofs/` and `reductions/` (directory listings) and oneski/left-to-solve-dossiers: no files for these statements;
- Palomar: nothing for `SoltesProblem`, `soltes`, `OpenQuantumProblem30`, `oqp_30`, `exact_fails_dim_three`, "quantum Birkhoff".

## Needs the owner's decision

Whether to submit these to Palomar and open "pending registration" issues upstream. Nothing was submitted or posted.
