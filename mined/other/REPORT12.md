# Report 12 (2027-01-01)

## State at the start

- origin/main = 2cca3d2 (`git pull --ff-only` worked this time).
- `monitor/monitor.py`: 7 changes, all of the form "Lean link added, status unchanged" (Erdős 98, 212, 373, 439, 654, 657, 1081);
  122 solved-without-Lean Erdős problems, all already touched by others; 0 candidates.
- Palomar: our Erdős 644 submission `6ausxvs0x9eg` is still `awaiting-review`, review not started. Registry revision 4680,
  4677 results (nothing registered since 2026-12-25).
- Our upstream threads (#13304, #13336, PR #13034, #12725): no replies.
- Upstream formal-conjectures: 36 commits after 384a0d0e, all merged 2026-12-31 16:54-16:56 UTC, up to c793c995
  (two more, 7290469c and dbc1e9c8, a few seconds later).

## Category choice

Kimberling (a): no new idea since the runs of 12-26 and 12-31, so the task rule says (b) or (c). (b): nothing new (see REPORT11).
(c): the statements added upstream on 12-31 were triaged first.

| New or changed `research solved` statement with `sorry` | Verdict |
|---|---|
| `Erdos380.erdos_380` (Tao 2026, bad intervals) | taken: the upstream docstring links plby/lean-proofs `Erdos380.lean` |
| `Kourovka.«13.44»`, `«19.26»`, `«21.80»` | taken: Lean proofs by Nilradical (alunik/kourovka-lean) are linked |
| `Kourovka.«12.88»` (Trofimov: periodic and non-periodic group with the same Cayley graph?) | the answer "no" follows from G. Willis, PAMS 145 (2017), Prop. 2.7. Its proof needs tidy subgroups, the scale function and contraction groups of totally disconnected locally compact groups (Baumgartner-Willis, Caprace-Reid-Willis); not formalizable in one run, and we found no elementary argument. No Lean proof found |
| Euler 2D global regularity (3 statements), `fermat_catalan.variants.darmon_granville` | deep (Wolibner/Hölder; Faltings), out of reach |
| `Erdos242.erdos_242.variants.mordell` (older statement, docstring changed) | taken: Adeel-19U/erdos-straus-lean has a patch for it |
| **`OpenQuantumProblem9.reduction_criterion_implies_majorization`** (Hiroshima 2003; added in PR #11874 by raidwaleed) | **proved here** |

## Open Quantum Problem 9: the reduction criterion implies the majorization criterion

Statement (upstream): for a bipartite density matrix ρ on ℂ^dA ⊗ ℂ^dB, if ρ_A ⊗ I − ρ ⪰ 0 and I ⊗ ρ_B − ρ ⪰ 0, then the eigenvalue
vector of ρ is majorized by the zero-padded eigenvalue vectors of ρ_A and of ρ_B. Majorization is defined upstream through doubly
stochastic matrices (`Majorization.Majorized p q := ∃ D ∈ doublyStochastic ℝ ι, D *ᵥ q = p`).

File: [lean436/OQP9Hiroshima.lean](../../lean436/OQP9Hiroshima.lean) (471 lines). Proof:

1. Write ρ = Σ λ_i ψ_i ψ_iᴴ, ρ_A = Σ μ_j a_j a_jᴴ, and c_i(j,k) = |⟨a_j ⊗ e_k, ψ_i⟩|². Put D_ij = λ_i Σ_k c_i(j,k) / μ_j for μ_j > 0.
   This is the matrix S of Hiroshima's Eq. (20).
2. Column sums are 1 because μ_j = (ρ_A)_jj = Σ_k ρ_(j,k),(j,k) = Σ_i λ_i Σ_k c_i(j,k).
3. Row sums are at most 1 (`key`): test ρ_A ⊗ I ⪰ ρ on w = (ρ_A ⊗ I)⁺ψ_i. With t = ⟨ψ_i, w⟩ one gets
   t = ⟨w, (ρ_A ⊗ I)w⟩ ≥ ⟨w, ρw⟩ ≥ λ_i t², so λ_i t ≤ 1. (Hiroshima uses Douglas' lemma and matrix square roots here.)
4. D μ = λ, because λ_i c_i(j,k) = 0 whenever μ_j = 0.
5. `core`/`aux_ds` complete D to a square doubly stochastic matrix: the columns of the padded zeros and of the j with μ_j = 0
   get the row deficits r_i / m, and Σ r_i = m. So, unlike the paper, there is no reduction to an invertible ρ_A (Hiroshima's
   Lemma 2) and no sorting of eigenvalues.
6. The ρ_B half is the same, with L = I ⊗ W instead of W ⊗ I (`sideB`).

Who wrote what: Part 1 (`key`, `aux_ds`, `core`, pure finite sums) was written by a sub-agent from the outline above, Parts 2-3
(spectral theorem, unitary conjugation, partial traces, the two sides) by the coordinator, who also checked the whole file.

### Checks

- 186 (Lean 4.36.0, Mathlib fc4f59e577fe, the same Mathlib as upstream c793c995): exit 0, no warnings, no `sorry`/`native_decide`/axioms;
  `#print axioms OQP9.main` gives `[propext, Classical.choice, Quot.sound]`;
  `example : type_of% @OpenQuantumProblem9.reduction_criterion_implies_majorization := @OQP9.main` checks the statement.
- The statement file is newer than the 186 snapshot and needs two new `FormalConjecturesForMathlib` files, so on 186 it was compiled
  in a private overlay (`work/ovq9`, see [lean436/check_ovq9.sh](../../lean436/check_ovq9.sh)): the two library files verbatim under
  module paths `OvQ9.*`, and `9.lean` verbatim plus two import lines.
- Independent check: GitHub Actions workflow [verify-oqp9.yml](../../.github/workflows/verify-oqp9.yml) compiles the proof against the
  unmodified upstream files at c793c995. Run [53041372432](https://github.com/TJUEZ/solving-maths/actions/runs/53041372432)
  (2026-12-31 21:30 UTC, commit 7638cc4): success, `'OQP9.main' depends on axioms: [propext, Classical.choice, Quot.sound]`.

### Prior work (checked 2027-01-01, about 05:00-06:30 UTC)

No earlier Lean proof found ("未发现先例", not "first"):
- upstream: only the formalization PR #11874 and the request issue #3415 mention the problem; no PR adds a proof or a `formal_proof` link;
- GitHub code search: `reduction_criterion_implies_majorization`, `OpenQuantumProblem9`, `SatisfiesReductionCriterion`,
  "reduction criterion" + "majorization" (Lean), "Hiroshima" (Lean), "Nielsen Kempe" (Lean): only the upstream file;
- Palomar: nothing for these names or words (the registry has added nothing since 2026-12-25);
- open-math-agents: no file under the theorem name; quantum Lean libraries LionSR/QICLean (majorization, reduction criterion
  via separability, but not Hiroshima's theorem), quantum-atlas-ai/qatlib, raidwaleed/atlas-lean (only OQP 35): not there;
- web search: only the problem page, the paper and issue #3415.

### Needs the owner's decision

Whether to submit this proof to Palomar and open a "pending registration" issue upstream (as for Erdős 644). Palomar has
registered nothing since 2026-12-25 and our 644 submission is still waiting, so there is no hurry. Nothing was submitted or posted.
