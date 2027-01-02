# Open Quantum Problem 9: the reduction criterion implies the majorization criterion

This is a Lean 4 proof of a theorem of T. Hiroshima (2003), which answers Problem 9 of the Open Quantum Problems list.

Let ρ be a density matrix (a positive semidefinite complex matrix of trace 1) on ℂ^dA ⊗ ℂ^dB, with reduced states
ρ_A = tr_B ρ and ρ_B = tr_A ρ.

- ρ satisfies the *reduction criterion* if ρ_A ⊗ I − ρ ⪰ 0 and I ⊗ ρ_B − ρ ⪰ 0. M. and P. Horodecki showed that every
  state violating it can be distilled. So every state that cannot be distilled satisfies it.
- ρ satisfies the *majorization criterion* if λ(ρ) ≺ λ(ρ_A) and λ(ρ) ≺ λ(ρ_B). Here λ(·) is the vector of eigenvalues,
  and the shorter vectors λ(ρ_A) and λ(ρ_B) are padded with zeros. Nielsen and Kempe proved that every separable state
  satisfies it.

[Open Quantum Problem 9](https://oqp.iqoqi.oeaw.ac.at/reduction-criterion-implies-majorization) asks whether the
reduction criterion implies the majorization criterion.

**Theorem (Hiroshima 2003).** Every density matrix that satisfies the reduction criterion satisfies the majorization
criterion.

Hence the global spectrum of every state that cannot be distilled (separable or bound entangled) is majorized by both of
its local spectra. This consequence is not formalized here.

In Lean the theorem is `OpenQuantumProblem9.reduction_criterion_implies_majorization`, stated exactly as in
google-deepmind/formal-conjectures:

```lean
theorem reduction_criterion_implies_majorization :
    ∀ {dA dB : ℕ} [NeZero dA] [NeZero dB]
      (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      IsDensityMatrix ρ → SatisfiesReductionCriterion ρ →
      ∀ (hρ : ρ.IsHermitian), SatisfiesMajorizationCriterion ρ hρ
```

There, majorization p ≺ q means p = D q for some doubly stochastic matrix D. By the Hardy–Littlewood–Pólya theorem this
is equivalent to the definition by partial sums of the sorted entries, and it does not depend on the order in which the
eigenvalues are listed. The dimensions are at least 1, and the padded vectors carry λ(ρ_A) at the indices (j, 0) and
λ(ρ_B) at the indices (0, j).

## Files

- `OQP9Challenge.lean`: the definitions and the statement, with `sorry`. Its module documentation explains the
  conventions. It also contains two proved theorems of formal-conjectures, `isHermitian_partialTraceB` and
  `isHermitian_partialTraceA`, because the definition of the majorization criterion uses them.
- `OQP9Solution.lean`: the same definitions and statement, with the proof. Its module documentation outlines the proof.
- `comparator-oqp9.json`: Comparator compares the theorem
  `OpenQuantumProblem9.reduction_criterion_implies_majorization` in the two files, allowing only the axioms `propext`,
  `Quot.sound` and `Classical.choice`.

The project uses Lean v4.36.0 and Mathlib v4.36.0. To build both files:

```
lake exe cache get
lake build
```

## Sources and earlier work

- **The theorem.** T. Hiroshima, *Majorization criterion for distillability of a bipartite quantum state*, Phys. Rev.
  Lett. 91, 057902 (2003), [arXiv:quant-ph/0303057](https://arxiv.org/abs/quant-ph/0303057). Theorem 1 there is the
  half λ(ρ) ≺ λ(ρ_A). The half for ρ_B follows by exchanging the subsystems, and Theorem 2 there states both.
- **The problem.** Open Quantum Problems (IQOQI Vienna), Problem 9,
  [*Reduction criterion implies majorization?*](https://oqp.iqoqi.oeaw.ac.at/reduction-criterion-implies-majorization).
  The page records Hiroshima's paper as the solution.
- **The two criteria.** M. Horodecki and P. Horodecki, *Reduction criterion of separability and limits for a class of
  distillation protocols*, Phys. Rev. A 59, 4206 (1999), [arXiv:quant-ph/9708015](https://arxiv.org/abs/quant-ph/9708015).
  M. A. Nielsen and J. Kempe, *Separable states are more disordered globally than locally*, Phys. Rev. Lett. 86, 5184
  (2001), [arXiv:quant-ph/0011117](https://arxiv.org/abs/quant-ph/0011117).
- **Statement and definitions.** These are copied verbatim from google-deepmind/formal-conjectures at commit
  [374e25f3](https://github.com/google-deepmind/formal-conjectures/tree/374e25f372e307c1ba4b994f8cceec6167619b39)
  (Apache-2.0):
  - `FormalConjectures/OpenQuantumProblems/9.lean`, where the theorem is stated with `sorry`;
  - `Majorization.Majorized` from `FormalConjecturesForMathlib/Analysis/Convex/Majorization.lean`;
  - `Matrix.IsDensityMatrix` from `FormalConjecturesForMathlib/Analysis/Matrix/DensityMatrix.lean`.

  Only the `@[category]` and `@[AMS]` attributes are dropped, and declarations that the statement does not use are left
  out.
- **The proof.** The Lean proof uses the matrix S of Hiroshima's Eq. (20), with a row for every eigenvalue of ρ, but it
  does not follow the paper step by step. Write ρ = Σ λ_i ψ_i ψ_i^* and ρ_A = Σ μ_j a_j a_j^*, and
  S_ij = λ_i Σ_k |⟨a_j ⊗ e_k, ψ_i⟩|² / μ_j for μ_j > 0.
  1. The column sums of S are 1, because μ_j is the j-th diagonal entry of ρ_A in its eigenbasis.
  2. The row sums are at most 1. Apply ρ_A ⊗ I ⪰ ρ to the test vector w = (ρ_A ⊗ I)⁺ψ_i, where ⁺ is the pseudo-inverse.
     With t = ⟨ψ_i, w⟩ this gives t = ⟨w, (ρ_A ⊗ I) w⟩ ≥ ⟨w, ρ w⟩ ≥ λ_i t², so the row sum λ_i t is at most 1. The
     paper uses Douglas' theorem and matrix square roots here (its Lemma 1).
  3. S μ = λ. The columns for the padded zeros and for the μ_j = 0 receive the row deficits in equal parts, which
     completes S to a doubly stochastic matrix D with D μ = λ. The paper instead first reduces to invertible ρ_A (its
     Lemma 2), proves weak majorization for the d_A largest eigenvalues of ρ, and concludes with their order and the
     trace.

  The half for ρ_B is the same argument with the two factors exchanged. The proof uses only that ρ is positive
  semidefinite, not that its trace is 1.
- **Other Lean work.** [LionSR/QICLean](https://github.com/LionSR/QICLean/tree/6b586d4f67e091752984b6167cd1fb2753dd56f5)
  formalizes the reduction criterion for states of Schmidt number at most n and majorization of Hermitian matrices.
  We found no statement of Hiroshima's theorem there.

**Novelty.** The theorem is Hiroshima's. We searched on 1 and 2 January 2027 for an earlier Lean proof of it and found
none. The search covered:
- the Palomar registry;
- GitHub code search for the Lean names of the statement and for the words of the problem;
- issues and pull requests of formal-conjectures;
- open-math-agents;
- the Lean quantum-information libraries LionSR/QICLean, quantum-atlas-ai/qatlib and raidwaleed/atlas-lean;
- a web search.

We do not know whether the simpler argument for the row sums appears elsewhere in the literature.

## How this was made

The proof was found and written by AI agents (Claude, Anthropic, in Claude Code). A coordinating agent:
- screened the statements added to formal-conjectures on 31 December 2026 and chose this one;
- wrote a proof outline and gave the finite-sum part (`key`, `aux_ds`, `core`) to a sub-agent, which wrote it from the
  outline;
- wrote the matrix part itself (spectral theorem, unitary conjugation, partial traces).

The coordinator compiled the proof against the formal-conjectures statement on a build server and in GitHub Actions, and
checked the axioms. Another sub-agent assembled this package, recompiled it, and compared the definitions and the
statement with formal-conjectures by printing both with `pp.all`. The maintainer (TJUEZ) started these agent runs and
did not write Lean code. The maintainer is not a mathematician and did not review the mathematics. No human
mathematician has reviewed the proof, so its correctness rests on the Lean kernel.

## Licence

Apache License 2.0 (see `LICENSE`). The copied parts keep their attribution: the copyright line of The Formal
Conjectures Authors appears in the source headers.
