# Open Quantum Problem 30, single-copy cases: Landau and Streater (1993)

This is a Lean 4 proof of two theorems of Landau and Streater (1993) about doubly stochastic quantum channels.

Birkhoff's theorem says that every doubly stochastic matrix is a convex combination of permutation matrices. In
the quantum version, a *doubly stochastic channel* on d × d complex matrices is a completely positive,
trace-preserving and unital linear map, and the role of the permutations is played by the unitary conjugations
X ↦ U X U†. A channel is *mixed-unitary* if it is a convex combination of unitary conjugations.

**Theorem (d = 2).** Every doubly stochastic channel on 2 × 2 complex matrices is mixed-unitary.

**Theorem (d = 3).** Some doubly stochastic channel on 3 × 3 complex matrices is not mixed-unitary.

In Lean these are `OpenQuantumProblem30.oqp_30.variants.qubit_exact` and
`OpenQuantumProblem30.oqp_30.variants.exact_fails_dim_three`, stated exactly as in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/374e25f372e307c1ba4b994f8cceec6167619b39/FormalConjectures/OpenQuantumProblems/30.lean).
There a channel is any ℂ-linear map on matrices, complete positivity means that the Choi matrix is positive
semidefinite, and mixed-unitary means equality, as linear maps, with a finite convex combination of unitary
conjugations. [Open Quantum Problem 30](https://oqp.iqoqi.oeaw.ac.at/asymptotic-version-of-birkhoffs-theorem)
itself asks an asymptotic question, answered negatively by Haagerup and Musat (2011); it is not treated here.

## Files

- `OQP30Challenge.lean`: the eight definitions and the two statements, with `sorry`. Its module documentation
  explains the conventions.
- `OQP30Solution.lean`: the same definitions and statements, with the proofs. Its module documentation outlines
  both proofs.
- `comparator-oqp30.json`: Comparator compares the two theorems in the two files, allowing only the axioms
  `propext`, `Quot.sound` and `Classical.choice`.

The project uses Lean v4.36.0 and Mathlib v4.36.0. `lake exe cache get && lake build` builds both files.

## The proofs

- **d = 3.** The example is the Werner–Holevo channel Φ(X) = (tr X · 1 − Xᵀ)/2. Its Choi matrix is (1 − F)/2,
  where F swaps the two tensor factors, so it is positive semidefinite. The linear functional
  L(Ψ) = Σ_{i,a} (Ψ(E_ii)_{aa} + Ψ(E_ia)_{ai}) vanishes on Φ, while Re L(Ad_U) = ½ Σ_{i,a} |U_ai + U_ia|². So if
  Φ were a convex combination of conjugations by unitaries U_j, some U_j would be antisymmetric. But a 3 × 3
  antisymmetric matrix has determinant 0, so it is not unitary.
- **d = 2.** Let J be the Choi matrix of T. In the magic (quaternion) basis Q₀, …, Q₃ = 1, iσ_x, iσ_y, iσ_z, the
  matrix G = M† J M is real, because both partial traces of J are the identity, and positive semidefinite. The
  real spectral theorem gives G = R diag(λ) Rᵀ with R orthogonal and λ ≥ 0, and then T = Σ_s (λ_s/4) Ad_{U_s}
  with U_s = Σ_k R_{ks} Q_k, which is unitary because R is orthogonal.

## Sources and earlier work

- **The theorems.** L. J. Landau and R. F. Streater, *On Birkhoff's theorem for doubly stochastic completely
  positive maps of matrix algebras*, Linear Algebra Appl. 193 (1993), 107–127, doi:10.1016/0024-3795(93)90274-R.
  We did not read this paper. The proofs here were written without it, and we do not know whether they follow it.
- **Statements and definitions.** These are copied verbatim from formal-conjectures (Apache-2.0, link above).
  Only the attributes are dropped. There the two theorems are stated with `sorry`.
- **The channel for d = 3** is named after R. F. Werner and A. S. Holevo, *Counterexample to an additivity
  conjecture for output purity of quantum channels*, arXiv:quant-ph/0203003.
- **Other Lean work.** [LeanPool/lean-pool](https://github.com/LeanPool/lean-pool/blob/037410200b103f0cba9f4f5388c6d128d7317f07/LeanPool/AxQM/Postulates/API/RandomUnitaryChannel.lean)
  defines random-unitary channels in another framework and says that the two Landau–Streater claims are not
  proved there.

**Novelty.** We searched on 1 January 2027 and found no earlier Lean proof of either statement. The search
covered:
- the Palomar registry;
- GitHub code search;
- pull requests and issues of formal-conjectures;
- open-math-agents;
- several quantum-information Lean libraries.

## How this was made

The proofs were written by AI agents (Claude, Anthropic, in Claude Code). A coordinating agent wrote the d = 3
proof. For d = 2 it wrote an outline and checked it numerically, and a sub-agent turned the outline into Lean.
The coordinator then:
- read and recompiled the d = 2 proof;
- checked the axioms;
- compared the definitions and statements with formal-conjectures by printing both with `pp.all`.

The maintainer (TJUEZ) decided to submit the proofs. The maintainer is not a mathematician and did not write or
review the Lean code. No human mathematician has reviewed the proofs, so their correctness rests on the Lean
kernel.

## Licence

Apache License 2.0 (see `LICENSE`). The copied parts keep their attribution: the copyright line of The Formal
Conjectures Authors appears in the source headers.
