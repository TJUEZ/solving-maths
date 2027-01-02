/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 TJUEZ.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Open Quantum Problem 9: the reduction criterion implies the majorization criterion

Let $\rho$ be a density matrix on $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$, that is, a
positive semidefinite complex matrix of trace $1$, with reduced states
$\rho_A = \mathrm{tr}_B \rho$ and $\rho_B = \mathrm{tr}_A \rho$.

* $\rho$ satisfies the *reduction criterion* if $\rho_A \otimes I_B - \rho \succeq 0$ and
  $I_A \otimes \rho_B - \rho \succeq 0$. Every state that cannot be distilled satisfies it
  [HH99].
* $\rho$ satisfies the *majorization criterion* if $\lambda(\rho) \prec \lambda(\rho_A)$ and
  $\lambda(\rho) \prec \lambda(\rho_B)$. Here $\lambda(\cdot)$ is the vector of eigenvalues,
  and the shorter vectors $\lambda(\rho_A)$ and $\lambda(\rho_B)$ are padded with zeros to
  length $d_A d_B$. Nielsen and Kempe [NK01] proved that every separable state satisfies it.

Open Quantum Problem 9 [OQP9] asks whether the reduction criterion implies the majorization
criterion. Hiroshima [Hi03] proved that it does. Hence the global spectrum of every state that
cannot be distilled (separable or bound entangled) is majorized by both of its local spectra.
This file states Hiroshima's theorem. `OQP9Solution.lean` proves it.

Conventions, all as in formal-conjectures:

* The dimensions satisfy $d_A, d_B \ge 1$ (`NeZero`). Matrices on
  $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ are indexed by `Fin dA × Fin dB`, and
  `Matrix.kroneckerMap (· * ·) X Y` is the tensor product $X \otimes Y$. Positive
  semidefiniteness is Mathlib's `Matrix.PosSemidef`.
* `Majorization.Majorized p q` ($p \prec q$) means $p = D q$ for some doubly stochastic
  matrix $D$. By the Hardy–Littlewood–Pólya theorem this is equivalent to the usual
  definition by partial sums of the entries in decreasing order. It does not depend on the
  order in which the entries are listed, so the statement can use Mathlib's
  `Matrix.IsHermitian.eigenvalues` in the order Mathlib gives them.
* `padLeft` places $\lambda(\rho_A)$ at the indices `(j, 0)` and zeros elsewhere. `padRight`
  places $\lambda(\rho_B)$ at the indices `(0, j)`.
* `SatisfiesMajorizationCriterion` takes a proof `hρ : ρ.IsHermitian` as an argument, because
  Mathlib defines eigenvalues for Hermitian matrices. The theorem holds for every such proof
  (any two proofs of a proposition are equal).
* The theorems `isHermitian_partialTraceB` and `isHermitian_partialTraceA` say that the
  reduced states are Hermitian. They belong to the statement because
  `SatisfiesMajorizationCriterion` uses them to take the eigenvalues of $\rho_A$ and $\rho_B$.
  They are copied with their proofs. The only `sorry` is the proof of
  `reduction_criterion_implies_majorization`.

The definitions, these two theorems and the statement are copied verbatim, docstrings included,
from google-deepmind/formal-conjectures, commit 374e25f372e307c1ba4b994f8cceec6167619b39. Only
the `@[category]` and `@[AMS]` attributes are dropped, and declarations of those files that the
statement does not use are left out. The sources are:

* `Majorization.Majorized`: `FormalConjecturesForMathlib/Analysis/Convex/Majorization.lean`;
* `Matrix.IsDensityMatrix`: `FormalConjecturesForMathlib/Analysis/Matrix/DensityMatrix.lean`;
* the declarations in the namespace `OpenQuantumProblem9`:
  `FormalConjectures/OpenQuantumProblems/9.lean`.

Each of the three parts below keeps the `@[expose] public section` and the `open` commands of
its source file.

## References

* [Hi03] T. Hiroshima, *Majorization criterion for distillability of a bipartite quantum
  state*, Phys. Rev. Lett. 91, 057902 (2003), arXiv:quant-ph/0303057.
* [OQP9] Open Quantum Problems (IQOQI Vienna), Problem 9, *Reduction criterion implies
  majorization?*, https://oqp.iqoqi.oeaw.ac.at/reduction-criterion-implies-majorization
* [HH99] M. Horodecki and P. Horodecki, *Reduction criterion of separability and limits for a
  class of distillation protocols*, Phys. Rev. A 59, 4206 (1999), arXiv:quant-ph/9708015.
* [NK01] M. A. Nielsen and J. Kempe, *Separable states are more disordered globally than
  locally*, Phys. Rev. Lett. 86, 5184 (2001), arXiv:quant-ph/0011117.
-/

/- From `FormalConjecturesForMathlib/Analysis/Convex/Majorization.lean`. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Majorization

/-- Majorization of finite real vectors via the Hardy–Littlewood–Pólya characterization:
`p ≺ q` iff `p = D *ᵥ q` for some doubly stochastic matrix `D`. -/
def Majorized {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) : Prop :=
  ∃ D ∈ doublyStochastic ℝ ι, D *ᵥ q = p

end Majorization

end

/- From `FormalConjecturesForMathlib/Analysis/Matrix/DensityMatrix.lean`. -/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

end Matrix

end

/- From `FormalConjectures/OpenQuantumProblems/9.lean`. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace OpenQuantumProblem9

open Matrix (IsDensityMatrix)
open Majorization (Majorized)

/-- Partial trace over the second subsystem $B$: $(\mathrm{tr}_B \rho)_{i,j} = \sum_k \rho_{(i,k),(j,k)}$. -/
def partialTraceB {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Matrix (Fin dA) (Fin dA) ℂ :=
  fun i j => ∑ k : Fin dB, ρ (i, k) (j, k)

/-- Partial trace over the first subsystem $A$: $(\mathrm{tr}_A \rho)_{i,j} = \sum_k \rho_{(k,i),(k,j)}$. -/
def partialTraceA {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Matrix (Fin dB) (Fin dB) ℂ :=
  fun i j => ∑ k : Fin dA, ρ (k, i) (k, j)

/-- The partial trace over $B$ preserves Hermiticity. -/
theorem isHermitian_partialTraceB {dA dB : ℕ}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.IsHermitian) :
    (partialTraceB ρ).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by
    simp only [partialTraceB, star_sum]
    exact Finset.sum_congr rfl fun k _ => hρ.apply (i, k) (j, k)

/-- The partial trace over $A$ preserves Hermiticity. -/
theorem isHermitian_partialTraceA {dA dB : ℕ}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.IsHermitian) :
    (partialTraceA ρ).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by
    simp only [partialTraceA, star_sum]
    exact Finset.sum_congr rfl fun k _ => hρ.apply (k, i) (k, j)

/-- A bipartite state $\rho_{AB}$ satisfies the **reduction criterion** if both
$\rho_A \otimes I_B - \rho_{AB} \succeq 0$ and $I_A \otimes \rho_B - \rho_{AB} \succeq 0$. -/
def SatisfiesReductionCriterion {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Prop :=
  (Matrix.kroneckerMap (· * ·) (partialTraceB ρ) (1 : Matrix (Fin dB) (Fin dB) ℂ) - ρ).PosSemidef ∧
  (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin dA) (Fin dA) ℂ) (partialTraceA ρ) - ρ).PosSemidef

/-- Embed a vector indexed by `Fin dA` into `Fin dA × Fin dB` by zero-padding outside `p.2 = 0`. -/
def padLeft {dA dB : ℕ} [NeZero dB] (v : Fin dA → ℝ) : Fin dA × Fin dB → ℝ :=
  fun p => if p.2 = 0 then v p.1 else 0

/-- Embed a vector indexed by `Fin dB` into `Fin dA × Fin dB` by zero-padding outside `p.1 = 0`. -/
def padRight {dA dB : ℕ} [NeZero dA] (v : Fin dB → ℝ) : Fin dA × Fin dB → ℝ :=
  fun p => if p.1 = 0 then v p.2 else 0

/-- A Hermitian bipartite matrix $\rho_{AB}$ satisfies the **majorization criterion** if its
eigenvalue vector is majorized by the zero-padded eigenvalue vectors of both reduced states
$\rho_A = \mathrm{tr}_B(\rho_{AB})$ and $\rho_B = \mathrm{tr}_A(\rho_{AB})$. -/
noncomputable def SatisfiesMajorizationCriterion {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hρ : ρ.IsHermitian) : Prop :=
  Majorized hρ.eigenvalues (padLeft (isHermitian_partialTraceB hρ).eigenvalues) ∧
  Majorized hρ.eigenvalues (padRight (isHermitian_partialTraceA hρ).eigenvalues)

/--
**Open Quantum Problem 9 (Hiroshima [Hi03]).**
Does every finite-dimensional bipartite density matrix $\rho_{AB}$ that satisfies the reduction
criterion $\rho_A \otimes I_B - \rho_{AB} \succeq 0$ and $I_A \otimes \rho_B - \rho_{AB} \succeq 0$
also satisfy the majorization criterion $\lambda(\rho_{AB}) \prec \lambda(\rho_A)$ and
$\lambda(\rho_{AB}) \prec \lambda(\rho_B)$? Yes; proved by Hiroshima [Hi03].
-/
theorem reduction_criterion_implies_majorization :
    ∀ {dA dB : ℕ} [NeZero dA] [NeZero dB]
      (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      IsDensityMatrix ρ → SatisfiesReductionCriterion ρ →
      ∀ (hρ : ρ.IsHermitian), SatisfiesMajorizationCriterion ρ hρ := by
  sorry

end OpenQuantumProblem9
