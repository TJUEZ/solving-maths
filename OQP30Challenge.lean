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
# Open Quantum Problem 30, single-copy cases: Landau and Streater (1993)

Birkhoff's theorem says that every doubly stochastic matrix is a convex combination of permutation
matrices. Its quantum analogue asks whether every *doubly stochastic* channel on $M_d(\mathbb{C})$
(a completely positive, trace-preserving and unital linear map) is *mixed-unitary*, that is, a
finite convex combination $\sum_j p_j \operatorname{Ad}_{U_j}$ of unitary conjugations
$\operatorname{Ad}_U(X) = U X U^\dagger$.

Landau and Streater (1993) proved that the answer is yes for $d = 2$ and no for $d = 3$. This file
states both results:

* `OpenQuantumProblem30.oqp_30.variants.qubit_exact`: every doubly stochastic channel on
  $M_2(\mathbb{C})$ is mixed-unitary;
* `OpenQuantumProblem30.oqp_30.variants.exact_fails_dim_three`: some doubly stochastic channel on
  $M_3(\mathbb{C})$ is not mixed-unitary.

`OQP30Solution.lean` proves both.

The definitions and the two statements are copied verbatim from google-deepmind/formal-conjectures,
file `FormalConjectures/OpenQuantumProblems/30.lean` at commit
374e25f372e307c1ba4b994f8cceec6167619b39, where the proofs are `sorry`. Only the attributes are
dropped. Conventions, as there:

* `Channel I` is any $\mathbb{C}$-linear map $M_I(\mathbb{C}) \to M_I(\mathbb{C})$.
* Complete positivity is Choi's criterion: the Choi matrix, whose $(i, j)$ block is
  $\Phi(E_{ij})$, is positive semidefinite.
* Mixed-unitary means equal, as a linear map, to $\sum_j p_j \operatorname{Ad}_{U_j}$ for finitely
  many weights $p_j \ge 0$ with $\sum_j p_j = 1$ and unitary matrices $U_j$.

The asymptotic question of Open Quantum Problem 30 itself (Haagerup and Musat 2011) is not treated.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace OpenQuantumProblem30

noncomputable section

variable {I : Type*}

/- ### Quantum channels and doubly stochastic maps -/

/-- A linear map on the matrix algebra $M_I(\mathbb{C})$. -/
abbrev Channel (I : Type*) := Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ

/-- The Choi matrix of a linear map $\Phi : M_I(\mathbb{C}) \to M_I(\mathbb{C})$, whose
$(i, j)$-block is $\Phi(E_{ij})$. -/
def choiMatrix [DecidableEq I] (Φ : Channel I) : Matrix (I × I) (I × I) ℂ :=
  fun i j ↦ Φ (Matrix.single i.1 j.1 1) i.2 j.2

/-- Complete positivity of a linear map on $M_I(\mathbb{C})$, via Choi's criterion that its Choi
matrix is positive semidefinite. -/
def IsCompletelyPositive [DecidableEq I] (Φ : Channel I) : Prop :=
  (choiMatrix Φ).PosSemidef

/-- A linear map on $M_I(\mathbb{C})$ is trace-preserving if
$\operatorname{tr}(T(X)) = \operatorname{tr}(X)$ for all $X \in M_I(\mathbb{C})$. -/
def IsTracePreserving [Fintype I] (T : Channel I) : Prop :=
  ∀ X, (T X).trace = X.trace

/-- A linear map on $M_I(\mathbb{C})$ is unital if $T(I) = I$. -/
def IsUnital [DecidableEq I] (T : Channel I) : Prop :=
  T 1 = 1

/-- A doubly stochastic (unital, completely positive, trace-preserving) quantum channel on
$M_I(\mathbb{C})$. -/
def IsDoublyStochastic [Fintype I] [DecidableEq I] (T : Channel I) : Prop :=
  IsCompletelyPositive T ∧ IsTracePreserving T ∧ IsUnital T

/- ### Unitary and mixed-unitary channels -/

/-- The unitary conjugation map $\operatorname{Ad}_U(X) = U X U^\dagger$. -/
def unitaryChannel [Fintype I] (U : Matrix I I ℂ) : Channel I where
  toFun X := U * X * Uᴴ
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- A channel on $M_I(\mathbb{C})$ is mixed-unitary (a Birkhoff channel) if it is a finite convex
combination $\sum_j p_j \operatorname{Ad}_{U_j}$ of unitarily implemented channels. -/
def IsMixedUnitary [Fintype I] [DecidableEq I] (T : Channel I) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (U : Fin m → Matrix I I ℂ),
    (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
    (∀ j, U j ∈ Matrix.unitaryGroup I ℂ) ∧
    T = ∑ j, (p j : ℂ) • unitaryChannel (U j)

/--
Landau and Streater (1993) proved that in dimension $d = 2$, every doubly stochastic qubit channel
is already a convex combination of unitary channels.
-/
theorem oqp_30.variants.qubit_exact (T : Channel (Fin 2)) (hT : IsDoublyStochastic T) :
    IsMixedUnitary T := by
  sorry

/--
Landau and Streater (1993) showed that the direct (single-copy) quantum Birkhoff theorem fails in
dimension $d = 3$: there exists a doubly stochastic channel on $M_3(\mathbb{C})$ that is not
mixed-unitary.
-/
theorem oqp_30.variants.exact_fails_dim_three :
    ∃ T : Channel (Fin 3), IsDoublyStochastic T ∧ ¬ IsMixedUnitary T := by
  sorry

end

end OpenQuantumProblem30
