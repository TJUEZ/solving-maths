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

Attribution and changes (Apache License 2.0, section 4):
* The definitions `Channel`, `choiMatrix`, `IsCompletelyPositive`, `IsTracePreserving`,
  `IsUnital`, `IsDoublyStochastic`, `unitaryChannel`, `IsMixedUnitary` and the two statements are
  copied from google-deepmind/formal-conjectures, file
  `FormalConjectures/OpenQuantumProblems/30.lean`, commit
  374e25f372e307c1ba4b994f8cceec6167619b39 (Copyright The Formal Conjectures Authors). Only the
  attributes are dropped.
* Everything in the namespaces `OQP30Dim3` and `OQP30Qubit` is new (TJUEZ/solving-maths,
  2027-01-01).
-/
module

public import Mathlib

/-!
# Open Quantum Problem 30, single-copy cases: proofs

Proofs of the two statements of `OQP30Challenge.lean` (Landau and Streater 1993).

## Dimension 3 (`OQP30Dim3`): a doubly stochastic channel that is not mixed-unitary

The example is the Werner–Holevo channel `Φ(X) = (tr X • 1 - Xᵀ) / 2` on `M₃(ℂ)`.

* Its Choi matrix is `(1 - F) / 2`, where `F` swaps the two tensor factors, so
  `x* Choi x = ¼ ∑_{i,a} |x(i,a) - x(a,i)|² ≥ 0`.
* The linear functional `L(Ψ) = ∑_{i,a} (Ψ(E_ii)_{aa} + Ψ(E_ia)_{ai})` (the trace of the Choi
  matrix against `1 + F`) vanishes on `Φ`, while `Re L(Ad_U) = ½ ∑_{i,a} |U_ai + U_ia|²`.
  If `Φ = ∑ p_j Ad_{U_j}`, some `p_j > 0`, so `U_j + U_jᵀ = 0`. A `3 × 3` antisymmetric matrix
  has determinant `0` (`det U = det Uᵀ = det (-U) = -det U`), so `U_j` is not unitary.

## Dimension 2 (`OQP30Qubit`): every doubly stochastic qubit channel is mixed-unitary

Let `J = choiMatrix T`. It is positive semidefinite, and trace preservation and unitality say that
both partial traces of `J` are the identity.

* `Q k` are the quaternion units `1, [[0,i],[i,0]], [[0,1],[-1,0]], [[i,0],[0,-i]]`, and `M` is
  the `4 × 4` matrix whose column `k` is `vec (Q k)` (`vec U (i,a) = U a i`), so `M Mᴴ = 2 • 1`.
* `G = Mᴴ J M` is positive semidefinite and all its entries are real (`G_im`, a direct computation
  that uses the partial traces). Hence `Gr = re G` is real symmetric positive semidefinite, and
  `M G Mᴴ = 4 • J`.
* By the real spectral theorem, `Gr = R diag(λ) Rᵀ` with `R` orthogonal, `λ ≥ 0` and `∑ λ = 4`.
* So `J = ∑ₛ (λₛ/4) vₛ vₛᴴ` with `vₛ = vec Uₛ`, where `Uₛ = ∑ₖ R k s • Q k` is unitary because
  `(∑ rₖ Qₖ)(∑ rₖ Qₖ)ᴴ = (∑ rₖ²) • 1` for real `r`. A linear map is determined by its Choi
  matrix, and the Choi matrix of `Ad_U` is `vec U (vec U)ᴴ`, so `T = ∑ₛ (λₛ/4) • Ad_{Uₛ}`.

This is the standard fact that a two-qubit operator whose two marginals are multiples of the
identity is real in the magic basis. We did not compare the argument with the 1993 paper.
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

end

end OpenQuantumProblem30

open Matrix
open scoped ComplexOrder

namespace OQP30Dim3

open OpenQuantumProblem30

/-- The Werner–Holevo channel `X ↦ (tr X • 1 - Xᵀ) / 2` on `M₃(ℂ)`. -/
noncomputable def wh : Channel (Fin 3) where
  toFun X := (1 / 2 : ℂ) • (X.trace • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Xᵀ)
  map_add' X Y := by
    simp only [trace_add, add_smul, transpose_add]
    rw [← smul_add]
    congr 1
    abel
  map_smul' c X := by
    simp only [trace_smul, smul_eq_mul, transpose_smul, RingHom.id_apply, mul_smul]
    rw [smul_comm c (1 / 2 : ℂ), ← smul_sub]

lemma wh_apply (X : Matrix (Fin 3) (Fin 3) ℂ) :
    wh X = (1 / 2 : ℂ) • (X.trace • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Xᵀ) := rfl

lemma trace_single' (i j : Fin 3) : trace (single i j (1 : ℂ)) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact trace_single_eq_same i (1 : ℂ)
  · exact trace_single_eq_of_ne i j (1 : ℂ) h

lemma wh_single_apply (i j a b : Fin 3) :
    wh (single i j 1) a b =
      (1 / 2 : ℂ) * ((if i = j ∧ a = b then 1 else 0) - (if j = a ∧ b = i then 1 else 0)) := by
  rw [wh_apply, trace_single']
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp

/-- The swap of the two tensor factors. -/
def sw : Fin 3 × Fin 3 ≃ Fin 3 × Fin 3 := Equiv.prodComm _ _

lemma choi_wh_apply (p q : Fin 3 × Fin 3) :
    choiMatrix wh p q = (1 / 2 : ℂ) * ((if p = q then 1 else 0) - (if q = sw p then 1 else 0)) := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  simp only [choiMatrix, wh_single_apply, sw, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Prod.mk.injEq]

lemma choi_wh_mulVec (x : Fin 3 × Fin 3 → ℂ) (p : Fin 3 × Fin 3) :
    (choiMatrix wh *ᵥ x) p = (1 / 2 : ℂ) * (x p - x (sw p)) := by
  simp only [mulVec, dotProduct, choi_wh_apply, mul_assoc, ← Finset.mul_sum, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

lemma choi_wh_isHermitian : (choiMatrix wh).IsHermitian := by
  ext p q
  rw [conjTranspose_apply, choi_wh_apply, choi_wh_apply]
  have h1 : (q = p) ↔ (p = q) := eq_comm
  have h2 : (p = sw q) ↔ (q = sw p) := by
    constructor <;> intro h <;> subst h <;> simp [sw]
  simp only [h1, h2]
  split_ifs <;> simp

lemma choi_wh_posSemidef : (choiMatrix wh).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨choi_wh_isHermitian, fun x => ?_⟩
  -- `S = ∑ conj(x p) (x p - x (sw p))` satisfies `2 S = ∑ |x p - x (sw p)|²`.
  have hS : ∑ p, star (x p) * (x p - x (sw p)) =
      ∑ p, star (x (sw p)) * (x (sw p) - x (sw (sw p))) :=
    (Equiv.sum_comp sw (fun p => star (x p) * (x p - x (sw p)))).symm
  have hsw : ∀ p, sw (sw p) = p := fun p => by simp [sw]
  simp only [hsw] at hS
  have key : star x ⬝ᵥ (choiMatrix wh *ᵥ x) =
      (1 / 4 : ℂ) * ∑ p, star (x p - x (sw p)) * (x p - x (sw p)) := by
    have e : ∑ p, star (x p - x (sw p)) * (x p - x (sw p)) =
        2 * ∑ p, star (x p) * (x p - x (sw p)) := by
      have : ∑ p, star (x p - x (sw p)) * (x p - x (sw p)) =
          ∑ p, star (x p) * (x p - x (sw p)) + ∑ p, star (x (sw p)) * (x (sw p) - x p) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [star_sub]
        ring
      rw [this, ← hS]
      ring
    rw [e]
    simp only [dotProduct, Pi.star_apply, choi_wh_mulVec]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [key]
  have h14 : (0 : ℂ) ≤ 1 / 4 := by
    have : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by push_cast; ring
    rw [← this]
    exact Complex.zero_le_real.2 (by norm_num)
  exact mul_nonneg h14 (Finset.sum_nonneg fun p _ => star_mul_self_nonneg _)

lemma wh_isDoublyStochastic : IsDoublyStochastic wh := by
  refine ⟨choi_wh_posSemidef, fun X => ?_, ?_⟩
  · rw [wh_apply, trace_smul, trace_sub, trace_smul, trace_one, trace_transpose]
    simp only [Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  · show wh 1 = 1
    rw [wh_apply, trace_one, transpose_one]
    ext a b
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
      Fintype.card_fin]
    split_ifs <;> norm_num

/-- The functional `Ψ ↦ ∑_{i,a} (Ψ(E_ii)_{aa} + Ψ(E_ia)_{ai})`, i.e. the trace of the Choi matrix
against `1 + F`. -/
noncomputable def L : Channel (Fin 3) →ₗ[ℂ] ℂ where
  toFun Ψ := ∑ i, ∑ a, (Ψ (single i i 1) a a + Ψ (single i a 1) a i)
  map_add' Ψ Θ := by
    simp only [LinearMap.add_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  map_smul' c Ψ := by
    simp only [LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_add]

lemma L_wh : L wh = 0 := by
  show ∑ i, ∑ a, (wh (single i i 1) a a + wh (single i a 1) a i) = 0
  simp only [wh_single_apply]
  simp [Fin.sum_univ_three]

lemma ad_single_apply (U : Matrix (Fin 3) (Fin 3) ℂ) (i j a b : Fin 3) :
    unitaryChannel U (single i j 1) a b = U a i * star (U b j) := by
  rw [show unitaryChannel U (single i j 1) = U * single i j 1 * Uᴴ from rfl]
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
    Finset.sum_ite_eq]

lemma re_L_ad (U : Matrix (Fin 3) (Fin 3) ℂ) :
    (L (unitaryChannel U)).re = (1 / 2) * ∑ i, ∑ a, Complex.normSq (U a i + U i a) := by
  have h1 : L (unitaryChannel U) =
      ∑ i, ∑ a, (U a i * star (U a i) + U a i * star (U i a)) := by
    show ∑ i, ∑ a, (unitaryChannel U (single i i 1) a a + unitaryChannel U (single i a 1) a i) = _
    simp only [ad_single_apply]
  have hswap : ∑ i, ∑ a, Complex.normSq (U i a) = ∑ i, ∑ a, Complex.normSq (U a i) :=
    Finset.sum_comm
  have hterm : ∀ i a, (U a i * star (U a i) + U a i * star (U i a)).re =
      Complex.normSq (U a i) + (U a i * (starRingEnd ℂ) (U i a)).re := by
    intro i a
    simp only [Complex.add_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hnorm : ∀ i a, Complex.normSq (U a i + U i a) = Complex.normSq (U a i) +
      Complex.normSq (U i a) + 2 * (U a i * (starRingEnd ℂ) (U i a)).re :=
    fun i a => Complex.normSq_add _ _
  have hR : ∑ i, ∑ a, Complex.normSq (U a i + U i a) =
      ∑ i, ∑ a, Complex.normSq (U a i) + ∑ i, ∑ a, Complex.normSq (U i a) +
        2 * ∑ i, ∑ a, (U a i * (starRingEnd ℂ) (U i a)).re := by
    simp only [hnorm, Finset.sum_add_distrib, Finset.mul_sum]
  have hL : (L (unitaryChannel U)).re = ∑ i, ∑ a, Complex.normSq (U a i) +
      ∑ i, ∑ a, (U a i * (starRingEnd ℂ) (U i a)).re := by
    rw [h1, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => hterm i a
  rw [hL, hR, hswap]
  ring

lemma antisymm_of_normSq (U : Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∑ i, ∑ a, Complex.normSq (U a i + U i a) = 0) : Uᵀ = -U := by
  have h0 : ∀ i a, Complex.normSq (U a i + U i a) = 0 := by
    intro i a
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun a _ => Complex.normSq_nonneg (U a i + U i a))).1 h i
      (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Complex.normSq_nonneg _)).1 hi a
      (Finset.mem_univ _)
  ext a i
  have := Complex.normSq_eq_zero.1 (h0 i a)
  simp only [transpose_apply, Matrix.neg_apply]
  linear_combination this

lemma det_eq_zero_of_antisymm (U : Matrix (Fin 3) (Fin 3) ℂ) (h : Uᵀ = -U) : U.det = 0 := by
  have h1 : U.det = -U.det := by
    calc U.det = Uᵀ.det := (det_transpose U).symm
      _ = (-U).det := by rw [h]
      _ = -U.det := by rw [det_neg, Fintype.card_fin]; ring
  linear_combination h1 / 2

lemma not_isMixedUnitary_wh : ¬ IsMixedUnitary wh := by
  rintro ⟨m, p, U, hp, hsum, hU, hT⟩
  have hL : L wh = ∑ j, (p j : ℂ) * L (unitaryChannel (U j)) := by
    rw [hT, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [L_wh] at hL
  have hre := congrArg Complex.re hL
  simp only [Complex.zero_re, Complex.re_sum, Complex.re_ofReal_mul, re_L_ad] at hre
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ p j * ((1 / 2) * ∑ i, ∑ a,
      Complex.normSq (U j a i + U j i a)) := fun j _ =>
    mul_nonneg (hp j) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _))
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hre.symm
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, 0 < p j := by
    by_contra hcon
    simp only [Finset.mem_univ, true_and, not_exists, not_lt] at hcon
    have : ∑ j, p j ≤ 0 := Finset.sum_nonpos fun j _ => hcon j
    linarith
  have hsj := hzero j (Finset.mem_univ _)
  have hs : ∑ i, ∑ a, Complex.normSq (U j a i + U j i a) = 0 := by
    rcases mul_eq_zero.1 hsj with h | h
    · exact absurd h hj.ne'
    · rcases mul_eq_zero.1 h with h' | h'
      · norm_num at h'
      · exact h'
  have hdet := det_eq_zero_of_antisymm (U j) (antisymm_of_normSq (U j) hs)
  have hu := (mem_unitaryGroup_iff'.1 (hU j))
  have := congrArg det hu
  rw [det_mul, det_one, hdet, mul_zero] at this
  exact zero_ne_one this

theorem main : ∃ T : Channel (Fin 3), IsDoublyStochastic T ∧ ¬ IsMixedUnitary T :=
  ⟨wh, wh_isDoublyStochastic, not_isMixedUnitary_wh⟩

end OQP30Dim3

open Matrix
open scoped ComplexOrder

namespace OQP30Qubit

open OpenQuantumProblem30

/- ### Choi matrices -/

theorem choi_expand {I : Type*} [Fintype I] [DecidableEq I] (T : Channel I)
    (X : Matrix I I ℂ) (a b : I) :
    T X a b = ∑ i, ∑ j, X i j * choiMatrix T (i, a) (j, b) := by
  have hdecomp : X = ∑ i : I, ∑ j : I, X i j • Matrix.single i j (1 : ℂ) := by
    simpa [Matrix.smul_single] using matrix_eq_sum_single X
  conv_lhs => rw [hdecomp]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

theorem choi_inj {I : Type*} [Fintype I] [DecidableEq I] {T S : Channel I}
    (h : choiMatrix T = choiMatrix S) : T = S := by
  refine LinearMap.ext fun X => Matrix.ext fun a b => ?_
  rw [choi_expand T, choi_expand S, h]

theorem choi_sum {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ} (c : Fin m → ℂ)
    (Φ : Fin m → Channel I) :
    choiMatrix (∑ s, c s • Φ s) = ∑ s, c s • choiMatrix (Φ s) := by
  ext p q
  simp [choiMatrix, LinearMap.sum_apply, Matrix.sum_apply]

theorem choi_unitary {I : Type*} [Fintype I] [DecidableEq I] (U : Matrix I I ℂ) (i a j b : I) :
    choiMatrix (unitaryChannel U) (i, a) (j, b) = U a i * star (U b j) := by
  simp [choiMatrix, unitaryChannel, Matrix.mul_apply, Matrix.single_apply, ite_and]

/- ### The magic basis -/

/-- The quaternion units as `2 × 2` complex matrices. -/
def Q : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 1], !![0, Complex.I; Complex.I, 0], !![0, 1; -1, 0],
    !![Complex.I, 0; 0, -Complex.I]]

/-- Magic basis matrix: column `k` is `vec (Q k)`, with `vec U (i, a) = U a i`. -/
def M : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ := fun p k => Q k p.2 p.1

theorem M_mul_conjTranspose :
    M * Mᴴ = (2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [M, Q, Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf

/-- A real combination of quaternion units is a multiple of a unitary. -/
theorem quat_mul_star (r : Fin 4 → ℝ) :
    (∑ k, (r k : ℂ) • Q k) * star (∑ k, (r k : ℂ) • Q k) =
      ((∑ k, r k ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [Q, Fin.sum_univ_four, Matrix.mul_apply, sq] <;> ring

/-- The matrix `Mᴴ J M` (entries `m_kᴴ J m_l`). -/
def G (J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ := Mᴴ * J * M

theorem M_G_M (J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : M * G J * Mᴴ = (4 : ℂ) • J := by
  rw [G, show M * (Mᴴ * J * M) * Mᴴ = (M * Mᴴ) * J * (M * Mᴴ) by simp only [Matrix.mul_assoc],
    M_mul_conjTranspose]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  norm_num

theorem trace_G (J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (htr : J.trace = 2) :
    (G J).trace = 4 := by
  rw [G, Matrix.trace_mul_cycle, M_mul_conjTranspose, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, htr, smul_eq_mul]
  norm_num

/-- Key computation: if `J` is Hermitian and both partial traces are the identity, then
`Mᴴ J M` is a real matrix. -/
theorem G_im (J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hH : J.IsHermitian)
    (t1 : J (0, 0) (0, 0) + J (0, 1) (0, 1) = 1) (t2 : J (1, 0) (1, 0) + J (1, 1) (1, 1) = 1)
    (t3 : J (0, 0) (1, 0) + J (0, 1) (1, 1) = 0)
    (u1 : J (0, 0) (0, 0) + J (1, 0) (1, 0) = 1) (u2 : J (0, 1) (0, 1) + J (1, 1) (1, 1) = 1)
    (u3 : J (0, 0) (0, 1) + J (1, 0) (1, 1) = 0) (k l : Fin 4) : (G J k l).im = 0 := by
  have hre : ∀ p q, (J q p).re = (J p q).re := fun p q => by
    rw [← hH.apply p q]; simp
  have him : ∀ p q, (J q p).im = -(J p q).im := fun p q => by
    rw [← hH.apply p q]; simp
  have t1r := congrArg Complex.re t1
  have t1i := congrArg Complex.im t1
  have t2r := congrArg Complex.re t2
  have t2i := congrArg Complex.im t2
  have t3r := congrArg Complex.re t3
  have t3i := congrArg Complex.im t3
  have u1r := congrArg Complex.re u1
  have u1i := congrArg Complex.im u1
  have u2r := congrArg Complex.re u2
  have u2i := congrArg Complex.im u2
  have u3r := congrArg Complex.re u3
  have u3i := congrArg Complex.im u3
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.zero_re,
    Complex.zero_im] at t1r t1i t2r t2i t3r t3i u1r u1i u2r u2i u3r u3i
  have h1 := hre (0, 0) (0, 1)
  have h2 := hre (0, 0) (1, 0)
  have h3 := hre (0, 0) (1, 1)
  have h4 := hre (0, 1) (1, 0)
  have h5 := hre (0, 1) (1, 1)
  have h6 := hre (1, 0) (1, 1)
  have i1 := him (0, 0) (0, 1)
  have i2 := him (0, 0) (1, 0)
  have i3 := him (0, 0) (1, 1)
  have i4 := him (0, 1) (1, 0)
  have i5 := him (0, 1) (1, 1)
  have i6 := him (1, 0) (1, 1)
  have d1 := him (0, 0) (0, 0)
  have d2 := him (0, 1) (0, 1)
  have d3 := him (1, 0) (1, 0)
  have d4 := him (1, 1) (1, 1)
  fin_cases k <;> fin_cases l <;>
    simp [G, M, Q, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    linarith

/-- The real part of `G J`. -/
def Gr (J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun k l => (G J k l).re

theorem G_eq_ofReal (J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hreal : ∀ k l, (G J k l).im = 0) (k l : Fin 4) : G J k l = (Gr J k l : ℂ) :=
  Complex.ext (by simp [Gr]) (by simp [hreal])

theorem Gr_isHermitian (J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hH : J.IsHermitian) :
    (Gr J).IsHermitian := by
  have hG : (G J).IsHermitian := isHermitian_conjTranspose_mul_mul M hH
  ext k l
  simp only [conjTranspose_apply, star_trivial, Gr]
  rw [← hG.apply k l]
  simp

theorem Gr_posSemidef (J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hJ : J.PosSemidef)
    (hreal : ∀ k l, (G J k l).im = 0) : (Gr J).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (Gr_isHermitian J hJ.1) fun x => ?_
  have hG : (G J).PosSemidef := hJ.conjTranspose_mul_mul_same M
  have h := hG.dotProduct_mulVec_nonneg (fun k => (x k : ℂ))
  have hx : star (fun k => (x k : ℂ)) ⬝ᵥ (G J *ᵥ fun k => (x k : ℂ)) =
      ((star x ⬝ᵥ (Gr J *ᵥ x) : ℝ) : ℂ) := by
    simp [dotProduct, mulVec, G_eq_ofReal J hreal]
  rw [hx] at h
  exact Complex.zero_le_real.mp h

/- ### Main theorem -/

theorem main (T : Channel (Fin 2)) (hT : IsDoublyStochastic T) : IsMixedUnitary T := by
  obtain ⟨hCP, hTP, hUn⟩ := hT
  set J := choiMatrix T with hJdef
  have hH : J.IsHermitian := hCP.1
  -- trace preservation: `∑ a, J (i,a) (j,a) = δ i j`
  have tp : ∀ i j : Fin 2, J (i, 0) (j, 0) + J (i, 1) (j, 1) =
      (Matrix.single i j (1 : ℂ)).trace := by
    intro i j
    have := hTP (Matrix.single i j 1)
    simpa [Matrix.trace, Fin.sum_univ_two, J, choiMatrix] using this
  have t1 : J (0, 0) (0, 0) + J (0, 1) (0, 1) = 1 := by simpa using tp 0 0
  have t2 : J (1, 0) (1, 0) + J (1, 1) (1, 1) = 1 := by simpa using tp 1 1
  have t3 : J (0, 0) (1, 0) + J (0, 1) (1, 1) = 0 := by simpa using tp 0 1
  -- unitality: `∑ i, J (i,a) (i,b) = δ a b`
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.single 0 0 1 + Matrix.single 1 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hU' : T (Matrix.single 0 0 1) + T (Matrix.single 1 1 1) = 1 := by
    rw [← map_add, ← h1]; exact hUn
  have un : ∀ a b : Fin 2,
      J (0, a) (0, b) + J (1, a) (1, b) = (1 : Matrix (Fin 2) (Fin 2) ℂ) a b :=
    fun a b => by simpa [J, choiMatrix] using congrFun (congrFun hU' a) b
  have u1 : J (0, 0) (0, 0) + J (1, 0) (1, 0) = 1 := by simpa using un 0 0
  have u2 : J (0, 1) (0, 1) + J (1, 1) (1, 1) = 1 := by simpa using un 1 1
  have u3 : J (0, 0) (0, 1) + J (1, 0) (1, 1) = 0 := by simpa using un 0 1
  have htr : J.trace = 2 := by
    rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [diag_apply]
    linear_combination t1 + t2
  have hreal := G_im J hH t1 t2 t3 u1 u2 u3
  have hGr : (Gr J).PosSemidef := Gr_posSemidef J hCP hreal
  -- spectral theorem for the real symmetric matrix `Gr J`
  set hGH := hGr.1 with hGHdef
  set R : Matrix (Fin 4) (Fin 4) ℝ := (hGH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ)
    with hRdef
  set lam : Fin 4 → ℝ := hGH.eigenvalues with hlamdef
  have hlam : ∀ s, 0 ≤ lam s := fun s => hGr.eigenvalues_nonneg s
  have hspec := hGH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hentry : ∀ k l, Gr J k l = ∑ s, R k s * lam s * R l s := by
    intro k l
    conv_lhs => rw [hspec]
    simp [Matrix.mul_apply, R, lam, Matrix.diagonal_apply]
  have hcol : ∀ s, ∑ k, R k s ^ 2 = 1 := by
    intro s
    have := congrFun (congrFun (Unitary.coe_star_mul_self hGH.eigenvectorUnitary) s) s
    simpa [Matrix.mul_apply, sq, R] using this
  have hsum : ∑ s, lam s = 4 := by
    have h1 := hGH.trace_eq_sum_eigenvalues
    have h2 : (Gr J).trace = 4 := by
      have := congrArg Complex.re (trace_G J htr)
      simpa [Matrix.trace, Gr, Complex.re_sum] using this
    simpa [lam, h2] using h1.symm
  -- reconstruction of `J`
  let U : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun s => ∑ k, (R k s : ℂ) • Q k
  let R' : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun k s => (R k s : ℂ)
  let D' : Matrix (Fin 4) (Fin 4) ℂ := diagonal fun s => (lam s : ℂ)
  have hGmat : G J = R' * D' * R'ᴴ := by
    ext k l
    rw [G_eq_ofReal J hreal, hentry, Matrix.mul_apply]
    simp only [D', R', Matrix.mul_diagonal, conjTranspose_apply, Matrix.of_apply]
    push_cast
    simp [Complex.conj_ofReal]
  have h4J : (4 : ℂ) • J = (M * R') * D' * (M * R')ᴴ := by
    rw [← M_G_M, hGmat, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hV : ∀ i a s, (M * R') (i, a) s = U s a i := by
    intro i a s
    rw [Matrix.mul_apply]
    simp [M, R', U, Matrix.sum_apply, mul_comm]
  have hJentry : ∀ i a j b, J (i, a) (j, b) =
      ∑ s, ((lam s / 4 : ℝ) : ℂ) * (U s a i * star (U s b j)) := by
    intro i a j b
    have := congrFun (congrFun h4J (i, a)) (j, b)
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at this
    simp only [D', Matrix.mul_diagonal, conjTranspose_apply, hV] at this
    have e : J (i, a) (j, b) = (4 * J (i, a) (j, b)) / 4 := by ring
    rw [e, this, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    push_cast
    ring
  refine ⟨4, fun s => lam s / 4, U, fun s => div_nonneg (hlam s) (by norm_num), ?_, ?_, ?_⟩
  · rw [← Finset.sum_div, hsum]; norm_num
  · intro s
    rw [Matrix.mem_unitaryGroup_iff]
    have := quat_mul_star (fun k => R k s)
    simp only [hcol s, Complex.ofReal_one, one_smul] at this
    exact this
  · apply choi_inj
    rw [choi_sum]
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, choi_unitary]
    rw [← hJdef, hJentry]

end OQP30Qubit

namespace OpenQuantumProblem30

/--
Landau and Streater (1993) proved that in dimension $d = 2$, every doubly stochastic qubit channel
is already a convex combination of unitary channels.
-/
theorem oqp_30.variants.qubit_exact (T : Channel (Fin 2)) (hT : IsDoublyStochastic T) :
    IsMixedUnitary T :=
  OQP30Qubit.main T hT

/--
Landau and Streater (1993) showed that the direct (single-copy) quantum Birkhoff theorem fails in
dimension $d = 3$: there exists a doubly stochastic channel on $M_3(\mathbb{C})$ that is not
mixed-unitary.
-/
theorem oqp_30.variants.exact_fails_dim_three :
    ∃ T : Channel (Fin 3), IsDoublyStochastic T ∧ ¬ IsMixedUnitary T :=
  OQP30Dim3.main

end OpenQuantumProblem30
