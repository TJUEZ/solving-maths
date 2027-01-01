import FormalConjectures.OpenQuantumProblems.«30»

/-!
# Landau–Streater: doubly stochastic qubit channels are mixed-unitary

This proves `OpenQuantumProblem30.oqp_30.variants.qubit_exact`: every completely positive,
trace-preserving, unital linear map `T` on `2 × 2` complex matrices is a convex combination of
unitary conjugations `X ↦ U X Uᴴ` (L. J. Landau and R. F. Streater, Linear Algebra Appl. 193
(1993)).

## Proof (magic basis)

Let `J = choiMatrix T`, so `J (i,a) (j,b) = T(E_ij) a b`. It is positive semidefinite, and trace
preservation and unitality say that both partial traces of `J` are the identity.

* `Q k` are the quaternion units `1, [[0,i],[i,0]], [[0,1],[-1,0]], [[i,0],[0,-i]]`, and `M` is
  the `4 × 4` matrix whose column `k` is `vec (Q k)` (`vec U (i,a) = U a i`). Then
  `M Mᴴ = 2 • 1` (`M_mul_conjTranspose`).
* `G = Mᴴ J M` is positive semidefinite, and (this is where the partial traces enter) all its
  entries are real (`G_im`, a direct computation on the 16 entries of `J`). Hence
  `Gr = re G` is a real symmetric positive semidefinite matrix, and `M G Mᴴ = 4 • J`.
* By the real spectral theorem, `Gr = R diag(λ) Rᵀ` with `R` orthogonal and `λ ≥ 0`, and
  `∑ λ = tr Gr = tr (J M Mᴴ) = 2 tr J = 4`.
* So `J = ∑ₛ (λₛ/4) vₛ vₛᴴ` with `vₛ = M Rₛ = vec Uₛ`, where `Uₛ = ∑ₖ R k s • Q k` is unitary
  because `(∑ rₖ Qₖ)(∑ rₖ Qₖ)ᴴ = (∑ rₖ²) • 1` for real `r` (`quat_mul_star`).
* The Choi matrix of `X ↦ U X Uᴴ` is `vec U (vec U)ᴴ`, and a linear map is determined by its
  Choi matrix, so `T = ∑ₛ (λₛ/4) • Ad_{Uₛ}`.

The final `example` checks that `OQP30Qubit.main` has exactly the type of the upstream statement.
-/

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

example : type_of% @OpenQuantumProblem30.oqp_30.variants.qubit_exact := @OQP30Qubit.main

#print axioms OQP30Qubit.main
