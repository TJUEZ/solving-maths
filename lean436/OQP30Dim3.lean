import FormalConjectures.OpenQuantumProblems.«30»

/-!
# Open Quantum Problem 30: the single-copy quantum Birkhoff theorem fails in dimension 3

This proves `OpenQuantumProblem30.oqp_30.variants.exact_fails_dim_three` (Landau–Streater 1993):
there is a doubly stochastic (unital, trace-preserving, completely positive) linear map on
`M₃(ℂ)` that is not a convex combination of unitary conjugations.

The example is the Werner–Holevo channel `Φ(X) = (tr X • 1 - Xᵀ) / 2`.

* Its Choi matrix is `(1 - F) / 2`, where `F` swaps the two tensor factors, so
  `x* Choi x = ¼ ∑_{i,a} |x(i,a) - x(a,i)|² ≥ 0`.
* The linear functional `L(Ψ) = ∑_{i,a} (Ψ(E_ii)_{aa} + Ψ(E_ia)_{ai})` (the trace of the Choi
  matrix against `1 + F`) vanishes on `Φ`, while `Re L(Ad_U) = ½ ∑_{i,a} |U_ai + U_ia|²`.
  If `Φ = ∑ p_j Ad_{U_j}`, some `p_j > 0`, so `U_j + U_jᵀ = 0`. A `3 × 3` antisymmetric matrix
  has determinant `0` (`det U = det Uᵀ = det (-U) = -det U`), so `U_j` is not unitary.
-/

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

example : type_of% @OpenQuantumProblem30.oqp_30.variants.exact_fails_dim_three := @OQP30Dim3.main

#print axioms OQP30Dim3.main
