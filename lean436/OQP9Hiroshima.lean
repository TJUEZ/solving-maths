import FormalConjectures.OpenQuantumProblems.«9»

/-!
# Open Quantum Problem 9: the reduction criterion implies the majorization criterion

This proves `OpenQuantumProblem9.reduction_criterion_implies_majorization` (google-deepmind/formal-conjectures,
added 2026-12-31): for a bipartite density matrix `ρ` on `ℂ^dA ⊗ ℂ^dB`, if `ρ_A ⊗ I - ρ ⪰ 0` and
`I ⊗ ρ_B - ρ ⪰ 0`, then `λ(ρ) ≺ λ(ρ_A)` and `λ(ρ) ≺ λ(ρ_B)` (reduced spectra padded with zeros).
The theorem is due to T. Hiroshima, Phys. Rev. Lett. 91, 057902 (2003), arXiv:quant-ph/0303057.

## Proof

Write `ρ = ∑ λ_i ψ_i ψ_iᴴ` and `ρ_A = ∑ μ_j a_j a_jᴴ`, and let `c i (j,k) = |⟨a_j ⊗ e_k, ψ_i⟩|²`.
The matrix `D_{ij} = λ_i ∑_k c i (j,k) / μ_j` is the matrix `S` of Hiroshima's Eq. (20). Here:

* column sums are `1`, because `μ_j = (ρ_A)_{jj} = ∑_k ρ_{(j,k),(j,k)} = ∑_i λ_i ∑_k c i (j,k)`;
* row sums are at most `1` (`key`): test `ρ_A ⊗ I ⪰ ρ` on `w = (ρ_A ⊗ I)⁺ ψ_i`. With
  `t = ⟨ψ_i, w⟩` this gives `t = ⟨w, (ρ_A ⊗ I) w⟩ ≥ ⟨w, ρ w⟩ ≥ λ_i t²`, so `λ_i t ≤ 1`.
  (Hiroshima uses Douglas' lemma and square roots instead.)
* `D μ = λ`, because `λ_i c i (j,k) = 0` whenever `μ_j = 0`.

`core` completes `D` to a square doubly stochastic matrix: the columns for the padded zeros
(and for `μ_j = 0`) receive the row deficits `r_i / m`. So no reduction to an invertible `ρ_A`
and no ordering of eigenvalues is needed. The `ρ_B` half is the same argument with the factors swapped.

Layout:
* Part 1 (finite sums): `key`, `aux_ds`, `core`. Written by a sub-agent from the outline above.
* Part 2 (`side`): spectral theorem for `ρ` and the conjugation by a unitary `L` that diagonalizes
  `σ = ρ_A ⊗ I` (or `I ⊗ ρ_B`), producing the hypotheses of Part 1.
* Part 3: `L = W ⊗ I` (resp. `I ⊗ W`) for the eigenvector unitary `W` of the reduced state;
  partial traces commute with this conjugation (`aux_ptB_conj`, `aux_ptA_conj`).

Checked with `example : type_of% @OpenQuantumProblem9.reduction_criterion_implies_majorization := ...`.
-/

open Matrix Finset
open scoped Matrix ComplexOrder Kronecker

namespace OQP9

/- ### Part 1: finite sums -/

theorem key {ι J : Type*} [Fintype ι] [Fintype J]
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (V : Matrix ι ι ℂ) (π : ι → J) (μ : J → ℝ)
    (H3 : ∀ w : ι → ℂ,
      ∑ i, lam i * Complex.normSq (∑ x, star (V x i) * w x) ≤
        ∑ x, μ (π x) * Complex.normSq (w x))
    (i : ι) :
    lam i * ∑ x ∈ univ.filter (fun x => 0 < μ (π x)), Complex.normSq (V x i) / μ (π x) ≤ 1 := by
  set t := ∑ x ∈ univ.filter (fun x => 0 < μ (π x)), Complex.normSq (V x i) / μ (π x) with ht
  have ht0 : 0 ≤ t := by
    refine Finset.sum_nonneg (fun x hx => ?_)
    have hx' : 0 < μ (π x) := (Finset.mem_filter.1 hx).2
    exact div_nonneg (Complex.normSq_nonneg _) hx'.le
  let w : ι → ℂ := fun x => if 0 < μ (π x) then V x i / (μ (π x) : ℂ) else 0
  have h1 : ∑ x, star (V x i) * w x = (t : ℂ) := by
    rw [ht, Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : 0 < μ (π x)
    · simp only [w, ite_eq_left hx]
      rw [Complex.ofReal_div, Complex.normSq_eq_conj_mul_self, starRingEnd_apply, mul_div_assoc]
    · simp only [w, ite_eq_right hx, mul_zero]
  have h2 : ∑ x, μ (π x) * Complex.normSq (w x) = t := by
    rw [ht, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : 0 < μ (π x)
    · have hne : μ (π x) ≠ 0 := hx.ne'
      simp only [w, ite_eq_left hx]
      rw [Complex.normSq_div, Complex.normSq_ofReal]
      field_simp
    · simp [w, hx]
  have h3 := H3 w
  rw [h2] at h3
  have h4 : lam i * Complex.normSq (∑ x, star (V x i) * w x) ≤
      ∑ i', lam i' * Complex.normSq (∑ x, star (V x i') * w x) :=
    Finset.single_le_sum (f := fun i' => lam i' * Complex.normSq (∑ x, star (V x i') * w x))
      (fun j _ => mul_nonneg (hlam j) (Complex.normSq_nonneg _)) (Finset.mem_univ i)
  rw [h1, Complex.normSq_ofReal] at h4
  have h5 : lam i * (t * t) ≤ t := h4.trans h3
  rcases ht0.lt_or_eq with htpos | htz
  · have h6 : lam i * t * t ≤ 1 * t := by rw [one_mul, mul_assoc]; exact h5
    exact le_of_mul_le_mul_right h6 htpos
  · rw [← htz]; simp

/-- A generic doubly stochastic matrix: the columns `s j` (`j ∈ P`) carry the weights `a · j`,
and the row deficits are spread evenly over the remaining columns. -/
theorem aux_ds {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (a : ι → J → ℝ) (ha : ∀ i j, 0 ≤ a i j) (P : Finset J)
    (hcol : ∀ j ∈ P, ∑ i, a i j = 1) (hrow : ∀ i, ∑ j ∈ P, a i j ≤ 1)
    (s : J → ι) (hs : Function.Injective s) (q : ι → ℝ)
    (hq : ∀ y, y ∉ P.image s → q y = 0) :
    ∃ D ∈ doublyStochastic ℝ ι, ∀ i, (D *ᵥ q) i = ∑ j ∈ P, a i j * q (s j) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((P.image s)ᶜ.card : ℝ) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ι → ℝ, ∀ i, r i = 1 - ∑ j ∈ P, a i j :=
    ⟨fun i => 1 - ∑ j ∈ P, a i j, fun i => rfl⟩
  have hr0 : ∀ i, 0 ≤ r i := fun i => by rw [hr i]; exact sub_nonneg.2 (hrow i)
  have hm0 : 0 ≤ m := by rw [hm]; exact Nat.cast_nonneg _
  have hsumr : ∑ i, r i = m := by
    have h1 : ∑ i, r i = (Fintype.card ι : ℝ) - P.card := by
      rw [Finset.sum_congr rfl fun i _ => hr i, Finset.sum_sub_distrib, Finset.sum_comm,
        Finset.sum_congr rfl hcol]
      simp
    have h2 : (((P.image s).card : ℕ) : ℝ) + ((P.image s)ᶜ.card : ℝ) = Fintype.card ι := by
      exact_mod_cast Finset.card_add_card_compl (P.image s)
    rw [h1, hm, ← h2, Finset.card_image_of_injective P hs]
    ring
  have hcompl : univ.filter (fun y => ¬ y ∈ P.image s) = (P.image s)ᶜ := by
    ext y; simp
  let D : Matrix ι ι ℝ := Matrix.of fun i y =>
    (∑ j ∈ P with s j = y, a i j) + if y ∈ P.image s then 0 else r i / m
  refine ⟨D, ?_, ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · intro i y
      simp only [D, Matrix.of_apply]
      refine add_nonneg (Finset.sum_nonneg fun j _ => ha i j) ?_
      split_ifs
      · exact le_rfl
      · exact div_nonneg (hr0 i) hm0
    · intro i
      simp only [D, Matrix.of_apply]
      rw [Finset.sum_add_distrib, Finset.sum_fiberwise, Finset.sum_ite, Finset.sum_const_zero,
        zero_add, Finset.sum_const, nsmul_eq_mul, hcompl, ← hm]
      rcases eq_or_ne m 0 with h0 | h0
      · have hri : r i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hr0 i)).1 (hsumr.trans h0) i
            (Finset.mem_univ i)
        rw [h0, zero_mul]
        have := hr i
        linarith
      · rw [mul_div_cancel₀ _ h0, hr i]
        ring
    · intro y
      simp only [D, Matrix.of_apply]
      by_cases hy : y ∈ P.image s
      · obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.1 hy
        have hfilt : P.filter (fun j => s j = s j₀) = {j₀} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h⟩; exact hs h
          · rintro rfl; exact ⟨hj₀, rfl⟩
        simp only [hfilt, Finset.sum_singleton, ite_eq_left hy, add_zero]
        exact hcol j₀ hj₀
      · have hfilt : P.filter (fun j => s j = y) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hj hjy
          exact hy (hjy ▸ Finset.mem_image_of_mem s hj)
        simp only [hfilt, Finset.sum_empty, ite_eq_right hy, zero_add]
        rw [← Finset.sum_div, hsumr]
        have hmne : m ≠ 0 := by
          rw [hm]
          have : 0 < (P.image s)ᶜ.card := Finset.card_pos.2 ⟨y, Finset.mem_compl.2 hy⟩
          exact_mod_cast this.ne'
        exact div_self hmne
  · intro i
    simp only [D, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hterm : ∀ y, ((∑ j ∈ P with s j = y, a i j) + if y ∈ P.image s then 0 else r i / m) * q y
        = ∑ j ∈ P with s j = y, a i j * q (s j) := by
      intro y
      by_cases hy : y ∈ P.image s
      · rw [ite_eq_left hy, add_zero, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [(Finset.mem_filter.1 hj).2]
      · rw [hq y hy, mul_zero]
        symm
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [(Finset.mem_filter.1 hj).2, hq y hy, mul_zero]
    rw [Finset.sum_congr rfl fun y _ => hterm y]
    exact Finset.sum_fiberwise P s (fun j => a i j * q (s j))

theorem core {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (c : ι → ι → ℝ) (hc : ∀ i x, 0 ≤ c i x) (hrow : ∀ i, ∑ x, c i x = 1)
    (π : ι → J) (μ : J → ℝ)
    (hμ : ∀ j, μ j = ∑ x ∈ univ.filter (fun x => π x = j), ∑ i, lam i * c i x)
    (hkey : ∀ i, lam i * ∑ x ∈ univ.filter (fun x => 0 < μ (π x)), c i x / μ (π x) ≤ 1)
    (s : J → ι) (hs : Function.Injective s)
    (q : ι → ℝ) (hq1 : ∀ j, q (s j) = μ j) (hq0 : ∀ y, y ∉ Set.range s → q y = 0) :
    Majorization.Majorized lam q := by
  have hμ0 : ∀ j, 0 ≤ μ j := fun j => by
    rw [hμ j]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (hc i x)
  have hb0 : ∀ i j, 0 ≤ lam i * ∑ x ∈ univ.filter (fun x => π x = j), c i x :=
    fun i j => mul_nonneg (hlam i) (Finset.sum_nonneg fun x _ => hc i x)
  have hb_le : ∀ i j, lam i * ∑ x ∈ univ.filter (fun x => π x = j), c i x ≤ μ j := by
    intro i j
    rw [hμ j, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    exact Finset.single_le_sum (f := fun i' => lam i' * c i' x)
      (fun i' _ => mul_nonneg (hlam i') (hc i' x)) (Finset.mem_univ i)
  have hbcol : ∀ j, ∑ i, lam i * ∑ x ∈ univ.filter (fun x => π x = j), c i x = μ j := by
    intro j
    rw [hμ j]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hbrow : ∀ i, ∑ j, lam i * ∑ x ∈ univ.filter (fun x => π x = j), c i x = lam i := by
    intro i
    rw [← Finset.mul_sum, Finset.sum_fiberwise, hrow, mul_one]
  obtain ⟨D, hD, hDq⟩ := aux_ds
    (fun i j => lam i * (∑ x ∈ univ.filter (fun x => π x = j), c i x) / μ j)
    (fun i j => div_nonneg (hb0 i j) (hμ0 j)) (univ.filter (fun j => 0 < μ j))
    (by
      intro j hj
      have hj' : 0 < μ j := (Finset.mem_filter.1 hj).2
      rw [← Finset.sum_div, hbcol j, div_self hj'.ne'])
    (by
      intro i
      refine Eq.trans_le ?_ (hkey i)
      rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun x => 0 < μ (π x)))
        (t := univ.filter (fun j => 0 < μ j)) (g := π)
        (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : 0 < μ j := (Finset.mem_filter.1 hj).2
      have hfilt : (univ.filter (fun x => 0 < μ (π x))).filter (fun x => π x = j) =
          univ.filter (fun x => π x = j) := by
        rw [Finset.filter_filter]
        exact Finset.filter_congr fun x _ => ⟨And.right, fun h => ⟨by rw [h]; exact hj', h⟩⟩
      rw [hfilt, mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.1 hx).2])
    s hs q
    (by
      intro y hy
      by_cases hyr : y ∈ Set.range s
      · obtain ⟨j, rfl⟩ := hyr
        have hj : ¬ 0 < μ j := fun hj =>
          hy (Finset.mem_image_of_mem s (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩))
        rw [hq1 j]
        exact le_antisymm (not_lt.1 hj) (hμ0 j)
      · exact hq0 y hyr)
  refine ⟨D, hD, ?_⟩
  funext i
  rw [hDq i]
  calc ∑ j ∈ univ.filter (fun j => 0 < μ j),
        lam i * (∑ x ∈ univ.filter (fun x => π x = j), c i x) / μ j * q (s j)
      = ∑ j ∈ univ.filter (fun j => 0 < μ j), lam i * ∑ x ∈ univ.filter (fun x => π x = j), c i x := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : 0 < μ j := (Finset.mem_filter.1 hj).2
        rw [hq1 j, div_mul_cancel₀ _ hj'.ne']
    _ = ∑ j, lam i * ∑ x ∈ univ.filter (fun x => π x = j), c i x := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        have hj' : ¬ 0 < μ j := fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
        exact le_antisymm ((hb_le i j).trans (not_lt.1 hj')) (hb0 i j)
    _ = lam i := hbrow i

/- ### Part 2: matrices -/

/-- `star w ⬝ᵥ (V * diag d * Vᴴ) w = ∑ d_i |(Vᴴ w)_i|²` -/
lemma aux_quad_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ) (d : ι → ℝ)
    (w : ι → ℂ) :
    star w ⬝ᵥ ((V * diagonal (fun i => (d i : ℂ)) * Vᴴ) *ᵥ w) =
      ((∑ i, d i * Complex.normSq (∑ x, star (V x i) * w x) : ℝ) : ℂ) := by
  have e : star w ᵥ* V = star (Vᴴ *ᵥ w) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, e]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : (Vᴴ *ᵥ w) i = ∑ x, star (V x i) * w x := by
    simp [Matrix.mulVec, dotProduct, conjTranspose_apply]
  rw [hz, Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.star_def]
  ring

/-- `star w ⬝ᵥ diag d w = ∑ d_x |w_x|²` -/
lemma aux_quad_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (w : ι → ℂ) :
    star w ⬝ᵥ (diagonal (fun x => (d x : ℂ)) *ᵥ w) =
      ((∑ x, d x * Complex.normSq (w x) : ℝ) : ℂ) := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.star_def]
  ring

theorem side {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (hpsd : ρ.PosSemidef)
    (σ : Matrix ι ι ℂ) (hσρ : (σ - ρ).PosSemidef)
    (L : Matrix ι ι ℂ) (hL : L ∈ unitary (Matrix ι ι ℂ))
    (π : ι → J) (μ : J → ℝ)
    (hdiag : Lᴴ * σ * L = diagonal (fun x => (μ (π x) : ℂ)))
    (htr : ∀ j, (μ j : ℂ) = ∑ x ∈ univ.filter (fun x => π x = j), (Lᴴ * ρ * L) x x)
    (s : J → ι) (hs : Function.Injective s)
    (q : ι → ℝ) (hq1 : ∀ j, q (s j) = μ j) (hq0 : ∀ y, y ∉ Set.range s → q y = 0) :
    Majorization.Majorized hρ.eigenvalues q := by
  set lam := hρ.eigenvalues with hlamdef
  set U : Matrix ι ι ℂ := (hρ.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  set V : Matrix ι ι ℂ := Lᴴ * U with hVdef
  have hlam : ∀ i, 0 ≤ lam i := hpsd.eigenvalues_nonneg
  -- spectral theorem
  have hspec : ρ = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    have h := hρ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [star_eq_conjTranspose, Function.comp_def] using h
  have hUU : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  have hLL : L * Lᴴ = 1 := by
    have := Unitary.mul_star_self_of_mem hL
    simpa [star_eq_conjTranspose] using this
  have hVV : Vᴴ * V = 1 := by
    rw [hVdef, conjTranspose_mul, conjTranspose_conjTranspose]
    calc Uᴴ * L * (Lᴴ * U) = Uᴴ * (L * Lᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hLL, Matrix.mul_one, hUU]
  have hconj : Lᴴ * ρ * L = V * diagonal (fun i => (lam i : ℂ)) * Vᴴ := by
    rw [hspec, hVdef, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hentry : ∀ x, (V * diagonal (fun i => (lam i : ℂ)) * Vᴴ) x x =
      ((∑ i, lam i * Complex.normSq (V x i) : ℝ) : ℂ) := by
    intro x
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, conjTranspose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [RCLike.star_def]
    ring
  have hrow : ∀ i, ∑ x, Complex.normSq (V x i) = 1 := by
    intro i
    have h := congrFun (congrFun hVV i) i
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at h
    have h' : ((∑ x, Complex.normSq (V x i) : ℝ) : ℂ) = 1 := by
      rw [← h, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.normSq_eq_conj_mul_self]
      simp only [RCLike.star_def]
    exact_mod_cast h'
  have hμ : ∀ j, μ j = ∑ x ∈ univ.filter (fun x => π x = j),
      ∑ i, lam i * Complex.normSq (V x i) := by
    intro j
    have h := htr j
    rw [hconj] at h
    simp_rw [hentry] at h
    exact_mod_cast h
  have H3 : ∀ w : ι → ℂ,
      ∑ i, lam i * Complex.normSq (∑ x, star (V x i) * w x) ≤
        ∑ x, μ (π x) * Complex.normSq (w x) := by
    intro w
    have hp : (Lᴴ * (σ - ρ) * L).PosSemidef := hσρ.conjTranspose_mul_mul_same L
    have h0 := hp.dotProduct_mulVec_nonneg w
    rw [Matrix.mul_sub, Matrix.sub_mul, hdiag, hconj, Matrix.sub_mulVec, dotProduct_sub,
      aux_quad_diag (fun x => μ (π x)), aux_quad_conj] at h0
    rw [← Complex.ofReal_sub, Complex.zero_le_real] at h0
    linarith
  exact core lam hlam (fun i x => Complex.normSq (V x i)) (fun i x => Complex.normSq_nonneg _)
    hrow π μ hμ (key lam hlam V π μ H3) s hs q hq1 hq0

/- ### Part 3: the two reduced states -/

lemma aux_sum_filter_fst {dA dB : ℕ} (f : Fin dA × Fin dB → ℂ) (j : Fin dA) :
    ∑ x ∈ univ.filter (fun x : Fin dA × Fin dB => x.1 = j), f x = ∑ k, f (j, k) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp [Finset.sum_ite_eq']

lemma aux_sum_filter_snd {dA dB : ℕ} (f : Fin dA × Fin dB → ℂ) (j : Fin dB) :
    ∑ x ∈ univ.filter (fun x : Fin dA × Fin dB => x.2 = j), f x = ∑ k, f (k, j) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type_right, Finset.sum_comm]
  simp [Finset.sum_ite_eq']

lemma aux_ptB_conj {dA dB : ℕ} (W : Matrix (Fin dA) (Fin dA) ℂ)
    (X : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (a b : Fin dA) :
    ∑ k, (((W ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ))ᴴ * X * (W ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) :
      Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (a, k) (b, k)) =
      (Wᴴ * OpenQuantumProblem9.partialTraceB X * W) a b := by
  rw [conjTranspose_kronecker, conjTranspose_one]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    OpenQuantumProblem9.partialTraceB, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

lemma aux_ptA_conj {dA dB : ℕ} (W : Matrix (Fin dB) (Fin dB) ℂ)
    (X : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (a b : Fin dB) :
    ∑ k, ((((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ W)ᴴ * X * ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ W) :
      Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (k, a) (k, b)) =
      (Wᴴ * OpenQuantumProblem9.partialTraceA X * W) a b := by
  rw [conjTranspose_kronecker, conjTranspose_one]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    OpenQuantumProblem9.partialTraceA, mul_ite, mul_zero, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

theorem sideA {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hpsd : ρ.PosSemidef)
    (hRC : (Matrix.kroneckerMap (· * ·) (OpenQuantumProblem9.partialTraceB ρ)
      (1 : Matrix (Fin dB) (Fin dB) ℂ) - ρ).PosSemidef)
    (hρ : ρ.IsHermitian) :
    Majorization.Majorized hρ.eigenvalues
      (OpenQuantumProblem9.padLeft (OpenQuantumProblem9.isHermitian_partialTraceB hρ).eigenvalues) := by
  set hA := OpenQuantumProblem9.isHermitian_partialTraceB hρ with hAdef
  set ρA := OpenQuantumProblem9.partialTraceB ρ with hρAdef
  set W : Matrix (Fin dA) (Fin dA) ℂ := (hA.eigenvectorUnitary : Matrix (Fin dA) (Fin dA) ℂ)
    with hWdef
  set μ := hA.eigenvalues with hμdef
  have hWdiag : Wᴴ * ρA * W = diagonal (fun j => (μ j : ℂ)) := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    simpa [star_eq_conjTranspose, Function.comp_def] using h
  have hW : W ∈ unitary (Matrix (Fin dA) (Fin dA) ℂ) := hA.eigenvectorUnitary.2
  refine side ρ hρ hpsd (ρA ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) hRC
    (W ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) (kronecker_mem_unitary hW (one_mem _))
    Prod.fst μ ?_ ?_ (fun j => (j, 0)) ?_ _ ?_ ?_
  · rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      hWdiag, Matrix.one_mul, Matrix.mul_one, ← diagonal_one, diagonal_kronecker_diagonal]
    simp
  · intro j
    rw [aux_sum_filter_fst, aux_ptB_conj, ← hρAdef, hWdiag]
    simp
  · intro a b h
    exact (Prod.mk.inj h).1
  · intro j
    simp [OpenQuantumProblem9.padLeft]
  · intro y hy
    have : y.2 ≠ 0 := fun h => hy ⟨y.1, by ext <;> simp [h]⟩
    simp [OpenQuantumProblem9.padLeft, this]

theorem sideB {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hpsd : ρ.PosSemidef)
    (hRC : (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin dA) (Fin dA) ℂ)
      (OpenQuantumProblem9.partialTraceA ρ) - ρ).PosSemidef)
    (hρ : ρ.IsHermitian) :
    Majorization.Majorized hρ.eigenvalues
      (OpenQuantumProblem9.padRight (OpenQuantumProblem9.isHermitian_partialTraceA hρ).eigenvalues) := by
  set hB := OpenQuantumProblem9.isHermitian_partialTraceA hρ with hBdef
  set ρB := OpenQuantumProblem9.partialTraceA ρ with hρBdef
  set W : Matrix (Fin dB) (Fin dB) ℂ := (hB.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)
    with hWdef
  set μ := hB.eigenvalues with hμdef
  have hWdiag : Wᴴ * ρB * W = diagonal (fun j => (μ j : ℂ)) := by
    have h := hB.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    simpa [star_eq_conjTranspose, Function.comp_def] using h
  have hW : W ∈ unitary (Matrix (Fin dB) (Fin dB) ℂ) := hB.eigenvectorUnitary.2
  refine side ρ hρ hpsd ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ ρB) hRC
    ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ W) (kronecker_mem_unitary (one_mem _) hW)
    Prod.snd μ ?_ ?_ (fun j => (0, j)) ?_ _ ?_ ?_
  · rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      hWdiag, Matrix.one_mul, Matrix.mul_one, ← diagonal_one, diagonal_kronecker_diagonal]
    simp
  · intro j
    rw [aux_sum_filter_snd, aux_ptA_conj, ← hρBdef, hWdiag]
    simp
  · intro a b h
    exact (Prod.mk.inj h).2
  · intro j
    simp [OpenQuantumProblem9.padRight]
  · intro y hy
    have : y.1 ≠ 0 := fun h => hy ⟨y.2, by ext <;> simp [h]⟩
    simp [OpenQuantumProblem9.padRight, this]

theorem main :
    ∀ {dA dB : ℕ} [NeZero dA] [NeZero dB]
      (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      Matrix.IsDensityMatrix ρ → OpenQuantumProblem9.SatisfiesReductionCriterion ρ →
      ∀ (hρ : ρ.IsHermitian), OpenQuantumProblem9.SatisfiesMajorizationCriterion ρ hρ := by
  intro dA dB _ _ ρ hD hRC hρ
  exact ⟨sideA ρ hD.posSemidef hRC.1 hρ, sideB ρ hD.posSemidef hRC.2 hρ⟩

end OQP9

example : type_of% @OpenQuantumProblem9.reduction_criterion_implies_majorization := @OQP9.main

#print axioms OQP9.main
