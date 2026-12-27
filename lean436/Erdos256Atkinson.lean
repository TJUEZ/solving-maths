import FormalConjectures.ErdosProblems.«256»

/-!
# Erdős 256: Atkinson's bound and `f(n)^(1/n) → 1`

This proves `Erdos256.erdos_256.variants.atkinson` (Atkinson 1961) and
`Erdos256.erdos_256.variants.nthRoot_tendsto` (Erdős–Szekeres 1959). The results are not new, and stronger
bounds (Odlyzko, Belov–Konyagin) already have Lean proofs in GurdjieffTrader/lean-aportes. This is a
short direct argument; we have not compared it with Atkinson's.

1. For `n = m(m+1)/2` take `m+1-j` copies of the exponent `j`, for `j = 1, …, m` (`decomp`, `f_le`). In
   general at most `m` factors are left over; give them exponent `1`, so they cost at most `2^m`.
2. (`smooth`) `|1-z| ≤ 2/(1+ρ) · |1-ρz|` for `|z| = 1`. With `ρ = m/(m+1)`, the constants `2/(1+ρ)` cost at
   most a factor `e^m` in total.
3. (`fejer`) The Fejér kernel is nonnegative: `∑ (m+1-j) cos(jθ) ≥ -(m+1)/2`.
4. (`log_sum`) Expand `log |1-ρz^j|` in a power series and apply 3 to each term:
   `∑ (m+1-j) log |1-ρz^j| ≤ (m+1)/2 · log(1/(1-ρ)) = (m+1)/2 · log(m+1)`.
5. So `log f(n) ≤ 2m + (m+1)/2 · log(m+1)`, which gives `log f(n) ≤ 5 √n log n` for `n ≥ 3`.
-/

open Filter Real Erdos256
open scoped Topology Asymptotics

namespace E256

/-- `f n` is at most the sup norm of any product of `n` factors, in any order. -/
lemma f_le {n : ℕ} {ι : Type} [Fintype ι] (hc : Fintype.card ι = n) (b : ι → ℕ)
    (hb : ∀ i, 1 ≤ b i) {S : ℝ} (hS : ∀ z : ℂ, ‖z‖ = 1 → ‖∏ i, (1 - z ^ b i)‖ ≤ S) :
    f n ≤ S := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hc).symm
  let c : Fin n → ℕ := b ∘ e
  let σ := Tuple.sort c
  refine (csInf_le (bddBelow_fSet n) ⟨c ∘ σ, fun i => hb _, Tuple.monotone_sort c, rfl⟩).trans ?_
  refine csSup_le ⟨_, 1, by simp, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hz
  have h1 : ∏ i, (1 - z ^ (c ∘ σ) i) = ∏ i, (1 - z ^ b i) := by
    rw [show (fun i => 1 - z ^ (c ∘ σ) i) = fun i => (fun j => 1 - z ^ b j) ((σ.trans e) i) from rfl]
    exact Equiv.prod_comp (σ.trans e) (fun j => 1 - z ^ b j)
  show ‖∏ i, (1 - z ^ (c ∘ σ) i)‖ ≤ S
  rw [h1]
  exact hS z hz

/-- Fejér: `∑_{k<m} (m-k) Re z^(k+1) ≥ -(m+1)/2` on the unit circle. -/
lemma fejer (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    -((m : ℝ) + 1) / 2 ≤ ∑ k ∈ Finset.range m, ((m : ℝ) - k) * (z ^ (k + 1)).re := by
  -- the square of the modulus of a geometric sum
  have key : ∀ m : ℕ, ‖∑ k ∈ Finset.range (m + 1), z ^ k‖ ^ 2 =
      (m + 1) + 2 * ∑ k ∈ Finset.range m, ((m : ℝ) - k) * (z ^ (k + 1)).re := by
    have hzz : ∀ j : ℕ, ∀ i ≤ j, (z ^ j * (starRingEnd ℂ) (z ^ i)).re = (z ^ (j - i)).re := by
      intro j i hij
      have : z ^ j = z ^ (j - i) * z ^ i := by rw [← pow_add, Nat.sub_add_cancel hij]
      rw [this, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz]
      simp
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
        Complex.normSq_eq_norm_sq, ih, Complex.normSq_eq_norm_sq, norm_pow, hz]
      have h2 : ((∑ k ∈ Finset.range (m + 1), z ^ k) * (starRingEnd ℂ) (z ^ (m + 1))).re =
          ∑ k ∈ Finset.range (m + 1), (z ^ (k + 1)).re := by
        rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm, map_sum, Finset.mul_sum,
          Complex.re_sum, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        rw [hzz _ _ (by omega)]
        congr 2
        omega
      rw [h2]
      have h3 : ∑ k ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℝ) - k) * (z ^ (k + 1)).re =
          ∑ k ∈ Finset.range m, ((m : ℝ) - k) * (z ^ (k + 1)).re +
            ∑ k ∈ Finset.range (m + 1), (z ^ (k + 1)).re := by
        have : ∑ k ∈ Finset.range m, ((m : ℝ) - k) * (z ^ (k + 1)).re =
            ∑ k ∈ Finset.range (m + 1), ((m : ℝ) - k) * (z ^ (k + 1)).re := by
          rw [Finset.sum_range_succ]; simp
        rw [this, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      rw [h3]; push_cast; ring
  have := key m
  have h0 : 0 ≤ ‖∑ k ∈ Finset.range (m + 1), z ^ k‖ ^ 2 := by positivity
  linarith

/-- `|1 - z| ≤ 2/(1+ρ) |1 - ρ z|` on the unit circle. -/
lemma smooth {ρ : ℝ} (h0 : 0 < ρ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - z‖ ≤ 2 / (1 + ρ) * ‖1 - ρ * z‖ := by
  have hre : -1 ≤ z.re := by
    have := Complex.abs_re_le_norm z
    rw [hz] at this
    exact (abs_le.1 this).1
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at this
    simpa using this
  have h : (1 + ρ) * ‖1 - z‖ ≤ 2 * ‖1 - ρ * z‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
    have h5 : 0 ≤ 2 * (1 - ρ) ^ 2 * (1 + z.re) := by
      have : 0 ≤ 1 + z.re := by linarith
      positivity
    nlinarith [hsq, h5]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

/-- The logarithmic sum for the damped factors. -/
lemma log_sum (m : ℕ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ k ∈ Finset.range m, ((m : ℝ) - k) * log ‖1 - ρ * z ^ (k + 1)‖ ≤
      ((m : ℝ) + 1) / 2 * -log (1 - ρ) := by
  have hs : ∀ k : ℕ, HasSum (fun j : ℕ => ρ ^ j / j * ((z ^ j) ^ (k + 1)).re)
      (-log ‖1 - ρ * z ^ (k + 1)‖) := by
    intro k
    have hn : ‖(ρ : ℂ) * z ^ (k + 1)‖ < 1 := by
      rw [norm_mul, norm_pow, hz]; simpa [abs_of_pos h0] using h1
    have := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hn)
    rw [Complex.neg_re, Complex.log_re] at this
    convert this using 1
    funext j
    have : ((ρ : ℂ) * z ^ (k + 1)) ^ j / j = ((ρ ^ j / j : ℝ) : ℂ) * (z ^ j) ^ (k + 1) := by
      push_cast; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (k + 1) j]; ring
    rw [this, Complex.re_ofReal_mul]
  have hone : HasSum (fun j : ℕ => ρ ^ j / j) (-log (1 - ρ)) := by
    have hn : ‖(ρ : ℂ)‖ < 1 := by simpa [abs_of_pos h0] using h1
    have := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hn)
    rw [Complex.neg_re, Complex.log_re, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    convert this using 1
    funext j
    rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hL := hasSum_sum (s := Finset.range m) fun k _ => (hs k).mul_left ((m : ℝ) - k)
  have hR : HasSum (fun j : ℕ => ((m : ℝ) + 1) / 2 * (ρ ^ j / j)) (((m : ℝ) + 1) / 2 * -log (1 - ρ)) :=
    hone.mul_left _
  have := hasSum_le (fun j => ?_) hL.neg hR
  · simpa [Finset.sum_neg_distrib] using this
  · have hf := fejer m (z := z ^ j) (by rw [norm_pow, hz, one_pow])
    have hp : 0 ≤ ρ ^ j / (j : ℝ) := by positivity
    have e : ∑ k ∈ Finset.range m, ((m : ℝ) - k) * (ρ ^ j / j * ((z ^ j) ^ (k + 1)).re) =
        ρ ^ j / j * ∑ k ∈ Finset.range m, ((m : ℝ) - k) * ((z ^ j) ^ (k + 1)).re := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hf hp]

/-- Every `n` is a triangular number `∑_{k<m} (m-k)` plus some `r ≤ m`. -/
lemma decomp (n : ℕ) : ∃ m r : ℕ, r ≤ m ∧ ∑ k ∈ Finset.range m, (m - k) + r = n := by
  induction n with
  | zero => exact ⟨0, 0, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨m, r, hr, h⟩ := ih
    rcases hr.lt_or_eq with h' | h'
    · exact ⟨m, r + 1, h', by omega⟩
    · refine ⟨m + 1, 0, by omega, ?_⟩
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      omega

lemma two_mul_tri (m : ℕ) : 2 * ∑ k ∈ Finset.range m, (m - k) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [mul_add, ih]; ring

/-- The bound for `n = ∑_{k<m} (m-k) + r`. -/
lemma log_f_le (m r : ℕ) (hm : 1 ≤ m) (hr : r ≤ m) :
    log (f (∑ k ∈ Finset.range m, (m - k) + r)) ≤ 2 * m + ((m : ℝ) + 1) / 2 * log (m + 1) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < f (∑ k ∈ Finset.range m, (m - k) + r) :=
    (Real.sqrt_pos.2 (by positivity)).trans_le (sqrt_le_f _)
  rw [Real.log_le_iff_le_exp hpos]
  refine f_le (ι := (Σ k : Fin m, Fin (m - k)) ⊕ Fin r)
    (by simp [Finset.sum_range]) (Sum.elim (fun p => p.1.1 + 1) fun _ => 1)
    (by rintro (p | _) <;> simp) fun z hz => ?_
  set ρ : ℝ := m / (m + 1) with hρ
  have h0 : 0 < ρ := by positivity
  have h1 : ρ < 1 := by rw [hρ, div_lt_one (by positivity)]; linarith
  have hfac : ∀ k : ℕ, ‖1 - z ^ (k + 1)‖ ≤ exp (1 / ((m : ℝ) + 1) + log ‖1 - ρ * z ^ (k + 1)‖) := by
    intro k
    have hw : ‖z ^ (k + 1)‖ = 1 := by rw [norm_pow, hz, one_pow]
    have hne : 0 < ‖1 - ρ * z ^ (k + 1)‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      intro h
      have := congrArg norm h
      rw [norm_one, norm_mul, hw, Complex.norm_real, Real.norm_of_nonneg h0.le] at this
      linarith
    rw [exp_add, exp_log hne]
    refine (smooth h0 hw).trans (mul_le_mul_of_nonneg_right ?_ hne.le)
    refine le_trans ?_ (add_one_le_exp _)
    rw [hρ, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have hA : ∏ k ∈ Finset.range m, ‖1 - z ^ (k + 1)‖ ^ (m - k) ≤
      exp (m + ((m : ℝ) + 1) / 2 * log (m + 1)) := by
    calc _ ≤ ∏ k ∈ Finset.range m, exp (((m : ℝ) - k) *
            (1 / ((m : ℝ) + 1) + log ‖1 - ρ * z ^ (k + 1)‖)) := by
          gcongr with k hk
          have hk' := (Finset.mem_range.1 hk).le
          rw [← Nat.cast_sub hk', exp_nat_mul]
          exact pow_le_pow_left₀ (norm_nonneg _) (hfac k) _
      _ = exp (∑ k ∈ Finset.range m, ((m : ℝ) - k) * (1 / ((m : ℝ) + 1)) +
            ∑ k ∈ Finset.range m, ((m : ℝ) - k) * log ‖1 - ρ * z ^ (k + 1)‖) := by
          rw [← exp_sum, ← Finset.sum_add_distrib]
          exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
      _ ≤ _ := by
          refine exp_le_exp.2 (add_le_add ?_ ?_)
          · calc _ ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  rw [mul_one_div, div_le_one (by positivity)]
                  have : (0 : ℝ) ≤ k := by positivity
                  linarith
              _ = m := by simp
          · have h := log_sum m h0 h1 hz
            have e : 1 - ρ = ((m : ℝ) + 1)⁻¹ := by rw [hρ]; field_simp; ring
            rwa [e, log_inv, neg_neg] at h
  have hB : ‖1 - z‖ ^ r ≤ exp m := by
    have h2 : ‖1 - z‖ ≤ exp 1 := by
      have : ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      rw [hz, norm_one] at this
      linarith [add_one_le_exp (1 : ℝ)]
    calc _ ≤ exp 1 ^ r := pow_le_pow_left₀ (norm_nonneg _) h2 r
      _ ≤ exp 1 ^ m := pow_le_pow_right₀ (one_le_exp zero_le_one) hr
      _ = exp m := by rw [← exp_nat_mul, mul_one]
  have hprod : ‖∏ i : (Σ k : Fin m, Fin (m - k)) ⊕ Fin r,
      (1 - z ^ (Sum.elim (fun p => p.1.1 + 1) (fun _ => 1) i))‖ =
      (∏ k ∈ Finset.range m, ‖1 - z ^ (k + 1)‖ ^ (m - k)) * ‖1 - z‖ ^ r := by
    rw [norm_prod, Fintype.prod_sum_type, Fintype.prod_sigma,
      Finset.prod_range fun k => ‖1 - z ^ (k + 1)‖ ^ (m - k)]
    simp
  rw [hprod]
  calc _ ≤ exp (m + ((m : ℝ) + 1) / 2 * log (m + 1)) * exp m :=
        mul_le_mul hA hB (by positivity) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- An explicit form of Atkinson's bound. -/
theorem log_f_le' {n : ℕ} (hn : 3 ≤ n) : log (f n) ≤ 5 * (√n * log n) := by
  obtain ⟨m, r, hr, h⟩ := decomp n
  have ht := two_mul_tri m
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h'
    · simp at h; omega
    · exact h'
  have hmn : m + 1 ≤ n := by
    rcases hm.lt_or_eq with h' | h'
    · nlinarith
    · omega
  have hsq : (m : ℝ) ≤ 3 / 2 * √n := by
    have h2 : (m : ℝ) * (m + 1) ≤ 2 * n := by exact_mod_cast (by omega : m * (m + 1) ≤ 2 * n)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [(by positivity : (0 : ℝ) ≤ m), (by positivity : (0 : ℝ) ≤ n)]
  have hlog : 1 ≤ log n := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  have hl : log ((m : ℝ) + 1) ≤ log n := log_le_log (by positivity) (by exact_mod_cast hmn)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have key := log_f_le m r hm hr
  rw [h] at key
  calc _ ≤ _ := key
    _ ≤ 2 * (m * log n) + m * log n := by
        have a : (m : ℝ) ≤ m * log n := by nlinarith
        have b : ((m : ℝ) + 1) / 2 * log (m + 1) ≤ m * log n :=
          mul_le_mul (by linarith) hl (log_nonneg (by linarith)) (by linarith)
        linarith
    _ ≤ _ := by
        have : (m : ℝ) * log n ≤ 3 / 2 * √n * log n := mul_le_mul_of_nonneg_right hsq (by linarith)
        have : 0 ≤ √n * log n := by positivity
        linarith

lemma log_f_nonneg (n : ℕ) : 0 ≤ log (f n) := by
  refine log_nonneg (le_trans ?_ (sqrt_le_f n))
  rw [Real.one_le_sqrt]
  linarith [(by positivity : (0 : ℝ) ≤ n)]

theorem atkinson :
    (fun n ↦ log (f n)) ≪ (fun n ↦ (n : ℝ) ^ (1 / 2 : ℝ) * log n) := by
  refine Asymptotics.IsBigO.of_bound 5 ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [Real.norm_of_nonneg (log_f_nonneg n), ← Real.sqrt_eq_rpow]
  exact (log_f_le' hn).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

theorem nthRoot_tendsto : Tendsto (fun n : ℕ ↦ f n ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => 5 * (log n / (n : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul 5
  have h1 : Tendsto (fun n : ℕ => log (f n) / n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (log_f_nonneg n) (by positivity))
      ?_ h0
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_iff₀ hp, ← Real.sqrt_eq_rpow]
    refine (log_f_le' hn).trans (le_of_eq ?_)
    have := Real.sqrt_pos.2 hp
    field_simp
    rw [Real.sq_sqrt hp.le, mul_comm]
  have h2 := (Real.continuous_exp.tendsto 0).comp h1
  rw [Real.exp_zero] at h2
  refine h2.congr fun n => ?_
  have : 0 < f n := (Real.sqrt_pos.2 (by positivity)).trans_le (sqrt_le_f n)
  rw [Function.comp, Real.rpow_def_of_pos this, mul_one_div]

end E256

example : type_of% @Erdos256.erdos_256.variants.atkinson := @E256.atkinson
example : type_of% @Erdos256.erdos_256.variants.nthRoot_tendsto := @E256.nthRoot_tendsto

#print axioms E256.atkinson
#print axioms E256.nthRoot_tendsto
