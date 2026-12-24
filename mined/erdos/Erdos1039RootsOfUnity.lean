/-
Erdős Problem 1039, variant `roots_of_unity` (Erdős–Herzog–Piranian 1958):
for `f(z) = z^n - 1` the largest open disc contained in the lemniscate `{|f| < 1}` has
radius at most `(π/2)/n`.

The statement and the definition of `ρ` are copied verbatim from upstream
google-deepmind/formal-conjectures `main`, file `FormalConjectures/ErdosProblems/1039.lean`
(the file is newer than the locally built formal-conjectures snapshot, so it is reproduced here).

Proof idea (elementary).
* `∏ i, (w - ζ^i) = w^n - 1` for the `n`-th roots of unity.
* Let `B(c, r) ⊆ {w : ‖w^n - 1‖ < 1}`.
  (A) Rotating `c` by an angle `ψ` with `|ψ| ≤ π/(2n)` gives a point `w` with `Re (w^n) = 0`,
      hence `‖w^n - 1‖ ≥ 1`, so `w ∉ B(c, r)` and `r ≤ ‖w - c‖ ≤ ‖c‖ |ψ| ≤ ‖c‖ π/(2n)`.
  (B) Every `u` in the lemniscate has `‖u‖^n < 2`. If `r > π/(2n)` then `‖c‖ > 1`, and the
      point `u = c (1 + r'/‖c‖)` with `π/(2n) < r' < r` lies in the disc but has
      `‖u‖ = ‖c‖ + r' > 1 + 1/n`, so `‖u‖^n > (1 + 1/n)^n ≥ 2`, a contradiction.
-/
import FormalConjecturesUtil

/-! Formal proof of `Erdos1039.erdos_1039.variants.roots_of_unity`. -/

namespace Erdos1039

/-- The radius $\rho$ of the largest open disc contained in $\{w : \lvert\prod_i (w - z_i)\rvert < 1\}$.
(verbatim from upstream) -/
noncomputable def ρ {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ c : ℂ, Metric.ball c r ⊆ {w : ℂ | ‖∏ i, (w - z i)‖ < 1}}

/-- The upstream statement of `erdos_1039.variants.roots_of_unity`, verbatim. -/
def UpstreamRootsOfUnity : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n),
    ρ (fun i : Fin n => Complex.exp (2 * Real.pi * Complex.I * i / n)) ≤ Real.pi / 2 / n

open Complex

/-- The product over the `n`-th roots of unity. -/
lemma prod_roots_of_unity (n : ℕ) (hn : 1 ≤ n) (w : ℂ) :
    ∏ i : Fin n, (w - Complex.exp (2 * Real.pi * Complex.I * i / n)) = w ^ n - 1 := by
  have hn0 : 0 < n := hn
  have hζ := Complex.isPrimitiveRoot_exp n hn0.ne'
  have h := X_pow_sub_C_eq_prod hζ hn0 (α := (1 : ℂ)) (a := 1) (one_pow n)
  have h2 := congrArg (Polynomial.eval w) h
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, mul_one] at h2
  rw [h2, Finset.prod_range (fun i => w - Complex.exp (2 * Real.pi * Complex.I / n) ^ i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Complex.exp_nat_mul]
  congr 2
  ring

/-- Key geometric lemma: a disc inside `{w : ‖w^n - 1‖ < 1}` has radius at most `π/(2n)`. -/
lemma radius_le (n : ℕ) (hn : 1 ≤ n) (c : ℂ) (r : ℝ)
    (h : Metric.ball c r ⊆ {w : ℂ | ‖w ^ n - 1‖ < 1}) : r ≤ Real.pi / 2 / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set x : ℝ := Real.pi / 2 / n with hxdef
  have hxpos : 0 < x := by positivity
  have hx1 : 1 / (n : ℝ) ≤ x := by
    rw [hxdef, div_le_div_iff_of_pos_right hnpos]
    linarith [Real.pi_gt_three]
  -- Step A: rotate `c` so that `Re (w^n) = 0`.
  set α : ℝ := arg (c ^ n) with hαdef
  have hα1 : α ≤ Real.pi := arg_le_pi _
  have hα2 : -Real.pi < α := neg_pi_lt_arg _
  set θ : ℝ := if 0 ≤ α then Real.pi / 2 else -(Real.pi / 2) with hθdef
  have hθ : |θ - α| ≤ Real.pi / 2 := by
    rw [abs_le]
    by_cases h0 : 0 ≤ α
    · simp only [hθdef, if_pos h0]; constructor <;> linarith
    · simp only [hθdef, if_neg h0]; push Not at h0; constructor <;> linarith
  have hcos : Real.cos θ = 0 := by
    by_cases h0 : 0 ≤ α
    · simp [hθdef, if_pos h0, Real.cos_pi_div_two]
    · simp [hθdef, if_neg h0, Real.cos_pi_div_two]
  set ψ : ℝ := (θ - α) / n with hψdef
  have hψ : |ψ| ≤ x := by
    rw [hψdef, abs_div, abs_of_pos hnpos, hxdef]
    exact div_le_div_of_nonneg_right hθ hnpos.le
  set w : ℂ := c * Complex.exp (ψ * I) with hwdef
  have hw : w ^ n = ((‖c ^ n‖ : ℝ) : ℂ) * Complex.exp (θ * I) := by
    have hnψ : (n : ℝ) * ψ = θ - α := by
      rw [hψdef]; field_simp
    have hnψC : (n : ℂ) * (ψ : ℂ) = (θ : ℂ) - (α : ℂ) := by exact_mod_cast hnψ
    calc w ^ n = c ^ n * Complex.exp (ψ * I) ^ n := by rw [hwdef, mul_pow]
      _ = (((‖c ^ n‖ : ℝ) : ℂ) * Complex.exp (α * I)) * Complex.exp (n * (ψ * I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I, Complex.exp_nat_mul]
      _ = ((‖c ^ n‖ : ℝ) : ℂ) * Complex.exp (α * I + n * (ψ * I)) := by
          rw [Complex.exp_add]; ring
      _ = ((‖c ^ n‖ : ℝ) : ℂ) * Complex.exp (θ * I) := by
          congr 2
          rw [← mul_assoc, hnψC]; ring
  have hre : (w ^ n).re = 0 := by
    rw [hw, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hcos, mul_zero]
  have hwS : ¬ ‖w ^ n - 1‖ < 1 := by
    have h1 := Complex.abs_re_le_norm (w ^ n - 1)
    rw [Complex.sub_re, hre, Complex.one_re] at h1
    norm_num at h1
    linarith
  have hwball : w ∉ Metric.ball c r := fun hm => hwS (h hm)
  have hdist : r ≤ ‖w - c‖ := by
    rw [Metric.mem_ball, not_lt, dist_eq_norm] at hwball
    exact hwball
  have hwc : ‖w - c‖ ≤ ‖c‖ * x := by
    have : w - c = c * (Complex.exp (I * ψ) - 1) := by
      rw [hwdef, mul_comm (ψ : ℂ) I]; ring
    rw [this, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
    calc ‖Complex.exp (I * ψ) - 1‖ ≤ ‖ψ‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = |ψ| := Real.norm_eq_abs ψ
      _ ≤ x := hψ
  have hA : r ≤ ‖c‖ * x := hdist.trans hwc
  -- Step B: radial argument.
  by_contra hcon
  push Not at hcon
  have hR : 1 < ‖c‖ := by
    by_contra hR; push Not at hR
    have : ‖c‖ * x ≤ x := by nlinarith
    linarith
  have hcpos : 0 < ‖c‖ := by linarith
  set r' : ℝ := (x + r) / 2 with hr'def
  have hr'1 : x < r' := by rw [hr'def]; linarith
  have hr'2 : r' < r := by rw [hr'def]; linarith
  have hr'pos : 0 < r' := by linarith
  have hq : 0 < r' / ‖c‖ := div_pos hr'pos hcpos
  set u : ℂ := c + (((r' / ‖c‖ : ℝ)) : ℂ) * c with hudef
  have hu_norm : ‖u‖ = ‖c‖ + r' := by
    have : u = (((1 + r' / ‖c‖ : ℝ)) : ℂ) * c := by
      rw [hudef]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0 : ℝ) < 1 + r' / ‖c‖)]
    field_simp
  have hu_dist : ‖u - c‖ = r' := by
    have : u - c = (((r' / ‖c‖ : ℝ)) : ℂ) * c := by rw [hudef]; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hq]
    field_simp
  have hu : u ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm, hu_dist]; exact hr'2
  have huS : ‖u ^ n - 1‖ < 1 := h hu
  have hun : ‖u‖ ^ n < 2 := by
    have : ‖u ^ n‖ ≤ ‖u ^ n - 1‖ + ‖(1 : ℂ)‖ := by
      calc ‖u ^ n‖ = ‖(u ^ n - 1) + 1‖ := by ring_nf
        _ ≤ ‖u ^ n - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    rw [norm_pow] at this
    simp at this
    linarith
  have hbig : 1 + 1 / (n : ℝ) < ‖u‖ := by rw [hu_norm]; linarith
  have hb : (2 : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ n := by
    have h1 := one_add_mul_le_pow (a := 1 / (n : ℝ)) (by
      have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      linarith) n
    have h2 : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
    rw [h2] at h1
    linarith
  have hpow : (1 + 1 / (n : ℝ)) ^ n < ‖u‖ ^ n :=
    pow_lt_pow_left₀ hbig (by positivity) (by omega)
  linarith

/-- **Erdős Problem 1039, variant `roots_of_unity`** (Erdős–Herzog–Piranian). -/
theorem erdos_1039.variants.roots_of_unity (n : ℕ) (hn : 1 ≤ n) :
    ρ (fun i : Fin n => Complex.exp (2 * Real.pi * Complex.I * i / n)) ≤ Real.pi / 2 / n := by
  unfold ρ
  apply csSup_le
  · exact ⟨0, 0, by simp⟩
  · rintro r ⟨c, hc⟩
    refine radius_le n hn c r fun w hw => ?_
    have h := hc hw
    simp only [Set.mem_ofPred_eq] at h ⊢
    rwa [prod_roots_of_unity n hn w] at h

/-- The proven statement is exactly the upstream one. -/
example : UpstreamRootsOfUnity := erdos_1039.variants.roots_of_unity

example : type_of% @erdos_1039.variants.roots_of_unity := erdos_1039.variants.roots_of_unity

end Erdos1039

#print axioms Erdos1039.erdos_1039.variants.roots_of_unity
