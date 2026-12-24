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

@[expose] public section

/-!
# Proof that $\rho(z^n - 1) \le \pi/(2n)$

Let `B(c, r)` lie in $\{w : \lvert w^n - 1\rvert < 1\}$.

* Rotating `c` about the origin by some angle of size at most $\pi/(2n)$ gives a point `w` with
  $\operatorname{Re}(w^n) = 0$, hence $\lvert w^n - 1\rvert \ge 1$ and `w` is not in the disc. So
  $r \le \lvert w - c\rvert \le \lvert c\rvert\pi/(2n)$.
* Every point `u` of the disc has $\lvert u\rvert^n < 2$. If $r > \pi/(2n)$, the first step gives
  $\lvert c\rvert > 1$, and the disc contains a point `u` on the ray through `c` with
  $\lvert u\rvert > 1 + 1/n$. Then $\lvert u\rvert^n > (1 + 1/n)^n \ge 2$, a contradiction.
-/

namespace Erdos1039

/-- The radius $\rho$ of the largest open disc contained in $\{w : \lvert\prod_i (w - z_i)\rvert < 1\}$.
-/
noncomputable def ρ {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ c : ℂ, Metric.ball c r ⊆ {w : ℂ | ‖∏ i, (w - z i)‖ < 1}}

open Complex in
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

open Complex in
/-- Every open disc contained in the lemniscate $\{w : \lvert w^n - 1\rvert < 1\}$, $n \ge 1$, has radius at
most $(\pi/2)/n$. In particular the supremum defining `ρ` in the next theorem is over a set that is
bounded above, so that theorem does not hold merely because `sSup` of an unbounded set is `0`. -/
theorem disc_radius_le (n : ℕ) (hn : 1 ≤ n) (c : ℂ) (r : ℝ)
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
    · simp only [hθdef, ite_eq_left h0]; constructor <;> linarith
    · simp only [hθdef, ite_eq_right h0]; push Not at h0; constructor <;> linarith
  have hcos : Real.cos θ = 0 := by
    by_cases h0 : 0 ≤ α
    · simp [hθdef, ite_eq_left h0, Real.cos_pi_div_two]
    · simp [hθdef, ite_eq_right h0, Real.cos_pi_div_two]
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

/-- Erdős, Herzog and Piranian [EHP58]: for $f(z) = z^n - 1$, $\rho(f) \le (\pi/2)/n$. Here the
$z_i$ are the $n$-th roots of unity. So $1/n$ would be the right order. -/
theorem erdos_1039.variants.roots_of_unity (n : ℕ) (hn : 1 ≤ n) :
    ρ (fun i : Fin n => Complex.exp (2 * Real.pi * Complex.I * i / n)) ≤ Real.pi / 2 / n := by
  unfold ρ
  apply csSup_le
  · exact ⟨0, 0, by simp⟩
  · rintro r ⟨c, hc⟩
    refine disc_radius_le n hn c r fun w hw => ?_
    have h := hc hw
    simp only [Set.mem_ofPred_eq] at h ⊢
    rwa [prod_roots_of_unity n hn w] at h

end Erdos1039
