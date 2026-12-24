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
# Discs in the lemniscate of $z^n - 1$ (Erdős Problem 1039)

For $f(z) = \prod_{i=1}^n (z - z_i)$ let $\rho(f)$ be the radius of the largest disc contained in
$\{z : \lvert f(z)\rvert < 1\}$. Erdős, Herzog and Piranian asked whether $\rho(f) \gg 1/n$ whenever all
$\lvert z_i\rvert \le 1$. That question is **not** addressed here; a proof was
claimed in 2026 and is formalized in https://github.com/KitaKen1/erdos1039-lean, which also contains an
earlier Lean proof of the bound below. The result here is the upper bound
$\rho(z^n - 1) \le \pi/(2n)$, which shows that $1/n$ would be the best possible order.

The definition `ρ` and the statement `erdos_1039.variants.roots_of_unity` are copied from
`FormalConjectures/ErdosProblems/1039.lean` in google-deepmind/formal-conjectures at commit
5f2098d5aa4410777edbbc2d49b5b8671eec7835, without the `@[category]` attribute.

* [EHP58] P. Erdős, F. Herzog and G. Piranian, *Metric properties of polynomials*,
  J. Analyse Math. 6 (1958), 125–148.
-/

namespace Erdos1039

/-- The radius $\rho$ of the largest open disc contained in $\{w : \lvert\prod_i (w - z_i)\rvert < 1\}$.
-/
noncomputable def ρ {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ c : ℂ, Metric.ball c r ⊆ {w : ℂ | ‖∏ i, (w - z i)‖ < 1}}

/-- Every open disc contained in the lemniscate $\{w : \lvert w^n - 1\rvert < 1\}$, $n \ge 1$, has radius at
most $(\pi/2)/n$. In particular the supremum defining `ρ` in the next theorem is over a set that is
bounded above, so that theorem does not hold merely because `sSup` of an unbounded set is `0`. -/
theorem disc_radius_le (n : ℕ) (hn : 1 ≤ n) (c : ℂ) (r : ℝ)
    (h : Metric.ball c r ⊆ {w : ℂ | ‖w ^ n - 1‖ < 1}) : r ≤ Real.pi / 2 / n := by
  sorry

/-- Erdős, Herzog and Piranian [EHP58]: for $f(z) = z^n - 1$, $\rho(f) \le (\pi/2)/n$. Here the
$z_i$ are the $n$-th roots of unity. So $1/n$ would be the right order. -/
theorem erdos_1039.variants.roots_of_unity (n : ℕ) (hn : 1 ≤ n) :
    ρ (fun i : Fin n => Complex.exp (2 * Real.pi * Complex.I * i / n)) ≤ Real.pi / 2 / n := by
  sorry

end Erdos1039
