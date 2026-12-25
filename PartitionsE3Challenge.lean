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
# The Ballantine–Beck–Merca inequality $o_3(n) \ge d_3(n)$ for all $n \ge 21$

For a partition $\lambda$ of $n$, let $\mathrm{pre}_3(\lambda)$ be the multiset of products of three parts
of $\lambda$ taken from distinct positions. As $\lambda$ runs over all partitions of $n$, let $o_3(n)$ be the
number of different multisets $\mathrm{pre}_3(\lambda)$ with only odd elements, and $d_3(n)$ the number with
pairwise distinct elements. For products of one part instead of three, Euler's theorem gives equality.
Ballantine, Beck and Merca conjectured $o_3(n) \ge d_3(n)$ for $n \ge 21$ (Conjecture 1 (ii) of [BBM24]).
The theorem below is the full conjecture. It fails at
$n = 18$, where $d_3 = 45$ and $o_3 = 42$.

The definitions and the statement are copied from
`FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean` in google-deepmind/formal-conjectures at
commit 5f2098d5aa4410777edbbc2d49b5b8671eec7835, with the namespace `Arxiv.«2408.13346»` renamed to
`Arxiv2408_13346` and without the `@[category]` attribute.

* [BBM24] C. Ballantine, G. Beck and M. Merca, *Partitions and elementary symmetric polynomials — an
  experimental approach*, https://arxiv.org/abs/2408.13346
-/

namespace Arxiv2408_13346

/-- $\mathrm{pre}_j(\lambda)$: the multiset of products of $j$ parts of $\lambda$ chosen at
distinct positions, that is, the monomials of $e_j$ evaluated at the parts of $\lambda$. -/
def pre (j : ℕ) {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  (p.parts.powersetCard j).map Multiset.prod

/-- $o_j(n)$: the number of elements of $\mathrm{pre}_j(\mathcal P(n))$ with only odd parts. -/
noncomputable def oddCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ ∀ x ∈ m, Odd x}.ncard

/-- $d_j(n)$: the number of elements of $\mathrm{pre}_j(\mathcal P(n))$ with distinct parts. -/
noncomputable def distinctCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ m.Nodup}.ncard

/-- **Conjecture 1 (ii)** of Ballantine, Beck and Merca: $o_3(n) \ge d_3(n)$ for every $n \ge 21$. -/
theorem oddCount_three_ge_distinctCount_three (n : ℕ) (hn : 21 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  sorry

end Arxiv2408_13346
