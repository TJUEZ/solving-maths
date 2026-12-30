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
# Erdős Problem 644 for six members: $f(k, 6) = k$

A family $\mathcal F$ of finite sets has *property $(r, 2)$* if every subfamily of at most $r$
members has a transversal (a set of points meeting every member) of at most two points. Let
$f(k, r)$ be the largest transversal number of a $k$-uniform family with property $(r, 2)$:
the least $b$ such that every such family has a transversal of at most $b$ points.

Erdős, Fon-Der-Flaass, Kostochka and Tuza [EFKT92] proved $f(k, 6) = k$ for every $k \ge 2$.
This file states that theorem. `Erdos644Solution.lean` proves it.

Conventions, all as in formal-conjectures and in the recent literature (for example [Has26]):

* The members of $\mathcal F$ are `Finset`s of a type `V : Type`. The family itself may be
  infinite.
* Property $(6, 2)$ is required of every finite subfamily with *at most* six members. So a family
  with fewer than six members must itself have a transversal of at most two points.
* `Hypergraph.subfamilyTransversalBound k 6 2` is an infimum in `ℕ∞`. It would be `⊤` if no
  finite bound existed. The equation `= k` says two things. Every $k$-uniform family with
  property $(6, 2)$ has a transversal of at most $k$ points. For every $b < k$, some $k$-uniform
  family with property $(6, 2)$ has no transversal of at most $b$ points.
* The hypothesis $k \ge 2$ is needed: $f(1, 6) = 2$. Two distinct singletons have property
  $(6, 2)$ and need two points, and three distinct singletons violate it.

The two definitions and the statement are copied verbatim from google-deepmind/formal-conjectures,
commit 9e65053d426dfe6967822a57e05a82ccb234c328. Only the docstrings are expanded, and the
`@[category]` and `@[AMS]` attributes are dropped. The sources are:

* `Set.HasFiniteTransversal`: `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`;
* `Hypergraph.subfamilyTransversalBound`:
  `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Extremal.lean`;
* `Erdos644.erdos_644.variants.r_eq_six`: `FormalConjectures/ErdosProblems/644.lean`.

## References

* [EFKT92] P. Erdős, D. Fon-Der-Flaass, A. V. Kostochka and Zs. Tuza, *Small transversals in
  uniform hypergraphs*, Siberian Adv. Math. (1992), 82–88.
* [Erdős Problem 644] https://www.erdosproblems.com/644
* [Has26] K. Hashimoto, *Bounds and exact values for 2-transversals in uniform hypergraphs with
  property (7, 2)*, preprint, December 2026, doi:10.5281/zenodo.25223344. Section 1 restates
  the values of [EFKT92], including $f(k, 6) = k$ for $k \ge 2$, under the convention above.
-/

@[expose] public section

namespace Set

/-- `F.HasFiniteTransversal k`: some finite set `S` of at most `k` points of `V` meets every
member of the family `F`. Such an `S` is a transversal (hitting set) of `F` of size at most
`k`. -/
def HasFiniteTransversal {V : Type*} (F : Set (Finset V)) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧ ∀ e ∈ F, ∃ v ∈ S, v ∈ e

end Set

namespace Hypergraph

/-- `subfamilyTransversalBound k q a` is the least natural number `b` with the following
property, as an element of `ℕ∞` (it is `⊤` if no natural number has the property).

For every type `V` and every family `F` of `k`-element finite subsets of `V`, finite or
infinite: if every finite subfamily `E ⊆ F` with at most `q` members has a transversal of at
most `a` points, then `F` has a transversal of at most `b` points.

For `a = 2` and `q = r` this is the function `f(k, r)` of Erdős Problem 644. -/
noncomputable def subfamilyTransversalBound (k q a : ℕ) : ℕ∞ :=
  ⨅ (b : ℕ) (_ : ∀ (V : Type) (F : Set (Finset V)),
    (∀ e ∈ F, e.card = k) →
    (∀ E : Finset (Finset V), (↑E : Set _) ⊆ F → E.card ≤ q →
      (E : Set (Finset V)).HasFiniteTransversal a) → F.HasFiniteTransversal b), (b : ℕ∞)

end Hypergraph

namespace Erdos644

/-- **Erdős–Fon-Der-Flaass–Kostochka–Tuza [EFKT92].** For every `k ≥ 2`, `f(k, 6) = k`.

1. Let `F` be a family of `k`-element sets in which any at most six members can be met by two
   points. Then some `k` points meet every member of `F`.
2. For every `b < k`, some such family cannot be met by `b` points. -/
theorem erdos_644.variants.r_eq_six (k : ℕ) (hk : 2 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 6 2 = (k : ℕ∞) := by
  sorry

end Erdos644
