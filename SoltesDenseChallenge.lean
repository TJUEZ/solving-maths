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
# Šoltés's problem: dense graphs have no Šoltés vertex

The *Wiener index* $W(G)$ of a connected graph $G$ is the sum of the distances between all
unordered pairs of vertices. A vertex $v$ of a connected graph $G$ is a *Šoltés vertex* if
$G - v$ is connected and $W(G - v) = W(G)$. Šoltés [So91] asked for all graphs in which every
vertex is a Šoltés vertex. The cycle $C_{11}$ is the only known example, and that problem is
open.

Knor, Majstorović and Škrekovski [KMS18] proved that dense graphs have no Šoltés vertex:

**Theorem.** If $G$ has $n$ vertices and minimum degree $\delta(G) \ge n / 2$, then no vertex of
$G$ is a Šoltés vertex.

This file states that theorem as `SoltesProblem.soltes_problem.variants.dense`.
`SoltesDenseSolution.lean` proves it.

Conventions, all as in formal-conjectures:

* `G : SimpleGraph V` is a simple graph on a finite type `V` with decidable equality. The number
  of vertices $n$ is `Fintype.card V`, and $\delta(G)$ is `G.minDegree`, which needs the instance
  `[DecidableRel G.Adj]`. The hypothesis $\delta(G) \ge n / 2$ is written
  `Fintype.card V ≤ 2 * G.minDegree`. If `V` is empty the statement is vacuous, and a graph with
  one vertex does not satisfy the hypothesis.
* $G - v$ is `G.induce {v}ᶜ`, the subgraph of `G` induced on the vertices other than `v`. It is a
  graph on the subtype `{v}ᶜ` of `V`.
* `SimpleGraph.wienerIndex G` is the sum of `G.dist u w` over all unordered pairs
  `s(u, w) : Sym2 V`. The pairs `s(u, u)` contribute `0`.
* `SimpleGraph.dist` is `0` between vertices in different components, so this sum is the Wiener
  index only for connected graphs. This is why `SoltesProblem.IsSoltesVertex G v` requires `G` and
  `G - v` to be connected, in addition to `W(G - v) = W(G)`.
* The statement is `¬ IsSoltesVertex G v` for every vertex `v`.

The two definitions and the statement are copied verbatim from google-deepmind/formal-conjectures,
commit 374e25f372e307c1ba4b994f8cceec6167619b39. Only the `@[category]` and `@[AMS]` attributes of
the statement are dropped. The sources are:

* `SimpleGraph.wienerIndex`:
  `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/WienerIndex.lean`;
* `SoltesProblem.IsSoltesVertex` and `SoltesProblem.soltes_problem.variants.dense`:
  `FormalConjectures/Paper/SoltesProblem.lean`.

## References

* [So91] Ľ. Šoltés, *Transmission in graphs: a bound and vertex removing*, Math. Slovaca 41
  (1991), 11–16.
* [KMS18] M. Knor, S. Majstorović and R. Škrekovski, *Graphs preserving Wiener index upon vertex
  removal*, Appl. Math. Comput. 338 (2018), 25–32, doi:10.1016/j.amc.2018.05.047.
* [KST23] M. Knor, R. Škrekovski and A. Tepeh, *Selected topics on Wiener index*, Ars Math.
  Contemp. 24 (2024), #P4.07, arXiv:2303.11405. Theorem 41 there restates the theorem of [KMS18].
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The Wiener index of `G`, which is the sum of distances between all
pairs of vertices. -/
noncomputable def wienerIndex (G : SimpleGraph α) : ℕ :=
  ∑ uv : Sym2 α, uv.lift ⟨fun u v ↦ G.dist u v, by simp [dist_comm]⟩

end SimpleGraph

open SimpleGraph

namespace SoltesProblem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex $v$ of a connected graph $G$ is a *Šoltés vertex* if $G - v$ is connected and
$W(G - v) = W(G)$. -/
def IsSoltesVertex (G : SimpleGraph V) (v : V) : Prop :=
  G.Connected ∧ (G.induce {v}ᶜ).Connected ∧ wienerIndex (G.induce {v}ᶜ) = wienerIndex G

/-- Knor, Majstorović and Škrekovski [KMS18], see [KST23, Theorem 41]: a graph on $n$ vertices with
minimum degree at least $n / 2$ has no Šoltés vertex. -/
theorem soltes_problem.variants.dense (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Fintype.card V ≤ 2 * G.minDegree) (v : V) : ¬ IsSoltesVertex G v := by
  sorry

end SoltesProblem
