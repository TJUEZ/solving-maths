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

Attribution and changes (Apache License 2.0, section 4):
* The definitions `SimpleGraph.wienerIndex`, `SoltesProblem.IsSoltesVertex` and the statement
  `SoltesProblem.soltes_problem.variants.dense` are copied from google-deepmind/formal-conjectures,
  commit 374e25f372e307c1ba4b994f8cceec6167619b39 (Copyright The Formal Conjectures Authors),
  files `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/WienerIndex.lean` and
  `FormalConjectures/Paper/SoltesProblem.lean`. The `@[category]` and `@[AMS]` attributes of the
  statement are dropped.
* The proof, namespace `SoltesDense`, is new (TJUEZ/solving-maths, file `lean436/SoltesDense.lean`,
  commit ca81831719be271ffc23cfca1bac7234cdd9c018, 2027-01-01). It is copied unchanged. Only that
  file's import line, its module documentation and its two trailing check commands are left out.
-/
module

public import Mathlib

/-!
# Proof that dense graphs have no Šoltés vertex

The definitions and the statement are identical to `SoltesDenseChallenge.lean`, which explains them.

Knor, Majstorović and Škrekovski [KMS18] proved that a graph with $n$ vertices and minimum degree
$\delta \ge n / 2$ has no Šoltés vertex. The proof below was not taken from their paper. Let `G`
have `n` vertices and minimum degree `δ` with `n ≤ 2 δ`, and let `v` be a vertex.

1. `two_le_card_common`: two distinct non-adjacent vertices `x` and `y` have at least two common
   neighbours. Indeed `N(x) ∪ N(y)` contains neither `x` nor `y`, so
   `|N(x) ∩ N(y)| = deg x + deg y - |N(x) ∪ N(y)| ≥ 2 δ - (n - 2) ≥ 2`.
2. `dist_induce_compl`: deleting `v` changes no distance between the other vertices. Two distinct
   such vertices are either adjacent, at distance `1` in `G` and in `G - v`, or by step 1 they
   have a common neighbour `w ≠ v`, and then they are at distance `2` in both graphs
   (`dist_eq_two`).
3. `wiener_lt`: if `G` is connected and `G - v` is nonempty and keeps all distances, then
   `W(G - v) < W(G)`. The unordered pairs of vertices of `G - v` embed into those of `G` with the
   same distances. The pair `s(v, u)`, for a vertex `u ≠ v`, is not in the image, and its distance
   is positive because `G` is connected.
4. `main`: if `v` were a Šoltés vertex, `G` and `G - v` would be connected, so `G - v` would be
   nonempty, and steps 2 and 3 would give `W(G - v) < W(G)`, contradicting `W(G - v) = W(G)`.

## References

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

end SoltesProblem

namespace SoltesDense

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two distinct non-adjacent vertices with a common neighbour are at distance exactly `2`. -/
lemma dist_eq_two {α : Type*} {K : SimpleGraph α} {a b c : α} (hab : a ≠ b) (hn : ¬ K.Adj a b)
    (h1 : K.Adj a c) (h2 : K.Adj c b) : K.dist a b = 2 := by
  have hle : K.dist a b ≤ 2 := by
    simpa using K.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
  have hlt : 1 < K.dist a b :=
    Reachable.one_lt_dist_of_ne_of_not_adj ⟨Walk.cons h1 (Walk.cons h2 Walk.nil)⟩ hab hn
  omega

/-- If `n ≤ 2 δ`, two distinct non-adjacent vertices have at least two common neighbours. -/
lemma two_le_card_common (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Fintype.card V ≤ 2 * G.minDegree) {x y : V} (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    2 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card := by
  have hx := G.minDegree_le_degree x
  have hy := G.minDegree_le_degree y
  rw [← card_neighborFinset_eq_degree] at hx hy
  have hu := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
  have hyn : y ∉ G.neighborFinset x ∪ G.neighborFinset y := by
    simp only [Finset.mem_union, mem_neighborFinset, not_or]
    exact ⟨hn, G.irrefl⟩
  have hxn : x ∉ insert y (G.neighborFinset x ∪ G.neighborFinset y) := by
    simp only [Finset.mem_insert, Finset.mem_union, mem_neighborFinset, not_or]
    exact ⟨hxy, G.irrefl, fun h' => hn h'.symm⟩
  have hc := Finset.card_le_univ (insert x (insert y (G.neighborFinset x ∪ G.neighborFinset y)))
  rw [Finset.card_insert_of_notMem hxn, Finset.card_insert_of_notMem hyn] at hc
  omega

/-- If `n ≤ 2 δ`, deleting a vertex does not change any distance between the remaining
vertices. -/
lemma dist_induce_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Fintype.card V ≤ 2 * G.minDegree) (v : V) (x y : ({v}ᶜ : Set V)) :
    (G.induce ({v}ᶜ : Set V)).dist x y = G.dist x y := by
  by_cases hxy : x = y
  · subst hxy
    simp
  by_cases hadj : G.Adj x y
  · rw [dist_eq_one_iff_adj.mpr hadj, dist_eq_one_iff_adj.mpr (induce_adj.mpr hadj)]
  · have hxy' : (x : V) ≠ y := fun h' => hxy (Subtype.ext h')
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (two_le_card_common G h hxy' hadj) v
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
    have hw' : w ∈ ({v}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hwv
    rw [dist_eq_two hxy' hadj hw.1 hw.2.symm,
      dist_eq_two (K := G.induce ({v}ᶜ : Set V)) (c := ⟨w, hw'⟩) hxy
        (fun h' => hadj (induce_adj.mp h')) (induce_adj.mpr hw.1) (induce_adj.mpr hw.2.symm)]

/-- If `G` is connected, `G - v` is nonempty and distance-preserving, then
`W(G - v) < W(G)`. -/
lemma wiener_lt (G : SimpleGraph V) (v : V) (hG : G.Connected) (hne : Nonempty ({v}ᶜ : Set V))
    (hd : ∀ x y : ({v}ᶜ : Set V), (G.induce ({v}ᶜ : Set V)).dist x y = G.dist x y) :
    wienerIndex (G.induce ({v}ᶜ : Set V)) < wienerIndex G := by
  obtain ⟨u⟩ := hne
  let f : Sym2 V → ℕ := Sym2.lift ⟨fun a b ↦ G.dist a b, fun _ _ ↦ dist_comm⟩
  let e : Sym2 ({v}ᶜ : Set V) ↪ Sym2 V := (Function.Embedding.subtype _).sym2Map
  have h1 : wienerIndex (G.induce ({v}ᶜ : Set V)) = ∑ z ∈ Finset.univ.map e, f z := by
    rw [Finset.sum_map]
    unfold SimpleGraph.wienerIndex
    refine Finset.sum_congr rfl fun z _ => ?_
    induction z using Sym2.ind with
    | h a b => simp [f, e, hd]
  have h2 : wienerIndex G = ∑ z, f z := rfl
  rw [h1, h2]
  refine Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (i := s(v, u)) (Finset.mem_univ _)
    ?_ ?_ (fun _ _ _ => Nat.zero_le _)
  · rw [Finset.mem_map]
    rintro ⟨z, -, hz⟩
    have hv : v ∈ e z := by
      rw [hz]
      exact Sym2.mem_mk_left v u
    simp only [e, Function.Embedding.sym2Map_apply, Sym2.mem_map,
      Function.Embedding.coe_subtype] at hv
    obtain ⟨a, -, ha⟩ := hv
    exact (Set.mem_compl_singleton_iff.mp a.2) ha
  · simp only [f, Sym2.lift_mk]
    exact hG.pos_dist_of_ne (fun h' => (Set.mem_compl_singleton_iff.mp u.2) h'.symm)

/-- The upstream statement `SoltesProblem.soltes_problem.variants.dense`. -/
theorem main (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Fintype.card V ≤ 2 * G.minDegree) (v : V) : ¬ SoltesProblem.IsSoltesVertex G v := by
  rintro ⟨hG, hH, hW⟩
  have hlt := wiener_lt G v hG hH.nonempty (dist_induce_compl G h v)
  exact (ne_of_lt hlt) hW

end SoltesDense

namespace SoltesProblem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Knor, Majstorović and Škrekovski [KMS18], see [KST23, Theorem 41]: a graph on $n$ vertices with
minimum degree at least $n / 2$ has no Šoltés vertex. -/
theorem soltes_problem.variants.dense (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Fintype.card V ≤ 2 * G.minDegree) (v : V) : ¬ IsSoltesVertex G v :=
  SoltesDense.main G h v

end SoltesProblem
