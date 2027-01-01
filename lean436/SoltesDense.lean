import FormalConjectures.Paper.SoltesProblem

/-!
# Šoltés's problem: dense graphs have no Šoltés vertex

We prove `SoltesProblem.soltes_problem.variants.dense` (Knor, Majstorović and Škrekovski 2018):
if `G` has `n` vertices and minimum degree `δ` with `n ≤ 2 δ`, then no vertex `v` of `G` is a
Šoltés vertex, i.e. we never have `W(G - v) = W(G)` with `G` and `G - v` connected.

Proof.
1. Let `x ≠ y` be two vertices of `G - v`. If they are adjacent, their distance is `1` in both
   `G` and `G - v`. Otherwise `N(x) ∪ N(y)` misses `x` and `y`, so
   `|N(x) ∩ N(y)| ≥ deg x + deg y - (n - 2) ≥ 2 δ - n + 2 ≥ 2`; hence `x` and `y` have a common
   neighbour `w ≠ v`, and their distance is `2` in both `G` and `G - v`.
   So `G - v` is distance-preserving (`dist_induce_compl`).
2. The unordered pairs of `G - v` embed into the unordered pairs of `G` via `Sym2.map Subtype.val`,
   preserving distances by step 1. The pair `{v, u}` (for any vertex `u ≠ v`, which exists since
   `G - v` is connected, hence nonempty) is not in the image and has positive distance in the
   connected graph `G`. Hence `W(G - v) < W(G)` (`wiener_lt`), contradicting `W(G - v) = W(G)`.
-/

open SimpleGraph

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

example : type_of% @SoltesProblem.soltes_problem.variants.dense := @SoltesDense.main

#print axioms SoltesDense.main
