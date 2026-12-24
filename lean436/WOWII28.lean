import FormalConjecturesUtil
import FormalConjectures.WrittenOnTheWallII.GraphConjecture28

/-!
# Written on the Wall II, Conjecture 28: a counterexample

Upstream statement: `FormalConjectures/WrittenOnTheWallII/GraphConjecture28.lean` (google-deepmind
/formal-conjectures, `main`, Dec 2026). The theorem statement below is copied verbatim.

Counterexample (from the upstream docstring): vertices `0, …, 7`, edges
`02 04 06 07 13 15 16 17 24 26 27 35 36 37 46 57`. The sets `{0, 2, 4, 6}` and `{1, 3, 5, 7}` are
cliques, so an induced bipartite subgraph has at most two vertices in each, giving `b ≤ 4`.
The minimum-degree vertices are `{4, 5}` (degree 3) at distance 3, and the maximum-degree vertices
are `{6, 7}` (degree 5) at distance 2, so the left side is at least `3 + 2^{1/4} > 4`.
-/

namespace WrittenOnTheWallII.GraphConjecture28

open SimpleGraph

namespace Proof

/-- Edge list of the counterexample. -/
def edges : List (ℕ × ℕ) :=
  [(0, 2), (0, 4), (0, 6), (0, 7), (1, 3), (1, 5), (1, 6), (1, 7), (2, 4), (2, 6), (2, 7),
    (3, 5), (3, 6), (3, 7), (4, 6), (5, 7)]

def adjB (a b : Fin 8) : Bool :=
  decide ((a.val, b.val) ∈ edges ∨ (b.val, a.val) ∈ edges)

def H : SimpleGraph (Fin 8) where
  Adj a b := adjB a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel H.Adj := fun a b => inferInstanceAs (Decidable (adjB a b = true))

lemma connected : H.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  have h07 : H.Adj 0 7 := by decide
  fin_cases v
  · exact Reachable.refl _
  · exact h07.reachable.trans (show H.Adj 7 1 by decide).reachable
  · exact (show H.Adj 0 2 by decide).reachable
  · exact h07.reachable.trans (show H.Adj 7 3 by decide).reachable
  · exact (show H.Adj 0 4 by decide).reachable
  · exact h07.reachable.trans (show H.Adj 7 5 by decide).reachable
  · exact (show H.Adj 0 6 by decide).reachable
  · exact h07.reachable

lemma degrees : ∀ v : Fin 8, H.degree v = [4, 4, 4, 4, 3, 3, 5, 5].getD v.val 0 := by
  decide

lemma minDegree_eq : H.minDegree = 3 := by
  apply le_antisymm
  · have := H.minDegree_le_degree 4
    rw [degrees] at this
    simpa using this
  · apply le_minDegree_of_forall_le_degree
    intro v; rw [degrees]; fin_cases v <;> decide

lemma maxDegree_eq : H.maxDegree = 5 := by
  apply le_antisymm
  · apply maxDegree_le_of_forall_degree_le
    intro v; rw [degrees]; fin_cases v <;> decide
  · have := H.degree_le_maxDegree 6
    rw [degrees] at this
    simpa using this

/-- No walk of length at most 2 from `4` to `5`. -/
lemma three_le_dist_four_five : 3 ≤ H.dist 4 5 := by
  obtain ⟨p, hp⟩ := connected.exists_walk_length_eq_dist (4 : Fin 8) 5
  rw [← hp]
  have hnot1 : ¬ H.Adj 4 5 := by decide
  have hnot2 : ∀ w, ¬ (H.Adj 4 w ∧ H.Adj w 5) := by decide
  match p with
  | .cons h .nil => exact absurd h hnot1
  | .cons h (.cons h' .nil) => exact absurd ⟨h, h'⟩ (hnot2 _)
  | .cons _ (.cons _ (.cons _ _)) => simp

/-- `6` and `7` are distinct and non-adjacent. -/
lemma two_le_dist_six_seven : 2 ≤ H.dist 6 7 := by
  obtain ⟨p, hp⟩ := connected.exists_walk_length_eq_dist (6 : Fin 8) 7
  rw [← hp]
  have hnot1 : ¬ H.Adj 6 7 := by decide
  match p with
  | .cons h .nil => exact absurd h hnot1
  | .cons _ (.cons _ _) => simp

/-- `{0,2,4,6}` and `{1,3,5,7}` are cliques. -/
lemma clique_parity : ∀ u v : Fin 8, u ≠ v → u.val % 2 = v.val % 2 → H.Adj u v := by
  decide

lemma b_le : H.b ≤ 4 := by
  unfold b largestInducedBipartiteSubgraphSize
  have : sSup {n | ∃ s : Finset (Fin 8), (H.induce s).IsBipartite ∧ s.card = n} ≤ 4 := by
    apply csSup_le'
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨c, hc⟩ := (induce_isBipartite_iff_exists_coloring H s).mp hs
    have part : ∀ r : ℕ, (s.filter fun v => v.val % 2 = r).card ≤ 2 := by
      intro r
      calc (s.filter fun v => v.val % 2 = r).card ≤ (Finset.univ : Finset (Fin 2)).card := by
            apply Finset.card_le_card_of_injOn c (fun _ _ => Finset.mem_univ _)
            intro u hu v hv huv
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
            by_contra hne
            exact hc u hu.1 v hv.1 (clique_parity u v hne (hu.2.trans hv.2.symm)) huv
        _ = 2 := by simp
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := s) (fun v : Fin 8 => v.val % 2 = 0)
    have hneg : (s.filter fun v : Fin 8 => ¬ v.val % 2 = 0) =
        s.filter fun v : Fin 8 => v.val % 2 = 1 := by
      apply Finset.filter_congr
      intro v _
      omega
    rw [hneg] at hsplit
    have h0 := part 0
    have h1 := part 1
    omega
  exact_mod_cast this

end Proof

open Proof in
open scoped Classical in
theorem conjecture28.proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
      let dA := sInf {d | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.dist u v = d}
      let dM := sInf {d | ∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ G.dist u v = d}
      (dA : ℝ) + (dM : ℝ) ^ (1 / 4 : ℝ) ≤ G.b := by
  intro h
  have hmain := h (Fin 8) H connected
  simp only [minDegree_eq, maxDegree_eq] at hmain
  have hA : (Finset.univ.filter fun v : Fin 8 => H.degree v = 3) = {4, 5} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, degrees]; fin_cases v <;> decide
  have hM : (Finset.univ.filter fun v : Fin 8 => H.degree v = 5) = {6, 7} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, degrees]; fin_cases v <;> decide
  rw [hA, hM] at hmain
  have hdA : 3 ≤ sInf {d | ∃ u ∈ ({4, 5} : Finset (Fin 8)), ∃ v ∈ ({4, 5} : Finset (Fin 8)),
      u ≠ v ∧ H.dist u v = d} := by
    refine le_csInf ⟨H.dist 4 5, 4, by simp, 5, by simp, by decide, rfl⟩ ?_
    rintro _ ⟨u, hu, v, hv, huv, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact three_le_dist_four_five
    · rw [SimpleGraph.dist_comm]; exact three_le_dist_four_five
    · exact absurd rfl huv
  have hdM : 2 ≤ sInf {d | ∃ u ∈ ({6, 7} : Finset (Fin 8)), ∃ v ∈ ({6, 7} : Finset (Fin 8)),
      u ≠ v ∧ H.dist u v = d} := by
    refine le_csInf ⟨H.dist 6 7, 6, by simp, 7, by simp, by decide, rfl⟩ ?_
    rintro _ ⟨u, hu, v, hv, huv, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact two_le_dist_six_seven
    · rw [SimpleGraph.dist_comm]; exact two_le_dist_six_seven
    · exact absurd rfl huv
  set dA := sInf {d | ∃ u ∈ ({4, 5} : Finset (Fin 8)), ∃ v ∈ ({4, 5} : Finset (Fin 8)),
      u ≠ v ∧ H.dist u v = d}
  set dM := sInf {d | ∃ u ∈ ({6, 7} : Finset (Fin 8)), ∃ v ∈ ({6, 7} : Finset (Fin 8)),
      u ≠ v ∧ H.dist u v = d}
  have h3 : (3 : ℝ) ≤ dA := by exact_mod_cast hdA
  have h2 : (2 : ℝ) ≤ dM := by exact_mod_cast hdM
  have hpow : (1 : ℝ) < (dM : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_lt_rpow (by linarith) (by norm_num)
  have hb := b_le
  linarith



end WrittenOnTheWallII.GraphConjecture28

/-- 与上游原题语句完全一致(由 Lean 核对)。 -/
example : type_of% @WrittenOnTheWallII.GraphConjecture28.conjecture28 := @WrittenOnTheWallII.GraphConjecture28.conjecture28.proof

#print axioms WrittenOnTheWallII.GraphConjecture28.conjecture28.proof
