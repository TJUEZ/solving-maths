import FormalConjecturesUtil
import FormalConjectures.WrittenOnTheWallII.GraphConjecture128

/-!
# Written on the Wall II, Conjecture 128: a counterexample

Upstream statement: `FormalConjectures/WrittenOnTheWallII/GraphConjecture128.lean` (google-deepmind
/formal-conjectures, `main`, Dec 2026). The theorem statement below is copied verbatim.

Counterexample (from the upstream docstring): the double star on 6 vertices, centres `0, 1`
(adjacent), leaves `2, 3` at `0` and `4, 5` at `1`, with `X = {0, 4, 5}`. Every edge meets a
centre, so a matching has at most two edges, while the right-hand side is `min (4, 4, 3) = 3`.
-/

namespace WrittenOnTheWallII.GraphConjecture128

open SimpleGraph

namespace Proof

/-- Edge list of the double star. -/
def adjB (a b : Fin 6) : Bool :=
  decide ((a.val, b.val) ∈ [(0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 0), (1, 4), (4, 1),
    (1, 5), (5, 1)])

/-- The double star with adjacent centres `0, 1`, leaves `2, 3` at `0` and `4, 5` at `1`. -/
def G : SimpleGraph (Fin 6) where
  Adj a b := adjB a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (adjB a b = true))

lemma adj_iff (a b : Fin 6) : G.Adj a b ↔ adjB a b = true := Iff.rfl

lemma connected : G.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  have h01 : G.Adj 0 1 := by decide
  fin_cases v
  · exact Reachable.refl _
  · exact h01.reachable
  · exact (show G.Adj 0 2 by decide).reachable
  · exact (show G.Adj 0 3 by decide).reachable
  · exact h01.reachable.trans (show G.Adj 1 4 by decide).reachable
  · exact h01.reachable.trans (show G.Adj 1 5 by decide).reachable

/-- Every edge meets one of the two centres. -/
lemma edge_meets_centre : ∀ a b : Fin 6, G.Adj a b → a = 0 ∨ b = 0 ∨ a = 1 ∨ b = 1 := by
  decide

/-- A matching in the double star has at most two edges. -/
lemma matching_card_le (M : G.Subgraph) (hM : M.IsMatching) [Fintype M.edgeSet] :
    M.edgeSet.toFinset.card ≤ 2 := by
  classical
  let f : Sym2 (Fin 6) → Fin 6 := fun e => if (0 : Fin 6) ∈ e then 0 else 1
  -- `f e` is a vertex of `e` for every edge `e` of `M`
  have hfmem : ∀ e ∈ M.edgeSet, f e ∈ e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := M.adj_sub he
      have hc := edge_meets_centre a b hadj
      by_cases h0 : (0 : Fin 6) ∈ s(a, b)
      · simp only [f, if_pos h0]; exact h0
      · simp only [f, if_neg h0]
        simp only [Sym2.mem_iff] at h0 ⊢
        rcases hc with h | h | h | h
        · exact absurd (Or.inl h.symm) h0
        · exact absurd (Or.inr h.symm) h0
        · exact Or.inl h.symm
        · exact Or.inr h.symm
  have hinj : Set.InjOn f M.edgeSet := by
    intro e₁ he₁ e₂ he₂ hf
    have h1 : f e₂ ∈ e₁ := hf ▸ hfmem e₁ he₁
    have h2 : f e₂ ∈ e₂ := hfmem e₂ he₂
    have a1 : M.Adj (f e₂) (Sym2.Mem.other h1) := by
      rw [← Subgraph.mem_edgeSet, Sym2.other_spec h1]; exact he₁
    have a2 : M.Adj (f e₂) (Sym2.Mem.other h2) := by
      rw [← Subgraph.mem_edgeSet, Sym2.other_spec h2]; exact he₂
    calc e₁ = s(f e₂, Sym2.Mem.other h1) := (Sym2.other_spec h1).symm
      _ = s(f e₂, Sym2.Mem.other h2) := by rw [hM.eq_of_adj_left a1 a2]
      _ = e₂ := Sym2.other_spec h2
  calc M.edgeSet.toFinset.card = (M.edgeSet.toFinset.image f).card :=
        (Finset.card_image_of_injOn (by simpa using hinj)).symm
    _ ≤ ({0, 1} : Finset (Fin 6)).card := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_image] at hy
        obtain ⟨e, -, rfl⟩ := hy
        by_cases h : (0 : Fin 6) ∈ e <;> simp [f, h]
    _ = 2 := rfl

lemma matchingNumber_le : G.matchingNumber ≤ 2 := by
  unfold matchingNumber
  apply Real.sSup_le
  · rintro _ ⟨M, hM, rfl⟩
    have key : ∀ inst : Fintype M.edgeSet, (@Set.toFinset _ M.edgeSet inst).card ≤ 2 :=
      fun inst => @matching_card_le M hM inst
    exact le_trans (Nat.cast_le.mpr (key _)) (by norm_num)
  · norm_num

lemma degreeSequence_eq : degreeSequence G = [1, 1, 1, 1, 3, 3] := by
  unfold degreeSequence
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Multiset.pairwise_sort _ _) (by decide) ?_
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
  decide

end Proof

open Proof in
theorem conjecture128.proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (X : Finset α), G.Connected → (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) →
      (∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v) → X.card ≤ Xᶜ.card →
      let d := degreeSequence G
      let freq : ℕ → ℕ := fun k => (Finset.univ.filter fun v => G.degree v = k).card
      ((min (min (freq (d.getD 0 0)) (freq (d.getD 1 0))) (Xᶜ.sup fun v => G.degree v) : ℕ) : ℝ) ≤
        G.matchingNumber := by
  intro h
  have hmain := h (Fin 6) Proof.G {0, 4, 5} connected (by decide) (by decide) (by decide)
  simp only [degreeSequence_eq] at hmain
  have e : (min (min ((Finset.univ.filter fun v => Proof.G.degree v = 1).card)
      ((Finset.univ.filter fun v => Proof.G.degree v = 1).card))
      (({0, 4, 5} : Finset (Fin 6))ᶜ.sup fun v => Proof.G.degree v)) = 3 := by decide
  have : ((3 : ℕ) : ℝ) ≤ Proof.G.matchingNumber := by
    rw [← e]; simpa using hmain
  have := matchingNumber_le
  push_cast at *
  linarith



end WrittenOnTheWallII.GraphConjecture128

/-- 与上游原题语句完全一致(由 Lean 核对)。 -/
example : type_of% @WrittenOnTheWallII.GraphConjecture128.conjecture128 := @WrittenOnTheWallII.GraphConjecture128.conjecture128.proof

#print axioms WrittenOnTheWallII.GraphConjecture128.conjecture128.proof
