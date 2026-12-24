import FormalConjectures.ErdosProblems.«834»

/-!
# Erdős Problem 834 (ii): a proof

Li [Li25, arXiv:2512.24850] exhibits a 3-uniform hypergraph on 9 vertices that has chromatic
number 3, becomes 2-colourable after deleting any edge or any vertex, and has minimum degree 7.
This file checks that construction against the statement `Erdos834.erdos_834.parts.ii` of
formal-conjectures. Vertices are Li's `1, …, 9` shifted to `0, …, 8`.
All finite checks use `decide`, so the proof is checked by the kernel and uses no extra axioms.
-/

-- `decide +kernel` sends the finite checks straight to the kernel; these limits cover the
-- 2^9-colouring enumeration and the 22 edge-deletion witnesses (about 3 minutes in total).
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Erdos834Proof

open Finset

/-- Li's hypergraph `H` (eq. (H-edges) of [Li25], vertices shifted by one). -/
def H : Finset (Finset (Fin 9)) :=
  {{0, 1, 2},
    {0, 1, 8},
    {0, 2, 7},
    {0, 3, 5},
    {0, 3, 7},
    {0, 3, 8},
    {0, 4, 6},
    {0, 4, 7},
    {0, 4, 8},
    {0, 5, 6},
    {1, 2, 5},
    {1, 2, 6},
    {1, 3, 8},
    {1, 4, 8},
    {1, 5, 6},
    {2, 3, 7},
    {2, 4, 7},
    {2, 5, 6},
    {3, 5, 7},
    {3, 5, 8},
    {4, 6, 7},
    {4, 6, 8}}

/-- No 2-colouring of `H` is proper. Checked by the kernel over all `2 ^ 9` colourings. -/
theorem not_two_colorable : ¬ H.HypergraphColorable 2 := by
  unfold Finset.HypergraphColorable Finset.IsProperHypergraphColoring
  decide +kernel

theorem two_colorable_erase : ∀ e ∈ H, (H.erase e).HypergraphColorable 2 := by
  unfold Finset.HypergraphColorable Finset.IsProperHypergraphColoring
  simp only [H, Finset.mem_insert, Finset.mem_singleton]
  rintro e (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact ⟨![0, 0, 0, 0, 0, 1, 1, 1, 1], by decide +kernel⟩
  · exact ⟨![0, 0, 1, 1, 1, 0, 1, 0, 0], by decide +kernel⟩
  · exact ⟨![0, 1, 0, 1, 1, 0, 1, 0, 0], by decide +kernel⟩
  · exact ⟨![0, 0, 1, 0, 0, 0, 1, 1, 1], by decide +kernel⟩
  · exact ⟨![0, 0, 1, 0, 1, 1, 0, 0, 1], by decide +kernel⟩
  · exact ⟨![0, 1, 0, 0, 1, 1, 0, 1, 0], by decide +kernel⟩
  · exact ⟨![0, 0, 1, 0, 0, 1, 0, 1, 1], by decide +kernel⟩
  · exact ⟨![0, 0, 1, 1, 0, 0, 1, 0, 1], by decide +kernel⟩
  · exact ⟨![0, 1, 0, 1, 0, 0, 1, 1, 0], by decide +kernel⟩
  · exact ⟨![0, 1, 1, 1, 1, 0, 0, 0, 0], by decide +kernel⟩
  · exact ⟨![0, 1, 1, 1, 1, 1, 0, 0, 0], by decide +kernel⟩
  · exact ⟨![0, 1, 1, 1, 1, 0, 1, 0, 0], by decide +kernel⟩
  · exact ⟨![0, 1, 0, 1, 0, 0, 1, 1, 1], by decide +kernel⟩
  · exact ⟨![0, 1, 0, 0, 1, 1, 0, 1, 1], by decide +kernel⟩
  · exact ⟨![0, 1, 0, 0, 0, 1, 1, 1, 1], by decide +kernel⟩
  · exact ⟨![0, 0, 1, 1, 0, 0, 1, 1, 1], by decide +kernel⟩
  · exact ⟨![0, 0, 1, 0, 1, 1, 0, 1, 1], by decide +kernel⟩
  · exact ⟨![0, 0, 1, 0, 0, 1, 1, 1, 1], by decide +kernel⟩
  · exact ⟨![0, 1, 0, 1, 1, 1, 0, 1, 0], by decide +kernel⟩
  · exact ⟨![0, 0, 1, 1, 1, 1, 0, 0, 1], by decide +kernel⟩
  · exact ⟨![0, 1, 0, 1, 1, 0, 1, 1, 0], by decide +kernel⟩
  · exact ⟨![0, 0, 1, 1, 1, 0, 1, 0, 1], by decide +kernel⟩

theorem two_colorable_delete : ∀ v : Fin 9, (H.filter (fun e ↦ v ∉ e)).HypergraphColorable 2 := by
  unfold Finset.HypergraphColorable Finset.IsProperHypergraphColoring
  intro v
  fin_cases v
  · exact ⟨![0, 0, 0, 0, 0, 1, 1, 1, 1], by decide +kernel⟩
  · exact ⟨![0, 0, 0, 0, 0, 1, 1, 1, 1], by decide +kernel⟩
  · exact ⟨![0, 0, 0, 0, 0, 1, 1, 1, 1], by decide +kernel⟩
  · exact ⟨![0, 0, 1, 0, 0, 0, 1, 1, 1], by decide +kernel⟩
  · exact ⟨![0, 0, 1, 0, 0, 1, 0, 1, 1], by decide +kernel⟩
  · exact ⟨![0, 0, 1, 0, 0, 0, 1, 1, 1], by decide +kernel⟩
  · exact ⟨![0, 0, 1, 0, 0, 1, 0, 1, 1], by decide +kernel⟩
  · exact ⟨![0, 0, 1, 0, 1, 1, 0, 0, 1], by decide +kernel⟩
  · exact ⟨![0, 0, 1, 1, 1, 0, 1, 0, 0], by decide +kernel⟩

theorem chromatic_three : H.HasHypergraphChromaticNumber 3 := by
  refine ⟨⟨![0, 0, 1, 0, 0, 1, 2, 1, 1], by unfold Finset.IsProperHypergraphColoring; decide⟩, ?_⟩
  intro j hj
  interval_cases j
  · rintro ⟨c, -⟩
    exact (c 0).elim0
  · rintro ⟨c, hc⟩
    obtain ⟨x, -, y, -, hxy⟩ := hc {0, 1, 2} (by decide +kernel)
    exact hxy (Subsingleton.elim _ _)
  · exact not_two_colorable

theorem uniform : H.IsUniform 3 := by
  unfold Finset.IsUniform
  decide +kernel

theorem min_degree : ∀ v : Fin 9, 7 ≤ H.hypergraphDegree v := by
  unfold Finset.hypergraphDegree
  decide +kernel

end Erdos834Proof

/-- **Erdős Problem 834 (ii)**, as stated in formal-conjectures, holds. -/
theorem Erdos834.erdos_834.parts.ii.proof :
    ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ H.HasHypergraphChromaticNumber 3 ∧
      (∀ e ∈ H, (H.erase e).HypergraphColorable 2) ∧
      (∀ v : Fin n, (H.filter (fun e ↦ v ∉ e)).HypergraphColorable 2) ∧
      ∀ v : Fin n, 7 ≤ H.hypergraphDegree v :=
  ⟨9, Erdos834Proof.H, Erdos834Proof.uniform, Erdos834Proof.chromatic_three,
    Erdos834Proof.two_colorable_erase, Erdos834Proof.two_colorable_delete,
    Erdos834Proof.min_degree⟩

/-- The statement proved above is literally the formal-conjectures statement. -/
example : type_of% @Erdos834.erdos_834.parts.ii := Erdos834.erdos_834.parts.ii.proof

#print axioms Erdos834.erdos_834.parts.ii.proof
