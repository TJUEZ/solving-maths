"""Generate a Lean proof of Erdős Problem 834 (ii) from Li's 9-vertex hypergraph.

Edge list: R. Li, arXiv:2512.24850, eq. (H-edges) / Appendix A (vertices shifted to 0..8).
Every 2-colouring witness below is found by brute force and re-checked by the Lean kernel.
"""
from itertools import product
import sys

EDGES_1 = """123 129 138 146 148 149 157 158 159 167 236 237 249 259 267 348 358 367
468 469 578 579""".split()
E = [tuple(int(ch) - 1 for ch in w) for w in EDGES_1]
N = 9


def proper(edges, c):
    return all(len({c[v] for v in e}) >= 2 for e in edges)


def colouring(edges, k):
    return next((c for c in product(range(k), repeat=N) if proper(edges, c)), None)


assert len(set(map(frozenset, E))) == 22 and all(len(set(e)) == 3 for e in E)
assert colouring(E, 2) is None
assert min(sum(v in e for e in E) for v in range(N)) >= 7
three = colouring(E, 3)
edge_w = [colouring([f for f in E if f != e], 2) for e in E]
vert_w = [colouring([f for f in E if v not in f], 2) for v in range(N)]
assert three and all(edge_w) and all(vert_w)


def fin_set(e):
    return "{" + ", ".join(map(str, e)) + "}"


def vec(c):
    return "![" + ", ".join(map(str, c)) + "]"


edges_lean = ",\n    ".join(fin_set(e) for e in E)
edge_cases = "\n".join(
    f"  · exact ⟨{vec(w)}, by decide +kernel⟩" for w in edge_w)
rintro_pat = "|".join(["rfl"] * len(E))
vert_cases = "\n".join(
    f"  · exact ⟨{vec(w)}, by decide +kernel⟩" for w in vert_w)

lean = f"""import FormalConjectures.ErdosProblems.«834»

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
  {{{edges_lean}}}

/-- No 2-colouring of `H` is proper. Checked by the kernel over all `2 ^ 9` colourings. -/
theorem not_two_colorable : ¬ H.HypergraphColorable 2 := by
  unfold Finset.HypergraphColorable Finset.IsProperHypergraphColoring
  decide +kernel

theorem two_colorable_erase : ∀ e ∈ H, (H.erase e).HypergraphColorable 2 := by
  unfold Finset.HypergraphColorable Finset.IsProperHypergraphColoring
  simp only [H, Finset.mem_insert, Finset.mem_singleton]
  rintro e ({rintro_pat})
{edge_cases}

theorem two_colorable_delete : ∀ v : Fin 9, (H.filter (fun e ↦ v ∉ e)).HypergraphColorable 2 := by
  unfold Finset.HypergraphColorable Finset.IsProperHypergraphColoring
  intro v
  fin_cases v
{vert_cases}

theorem chromatic_three : H.HasHypergraphChromaticNumber 3 := by
  refine ⟨⟨{vec(three)}, by unfold Finset.IsProperHypergraphColoring; decide⟩, ?_⟩
  intro j hj
  interval_cases j
  · rintro ⟨c, -⟩
    exact (c 0).elim0
  · rintro ⟨c, hc⟩
    obtain ⟨x, -, y, -, hxy⟩ := hc {{0, 1, 2}} (by decide +kernel)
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
"""

out = sys.argv[1] if len(sys.argv) > 1 else "Erdos834ii.lean"
with open(out, "w", encoding="utf-8", newline="\n") as fh:
    fh.write(lean)
print("wrote", out, "3-colouring", three)
