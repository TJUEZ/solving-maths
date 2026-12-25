# Third round (2026-12-25)

Upstream `main` tarball of 2026-12-25. Nothing was posted outside this repository.

## Proved: acyclic edge colouring for maximum degree at most 3

`AcyclicEdgeColoringConjecture.acyclic_edge_coloring_conjecture.variants.maxDegree_le_three`,
in [lean436/AcyclicEdgeDeg3.lean](../../lean436/AcyclicEdgeDeg3.lean). Compiled on 186 (Lean 4.36.0) in 8 s;
axioms `propext`, `Classical.choice`, `Quot.sound`; the statement is checked with `type_of%`. The upstream statement
file and the file defining `AcyclicEdgeColourable` on 186 are identical to upstream `main` of this date.

**Prior work: the mathematics was already formalised.** `lefttosolve2/open-math-agents`,
`reductions/opg-acyclic-edge-coloring.R1.lean` (1,427 lines) says it proves all cases with maximum degree at most 3 in
full, for a differently phrased statement (cycles have at least 3 colours). We did not compile it. No direct proof of the
upstream statement was found: upstream PRs and issues, Palomar, GitHub code search, ChironTheCentaur, open-math-agents
`proofs/`. `google-deepmind/formal-papers-2023` 2305.01948 has weaker bounds (Δ+5 for 3-degenerate graphs).

**Proof (Δ = 3, 5 colours).** Remove an edge uv, colour the rest by induction. Let A, B be the colours at u, v
(at most 2 each). A colour c outside A ∪ B fails for uv only if a path from u to v alternates c and some a ∈ A ∩ B;
then the a-neighbours of u and of v both have an edge coloured c. Suppose every colouring of the rest fails.

1. A ∩ B = {a}. The free colours all sit at the a-neighbour u' of u, next to a. So there are exactly two, c1 and c2, and
   A = {a, x}, B = {a, y}. The same holds at the a-neighbour v' of v. Recolouring vv' with x is allowed, and the failure
   of the new colouring shows that the x-neighbour u'' of u has colours {x, c1, c2}. Now swap the colours of uu' and uu''.
   The (a, c1) path from v used to end at u', so it does not reach u'', and c1 works for uv. Contradiction.
2. |A ∩ B| = 2. Of the three free colours, two fail through the same a ∈ A. The a-neighbour of u is then full, so the
   edge to it can take the third free colour. This leads to case 1.

For Δ ≤ 2 a count of colours is enough.

## Candidates from the task list that are taken

| Statement | Existing proof |
|---|---|
| 660 `altman_planar`, 1189 `simpson` | open-math-agents `proofs/` under the same names |
| 368 `tendsto` | plby `Erdos368b.lean` (announced in the forum thread, 2026-02-17); also open-math-agents |
| 2005.02797 `zero_probability_iff` | GurdjieffTrader/lean-aportes; PALOMAR-2026-12-25-000004 |
| Kourovka 18.117 `alternating` | vincentkoc/shumyatsky-alt-lean |
| `overfull_conjecture.variants.vizing` | ysf/lean-proofs |

These were matched by name and were not compiled.

## Tool

`scripts/crosscheck_oma.py` lists solved, unlinked, `sorry` statements missing from open-math-agents `proofs/`, whose
file names are the theorem names. Output: `free_2026-12-25.txt`. It is a hint, not a prior-work check: that repository
pins an older upstream, and proofs also sit in its `reductions/` folder and elsewhere.
