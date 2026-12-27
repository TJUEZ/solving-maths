# Sixth round (2026-12-27)

Nothing was posted outside this repository. Upstream `main` is still d3dbc6f.

## Proved: the majority lower bound of Green's Problem 89

`Green89.green_89.variants.majority_lower_bound`, in [lean436/Green89Majority.lean](../../lean436/Green89Majority.lean).
For the majority set, every linear subspace on which the density is ε-stable has codimension at least 1/(256 ε), for
arbitrarily small ε. Problem 89 itself (is a polynomial bound enough?) stays open.

Compiled on 186 (Lean 4.36.0) in 12 s; axioms `propext`, `Classical.choice`, `Quot.sound`. The 186 snapshot has no `89.lean`,
so the current upstream file was compiled into the overlay folder; compile with `check_overlay.sh`, not `check.sh`. The statement is checked
with `type_of%`; as a control, the same file checked against another theorem of `89.lean` is rejected.
`scripts/verify_green89.py` tests both inequalities numerically, without Lean, on 240 random subspaces.

**Proof.** S(x) = Σ (−1)^(x_i) is negative exactly on the majority set. On a subspace of codimension k, m = n − k coordinates are free and
the others change S by at most k, so the mean of |S| is at least √m/2 − k (second and fourth moments). Writing |S| = Σ sign(S)(−1)^(x_i)
and using stability on each hyperplane x_i = 0 bounds the same mean by k + 2εn. Take ε = 1/(16√n).

**Prior work: the mathematics was already formalised, this statement was not found.**

| Source | Relation |
|---|---|
| [formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023) `lipics-icalp-2023-83`, `MajorityLowerBounds.lean` (2026-12-05) | Formalises Iyer–Whitmeyer. Its `lemma32_majority_lower` is the Fourier form of this bound, for affine subspaces. Our statement should follow after translating definitions; not compiled by us. It is about 1,400 lines with a different method; ours is about 350 |
| [truth-mines #895](https://github.com/tomato414941/truth-mines/pull/895) (2026-12-20) | A stronger (superlinear) lower bound for the same problem, but for other sets, not majority |

Also checked: upstream PRs and issues, Palomar, open-math-agents, lean-aportes, plby, GitHub code search, Botnet, one web search.

## Dropped because already proved elsewhere (none compiled by us)

| Statement | Where |
|---|---|
| Erdős 293 `upper_bound` (first on the REPORT5 list) | DanDaDaDanDan/lean `Erdos293/Defs.lean`, `erdos_293_upper` |
| Green 90, both halves (`construction`, `obstruction`) | [truth-mines #875](https://github.com/tomato414941/truth-mines/pull/875) (2026-12-20), a sharper quantitative form |
| Kahn's permanent conjecture `char_three` | open-math-agents `reductions/opg-the-permanent-conjecture.R1.lean`, `characteristic_three` |
| Kahn `half`, `three_quarters` | lean-aportes `PermanentRank/` |
| Alon–Tarsi `prime_sub_one`, `prime_add_one`, `const_diag_prime` | Lean files on these cases in open-math-agents, liyiliuxingyu/2026-12-13-alon-tarsi-conjecture-zh and lean-aportes; matched by file name only |

## Lesson

`tomato414941/truth-mines` was not on our checklist. Its theorem names do not follow upstream, so a search by name misses it; a search of all GitHub
issues and PRs for the paper's arXiv number found it. Also search google-deepmind/formal-papers-* for the arXiv number of the source paper.

## Next candidates

1. Cereceda `many_colours`, `polynomial` (Bousquet–Heinrich 2019): medium to hard.
2. Erdős 813 `erdos_hajnal` (n^(1/3) ≪ h(n) ≪ n^(1/2)) and Erdős 909 `variants.one` (the rational points of ℓ² have dimension 1): prior work not checked yet.
