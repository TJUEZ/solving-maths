# Erdős Problem 644 for six members: f(k, 6) = k

This is a Lean 4 proof of a theorem of Erdős, Fon-Der-Flaass, Kostochka and Tuza (1992).

A family of sets has *property (r, 2)* if every subfamily of at most r members can be met by two points. Let
f(k, r) be the largest transversal number (the fewest points meeting every member) of a family of k-element sets
with property (r, 2). [Erdős Problem 644](https://www.erdosproblems.com/644) asks about the growth of f(k, r),
in particular whether f(k, 7) = (3/4 + o(1))k. For r ≤ 6 the exact values are known.

**Theorem.** For every k ≥ 2, f(k, 6) = k.

1. If any six members of a family of k-sets (or fewer) can be met by two points, then k points meet all members.
2. This is sharp: the family of all k-subsets of a (2k − 1)-set has property (6, 2), and no k − 1 points meet
   all of its members.

The hypothesis k ≥ 2 is needed: f(1, 6) = 2. In Lean the theorem is
`Erdos644.erdos_644.variants.r_eq_six : Hypergraph.subfamilyTransversalBound k 6 2 = k`. The families range over
all families, finite or infinite, of k-element `Finset`s of an arbitrary type `V : Type`. The value is an infimum
in `ℕ∞`, so the equation includes the statement that k points always suffice.

## Files

- `Erdos644Challenge.lean`: the two definitions and the statement, with `sorry`. Its module documentation
  explains the conventions.
- `Erdos644Solution.lean`: the same definitions and statement, with the proof. Its module documentation outlines
  the proof lemma by lemma.
- `comparator-erdos644.json`: Comparator compares the theorem `Erdos644.erdos_644.variants.r_eq_six` in the two files,
  allowing only the axioms `propext`, `Quot.sound` and `Classical.choice`.

The project uses Lean v4.36.0 and Mathlib v4.36.0, and `lake build` builds both files.

## Sources and earlier work

- **The theorem.** P. Erdős, D. Fon-Der-Flaass, A. V. Kostochka and Zs. Tuza, *Small transversals in uniform
  hypergraphs*, Siberian Adv. Math. (1992), 82–88. We could not obtain this paper. The attribution is taken
  from erdosproblems.com, from formal-conjectures and from K. Hashimoto's preprint *Bounds and exact values for
  2-transversals in uniform hypergraphs with property (7, 2)* (December 2026, doi:10.5281/zenodo.25223344).
  Hashimoto's Section 1 states f(k, 6) = k for k ≥ 2 with the same convention as here: property (r, 2) is required
  of every finite subfamily with at most r members.
- **Statement and definitions.** These are copied verbatim from
  [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9e65053d426dfe6967822a57e05a82ccb234c328/FormalConjectures/ErdosProblems/644.lean)
  (Apache-2.0). Only the docstrings are expanded and the attributes are dropped. There the theorem is stated
  with `sorry`.
- **Lower bound and even k.** These are taken from Left to Solve,
  [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/34a5a2858e1cd84c9f91fce6a0b99f997261deb9/proofs/Erdos644.erdos_644.parts.ii.R1.H1.R2.H3.lean)
  (proof contributed by xor2k, Apache-2.0). That file proves k ≤ f(k, 6) ≤ 2⌈k/2⌉, which settles even k. Its
  lemmas `six_small`, `six_lower` and `six_cover` are copied into the Solution, as its header records.
- **Odd k (new).** For k = 2n + 1 the bound f(k, 6) ≤ k needs a different argument. The argument in section
  `OddCase` of the Solution was found by an AI agent without access to the 1992 paper. In outline, suppose no k
  points meet every member.
  1. For disjoint members P and Q, every member has at least n + 1 points in P or in Q.
  2. Members can then be modified point by point while staying in the family.
  3. Every k-subset of the union of two disjoint members is a member.
  4. An explicit design gives six k-subsets of a 2k-set that no two points meet. Their points carry types, which
     are 3-subsets of {0, …, 5}, and any two types intersect.
- **Other Lean work.** [rjwalters/lean-genius](https://github.com/rjwalters/lean-genius/blob/98630041efbcca1a31cee1c2aca8c035c2e9af57/proofs/Proofs/Erdos644Problem.lean)
  states f(k, 6) = k and leaves it as `sorry`. Other 2026 Lean work on Erdős Problem 644 treats property (7, 2).
  For example, [Hashimoto's development](https://github.com/ramuza0113-sketch/erdos-644-transversals-lean4/tree/0c4bdc74609a1fd316e5f970015c21396bfc2919)
  proves f(k, r) ≤ k for r ≥ 7, which also follows from the present theorem.

**Novelty.** We searched on 30 December 2026 and found no earlier complete Lean proof of f(k, 6) = k. The search
covered:
- the Palomar registry;
- GitHub code search;
- pull requests and issues of formal-conjectures;
- open-math-agents;
- the Lean repositories cited by the 2026 preprints on Erdős Problem 644.

We do not know whether the odd-case argument differs from the 1992 one, because we could not read that paper.

## How this was made

The proof was found and written by AI agents (Claude, Anthropic, in Claude Code). A coordinating agent ran:
- scout sub-agents, which screened unproved formal-conjectures statements and found that only the odd case of this
  one was missing in Lean;
- a prover sub-agent, which found the odd-case argument and wrote the Lean proof.

The coordinator recompiled the proof, checked the axioms, and compared the definitions and statement with
formal-conjectures by printing both with `pp.all`. The maintainer (TJUEZ) chose the project and decided to submit
it. The maintainer is not a mathematician and did not write or review the Lean code. No human mathematician has
reviewed the proof, so its correctness rests on the Lean kernel.

## Licence

Apache License 2.0 (see `LICENSE`). The copied parts keep their attribution: the copyright lines of The Formal
Conjectures Authors and of Guillaume Baud and the Left to Solve contributors appear in the source headers.
