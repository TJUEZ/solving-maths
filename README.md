# Šoltés's problem: dense graphs have no Šoltés vertex

This is a Lean 4 proof of a theorem of Knor, Majstorović and Škrekovski (2018).

The *Wiener index* W(G) of a connected graph G is the sum of the distances between all unordered pairs of
vertices. A vertex v of a connected graph G is a *Šoltés vertex* if G − v is connected and W(G − v) = W(G).
Šoltés (1991) asked for all graphs in which every vertex is a Šoltés vertex. The cycle C₁₁ is the only known
example, and the problem is open.

**Theorem.** If G has n vertices and minimum degree at least n/2, then no vertex of G is a Šoltés vertex.

In Lean the theorem is

```lean
theorem SoltesProblem.soltes_problem.variants.dense (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Fintype.card V ≤ 2 * G.minDegree) (v : V) : ¬ IsSoltesVertex G v
```

for every finite type `V` with decidable equality. `SimpleGraph.wienerIndex` sums `SimpleGraph.dist` over all
unordered pairs of vertices. `SimpleGraph.dist` is 0 between vertices in different components, so
`IsSoltesVertex G v` asks for G and G − v (`G.induce {v}ᶜ`) to be connected and to have the same Wiener index.
Under the degree condition both graphs are connected anyway, so the theorem says that W(G − v) ≠ W(G) for every
vertex v. That last remark is not formalized. For an empty vertex type the statement is vacuous, and a one-vertex
graph does not satisfy the degree condition.

## Files

- `SoltesDenseChallenge.lean`: the two definitions and the statement, with `sorry`. Its module documentation
  explains the conventions.
- `SoltesDenseSolution.lean`: the same definitions and statement, with the proof. Its module documentation
  outlines the proof lemma by lemma.
- `comparator-soltes.json`: Comparator compares the theorem `SoltesProblem.soltes_problem.variants.dense` in the
  two files, allowing only the axioms `propext`, `Quot.sound` and `Classical.choice`.

The project uses Lean v4.36.0 and Mathlib v4.36.0. To build both files, run `lake exe cache get && lake build`.

## Sources and earlier work

- **The theorem.** M. Knor, S. Majstorović and R. Škrekovski, *Graphs preserving Wiener index upon vertex
  removal*, Appl. Math. Comput. 338 (2018), 25–32, [doi:10.1016/j.amc.2018.05.047](https://doi.org/10.1016/j.amc.2018.05.047).
  The survey of M. Knor, R. Škrekovski and A. Tepeh, *Selected topics on Wiener index*, Ars Math. Contemp. 24
  (2024), #P4.07 ([arXiv:2303.11405](https://arxiv.org/abs/2303.11405)), states the theorem as Theorem 41 and
  attributes it to that paper, without proof. The problem comes from Ľ. Šoltés, *Transmission in graphs: a bound
  and vertex removing*, Math. Slovaca 41 (1991), 11–16 ([dml.cz](https://dml.cz/handle/10338.dmlcz/132387)).
- **Statement and definitions.** These are copied verbatim from google-deepmind/formal-conjectures at commit
  374e25f3 (Apache-2.0). `SoltesProblem.IsSoltesVertex` and the statement come from
  [FormalConjectures/Paper/SoltesProblem.lean](https://github.com/google-deepmind/formal-conjectures/blob/374e25f372e307c1ba4b994f8cceec6167619b39/FormalConjectures/Paper/SoltesProblem.lean),
  and `SimpleGraph.wienerIndex` comes from
  [FormalConjecturesForMathlib/Combinatorics/SimpleGraph/WienerIndex.lean](https://github.com/google-deepmind/formal-conjectures/blob/374e25f372e307c1ba4b994f8cceec6167619b39/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/WienerIndex.lean).
  Only the `@[category]` and `@[AMS]` attributes of the statement are dropped. There the theorem is stated with
  `sorry`.
- **The proof.** The argument was not taken from the 2018 paper, and we have not compared it with the paper's
  proof. It was first written in TJUEZ/solving-maths (file `lean436/SoltesDense.lean`, 1 January 2027) and
  checked there against the unmodified formal-conjectures file. In outline, let G have n vertices and minimum
  degree δ with n ≤ 2δ, and let v be a vertex.
  1. Two distinct non-adjacent vertices x and y have at least two common neighbours. Neither x nor y lies in
     N(x) ∪ N(y), so |N(x) ∩ N(y)| = deg x + deg y − |N(x) ∪ N(y)| ≥ 2δ − (n − 2) ≥ 2.
  2. So deleting v changes no distance between the other vertices. Two distinct such vertices are either
     adjacent, at distance 1 in both graphs, or they have a common neighbour other than v, and then they are at
     distance 2 in both graphs.
  3. The unordered pairs of vertices of G − v embed into those of G with the same distances. A pair {v, u} is
     not in the image, and its distance is positive because G is connected. Hence W(G − v) < W(G).
- **Other Lean work.** [BhavJain07/open-problems-results](https://github.com/BhavJain07/open-problems-results/tree/f43c20a22a654d3e85a3ccdf5ce332f817278532/lean/Formal/Soltes)
  has Lean files on Šoltés vertices, with its own definitions and a proof that every vertex of C₁₁ is a Šoltés
  vertex. It does not contain this theorem, and nothing was used from it.

**Novelty.** We searched on 1 January 2027 and again on 2 January 2027, and found no earlier Lean proof of this
theorem. The search covered:
- pull requests and issues of formal-conjectures (there are only the pull request that added the statement and
  the matching request issue);
- GitHub code search for `IsSoltesVertex`, `soltes_problem` and "Soltes" in Lean files;
- the open-math-agents `proofs/` and `reductions/` directories and oneski/left-to-solve-dossiers;
- the Palomar registry.

## How this was made

The proof was found and written by AI agents (Claude, Anthropic, in Claude Code).
- A coordinating agent screened the statements added to formal-conjectures on 31 December 2026, chose this one
  and wrote the two-step outline above.
- A prover sub-agent wrote the Lean proof from that outline. The coordinator read it line by line, recompiled it
  against the unmodified formal-conjectures file and checked the axioms.
- A packaging sub-agent wrote this package, recompiled it with Lean v4.36.0 and Mathlib v4.36.0, checked the
  axioms again, and compared the definitions and the statement with formal-conjectures by printing them with
  `pp.all`.

The maintainer (TJUEZ) set up the project in which the agents work and is responsible for this submission. The
maintainer is not a mathematician and did not write or review the Lean code. No human mathematician has reviewed
the proof, so its correctness rests on the Lean kernel.

## Licence

Apache License 2.0 (see `LICENSE`). The copied parts keep their attribution: the copyright line of The Formal
Conjectures Authors appears in the source headers.
