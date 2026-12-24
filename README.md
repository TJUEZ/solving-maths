# Discs in the lemniscate of zⁿ − 1 (Erdős Problem 1039)

Lean 4 proof that every open disc contained in {w : |wⁿ − 1| < 1} has radius at most π/(2n), for n ≥ 1.

This is a known upper bound, attributed to Erdős, Herzog and Piranian (1958). It shows that the order 1/n in
[Erdős Problem 1039](https://www.erdosproblems.com/1039) would be best possible. The problem itself, a lower
bound of order 1/n for all monic polynomials with roots in the closed unit disc, is open and is not addressed.

- `Erdos1039Challenge.lean`: definitions and statements, with `sorry`.
- `Erdos1039Solution.lean`: the same statements with proofs. An outline of the argument is at the top.

The proof was written by an AI agent (Claude). No human mathematician has reviewed it; correctness rests on the
Lean kernel. Statement and definition come from google-deepmind/formal-conjectures (Apache-2.0).
