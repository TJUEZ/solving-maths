# Discs in the lemniscate of zⁿ − 1 (Erdős Problem 1039)

Lean 4 proof that every open disc contained in {w : |wⁿ − 1| < 1} has radius at most π/(2n), for n ≥ 1.

This is a known upper bound, attributed to Erdős, Herzog and Piranian (1958). It shows that the order 1/n in
[Erdős Problem 1039](https://www.erdosproblems.com/1039) would be best possible. The question itself, a lower
bound of order 1/n for all monic polynomials with roots in the closed unit disc, is not addressed here.

## Earlier work

This is not the first Lean proof of the bound. [KitaKen1/erdos1039-lean](https://github.com/KitaKen1/erdos1039-lean)
(May 2026) proves it for zⁿ − 1 as `Rn_upper_bound_pi_div_two_mul`, together with a proof of the lower bound
log 2 / n for the question itself, based on an argument by Liam Price. The proof here was written without
knowledge of that repository, which was found afterwards. As of 2026-12-25, erdosproblems.com lists the lower
bound as a claimed proof. What this package adds is a proof of the exact formal-conjectures statement.

## Files

- `Erdos1039Challenge.lean`: definitions and statements, with `sorry`.
- `Erdos1039Solution.lean`: the same statements with proofs. An outline of the argument is at the top.

The proof was written by an AI agent (Claude). No human mathematician has reviewed it; correctness rests on the
Lean kernel. Statement and definition come from google-deepmind/formal-conjectures (Apache-2.0).
