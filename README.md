# The Ballantine–Beck–Merca inequality o₃(n) ≥ d₃(n) for all n ≥ 21

Lean 4 proof of Conjecture 1 (ii) of C. Ballantine, G. Beck and M. Merca, *Partitions and elementary symmetric
polynomials — an experimental approach* ([arXiv:2408.13346](https://arxiv.org/abs/2408.13346)), for every n ≥ 21.

For a partition λ of n, pre₃(λ) is the multiset of products of three parts of λ. Among the different multisets
pre₃(λ), λ ⊢ n, let o₃(n) count those with only odd elements and d₃(n) those with pairwise distinct elements.
The theorem says d₃(n) ≤ o₃(n) for n ≥ 21.

## Relation to earlier work

[n1ghtr1der365/partitions_e3](https://github.com/n1ghtr1der365/partitions_e3) (24 December 2026,
PALOMAR-2026-12-24-000294) announced a proof for all n ≥ 21 first. Its Lean theorem covers n ≥ 100000; the range
21 ≤ n < 100000 is checked by a Python program outside Lean.

This package proves the whole statement in Lean. It takes from that work the outline: the lower bound
1 + D(n − 2) ≤ o₃(n), the exclusion of four parts with ab = cd, and Abel summation over the small parts. It uses
no code from it. New here are the use of all parts up to 15 and shorter growth bounds, which lower the
threshold from 100000 to 180, and kernel computations for 21 ≤ n < 180.

Computation also supports the case n ≥ 180. The coefficients to which Abel summation is applied have negative
partial sums at first. Fifty explicit growth inequalities (the list `cs`) transform them, and the Lean kernel
verifies that the resulting partial sums are nonnegative. The solution file explains this step in detail.

## Files

- `PartitionsE3Challenge.lean`: definitions and statement, with `sorry`.
- `PartitionsE3Solution.lean`: the same statement with its proof. An outline is at the top.

The proof was written by an AI agent (Claude). No human mathematician has reviewed it; correctness rests on the
Lean kernel. Definitions and statement come from google-deepmind/formal-conjectures (Apache-2.0).
