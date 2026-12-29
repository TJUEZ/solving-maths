# Eighth round (2026-12-30)

Nothing was posted outside this repository. Upstream `main` was checked at d8846cee (2026-12-29).

## Proved: Erdős 457, `variants.upper`

`Erdos457.erdos_457.variants.upper`: q(n, log n) ≤ (1 + o(1)) (log n)², where q(n, k) is the least prime not dividing
(n+1)(n+2)⋯(n+⌊k⌋). The statement was added upstream on 2026-12-29 (PR #8901, merged with `sorry`).
File: [lean436/Erdos457Upper.lean](../../lean436/Erdos457Upper.lean).

The mathematics is the one-line argument in the upstream docstring and is not new: every prime below q divides the
product, so the primorial (q−1)# is at most (2n)^⌊log n⌋; the prime number theorem, which Mathlib now has
(`Nat.tendsto_log_primorial_div_atTop` in `Mathlib/NumberTheory/LSeries/WeakPNT.lean`), turns this into the bound.

Compiled on 186 (Lean 4.36.0) in 8 s with `check_overlay.sh`, because the 186 snapshot of `457.lean` predates the new
statement (the current upstream file was compiled into `work/ov`). Axioms: `propext`, `Classical.choice`, `Quot.sound`.
The statement is checked with `example : type_of% @Erdos457.erdos_457.variants.upper := @E457.upper`.

Prior work: none found (2026-12-30): upstream issues/PRs (only #8901, which adds the statement), Palomar (searched
"457", "Erdos457", "primorial", "least prime which does not divide"), plby/lean-proofs (`Erdos457.lean` proves the main
`erdos_457`, not this bound), lefttosolve2/open-math-agents (only `one_sub` files), jbaelaw/erdos457-lean (lower bounds),
rjwalters/lean-genius (statements), GitHub code search for the theorem name. This is only "no precedent found".

## Kimberling check

Rechecked the problem page: 8, 14 and 24 are marked solved; still unsolved are 1, 2, 4 (special case), 10, 11, 12, 13, 15, 18, 23.
No new idea for any of them this run; the Botnet Kimberling board has had no new thread since 2026-11-06.
Problem 12 note: "pretend" models (a set defined through a Dirichlet character) are ruled out because every prime must lie in
the first row or column, and the primes ≡ 1 mod q would land in the wrong class. Non-pretentious models remain, so this is not a proof.
