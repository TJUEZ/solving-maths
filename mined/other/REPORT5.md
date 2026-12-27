# Fifth round (2026-12-27)

Nothing was posted outside this repository. Upstream `main` is still d3dbc6f.

## Proved: Parsons's theorem R(C4, K_{1,q²+1}) = q² + q + 2 (q = 1 or a prime power)

`Erdos552.erdos_552.variants.parsons_prime_power_sq_succ`, in [lean436/ParsonsC4Star.lean](../../lean436/ParsonsC4Star.lean).
The theorem is from 1975 (T. D. Parsons, *Ramsey graphs and block designs I*); only the formalization is new. Erdős 552 itself stays open.

Compiled on 186 (Lean 4.36.0) in 10 s; axioms `propext`, `Classical.choice`, `Quot.sound`. The 186 snapshot has an older
`552.lean` without this statement, so the current upstream file was compiled into a separate folder placed first in `LEAN_PATH`,
and the statement was checked against it with `type_of%`. Plain `check.sh ParsonsC4Star` therefore fails on that snapshot.

The proof outline is in the header of the Lean file. The upper bound holds for every q ≥ 1. Traces leave only q = 5,
where Parsons omits the details (according to the upstream docstring; we did not read the paper).
There the graph is a signed double cover of a strongly regular graph (16, 6, 2, 2), and following the neighbours around gives a contradiction.

Checks without Lean:
- `scripts/verify_parsons.py`: the lower-bound graph for q = 2, 3, 5, 7, 11; the trace conditions leave only q = 5 below 10⁵.
- `scripts/verify_parsons_q5.py`: neither (16, 6, 2, 2) graph has the required signing.

**Prior work.** No earlier Lean proof found. Checked: upstream PRs and issues, Palomar, open-math-agents, GitHub code search, Botnet, one web search.
The closest is [tunaovul/erdos552-parsons-palomar](https://github.com/tunaovul/erdos552-parsons-palomar) (PALOMAR-2026-12-21-000119): the general
upper bound and the case q², with q² + 1 listed as out of scope.

## Dropped

Davenport constant `rank_two` and `prime_power` (first on the REPORT4 list): already in GurdjieffTrader/lean-aportes (`DavenportRankTwo/`),
dumbjack/davenport-constant-olson-lean and google-deepmind/formal-papers. Matched by name or description, not compiled.

## Next candidates

1. Erdős 293 `upper_bound` (log log v(k) ≪ k): looks elementary (all denominators are at most doubly exponential in k). PR #7522 and DanDaDaDanDan/lean `Erdos293/` must be checked first.
2. Cereceda `many_colours`, `polynomial` (Bousquet–Heinrich 2019): medium to hard.
