# Fourth round (2026-12-27)

Upstream `main` tarball d3dbc6f. Nothing was posted outside this repository.

## Proved: perfect 1-factorizations of K_{2p} and K_{p+1}

`OneFactorization.perfect_one_factorization_conjecture.variants.two_mul_prime` and `.variants.prime_add_one`, in
[lean436/PerfectOneFactorization.lean](../../lean436/PerfectOneFactorization.lean). Compiled on 186 (Lean 4.36.0) in
6 s; axioms `propext`, `Classical.choice`, `Quot.sound`; statements checked with `type_of%` against the upstream file,
which was added to the 186 copy and compiled there (it is newer than that snapshot).
`scripts/verify_perfect_1f.py` checks both colourings by brute force, without Lean, for every odd prime up to 23.

**Construction (classical: Kotzig, Anderson, Nakamura).**

- K_{p+1}: vertices Z/p and ∞. Edge xy has colour x + y, edge x∞ has colour 2x.
- K_{2p}: vertices Z/p × {0, 1}. An edge inside a layer, or between (x,0) and (x,1), has the sum of the two
  coordinates as colour. Any other edge, from (x,0) to (y,1), has the nonzero difference y − x as a second kind of colour.

**Proof.** Upstream asks that the union of two colour classes be connected. A set closed under two classes is closed
under a nonzero translation of Z/p, so it contains a whole layer. A sum colour or a difference colour joins the layers.

**Prior work.**

| Family | Earlier Lean proofs found |
|---|---|
| K_{2p} | none. Checked: upstream PRs and issues, Palomar, open-math-agents, lean-aportes, GitHub code search, Botnet, web search |
| K_{p+1} | the-omega-institute/trureturing `OddPrimePerfectOneFactorization.lean` (2026-09-06); Okidoki9903/unsolved-science PR #1324 (2026-11-30). Different phrasing; not compiled by us |

google-deepmind/formal-papers (`OneFactorization/Perfect.lean`, `Starter.lean`) has criteria but neither family.
whyself/kotzig-pof-theory-and-solvers has partial systems on K_{4p-2} and single orders.

## Looked at and dropped

| Statement | Reason |
|---|---|
| Woodall `variants.two`, `dijoin_and_sub_one` | PALOMAR-2026-12-25-000033 (lean-aportes) |
| Moore graph `hoffman_singleton`, `card` | PALOMAR-2026-10-17-000018, TauCeti |
| Davenport `prime_power` | Olson's theorem for p-groups is claimed in Toolbloxindex/solved-problems `davenport-incidence-identities` |
| Cereceda `connected` | formal-papers `DegenerateMixing.lean` (`IsDegenerate.isKMixing`) |

These were matched by name or description and were not compiled.

## Next candidates (all added upstream on 2026-12-25; no proof found in a first, incomplete search)

1. Davenport `rank_two` (Olson 1969): needs D and η for (Z/p)², then induction on the exponent.
2. Enomoto–Ota `k_eq_one` (Ore): short, but Ore's theorem has several Lean proofs already.
3. Cereceda `many_colours` and `polynomial` (Bousquet–Heinrich 2019): a research paper, medium to hard.

## Tool

`scripts/filter_prior.py` removes candidates already in Palomar or lean-aportes and lists open upstream PRs that mention
the rest. Both sources missed the K_{p+1} proofs above, so a manual keyword search is still required.
