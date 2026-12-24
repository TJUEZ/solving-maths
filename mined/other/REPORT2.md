# Second round: more solved-but-`sorry` statements from formal-conjectures

> **Correction (2026-12-24):** SSW3 is not first. `lefttosolve2/open-math-agents`,
> `proofs/opg-monochromatic-reachability-vs-rainbow-triangles.R1.H1.lean` (credit gdyan2022) already proves the
> three-colour, two-colours-per-vertex case. Its theorem names differ, so the name search missed it.

Date: 2026-12-24. Nothing here has been committed, pushed or posted.
Upstream `main` at the time of checking: 5f2098d5aa4410777edbbc2d49b5b8671eec7835.

## Correction to REPORT.md: the WOWII targets were not free

`GurdjieffTrader/lean-aportes` (public, folder `LeanAportes/WOWII/`, first commit 2026-12-18) has
Lean proofs of WOWII 21, 22, 26, 28, 60, 62, 87, 88, 90, 95, 104, 105, 107, 110, 128, 132, 193, 202,
204, 210, 212, 214 and 447b. The first round missed it because it only looked at the upstream
attributes, PR text and Palomar, and this package is in none of them.

* WOWII 28 and 128, which REPORT.md calls free and "PROVED here", had public proofs six days
  earlier. Ours are independent, but not first.
* WOWII 21, 26, 107 (this round's targets), and 22, 193, 202, 204, 212 are taken, so they were
  skipped. 107 also has a proof in `ysf/lean-proofs` (PR #11208, closed until Palomar accepts it).
* We did not compile the external proofs. Their files contain no `sorry` or `native_decide` outside
  the challenge files; the repository states standard axioms only.

The three counterexamples were still checked numerically (`scripts/verify_21_107_26.py`):
21: 8 <= 7 false; 107: 6 <= 5*1 false; 26: 5 <= 4 false (82 distinct degrees).

**Add to the prior-work check:** GitHub code search for the file stem and theorem name
(`gh api search/code`), and a look at the known proof repositories.

## Proved in this round

| Upstream theorem | File | Prior work found |
|---|---|---|
| `SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours_at_each_vertex` | `SSW3.lean` | **None found** |
| `SelfAvoidingWalk.tendsto_connectiveConstant_integerLattice` | `SAWLimit.lean` | None for this statement. Same mathematics, different encoding and d >= 1, in `AItoBit/erdos528-lean` (PR #7077) |
| `SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours` | `SSW2.lean` | None by name, but it follows at once from Shen's theorem, registered as PALOMAR-2026-12-22-000168 (PR #11361): two colours allow no rainbow triangle |
| `WrittenOnTheWallII.GraphConjecture326.conjecture326` | `WOWII326.lean` | **Already proved** in lean-aportes at commit 66002f7 (2026-12-19), later removed from that package |

Proof ideas:

* `SSW3`: the Georgakopoulos-Spruessel proof (arXiv:0904.1967) of the Galeana-Sanchez/Rojas-Monroy
  theorem. Hamilton cycle in a minimal counterexample, then infinite descent on segments.
* `SSW2`: minimal counterexample, 1 page.
* `SAWLimit`: c(m+n) <= c(m)c(n) by cutting walks and translating, then Mathlib's Fekete lemma.
  The case where some c(n) = 0 (d = 0) is handled separately.
* `WOWII326`: counting edges near a maximum matching forces the graph to be a triangle.

### Checks

* All four compile on 186 (Lean 4.33.1); axioms are `propext`, `Classical.choice`, `Quot.sound`.
  Re-run: `bash scripts/run186.sh SSW2 SSW3 SAWLimit WOWII326`.
* `scripts/check_verbatim.py` confirms that the statements, the copied definitions and their
  docstrings match upstream up to whitespace, and that there is no `sorry`, `native_decide`, `admit`
  or `axiom`. The library files behind the other definitions (`IsTournament`, `matchingNumber`,
  `internalEdges`, `IsWellTotallyDominated`) are the same in the 186 snapshot and on `main`, except
  for one import path.
* **Not compiled on Lean 4.36**: that build was still running. The main lemmas used were looked up
  in the 4.36 sources and exist there. Upstream's files already contain the copied definitions, so
  only the lemmas and proofs need to be moved.

## Remaining free candidates

The OEIS items marked "worth a second look" in REPORT.md were read. A109074 needs the count of
vertically symmetric alternating sign matrices, A218585 needs Hecke equidistribution, A247824
needs primes near index 2.6*10^12, A287616 is a 2026 research paper, A261680 needs an automaton
proof, A001818 conj. 2 is a recent permanent congruence. None is a quick target. The most
elementary one left seems to be `AcyclicEdgeColoringConjecture...maxDegree_le_three` (medium-hard);
its prior work has not been checked by code search.
