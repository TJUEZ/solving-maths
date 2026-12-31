# Report 11 (2026-12-31, second run)

## State at the start

- origin/main = 11c0c77 (checked with `gh api`; `git fetch` over https failed again: "Empty reply from server").
- `monitor/monitor.py`: no changes (`changes=0`, 125 solved-without-Lean Erdős problems, all already touched by others).
- Upstream formal-conjectures: no commit after 384a0d0e (2026-12-30 10:37 UTC).
- erdosproblems database (teorth/erdosproblems): no status change to proved/disproved since 2026-12-26 (only Lean and OEIS links).
- Palomar: our Erdős 644 submission `6ausxvs0x9eg` is still `awaiting-review` (no review started, no queue position). Registry
  revision 4680, 4677 results.
- JSP problem bank (TheJustinSunPrize/awards): no commit since 2026-11-25.

## Category choice

Kimberling (a) had no substantive progress on 12-26 (twice) and 12-31, so the rule says (b) or (c).

(b) Bounty problems: nothing realistic.
- Erdős prize problems with small prizes: #647 (£25, "is there n > 24 with max_{m<n}(m+τ(m)) ≤ n+2?") is searched to 10^20 (forum,
  2026-10) and 10^22 (veljjanoski); #470 (odd weird numbers, $10) to 10^21 (Fang); #1052 (unitary perfect numbers, $10) and #7, #634, #661
  are research problems.
- BrainChain: all 261 problems are open; none is claimed.
- JSP: bank unchanged; Lean-only claims were already exhausted (REPORT of 2026-12-29).

(c) The candidate list in the scheduled task is exhausted:
- `AcyclicEdgeColoringConjecture ... maxDegree_le_three`: done by us (`lean436/AcyclicEdgeDeg3.lean`).
- Erdős 660 `altman_planar`, 368 `tendsto`, 1189 `simpson`: taken by others (2026-12-25, see memory/REPORT7).
- Erdős 1039 `pommerenke` (ρ ≥ 1/(2e n²)): follows at once from KitaKen1/erdos1039-lean `erdos1039_rho_lower_bound_log_two_div`
  (ρ(f) ≥ log 2 / n for every monic f with roots in the closed unit disc; based on Liam Price's proof), since log 2 / n ≥ 1/(2e n²).
  We did not compile that 7,093-line file again; it was axiom-clean when recompiled on 2026-12-25.
- Erdős 644 r = 7 variants (`seven_eighths_upper_bound`, `four_m_lower_bound`): `four_m_lower_bound` is proved in
  [barislabs/erdos-644-transversals](https://github.com/barislabs/erdos-644-transversals) (2026-12-30 20:30 UTC); the r = 7 upper bounds
  are a crowded field (Keven-Crick, llopez-s 31/37, skyvegetable666 11/13, xccElephant, f3rnandomoreno, ramuza0113-sketch, rolottr, ...).

The most valuable free (c) target left from the round-10 scout tables is **Kourovka 18.1** (no precedent found; see below).

## Erdős 644 `r_eq_six`: a later proof by another group

barislabs/erdos-644-transversals (created 2026-12-30 20:30:29 UTC) contains Lean proofs of `r_eq_six` (f(k,6) = k) and
`four_m_lower_bound`, packaged for Palomar (`formalization.yaml`, `comparator.json`). Our `r_eq_six` was public at 12:33 UTC the same day
(commit df94c0d) and submitted to Palomar at 13:54 UTC. Their README describes the odd case as: two edges sharing just over half their points
force every k-subset of their union into the family; the union is enlarged to 2k points; a block design gives six edges with no 2-point
transversal. That is the same overall plan as ours (REPORT10, steps 3-4); the intermediate lemmas differ (they grow a "full" set from 3m+1 to
4m+2 points, we use two disjoint edges directly), and their 6+4 block design is isomorphic to ours (checked by a permutation search; it is
probably the only design of that shape). They cite open-math-agents, f3rnandomoreno, Ovidio1988 and ramuza0113-sketch, not us. We cannot tell
whether they saw our repository. No action was taken (contacting them or Palomar needs the owner's decision).

**Update (2026-12-31 13:41 UTC).** With the owner's approval we opened upstream issue
[google-deepmind/formal-conjectures#13304](https://github.com/google-deepmind/formal-conjectures/issues/13304),
as CONTRIBUTING asks while a Palomar entry is pending. It links the first public commit (df94c0d, pushed
2026-12-30 12:33 UTC), the Palomar package (42fd894b) and the Palomar verification run, credits open-math-agents,
and lists the barislabs repository with its creation time. Before posting we checked that the three upstream files
behind the statement (`644.lean`, `Hypergraph/Extremal.lean`, `Hypergraph/Finite.lean`) are unchanged from 9e65053d
to main 384a0d0e, and that nobody had reported an `r_eq_six` proof upstream. At that time the Palomar submission
was still awaiting review, and the registry had added nothing since PALOMAR-2026-12-25-000244. The PR that adds the
`formal_proof` link waits for an entry id and a new yes from the owner. Nobody else was contacted.

## Kourovka 18.1 (main work of this run)

Upstream: `Kourovka.«18.1».kourovka_18_1` (added 2026-12-24, PR #11797), tagged `research solved` on the strength of M. Amiri,
J. Pure Appl. Algebra 228 (2024) 107632 = arXiv:2002.11455. Prior work (2026-12-31): no Lean proof anywhere (upstream PRs/issues: only
#11797; Palomar: nothing; GitHub code search for `kourovka_18_1`: only upstream and data mirrors; open-math-agents: no 18.1 file).

Two subagents ran in parallel: a prover for Frobenius' theorem and a mathematician auditing Amiri's proof (Section 2, line by line, with
computer checks on 141 groups). Full write-up: [kourovka181/PROOF.md](../../kourovka181/PROOF.md); summary in
[kourovka181/README.md](../../kourovka181/README.md).

### Finding: the published proof does not work (arXiv v18 text)

* Theorem 2.7 (`main3341`) is false: SL(2,3), p = 2, B = {-1}, d = 3 (8 elements of order 6 cannot be placed in three C₃-cosets of C₂₄,
  which hold at most 6 elements of order divisible by 3). 49 of 890 tested instances fail, in 19 groups.
* Theorem 2.8 (`main33`) is false: A₄, d = 6 (also A₅, d = 30). The main corollary is its case d = exp G.
* Lemma 2.6(ii) (`jai`) is false (C₁₈), and every coset-moving step relies on it.
* Proposition 2.2 (`dis`) and Lemma 2.4 (`ja`) are true (some proofs need repair).

The coordinator rechecked the two main counterexamples by hand (cosets y + {0, 8, 16} of C₃ in Z/24 contain exactly one element of order
prime to 3; in A₄ the involutions take orders 2, 6, 6 and leave 6 slots for 8 elements of order 3) and ran `certificates.py` locally.
The journal text could not be accessed. No earlier discussion of these errors was found (Kourovka Notebook v52 lists 18.1 as solved;
citing papers use the result as a black box; the MathOverflow question 104183 has no objection). The statement is very likely true
(GAP check up to order 511 in 2012; 141 larger groups here), but in our assessment the general case is unproved: only solvable groups
(Ladisch) and the cases below are known.

### Lean

[kourovka181/K181Partial.lean](../../kourovka181/K181Partial.lean) (671 lines; 186, `check_overlay.sh` with the current upstream
`18_1.lean` in `work/ov`; exit 0, 8 s; no sorry/native_decide/axioms; `#print axioms` gives propext, Classical.choice, Quot.sound):
* `K181.kourovka_18_1_of_counting`: Hall's marriage theorem reduces the upstream statement to the counting inequality
  "for every finite set ds, #{y ∈ C_n : y^d = 1 for some d ∈ ds} ≤ #{x ∈ G : x^d = 1 for some d ∈ ds}"; checked against upstream with
  `example : type_of% @Kourovka.«18.1».kourovka_18_1`.
* `K181.kourovka_18_1_of_isCP`: every finite group whose non-identity elements all have prime-power order satisfies 18.1 (covers A₅, A₆,
  PSL(2,7), PSL(2,8), ...). Proof: with D the divisors e of n such that all solutions of x^e = 1 lie in the union, m = lcm D satisfies
  sol(ds) = sol({m}) in G (prime-power orders) and sol_C(ds) ⊆ sol_C({m}); then Frobenius. No precedent found.
* Frobenius' theorem (`frobenius_dvd_card_pow_eq_one`): **adapted, not ours**, from open-math-agents
  `reductions/opg-subgroup-formed-by-elements-of-order-dividing-n.R1.H2.R3.lean` (Oceanswave, 2026-12-02, Apache-2.0; credited in the file).

The general upstream statement cannot be formalized now: there is no valid proof to follow. Formalizing the solvable case would take an
estimated 900–1,600 more lines (PROOF.md section (c), items L7–L9); it was not started.

### Needs the owner's decision

Whether to tell formal-conjectures (status `solved` → `open`, or a note), Amiri, or the Kourovka Notebook editors. Drafts (not sent) are
outside the repo in `D:/mathwork/r1231b/drafts/`.
