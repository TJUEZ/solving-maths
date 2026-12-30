# Report 10 (2026-12-30, fourth run: parallel subagents)

The user asked for more parallel subagents. Plan: five scouts first, then provers on whatever the scouts found.

## Round structure

- Input: 451 upstream statements (upstream main of 2026-12-29, commit 9e65053d) tagged `research solved` that still had `sorry`, had no
  `formal_proof` link and were not in lefttosolve2/open-math-agents `proofs/` (script `scripts/crosscheck_oma.py`).
- Scouts: Erdős N < 500 (A1), Erdős N ≥ 500 (A2), Wikipedia/OEIS/Hilbert/Millennium/Kourovka (B), Green/Paper/Other/Arxiv/OQP/
  OptimizationConstants/WOWII (C). Their per-entry verdicts and prior-work commands are in [round10/](../round10/).
- A fifth agent triaged the 131 MathOverflow statements added upstream since 2026-12-24 and ran searches ([mo2/](../mo2/README.md)).
- No upstream commits had landed since 2026-12-29 16:11 UTC, so there was no newer source.

### Scout results

Almost everything is taken or deep:
- Taken: open upstream PRs (e.g. 273 three, 416 Pillai, 216, 176, 908, 697, 576, 811, 1172, 909, 593, DegreeDiameter #12913),
  Palomar entries (242, 223, PropertyB, Green 13, WOWII 431a, Grothendieck constant), open-math-agents (644 r = 4, 5 exact values under other names,
  OEIS A100478), lean-aportes and plby (1076, 1120, 784).
- Deep: 451, 293, 471, 496, 387, Kourovka 18.1 (Amiri; would need Frobenius' theorem, > 1500 lines), Firoozbakht consequence (needs
  sharper prime counting than Mathlib's PNT), C55a (needs entropy compression), Erdős 144 strong (porting a 14,000-line development).
- Feasible but the mathematics is already in Lean: Erdős 169 Gerver lower bound (open-math-agents proves a stronger bound), Green 8 qualitative
  (done below).
- One unclaimed, purely combinatorial piece: the odd-k case of Erdős 644 `r_eq_six` (done below).
- Upstream oddities noted by scout C (not reported anywhere): `c10b_lower_bound` and the C14 lower bounds cannot be proved as stated because the
  infimum of an empty set is 0; Weil's criterion has an unconditional Lean proof (PR #10730), which suggests its definitions are too weak.

## Result 1: Erdős 644, `variants.r_eq_six` (f(k, 6) = k for all k ≥ 2)

File: [lean436/Erdos644R6.lean](../../lean436/Erdos644R6.lean) (872 lines).

Meaning: if every at most 6 members of a family of k-sets can be met by 2 points, the whole family can be met by k points, and k is
best possible. The theorem is Erdős–Fon-Der-Flaass–Kostochka–Tuza (1992). We could not find their proof (the 1992 journal is not online;
FKW99 and later papers only cite it), so the odd case was reconstructed by our prover agent:

Suppose k = 2n + 1, n ≥ 1, and no k points meet every edge. Then every set of at most k points misses some edge.
1. Frame lemma: for disjoint edges P, Q, every edge G has at least n + 1 points in P or in Q. Otherwise split P = P1 ∪ P2 and Q = Q1 ∪ Q2
   with |P1| = |Q1| = n containing G ∩ P and G ∩ Q. Edges missing P1 ∪ Q1, P1 ∪ Q2 and P2 ∪ Q1, together with P, Q, G, are six edges with no
   two-point transversal (a two-point transversal must take one point of P and one of Q).
2. Swap and cone lemmas: if an edge G meets an edge E (disjoint from some edge P) in exactly n + 1 points, then Z ∪ R is an edge for all
   Z ⊆ E, R ⊆ G ∖ E with |Z| + |R| = k (queries forced by the frame lemma).
3. For disjoint edges A, B, an edge with exactly n + 1 points in A has its other n points in B; hence every k-subset of A ∪ B is an edge.
4. Design: give the 2k points of A ∪ B types {014, 234, 145, 025, 035, 123} once and {012, 034, 135, 245} (k − 3)/2 times. The six sets
   "points whose type omits j" are k-subsets of A ∪ B, hence edges, and no two points meet all six because any two types intersect.
   ([round10/design644.py](../round10/design644.py) checks the design for k ≤ 29.)

The lower bound (complete family on 2k − 1 points) and the even case (halving two disjoint edges) are adapted from
open-math-agents `proofs/Erdos644.erdos_644.parts.ii.R1.H1.R2.H3.lean` (Apache-2.0, noted in the file header). That file proves only
k ≤ f(k, 6) ≤ 2⌈k/2⌉.

Checks:
- Server 186, Lean 4.36.0, compiled against the current upstream `644.lean` and `Extremal.lean` (md5 84e66e72…, 8e89cef2…, identical to upstream
  9e65053d). The snapshot's older `Extremal.lean` was swapped out in a private overlay `work/p644/ovm`; the other imported definition files
  (`Finite.lean`, `Basic.lean`, `Uniform.lean`) are identical to upstream. Recompiled by the coordinator: exit 0, 9 s.
- `#print axioms Erdos644R6.r_eq_six`: propext, Classical.choice, Quot.sound. No sorry, native_decide or axioms in the file.
- `example : type_of% @Erdos644.erdos_644.variants.r_eq_six := Erdos644R6.r_eq_six` compiles.
- Independent compile on GitHub Actions against upstream 9e65053d (`.github/workflows/verify.yml`): passed, with the same axioms output for both
  files ([run 52750762635](https://github.com/TJUEZ/solving-maths/actions/runs/52750762635)).

Prior work (2026-12-30): none found. Upstream PRs and issues (only #10604 adding the statements, issues #10602 and #849); Palomar search
(644, Erdos644, transversal; no entry); code search for `erdos_644.variants.r_eq_six`, `r_eq_six` and `subfamilyTransversalBound` (only upstream and
open-math-agents' bounds); the 2026 Lean works on Erdős 644 treat r = 7, 8 or large samples (Keven-Crick/erdos-644-unified-transversal-lean4 says r ≤ 6 is
"not reproduced"; Xiang 2026; Ovidio1988 f(12, 7) = 10; skyvegetable666 11/13; 1337isnot1337/solved-conjectures); rjwalters/lean-genius states
f(k, 6) = k with `sorry`. So: "no precedent found", not "first".

## Result 2: Green's Open Problem 8, `variants.qualitative`

File: [lean436/Green8Qualitative.lean](../../lean436/Green8Qualitative.lean) (266 lines).

Statement: for every η > 0 there is ε > 0 such that every A ⊆ {1, …, N} with at most εN² Schur triples (x + y = z) becomes sum-free after
deleting at most ηN elements (Green 2005, Corollary 1.6). Proof: greedily delete disjoint solutions; the triangles (x, x + a, x + a + b) in
ℤ/(2N + 1) are edge-disjoint, so Mathlib's triangle removal lemma (`TripartiteFromTriangles.farFromTriangleFree`,
`FarFromTriangleFree.le_card_cliqueFinset`, as in Mathlib's corners theorem) gives many triangles, while without wrap-around every triangle comes
from a Schur triple. ε = triangleRemovalBound(η/81).

Checks: 186, current upstream `8.lean` in the overlay (md5 c4ed7f8d…, identical to upstream), recompiled by the coordinator (exit 0, 7 s);
axioms propext, Classical.choice, Quot.sound; `type_of%` check compiles; also in the GitHub Actions workflow.

Prior work: no proof of this exact statement (upstream PRs #9164, #12442 only; Palomar, code search, open-math-agents, Botnet). The
mathematics is already in Lean as the lemma `schur_removal` in ChironTheCentaur/formal-conjectures-proofs
(`FormalConjecturesProofs/Erdos748CameronErdosFC.lean`) and in open-math-agents (`proofs/Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown.lean`).
Our argument differs (no edge deletion counting) and copies no code.

## Erdős 1108: all prime exponents

`fsum` with every prime exponent 17 ≤ p ≤ 337 and largest element n ≤ 70 (log₂ 71! < 340, so this covers every exponent for sums below 71!):
no perfect power except the trivial 1 = 1!. With the earlier run (exponents 2–13 up to 87!), every perfect power below 71! that is a sum of
distinct factorials is already in OEIS A051761/A025494. Log: 186 `/data/workspace/wzx/fsum/allp.err`.

## MathOverflow (mined/mo2)

124 new statements triaged: 71 not settleable by finite computation, 41 finitely checkable but already searched far by others, 12 searched
(475478, 343742, 418213, 418058, 518465, 513021, 515132, 432432, 512317, 518324, 518315, 506281). No witness or counterexample. 506281 is
already solved in open-math-agents (`proofs/mo-506281.lean`); open-math-agents also has 474015 and disproofs of 52552 and 515601.

## Incident

While setting up its overlay, the 644 agent put a fresh `Extremal.lean` into the shared `work/ov`, which broke `check_overlay.sh` for about
eight minutes (no other compile ran then). It moved it to a private overlay and restored `work/ov`. Rule for next time: new
FormalConjecturesForMathlib files go into a private overlay, never into `work/ov`.

## Next

- Upstream: scan commits after 9e65053d.
- Erdős 644: with the user's approval, submitted to Palomar on 2026-12-30 (submission `6ausxvs0x9eg`). The package is the orphan branch
  [palomar-erdos644-r6](https://github.com/TJUEZ/solving-maths/tree/palomar-erdos644-r6), commit 42fd894b: `Erdos644Challenge.lean` (definitions and
  statement copied verbatim from upstream, imports only Mathlib), `Erdos644Solution.lean` (the proof as a Lean module), `formalization.yaml`, `comparator.json`.
  Before intake: compiled on 186 (identical `pp.all` statement output from Challenge, Solution and upstream 9e65053d), and Palomar's reusable preflight workflow
  passed ([run 52762555244](https://github.com/TJUEZ/solving-maths/actions/runs/52762555244), status pass, no warnings). Palomar's own verification passed
  13:57 UTC. Registration needs the user's decision after reading the review. Palomar has registered no entry since 2026-12-25, so this may wait.
  An upstream PR can only link the proof once a registry entry exists.
- Remaining feasible-but-precedented items: Erdős 169 Gerver lower bound.
