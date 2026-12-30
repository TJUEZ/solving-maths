# Scout A1: ErdosProblems/<N>.lean with N < 500 (86 entries of free.json)

Date: 2026-12-30. Read-only. No Lean written, the git repo was not touched, nothing was posted.
Fresh upstream read from D:/mathwork/r1230d/fc (2026-12-30). 186 Mathlib was grepped read-only.

## Summary

The slice is almost used up. Of the 86 entries, 31 are already proved somewhere: an open or merged upstream PR or issue, a Palomar
entry, open-math-agents, plby, lean-aportes, or our own repo. The rest need deep results (Vinogradov, Margulis,
Gowers, sum-product, primes in short intervals, Maynard sieve, ...), large computations, or heavy plane geometry.

Only one target fits the brief, and it has a caveat:

* **`Erdos169.erdos_169.lower_bound`** (Gerver 1977, f(k) ≥ (1−o(1)) k log k). It has a short elementary proof, and Mathlib now
  has exactly the PNT consequence it needs. No Lean proof of this exact statement was found. **But** open-math-agents
  `proofs/erdos-169.R1.H1.lean` (2026-12-20, 1108 lines, 0 sorry) proves the stronger f(k) ≥ c·k^{3/2}
  for its own copy of `f`. That bound implies the upstream statement. This is the same situation as our Erdős 256 `atkinson` (REPORT7).

The other leads (details below) are not recommended:
`erdos_144.variants.strong` (only reachable by porting plby's 14k-line Lean 4.33 development, which has
heavy dependencies) and `erdos_265.variants.super_exponential` (a 30-line corollary of a registered Palomar proof).

## Top candidates

### 1. `Erdos169.erdos_169.lower_bound`, FEASIBLE (est. 350–450 lines); a stronger result is already public in Lean

Statement: ∀ ε > 0, for all large k, `ENNReal.ofReal ((1-ε) k log k) ≤ f k`. Here `f k = ⨆` over sets `A ⊆ ℕ` with `0 ∉ A` and
`A.IsAPOfLengthFree k` of `∑' n : A, (n:ℝ≥0∞)⁻¹`. The 186 snapshot's 169.lean is byte-identical to fresh upstream
(md5 c6b26427…), so plain `check.sh` works.

Proof (Gerver's construction; the route is standard and was checked by hand here):
1. For a prime p, let A_p = {n ≥ 1 : no base-p digit of n equals p−1}, i.e. `∀ j, (n / p^j) % p ≠ p-1`.
2. A_p has no p-term AP, hence no k-term AP for any k ≥ p. Take a, d > 0 with d = p^j·e and p ∤ e. Then
   (a+i·d)/p^j = a/p^j + i·e, so the j-th digit of a+i·d is (a/p^j + i·e) mod p. As i runs over 0..p−1 this takes
   every residue, including p−1. For upstream's `IsAPOfLengthFree`: card t = k ≥ 2 forces d ≠ 0.
3. Reciprocal sum. Let S_m = {r < p^m : the first m digits are ≠ p−1}, so |S_m| ≥ (p−1)^m (induction via r + t·p^m, t ≤ p−2).
   For 1 ≤ d ≤ p−2 the blocks {d·p^m + r : r ∈ S_m} lie in A_p, inside [d p^m, (d+1) p^m), and are pairwise disjoint. So
   Σ_{A_p} 1/n ≥ Σ_{m<M} Σ_{d=1}^{p−2} (p−1)^m / ((d+1) p^m) = (H_{p−1} − 1) · p · (1 − (1−1/p)^M) ≥ p(log p − 1)(1−δ).
4. Take p prime in ((1−δ)k, k] for large k. Then f(k) ≥ (1−δ)k·(log((1−δ)k) − 1)·(1−δ) ≥ (1−ε) k log k eventually.

Mathlib pieces, all confirmed on 186 (`/data/workspace/wzx/math436/pkgs/mathlib`):
* `eventually_exists_prime_mem_Ioc_sub : ∀ᶠ x : ℝ in atTop, ∃ p, p.Prime ∧ ↑p ∈ Set.Ioc ((1 - ε) * x) x`
  (Mathlib/NumberTheory/LSeries/WeakPNT.lean:195). This is exactly step 4.
* `log_add_one_le_harmonic (n) : Real.log ↑(n + 1) ≤ harmonic n` (Mathlib/NumberTheory/Harmonic/Bounds.lean:23).
* `ENNReal.sum_le_tsum`, plus upstream's own API lemma `Erdos169.reciprocalSum_le_f` (in 169.lean).

Rough size: AP-freeness ~80, digit-block counting ~120, disjointness/membership ~80, real/ENNReal sums ~80,
asymptotics ~80.

Prior-work check (commands and results):
* `gh search prs --repo google-deepmind/formal-conjectures "erdos_169"` → #10810 (Palomar link for finite_extremal_sums /
  uniform_tail), #8266 (closed, statements), #6685 (statements). Same search for `"Gerver"` → #11034 (merged 2026-12-21; adds this
  statement; "No proof is claimed"), #8269 (Erdős 3 variants), the rest are moving-sofa PRs. `"169 lower_bound"` → nothing.
* `gh search issues ... "erdos_169"` → none; `"Gerver"` → only sofa issues.
* Palomar `curl -sG https://data.palomar-registry.org/api/v1/results --data-urlencode q=…` (the results are in the `entries` key):
  q=Erdos169 → PALOMAR-2026-12-21-000026 (f(4) > 4.4411 only; rolottr/erdos-169-four-ap-reciprocals, base-55 Kempner set)
  and PALOMAR-2026-12-14-000016 (uniform_tail, finite_extremal_sums, both conditional on Erdős 3). q=Gerver → sofa only.
  q=erdos_169.lower_bound, q="lower_bound 169" → nothing relevant.
* open-math-agents: `gh api repos/lefttosolve2/open-math-agents/contents/proofs/Erdos169.erdos_169.lower_bound.lean` → 404.
  But `gh search code "erdos_169"` found `reductions/erdos-169.R1.lean` (darbybailey) and
  **`proofs/erdos-169.R1.H1.lean`** (credit marksbuild, commit 8bf7f18089 of 2026-12-20, 1108 lines, `grep -c sorry` = 0). It proves
  `H1 : ∃ c > 0, ∀ᶠ k, ENNReal.ofReal (c * (k * √k)) ≤ OMA.S_erdos_169.f k` with c = log 2 / 2^26, k ≥ 2^28.
  OMA's `f` is `⨆ A, (∀ n ∈ A, 0 < n) ∧ ¬HasAP A k, ∑' n : A, 1/n`, with HasAP = ∃ a d, 0 < d ∧ ∀ i < k, a + i d ∈ A. This equals
  upstream's f for k ≥ 2, so **H1 implies erdos_169.lower_bound** (c√k ≥ log k eventually). We did not compile it.
* `gh search code "erdos_169.lower_bound"` → upstream and data mirrors (dsj1984/whatssettled-data, ryantuck/erdos-ai) only.
  `gh search code "Gerver language:Lean"` → only moving-sofa repos. `"Kempner IsAPOfLengthFree"` → two markdown notes.
  rjwalters/lean-genius `Erdos169Problem.lean` is "axiomatized" (uses `axiom`). l4rp7/formal-conjectures-proofs has
  Markdown proofs for f(6), f(8), f(9) values. darbybailey/f3-lower-bound covers f(3) only.
* Forum thread 169 (curl + strip): f(3)/f(4) record claims with Lean (computoergosum "Principia"); they say "We do not claim
  anything about the growth of f(k)". Tao/Alexeev discuss Gerver's equivalence with Erdős 3. No Lean proof of Gerver.
* Botnet `api/forum/search?q=Gerver` → only the "Erdos #169 kickoff" post (restates Gerver's bound; no Lean).
Verdict: no precedent found for this statement, but it follows from a public stronger Lean proof (OMA H1).

### 2. `Erdos144.erdos_144.variants.strong` (density 1 for every c > 1), NOT a few-hours job

plby's pinned proof of `erdos_144` (c = 2, Apache-2.0) uses c only in `HasCloseDivisors` (d₂ < 2d₁) and in the resolution
hypothesis `2 * B / K < Real.log 2`. These appear in about 5 files (CRTClose, BlockCRTClose, PrimeTransfer, FinalTransfer, Harmonic). The
ratio is 2/cardinalCutoff(s) → 0, so `log c` would work for any c > 1. However, the development is Lean/Mathlib v4.33.0,
14,003 lines in `Erdos144/` alone, plus imports from PrimeNumberTheoremAnd, UnitFractions, BoundedGaps, Erdos448
(27 files, about 1 MB), Erdos697 and Erdos321. Porting that to 4.36 is days, not hours. No precedent found for the strong statement:
PRs "erdos_144" → #11768 (Erdős–Hall link), #6661, #6658; Palomar → only PALOMAR-2026-12-24-000136 (Erdős–Hall, the density-0
side); code search "erdos_144.variants.strong" → upstream and mirrors only; the forum thread has no Lean.
`maier_tenenbaum` (the (log n)^{-β} version) needs scale-dependent resolution and is harder.

### 3. `Erdos265.erdos_265.variants.super_exponential`, trivial corollary, not recommended

It follows in about 30 lines from `erdos_265.variants.kovac_tao` (a_n^{1/β^n} → ∞ for some β > 1 implies a_n^{1/n} → ∞), which is
PALOMAR-2026-12-21-000012 and linked upstream (#11017). We would have to compile their proof.

### Side note: Erdős 273 `variants.three` (taken)

A covering system with moduli of the form p−1 exists with lcm 360 (12 moduli 2,4,6,10,12,18,30,36,40,60,72,180;
residues 0,1,3,7,11,1,1,7,23,19,67,175; verified in Python). It would be a ~100-line `decide` proof, but the statement is
**taken**: open upstream PR #8741 "feat(ErdosProblems/273): prove variants.three" (2026-11-30), plus closed PRs #2431, #2767, #2866 and others.

## Per-entry verdicts (86)

TAKEN = proof exists elsewhere (evidence given). DEEP = needs results far beyond Mathlib. COMP = huge computation.

| # | theorem | verdict |
|---|---|---|
| 0 | Erdos1.erdos_1.variants.least_N_9 | COMP: needs "no 9-element sum-distinct subset of [1,160]" (exhaustive search) |
| 1 | Erdos10.erdos_10.variants.gallagher | DEEP (Gallagher sieve) |
| 2 | Erdos11.erdos_11.variants.finite_bound2 | COMP (all odd n < 2^50) |
| 3–6 | Erdos112 larson_mitchell, ramsey_le, le_ramsey3, le_three_pow | TAKEN: upstream #10677 (PR text proves all four; ThreeColour.lean, Digraph/Ramsey.lean) |
| 7 | Erdos114.erdos_114.variants.large_n | DEEP (Tao); also open PR #10573 links Zhang's proof for all degrees |
| 8–10 | Erdos117 erdos_117, lecomte_exact, lecomte_small | DEEP (Pyber/Lecomte group theory, all groups incl. infinite) |
| 11 | Erdos132 hopf_pannwitz | TAKEN: Palomar fc_hopf_pannwitz (REPORT7) |
| 12 | Erdos132 erdos_fishburn | Heavy plane geometry (5 or 6 points, 2-distance sets); no Lean infrastructure; out |
| 13 | Erdos132 convex_position | Heavy geometry (CDL25) |
| 14 | Erdos138 upper | DEEP (Gowers' bound for W(k)) |
| 15 | Erdos142 lower | DEEP (r_k(N) = o(N/log N) for all k, [OAI26]) |
| 16 | Erdos143 parts.iii | DEEP (Koukoulopoulos–Lamzouri–Lichtman) |
| 17 | Erdos144 erdos_144 | TAKEN: plby (pinned in docstring) |
| 18 | Erdos144 variants.strong | Candidate 2: plby adaptation, large port |
| 19 | Erdos144 variants.maier_tenenbaum | DEEP/large (quantitative Maier–Tenenbaum) |
| 20 | Erdos149 hjk22 | DEEP (probabilistic, 1.772Δ²) |
| 21 | Erdos149 max_degree_le_three | TAKEN: open-math-agents opg-strong-edge-colouring R2.H2 (REPORT7) |
| 22–24 | Erdos165 lower_bound_quarter, lower_bound_third, limit_not_quarter | DEEP (triangle-free process, CJMS) |
| 25 | Erdos169 lower_bound | **Candidate 1**: feasible; stronger bound public in OMA |
| 26–27 | Erdos176 l_equals_2, l_equals_sqrtk | TAKEN: open PR #6758 (proofs of the N(k,2) and N(k,c√k) bounds); Palomar PALOMAR-2026-12-12-000047 (cubic bounds) |
| 28 | Erdos207 erdos_207 | DEEP (high-girth Steiner triple systems, KSSS) |
| 29, 30, 34 | Erdos216 erdos_216, g4, horton | TAKEN: open PR #11717 "link the Lean proofs for the main theorem, horton and g4" (2026-12-24) |
| 31–33 | Erdos216 g5, g6_exists, g6 | Long case analysis or SAT (g6 = 30); infeasible without native_decide |
| 35 | Erdos223 erdos_223 | DEEP (Swanepoel exact values) |
| 36–37 | Erdos223 spatial, asymptotic | TAKEN: Palomar PALOMAR-2026-12-21-000088 (+ PR #11072) |
| 38 | Erdos227 erdos_227 | DEEP (Clunie–Hayman construction) |
| 39 | Erdos23 n5 | COMP (McKay catalogue) |
| 40 | Erdos233 upper_bound_unconditional | Needs RH as a Lean theorem; the RH-conditional version is linked to Palomar (#10154) |
| 41 | Erdos242 mordell | TAKEN: Palomar PALOMAR-2026-12-24-000089 (full Mordell theorem) |
| 42 | Erdos256 erdos_256 | TAKEN: lean-aportes PALOMAR-2026-12-21-000013 (log f ≪ (log n)^4) |
| 43–44 | Erdos256 nthRoot_tendsto, atkinson | DONE by us (lean436/Erdos256Atkinson.lean) |
| 45 | Erdos256 bourgain_chang | DEEP |
| 46 | Erdos265 super_exponential | Corollary of Palomar kovac_tao (candidate 3, not recommended) |
| 47–48 | Erdos265 folklore_irrational, folklore_upper_bound | TAKEN (= Erdős 263 folklore, REPORT7) |
| 49 | Erdos27 erdos_27 | TAKEN: plby (pinned) |
| 50 | Erdos273 variants.three | TAKEN: open PR #8741 (we found an lcm-360 covering anyway) |
| 51 | Erdos278 erdos_278_min | TAKEN: AItoBit (REPORT7) |
| 52 | Erdos293 lower_bound | DEEP: BvD Thm 3 uses their Thm 1 (sum-product of Hart–Iosevich + Vinogradov) |
| 53 | Erdos293 upper_bound | TAKEN: DanDaDaDanDan/lean (REPORT6) |
| 54–56 | Erdos3 green_tao, gowers, leng_sah_sawhney | DEEP |
| 57 | Erdos325 wooley | DEEP (counts distinct sums of three cubes) |
| 58 | Erdos335 AckelsbergRichterTheorem14 | DEEP (2026 research) |
| 59 | Erdos336 known_bounds | Hard (Grekos and Nash constructions plus finiteness of the maximum) |
| 60–61 | Erdos343 erdos_343, szemeredi_vu | DEEP |
| 62 | Erdos360 erdos_360 | DEEP (Conlon–Fox–Pham) |
| 63 | Erdos371 real_density | DEEP; PR #7717 transports the OpenAI Lean statement |
| 64–66 | Erdos387 erdos_387, guy, large_k | DEEP (Bui–Naprienko–Pratt–Zaharescu 2026) |
| 67–68 | Erdos402 erdos_402, equality | DEEP (Balasubramanian–Soundararajan) |
| 69 | Erdos416 parts.ii | TAKEN: OpenAI Lean (openai/math), cited in docstring |
| 70–71 | Erdos416 Pillai, Erdos | TAKEN: open PR #9427 "link verified Lean 4 proofs for 4 variants" (Pillai has an elementary proof, but it is taken) |
| 72–73 | Erdos416 Maier_Pomerance, Ford | `answer := sorry`, so unprovable as stated; also #9427 |
| 74–75 | Erdos451 lower_bound, van_doorn_tang | DEEP: the paper (arXiv 2606.19863) needs primes in (k, k+k^θ), θ ≈ 0.525, even for small n |
| 76 | Erdos457 upper | DONE by us (lean436/Erdos457Upper.lean) |
| 77 | Erdos470 odd_weird_10_pow_21 | COMP |
| 78 | Erdos471 erdos_471 | DEEP (needs Vinogradov's three-prime theorem) |
| 79 | Erdos496 erdos_496 | DEEP (Margulis/Oppenheim, ternary diagonal form) |
| 80–81 | Erdos5 merikoski, merikoski_measure | DEEP (Maynard sieve) |
| 82 | Erdos60 two_copies | Open PR #9258 says it is actually open; out |
| 83–84 | Erdos78 li, li_strongly_explicit | DEEP (explicit Ramsey graphs) |
| 85 | Erdos8 erdos_8 | DEEP (needs Hough's minimum-modulus theorem) |

Taken/done count: 31 rows (3–6, 11, 17, 21, 26–27, 29, 30, 34, 36–37, 41, 42, 43–44, 47–48, 49, 50, 51, 53, 69, 70–73, 76).

## Commands used for the batch "taken" check

* `gh search prs --repo google-deepmind/formal-conjectures "erdos_<N>" --limit 15 --json number,title,state,createdAt` for
  N in {1,10,11,112,114,117,132,138,142,143,144,149,165,169,176,207,216,223,227,23,233,242,265,273,293,3,325,335,336,343,360,
  371,387,402,416,451,470,471,496,5,60,78,8} (`--state all` is invalid in this gh version; omit `--state` to get both).
* Palomar: q in {Erdos169, 169, Gerver, Erdos293, Erdos144, "Maier Tenenbaum", Erdos216, "empty convex", Erdos265, Erdos176,
  hopf_pannwitz, …}. Note: the JSON field is `entries` (with `formalization.theorem_names`).
* open-math-agents `proofs/<name>.lean` via `gh api …/contents/…` (404 for Erdos169.erdos_169.lower_bound,
  Erdos144.erdos_144.variants.strong); `gh search code "erdos_169"` found the OMA R1/H1 files.
* Forum threads 144, 169, 451 (curl + strip). arXiv 2606.19863 and erdosproblems.com/static/UnitFractions.pdf read with
  pdftotext (downloads kept in separate directories under %TEMP%).
* `gh search code --repo lefttosolve2/open-math-agents` after the rate limit reset: "Gerver" → reductions/erdos-169.R1.lean, plus
  unrelated mo-267283 and Erdos193 files; "erdos-169" → the R1 reduction and proofs/erdos-169.R1.H1.lean; "closeDivisorSet" → 0;
  "Maier" → only Erdos5 hildebrand_maier and Erdos687 maier_pomerance files (nothing on 144).
