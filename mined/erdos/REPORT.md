# Mining `FormalConjectures/ErdosProblems/` for solved-but-`sorry` statements

Date: 2026-12-24. Scope: only `FormalConjectures/ErdosProblems/`. Nothing was committed, pushed or posted.

## Result

> **Correction (2026-12-25).** The proof below is not the first. KitaKen1/erdos1039-lean (2026-05-15)
> already proves the same bound for z^n - 1 (`Rn_upper_bound_pi_div_two_mul`; axiom-clean when recompiled
> on Lean 4.36). It also claims the main question (rho >= log 2 / n); lefttosolve2/open-math-agents#9133
> (2026-11-27) adapts that part. erdosproblems.com lists the main result as a claimed proof. The
> prior-work check below missed this because it did not read the problem's forum thread.

**One new proof:** `Erdos1039.erdos_1039.variants.roots_of_unity` (Erdős–Herzog–Piranian 1958). If
`f(z) = z^n - 1`, then the largest open disc inside `{|f| < 1}` has radius at most `π/(2n)`.

- File: `Erdos1039RootsOfUnity.lean` (in this folder; also on 186 at
  `/data/workspace/wzx/math/work/mined_erdos/`).
- Compile command:
  `ssh 186 'cd /data/workspace/wzx/math/pkgs/formal_conjectures && . ../../env.sh && lake env lean ../../work/mined_erdos/Erdos1039RootsOfUnity.lean'`
- Axiom output (full log in `Erdos1039RootsOfUnity.compile.log`; it has only linter warnings):
  `'Erdos1039.erdos_1039.variants.roots_of_unity' depends on axioms: [propext, Classical.choice, Quot.sound]`
- The file has no `sorry`, no `native_decide` and no `axiom`. It compiles in about 10 s.
- **Statement fidelity.** `1039.lean` exists only on upstream `main`. It is not in the 9097e2f9
  snapshot built on 186. So the file copies upstream's `def ρ` and the theorem statement verbatim
  (fully qualified names, no `open` in effect). It also adds a verbatim
  `def UpstreamRootsOfUnity : Prop` and checks `example : UpstreamRootsOfUnity := …` plus the
  `type_of%` example. The statement therefore matches upstream text exactly. It is not checked
  against a compiled upstream declaration, because no such declaration exists on 186.
- **Prior-work check.** There are no Palomar entries for `Erdos1039`. No PR or issue proves any
  1039 variant: the GitHub search for "1039" finds only issue #1088 and the two formalisation PRs
  #5875 and #8424. There is no plby entry. No open PR mentions it.
- **Proof idea (elementary).** First, `∏ (w - ζ^i) = w^n - 1`, via `X_pow_sub_C_eq_prod`.
  1. Rotate the centre `c` by an angle `|ψ| ≤ π/(2n)` to a point `w` with `Re(w^n) = 0`. Then
     `|w^n - 1| ≥ 1`, so `w` is outside the disc, and `r ≤ |c|·π/(2n)`.
  2. Every point of the lemniscate has `|u|^n < 2`. If `r > π/(2n)`, then `|c| > 1`, and the radial
     point at distance `r' ∈ (π/2n, r)` would have `|u| > 1 + 1/n`. That gives `|u|^n ≥ 2` by
     Bernoulli, a contradiction.

## Method / numbers

1. On 186 (snapshot 9097e2f9) there are **1941** theorems tagged `research solved` whose proof is
   `sorry`. 757 of them already carry a `formal_proof` tag, which leaves **1184**. Data:
   `erdos_solved_sorry.json`.
2. Re-parsing upstream `main` (codeload tarball, 2026-12-24) changes the picture a lot:
   - **495 more** of these now carry `formal_proof` tags, mostly links to the Palomar registry
     (`palomar-registry.org`).
   - 4 are no longer `sorry`.
   - 133 statements are new on main (`main_only.json`).
3. Prior-work sources checked:
   - all 1999 open PRs, with titles and bodies;
   - a GitHub title search for every remaining problem number (154 + extras), which catches
     closed PRs such as "link Lean proof of X" and the many bot PRs "solve(ErdosProblems):
     formally solved X in N";
   - the Palomar API (`data.palomar-registry.org/api/v1/results?q=ErdosN`, theorem names);
   - plby `sources.yaml` and `src/latest/ErdosProblems/ErdosN.lean`.
4. The full machine table is `triage_all.csv`, with 1317 rows. Columns: main status /
   `formal_proof` link, open PRs, relevant PR-title hits, Palomar ids, statement. 310 rows have no
   main tag, no open PR and no Palomar entry. Only 44 of those have no proof-related PR title hit
   at all, and those 44 are essentially all deep results (analytic number theory, set theory,
   asymptotic extremal combinatorics).

**Main finding:** this directory has been mined very heavily (Palomar, plby, bot PRs). Every
trivially easy solved variant I found was already taken. What is left is almost entirely deep.

## Triage of the candidates that looked tractable

| Candidate | Tractability | Prior work |
|---|---|---|
| 1136 `variants.multiples_of_three` | trivial | **taken**: main tag → Palomar PALOMAR-2026-12-12-000038 |
| 292 `variants.mul / prime_pow / two_mul` | easy (Egyptian fractions) | **taken**: open PR #7059 |
| 939 `variants.seven / eight` | explicit witnesses | **taken**: PRs #2591, #3115, #7298 |
| 1100 `variants.eq_omega` | moderate (construction) | **taken**: Palomar PALOMAR-2026-12-04-000050 |
| 878 `parts.iii_all` | computation at x = 210, or corollary of Pauzner's fork proof | **taken**: Palomar 000050, PR #8888 |
| 668 `variants.four_points`, `parts.ii` | elementary geometry, ~400 lines | **taken**: closed PR #8835 links proofs |
| 112 `ramsey_le / le_ramsey3 / le_three_pow` (main-only) | elementary (neighbourhood splitting) | **taken**: open PR #10677 |
| 1186 `variants.van_der_waerden / probabilistic` | moderate | **taken**: PR #8820 + Palomar 000055 |
| 792 `variants.alon_kleitman` | classic Erdős argument | **taken**: Palomar 2026-12-07-000051 |
| 120 `variants.finite_set` | Steinhaus / Lebesgue density | **taken**: Palomar 000053 |
| 1022 `variants.lt_two` | follows from plby 1022 | **taken**: Palomar 000038 |
| 214 `variants.juhasz` | plby has the general 4-point Juhász | **taken in practice** (plby `Erdos214.lean`) |
| 821 `variants.erdos`, `variants.lichtman` | **immediate corollaries** of `erdos_821` (take ε = 1/2, resp. ε = 0.2), which has an external formal proof (cadamcat/totient-fibers-lean4) | no PR for these two variants; a 3-line closure if upstream imports or links that proof |
| 884 `erdos_884_false_of_hardy_littlewood` | **immediate corollary** of `erdos_884` (`fun _ => erdos_884`), which has an external formal proof (Jayyhk/erdos-lean) | none found for the conditional variant |
| 214 `variants.bounds` (4 ≤ k ≤ 7) | assembly: juhasz (plby) + csizmadia_toth (Palomar 2026-12-15-000008) + monotonicity of `HasRedCopies` + `sSup` | none found; it is an assembly of others' proofs |
| **1039 `variants.roots_of_unity`** (main-only) | elementary analysis, ~150 lines | **untaken → PROVED here** |
| 1039 `variants.pommerenke` (1/(2en²)) | needs Pommerenke's argument; the naive root-centred disc only gives an exponentially small radius | untaken |
| 1189 `variants.simpson` (n ≤ 2^{k-1}) | reduces in a few lines to the Crittenden–Vanden Eynden theorem (k APs covering 2^k consecutive integers cover ℤ), which is itself nontrivial | untaken (other 1189 variants are linked) |
| 368 `variants.tendsto` (Pólya: P⁺(n(n+1)) → ∞) | Størmer via Pell equations with Lehmer's bound; Mathlib has Pell, but substantial | untaken (`subpower` is linked) |
| 660 `variants.altman_planar` (≥ ⌊n/2⌋ distances, convex position) | elementary but delicate convex geometry | untaken |
| 827 `n_four_le` / `n_five_le` | geometry of circumradii, from MaRo15 | untaken |
| 505 `small_dim` (Borsuk, n ≤ 3) | n = 3 is hard (Perkal/Eggleston) | untaken |
| 694 `variants.inf_unique` | Erdős's argument is not elementary as far as I can reconstruct | claimed in bot PRs #2690 / #3212 (closed) |
| 240 `variants.finite` (gaps of S-smooth numbers → ∞) | needs S-unit / Thue finiteness | untaken |
| 1100 `parts.i/ii`, 955, 946, 1057, 830, 186, … | deep analytic number theory | mostly untaken; out of reach |

## Unfinished / suggestions

- The most valuable cheap upstream wins are **closures by linking existing proofs**:
  - 821 `variants.erdos` and `variants.lichtman` follow from `erdos_821`;
  - 884's conditional variant follows from `erdos_884`;
  - 214 `variants.bounds` follows from linked proofs plus a short monotonicity lemma.

  None of these is original mathematics.
- Next original targets in increasing difficulty:
  1. 660 Altman;
  2. 1189 Simpson (formalise Crittenden–Vanden Eynden first, e.g. via the
     Balister–Bollobás–Morris–Sahasrabudhe–Tiba polynomial proof);
  3. 368 Pólya/Størmer;
  4. 1039 Pommerenke.
- Before using any of this, re-check the prior work. The repo is changing fast (several PRs per
  day; Palomar returned HTTP 409 "registry changed" during paging).

## Files here

- `Erdos1039RootsOfUnity.lean`, `Erdos1039RootsOfUnity.compile.log`: the proof and its compile output.
- `triage_all.csv`: the full per-statement prior-work table.
- `erdos_solved_sorry.json`, `main_solved_sorry.json`, `main_only.json`, `cands_with_prs.json`,
  `free_main.json`: extraction data.
- `gh_search_by_num.json`, `gh_summary.txt`: GitHub title-search results.
- Raw downloads (upstream tarball, PR dumps, Palomar data) are in `D:\mathwork\erdos_up` and
  `D:\mathwork\fc_main`.
