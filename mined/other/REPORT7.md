# Seventh round (2026-12-28)

Nothing was posted outside this repository. Upstream `main` is 862ce93.

## Proved: two known upper bounds of Erdős 256

`Erdos256.erdos_256.variants.atkinson` (log f(n) ≪ √n log n) and `.variants.nthRoot_tendsto` (f(n)^(1/n) → 1), in
[lean436/Erdos256Atkinson.lean](../../lean436/Erdos256Atkinson.lean). In fact log f(n) ≤ 5 √n log n for n ≥ 3.

Compiled on 186 (Lean 4.36.0) in 8 s; axioms `propext`, `Classical.choice`, `Quot.sound`. The 186 snapshot of `256.lean` differs from
upstream, so the current file was compiled into the overlay; use `check_overlay.sh`. Both statements are checked with `type_of%`; as a
control, the same file checked against another theorem of `256.lean` is rejected with a type mismatch.
`scripts/verify_erdos256.py` tests the inequalities numerically, without Lean, for 12 values of n up to 3000 (grid search).
The proof outline is in the header of the Lean file.

**Prior work: stronger results were already formalised.** GurdjieffTrader/lean-aportes, PALOMAR-2026-12-21-000013, proves log f(n) ≪ (log n)⁴
and Odlyzko's bound for the same `f`. Both of our statements follow from it. Its proof also uses Fejér kernels. We did not compile it.
No direct proof of these two statements was found: upstream PRs and issues, Palomar, open-math-agents, GitHub code search, Botnet, the
erdosproblems.com thread, one web search.

## Dropped because already proved elsewhere (none compiled by us)

| Statement | Where |
|---|---|
| Erdős 813 `erdos_hajnal` | work in open-math-agents; upstream issue #8461 also says the log-free upper bound n^(1/2) has no accessible proof |
| Erdős 909 `variants.one` | upstream PR #12625 (opened 2026-12-27) |
| Cereceda `many_colours`, `polynomial` | lean-aportes; upstream PR #12631 |
| Uniform forests `spanning_tree` | Palomar, according to the title of an upstream PR that links the entry |
| Ruskey–Savage `quadratic`; Chudnovsky–Seymour–Sullivan upper bounds | upstream PRs #11901; #11592, #11769 |
| Erdős 278 `erdos_278_min` | AItoBit/erdos278-palomar, named in the header of the upstream file |
| Erdős 1117 `part.a` | cadamcat/max-modulus-points-lean4 (PALOMAR-2026-11-06-000007), TheJustinSunPrize/awards #5069 |
| Erdős 149 `max_degree_le_three` | open-math-agents `opg-strong-edge-colouring-conjecture.R2` with `R2.H2` (cubic case) |
| Erdős 265 `folklore_*` | the same theorem as Erdős 263 `folklore`, linked upstream |
| Erdős 1045 `pommerenke` | spiderduckpig/erdos-1045-lean claims the exact maximum for every n |
| Erdős 606 `interval` | plby/lean-proofs `Erdos606.lean` proves the full classification for large n; small n not checked |
| Erdős 132 `hopf_pannwitz` | Palomar (`fc_hopf_pannwitz`) |
| Erdős 1143 `short`, `ruzsa` | lean-aportes; upstream PR #11900 |
| Erdős 112 `ramsey_le`, `larson_mitchell` | upstream issue #10677 |
| OQP 35 `ame_4_exists_of_odd` | upstream issue #9943 (external Lean proof) |

## Lessons

1. `crosscheck_oma.py` had a silent gap: GitHub cuts the listing of `proofs/` at 100,000 files, so `opg-*` and `wp-*` proofs looked absent.
   The script now warns. Names starting with a capital letter (Erdos…, Green…) are not affected.
2. New script `scripts/filter_prs.py` compares the remaining statements with Palomar and the newest 4,500 upstream PRs in one pass:
   484 → 272. Of the survivors looked at closely, almost all elementary ones were still taken.
3. Search issues and PRs by descriptive words, not only by theorem name. That is how the earlier 1117 proofs were found.

## Next

The supply of easy solved-but-unproved statements looks exhausted; what is left is mostly research-level (see `clean.json` from the script).
Better options: statements added upstream on the day of the run, or a Kimberling problem if there is a new idea.
