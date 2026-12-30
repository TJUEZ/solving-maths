# Report 9 (2026-12-30, third run)

## Result: Erdős 1134, `variants.klarner_seed_one`

Upstream statement (added 2026-12-29, PR #8563, still `sorry`):
`theorem erdos_1134.variants.klarner_seed_one : ¬ 0 < (klarnerOrbit 1).lowerDensity`,
where `klarnerOrbit 1` is the smallest set containing 1 and closed under x ↦ 2x, 3x+2, 6x+3
(OEIS A005658; Klarner's original seed, Guy 1982).

Proof: [lean436/Erdos1134SeedOne.lean](../../lean436/Erdos1134SeedOne.lean). It proves natural density 0
(`klarner_seed_one_hasDensity_zero`), hence the statement.

Mathematics is not ours: Kalmynin (arXiv:2611.22034, Theorem 3) proves it. The Lean proof is an
adaptation of KitaKen1's Apache-2.0 proof of the seed-0 version
([KitaKen1/erdos-1134-lean](https://github.com/KitaKen1/erdos-1134-lean), 2120 lines, Lean 4.33.1).
That proof embeds the set in ℤ₂ × ℤ₃, shows its closure K satisfies K = 2K ∪ (3K+2) ∪ (6K+3), and derives
a contradiction from μ(K) > 0 via stationary-measure cylinder densities. For seed 0 the identity is exact
(0 is a fixed point). For seed 1 it is K = {1} ∪ 2K ∪ (3K+2) ∪ (6K+3); the point 1 has Haar measure 0
(`productHaar_singleton`: it lies in binary cylinders of measure 2^-m), so the two sides agree almost
everywhere (`K_ae_eq`) and every later measure identity goes through unchanged. Other edits: four small
ports to Lean 4.36 / current Mathlib (`Measure.map_smul` now needs measurability, `Nat.strong_induction_on`
case name, a cast in `diagonal_sextuple`).

Check: 186, Lean 4.36.0, `check_overlay.sh` (current upstream `1134.lean` compiled into `work/ov`), 13 s.
No `sorry`, `native_decide` or axioms; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`.
Statement checked with `example : type_of% @Erdos1134.erdos_1134.variants.klarner_seed_one := klarner_seed_one`.

Prior work: none found (2026-12-30). Upstream main (still sorry) and issues/PRs mentioning Klarner/1134
(#8563 adds the statement; #6536, #6432, #6147 concern seed 0); Palomar API (q = Klarner, 1134, Erdos1134,
A005658, Kalmynin: only unrelated 481/787 bundles); plby/lean-proofs (its Erdos1134 is the 2x+1, 3x+1, 6x+1
problem); GitHub code search for `klarner_seed_one` and `klarnerOrbit` (only upstream and a data mirror).
So: "no precedent found", not "first". The upstream docstring itself says the result follows from Kalmynin.

## Scan of upstream commits since 2026-12-29

100 commits, 109 Lean files. Solved statements still `sorry`: most already link a Palomar or GitHub proof
(e.g. 222 gap bound, 37, 98, 531, 603, 903, 217, Beal 17-17-5, lonely runner prime reflection).
Unlinked ones considered and left: 890 liminf (needs Størmer/Pólya on smooth-number gaps), 174 trapezoid
(Kříž), independent spanning trees k ≤ 4, 1088 sqrt bound, 1076 (Bohman–Warnke), lonely runner two-entry
modifications (Silver; may have its own Lean).

Note: upstream `perfect_one_factorization_conjecture.variants.two_mul_prime` is still `sorry`; our
[PerfectOneFactorization](../../lean436/PerfectOneFactorization.lean) (2026-12-27) already proves it.

## Kimberling

No new idea this run (see REPORT8); category (c) chosen per the two-run rule.
