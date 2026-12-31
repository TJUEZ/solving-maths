"""Assemble k181/Frobenius.lean from the extracted open-math-agents code.

Usage: python -I assemble.py <prior_dir> <out_file>
"""
import re
import sys

prior, out = sys.argv[1], sys.argv[2]
src = open(prior + "/opg-subgroup-formed-by-elements-of-order-dividing-n.R1.H2.R3.lean",
           encoding="utf-8").read().split("\n")

def lines(a, b):  # 1-based inclusive
    return src[a - 1:b]

part1 = lines(146, 196)   # SemiprimeRoots: generators_card, totient_count
part2 = lines(468, 781)   # FrobeniusCount: ... frobenius, frobenius_gcd
assert part1[1].startswith("namespace SemiprimeRoots"), part1[:2]
assert part1[-1].startswith("end SemiprimeRoots"), part1[-1]
assert part2[0].startswith("namespace FrobeniusCount"), part2[0]
assert part2[-1].strip() == "exact frobenius _ _ (Nat.gcd_dvd_right ..)", part2[-1]

def generalize(s):
    s = s.replace("(G : Type)", "(G : Type*)").replace("{G : Type}", "{G : Type*}")
    s = s.replace("{G H : Type}", "{G H : Type*}").replace("(A : Type)", "(A : Type*)")
    s = re.sub(r"^private ", "", s)
    s = s.replace("SemiprimeRoots.totient_count", "totient_count")
    # Mathlib change: `Subgroup.mem_centralizer_singleton_iff` now returns `Commute`.
    s = s.replace(
        "simpa only [map_mul,e.apply_symm_apply] using Subgroup.mem_centralizer_singleton_iff.mp hz",
        "simpa only [map_mul,e.apply_symm_apply] using (Subgroup.mem_centralizer_singleton_iff.mp hz).eq")
    return s

body1 = [generalize(s) for s in part1[2:-1]]   # drop doc line, namespace line and end line
body2 = [generalize(s) for s in part2[1:]]      # drop namespace line
text = "\n".join(body1 + body2)
assert "Type)" not in text and "{G : Type}" not in text
assert "sorry" not in text and "native_decide" not in text and "axiom" not in text

HEADER = r'''import Mathlib

/-!
# Frobenius' theorem on the number of solutions of `x ^ n = 1`

Frobenius (1895): if `G` is a finite group and `n` divides `|G|`, then `n` divides the number
of `x ∈ G` with `x ^ n = 1`.

Main statements (end of file):
* `frobenius_dvd_ncard_pow_eq_one` : `n ∣ Nat.card G → n ∣ Set.ncard {x : G | x ^ n = 1}`
* `frobenius_dvd_card_pow_eq_one`  : the same with `Fintype.card` and `Finset.univ.filter`
* `frobenius_gcd_dvd_ncard_pow_eq_one` : `gcd n |G|` divides `Set.ncard {x : G | x ^ n = 1}`
  for every `n`.

## Credit and license

The proof in this file is adapted from the Lean file
`reductions/opg-subgroup-formed-by-elements-of-order-dividing-n.R1.H2.R3.lean`
of the repository https://github.com/lefttosolve2/open-math-agents
(Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0):
namespace `SemiprimeRoots` (`generators_card`, `totient_count`) and namespace `FrobeniusCount`
(`root_count`, ..., `frobenius`, `frobenius_gcd`). The theorem `FrobeniusCount.frobenius` was
added there in commit 97f13ffa4f (2026-12-02) by GitHub user Oceanswave; the code here was copied
from branch `main` on 2026-12-31 (last commit touching that file: 4ded916212).

Changes made here (2026-12-31): the two namespaces are merged into `FrobeniusRootCount`;
`G : Type` is generalized to `G : Type*`; the `private` modifiers are removed; one proof step in
`central_conj` is adapted to the current Mathlib (`Subgroup.mem_centralizer_singleton_iff` now
returns `Commute`); this header and the three final statements are added.

## Proof outline

Write `X_n(H) = {x ∈ H | x ^ n = 1}` and `count H n = |X_n(H)|`.
1. `totient_count`: `|X_n(G)|` is the sum of `φ(|H|)` over the cyclic subgroups `H` with
   `|H| ∣ n` (group the elements by the cyclic subgroup they generate).
2. `root_count`: for coprime `m`, `k`, `|X_{mk}(G)| = ∑_{y ∈ X_m(G)} |X_k(C_G(y))|`
   (split `x = x^i * x^j` with `i ≡ 1 mod m`, `i ≡ 0 mod k`, `j = 1 - i` mod `mk`).
3. `weight_mod` (class equation): `|X_{mk}(G)| = |X_m(Z(G))| * |X_k(G)| + A`, where `P ∣ A`
   as soon as `P ∣ |G : C_G(x)| * |X_k(C_G(x))|` for every noncentral `x`.
4. `saturated`: if `P` is the `p`-part of `|G|`, then `P ∣ |X_P(G)|` (strong induction on `|G|`,
   step 3 with `m` the `p'`-part of `|G|`; `p ∤ |X_m(Z(G))|` because `Z(G)` is abelian and `p ∤ m`).
5. `saturated_product`: `P ∣ |X_{mP}(G)|` whenever `p ∤ m`.
6. `pure_compare`: `|X_{p^a}(H)| ≡ |X_{p^b}(H)| [MOD p^a]` for `a ≤ b` (by step 1: a cyclic
   subgroup of order `p^j` with `j > a` contributes `φ(p^j)`, a multiple of `p^a`).
7. `frobenius`: for `n = m * p^a` with `p ∤ m` and `p^b` the `p`-part of `|G|`,
   `|X_n(G)| = ∑_{y ∈ X_m} |X_{p^a}(C(y))| ≡ ∑_{y ∈ X_m} |X_{p^b}(C(y))| = |X_{m p^b}(G)| ≡ 0`
   modulo `p^a`, by steps 2, 6, 2, 5. Hence every prime power dividing `n` divides `|X_n(G)|`.
-/

open scoped Pointwise

namespace FrobeniusRootCount

section CyclicCount

/-! Count the roots by generators of their cyclic subgroups. -/
'''

MIDDLE = '''
end CyclicCount

/-! Roots in centralizers, the class equation, and Frobenius' theorem. -/
'''

FOOTER = r'''

end FrobeniusRootCount

/-- **Frobenius' theorem** (1895), `Set.ncard` form: if `n` divides the order of a finite group
`G`, then `n` divides the number of solutions of `x ^ n = 1` in `G`. -/
theorem frobenius_dvd_ncard_pow_eq_one {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hn : n ∣ Nat.card G) : n ∣ Set.ncard {x : G | x ^ n = 1} :=
  FrobeniusRootCount.frobenius G n hn

/-- **Frobenius' theorem** (1895), `Finset` form. -/
theorem frobenius_dvd_card_pow_eq_one {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : ℕ}
    (hn : n ∣ Fintype.card G) : n ∣ (Finset.univ.filter (fun x : G => x ^ n = 1)).card := by
  have h := frobenius_dvd_ncard_pow_eq_one (G := G) (n := n) (by rwa [Nat.card_eq_fintype_card])
  have e : {x : G | x ^ n = 1} = ↑(Finset.univ.filter (fun x : G => x ^ n = 1)) := by
    ext x
    simp
  rwa [e, Set.ncard_coe_finset] at h

/-- Frobenius' theorem for an arbitrary exponent: `gcd n |G|` divides the number of solutions of
`x ^ n = 1` in `G`. -/
theorem frobenius_gcd_dvd_ncard_pow_eq_one {G : Type*} [Group G] [Finite G] (n : ℕ) :
    n.gcd (Nat.card G) ∣ Set.ncard {x : G | x ^ n = 1} :=
  FrobeniusRootCount.frobenius_gcd G n

#print axioms frobenius_gcd_dvd_ncard_pow_eq_one
#print axioms frobenius_dvd_card_pow_eq_one
#print axioms frobenius_dvd_ncard_pow_eq_one
'''

full = HEADER + "\n".join(body1) + "\n" + MIDDLE + "\n".join(body2) + FOOTER
with open(out, "w", encoding="utf-8", newline="\n") as f:
    f.write(full)
print("wrote", out, full.count("\n"), "lines")
