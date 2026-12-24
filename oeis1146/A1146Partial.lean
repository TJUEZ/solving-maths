import FormalConjectures.OEIS.«1146»

/-!
# OEIS A001146: partial results on Hasler's conjecture

Conjecture (`OeisA1146.conjecture`, open): if `k > 1` and `k ^ 4 - 1 ∣ 2 ^ k - 1`, then
`k = 2 ^ (2 ^ n)` for some `n ≥ 2`.

This file does **not** prove the conjecture. It proves:
* every solution `k` is even (`even_of_dvd`);
* every solution satisfies `4 ∣ k ∨ 5 ∣ k` (`four_dvd_or_five_dvd`);
* among powers of two the conjecture holds exactly (`pow_two_case`);
* hence the conjecture is equivalent to "every solution is a power of two"
  (`conjecture_iff_powers_of_two`).
A computer search (see `search.md`) found no solution other than 16, 256, 65536 below the
stated bound.
-/

namespace A1146Partial

/-- `2 ^ a - 1 ∣ 2 ^ b - 1 ↔ a ∣ b`. -/
lemma mersenne_dvd_iff (a b : ℕ) : 2 ^ a - 1 ∣ 2 ^ b - 1 ↔ a ∣ b := by
  constructor
  · intro h
    have hg : Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ a - 1 := Nat.gcd_eq_left h
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
    have h1 : 1 ≤ 2 ^ Nat.gcd a b := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h3 : 2 ^ Nat.gcd a b = 2 ^ a := by omega
    have h4 : Nat.gcd a b = a := Nat.pow_right_injective (le_refl 2) h3
    rw [← h4]
    exact Nat.gcd_dvd_right a b
  · rintro ⟨c, rfl⟩
    rw [pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one _ _

/-- Every solution is even: for odd `k > 1`, `k ^ 4 - 1` is even but `2 ^ k - 1` is odd. -/
theorem even_of_dvd {k : ℕ} (hk : 1 < k) (h : k ^ 4 - 1 ∣ 2 ^ k - 1) : Even k := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have h1 : 2 ∣ k ^ 4 - 1 := by
    obtain ⟨r, hr⟩ := hodd.pow (n := 4)
    omega
  have h2 : ¬ 2 ∣ 2 ^ k - 1 := by
    have : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  exact h2 (h1.trans h)

lemma two_pow_mod_five (k : ℕ) : 2 ^ k % 5 = 2 ^ (k % 4) % 5 := by
  have h : 2 ^ k = 16 ^ (k / 4) * 2 ^ (k % 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [h, Nat.mul_mod, Nat.pow_mod]
  norm_num

lemma pow_four_mod_five {k : ℕ} (hk : ¬ 5 ∣ k) : k ^ 4 % 5 = 1 := by
  rw [Nat.pow_mod]
  have : k % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have h0 : k % 5 ≠ 0 := fun h ↦ hk (Nat.dvd_of_mod_eq_zero h)
  interval_cases hr : k % 5 <;> simp_all

/-- Every solution satisfies `4 ∣ k ∨ 5 ∣ k`: if `5 ∤ k` then `5 ∣ k ^ 4 - 1 ∣ 2 ^ k - 1`,
and the order of `2` modulo `5` is `4`. -/
theorem four_dvd_or_five_dvd {k : ℕ} (h : k ^ 4 - 1 ∣ 2 ^ k - 1) : 4 ∣ k ∨ 5 ∣ k := by
  by_cases h5 : 5 ∣ k
  · exact Or.inr h5
  left
  have hk4 : k ^ 4 % 5 = 1 := pow_four_mod_five h5
  have h1 : 5 ∣ k ^ 4 - 1 := by omega
  have h2 : 5 ∣ 2 ^ k - 1 := h1.trans h
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h3 : 2 ^ k % 5 = 1 := by omega
  rw [two_pow_mod_five] at h3
  have : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : k % 4 <;> omega

/-- The conjecture holds exactly on powers of two:
`(2 ^ m) ^ 4 - 1 ∣ 2 ^ (2 ^ m) - 1` iff `2 ^ m = 2 ^ (2 ^ n)` for some `n ≥ 2`. -/
theorem pow_two_case (m : ℕ) :
    (2 ^ m) ^ 4 - 1 ∣ 2 ^ (2 ^ m) - 1 ↔ ∃ n, 2 ≤ n ∧ 2 ^ m = OeisA1146.a n := by
  rw [← pow_mul, mersenne_dvd_iff]
  simp only [OeisA1146.a]
  constructor
  · intro h
    obtain ⟨t, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (dvd_of_mul_right_dvd h)
    have h' : 2 ^ (t + 2) ∣ 2 ^ (2 ^ t) := by
      rwa [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
    rw [Nat.pow_dvd_pow_iff_le_right (by norm_num)] at h'
    refine ⟨t, ?_, rfl⟩
    by_contra ht
    interval_cases t <;> norm_num at h'
  · rintro ⟨n, hn, h⟩
    have hm : m = 2 ^ n := Nat.pow_right_injective (le_refl 2) h
    subst hm
    rw [show 2 ^ n * 4 = 2 ^ (n + 2) by rw [pow_add]; norm_num]
    exact pow_dvd_pow 2 (OeisA1146.n_add_two_le_two_pow n hn)

/-- The open conjecture, exactly as stated in formal-conjectures, is equivalent to:
every solution `k > 1` of `k ^ 4 - 1 ∣ 2 ^ k - 1` is a power of two. -/
theorem conjecture_iff_powers_of_two :
    type_of% @OeisA1146.conjecture ↔
      ∀ k : ℕ, k ^ 4 - 1 ∣ 2 ^ k - 1 → 1 < k → ∃ m, k = 2 ^ m := by
  constructor
  · intro H k hk h1
    obtain ⟨n, -, rfl⟩ := H k hk h1
    exact ⟨2 ^ n, rfl⟩
  · intro H k hk h1
    obtain ⟨m, rfl⟩ := H k hk h1
    exact (pow_two_case m).1 hk

end A1146Partial

#print axioms A1146Partial.conjecture_iff_powers_of_two
#print axioms A1146Partial.four_dvd_or_five_dvd
#print axioms A1146Partial.even_of_dvd
