
/-! ## Groups in which every element has prime-power order

If every non-identity element of `G` has prime-power order, the counting inequality holds for `G`,
hence `G` satisfies Kourovka 18.1. Proof: for a finite set `ds` of exponents let `D` be the set of
divisors `e` of `|G|` such that every solution of `x ^ e = 1` already lies in `sol G ds`, and let
`m = lcm D`. Prime-power orders make `m ∈ D`, so `sol G ds = sol G {m}`; and every solution in the
cyclic group lies in `sol C {m}` because `gcd d |G| ∈ D` for `d ∈ ds`. Then
`|sol C ds| ≤ |sol C {m}| ≤ m ≤ |sol G {m}| = |sol G ds|` by Frobenius' theorem. -/

namespace K181

open Finset

/-- Every non-identity element has prime-power order. -/
def IsCP (G : Type*) [Group G] : Prop := ∀ x : G, x ≠ 1 → IsPrimePow (orderOf x)

theorem exists_dvd_of_primePow_dvd_lcm {s : Finset ℕ} (hs0 : ∀ e ∈ s, e ≠ 0) {q : ℕ}
    (hq : IsPrimePow q) (h : q ∣ s.lcm id) : ∃ e ∈ s, q ∣ e := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).1 hq
  have hl : s.lcm id ≠ 0 := by
    intro h0
    obtain ⟨e, he, he0⟩ := Finset.lcm_eq_zero_iff.1 h0
    exact hs0 e he he0
  rw [hp.pow_dvd_iff_le_factorization hl, Finset.factorization_lcm (f := id) (fun e he => hs0 e he)] at h
  obtain ⟨e, he, hke⟩ := (Finset.le_sup_iff (by simpa using hk)).1 h
  exact ⟨e, he, (hp.pow_dvd_iff_le_factorization (hs0 e he)).2 hke⟩

theorem sol_singleton_card (G : Type*) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :
    (sol G {m}).card = (univ.filter (fun x : G => x ^ m = 1)).card := by
  congr 1
  ext x
  simp [sol]

theorem orderOf_dvd_zmod {n : ℕ} [NeZero n] (y : Multiplicative (ZMod n)) : orderOf y ∣ n := by
  have h := orderOf_dvd_card (x := y)
  simpa [ZMod.card] using h

theorem card_pow_eq_one_zmod_le {n m : ℕ} [NeZero n] (hm : 0 < m) :
    (univ.filter (fun y : Multiplicative (ZMod n) => y ^ m = 1)).card ≤ m := by
  classical
  convert IsCyclic.card_pow_eq_one_le (α := Multiplicative (ZMod n)) hm using 2

/-- The divisors `e` of `n` such that every solution of `x ^ e = 1` lies in `sol G ds`. -/
def goodDivs (G : Type*) [Group G] [Fintype G] [DecidableEq G] (ds : Finset ℕ) : Finset ℕ :=
  (Nat.divisors (Fintype.card G)).filter (fun e => ∀ x : G, x ^ e = 1 → ∃ d ∈ ds, x ^ d = 1)

theorem goodDivs_ne_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ds : Finset ℕ} :
    ∀ e ∈ goodDivs G ds, e ≠ 0 :=
  fun e he => (Nat.pos_of_mem_divisors (mem_filter.1 he).1).ne'

theorem orderOf_mem_goodDivs {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ds : Finset ℕ}
    {x : G} {d : ℕ} (hd : d ∈ ds) (hxd : x ^ d = 1) : orderOf x ∈ goodDivs G ds := by
  simp only [goodDivs, mem_filter, Nat.mem_divisors]
  refine ⟨⟨orderOf_dvd_card, Fintype.card_ne_zero⟩, fun y hy => ⟨d, hd, ?_⟩⟩
  rw [← orderOf_dvd_iff_pow_eq_one] at hy ⊢
  exact hy.trans (orderOf_dvd_of_pow_eq_one hxd)

theorem gcd_mem_goodDivs {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ds : Finset ℕ}
    {d : ℕ} (hd : d ∈ ds) : Nat.gcd d (Fintype.card G) ∈ goodDivs G ds := by
  simp only [goodDivs, mem_filter, Nat.mem_divisors]
  refine ⟨⟨Nat.gcd_dvd_right _ _, Fintype.card_ne_zero⟩, fun x hx => ⟨d, hd, ?_⟩⟩
  rw [← orderOf_dvd_iff_pow_eq_one] at hx ⊢
  exact hx.trans (Nat.gcd_dvd_left _ _)

theorem counting_of_isCP (G : Type) [Group G] [Fintype G] [DecidableEq G] (hcp : IsCP G)
    (ds : Finset ℕ) :
    (sol (Multiplicative (ZMod (Fintype.card G))) ds).card ≤ (sol G ds).card := by
  classical
  haveI : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  rcases ds.eq_empty_or_nonempty with hds | ⟨d0, hd0⟩
  · subst hds
    simp [sol]
  have hD0 := goodDivs_ne_zero (G := G) (ds := ds)
  have hmn : (goodDivs G ds).lcm id ∣ Fintype.card G := Finset.lcm_dvd (fun e he => by
    simp only [goodDivs, mem_filter, Nat.mem_divisors] at he
    exact he.1.1)
  have hm0 : 0 < (goodDivs G ds).lcm id := by
    rcases Nat.eq_zero_or_pos ((goodDivs G ds).lcm id) with h | h
    · obtain ⟨e, he, he0⟩ := Finset.lcm_eq_zero_iff.1 h
      exact absurd he0 (hD0 e he)
    · exact h
  -- (1) `sol G ds = sol G {m}` with `m = lcm (goodDivs G ds)`
  have hsubG : sol G ds ⊆ sol G {(goodDivs G ds).lcm id} := by
    intro x hx
    simp only [sol, mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨d, hd, hxd⟩ := hx
    exact ⟨_, mem_singleton_self _, orderOf_dvd_iff_pow_eq_one.1
      (Finset.dvd_lcm (f := id) (orderOf_mem_goodDivs hd hxd))⟩
  have hsupG : sol G {(goodDivs G ds).lcm id} ⊆ sol G ds := by
    intro x hx
    simp only [sol, mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left] at hx
    simp only [sol, mem_filter, mem_univ, true_and]
    by_cases h1 : x = 1
    · exact ⟨d0, hd0, by simp [h1]⟩
    · obtain ⟨e, he, hoe⟩ :=
        exists_dvd_of_primePow_dvd_lcm hD0 (hcp x h1) (orderOf_dvd_of_pow_eq_one hx)
      simp only [goodDivs, mem_filter] at he
      exact he.2 x (orderOf_dvd_iff_pow_eq_one.1 hoe)
  -- (2) the cyclic side
  have hsubC : sol (Multiplicative (ZMod (Fintype.card G))) ds ⊆
      sol (Multiplicative (ZMod (Fintype.card G))) {(goodDivs G ds).lcm id} := by
    intro y hy
    simp only [sol, mem_filter, mem_univ, true_and] at hy
    simp only [sol, mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left]
    obtain ⟨d, hd, hyd⟩ := hy
    have hyg : orderOf y ∣ Nat.gcd d (Fintype.card G) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hyd) (orderOf_dvd_zmod y)
    exact orderOf_dvd_iff_pow_eq_one.1 (hyg.trans (Finset.dvd_lcm (f := id) (gcd_mem_goodDivs hd)))
  -- (3) the cyclic bound and Frobenius
  have hC : (sol (Multiplicative (ZMod (Fintype.card G))) {(goodDivs G ds).lcm id}).card ≤
      (goodDivs G ds).lcm id := by
    rw [sol_singleton_card]
    exact card_pow_eq_one_zmod_le hm0
  have hF : (goodDivs G ds).lcm id ≤ (sol G {(goodDivs G ds).lcm id}).card := by
    rw [sol_singleton_card]
    have hdvd := frobenius_dvd_card_pow_eq_one (G := G) (n := (goodDivs G ds).lcm id) hmn
    have hpos : 0 < (univ.filter (fun x : G => x ^ ((goodDivs G ds).lcm id) = 1)).card :=
      Finset.card_pos.2 ⟨1, by simp⟩
    exact Nat.le_of_dvd hpos hdvd
  calc (sol (Multiplicative (ZMod (Fintype.card G))) ds).card
      ≤ (sol (Multiplicative (ZMod (Fintype.card G))) {(goodDivs G ds).lcm id}).card :=
        card_le_card hsubC
    _ ≤ (goodDivs G ds).lcm id := hC
    _ ≤ (sol G {(goodDivs G ds).lcm id}).card := hF
    _ = (sol G ds).card := by rw [Finset.Subset.antisymm hsupG hsubG]

/-- **Kourovka 18.1 for groups whose elements all have prime-power order** (e.g. `A₅`, `A₆`,
`PSL(2,7)`, `PSL(2,8)`): there is a bijection onto a cyclic group with `orderOf x ∣ orderOf (f x)`. -/
theorem kourovka_18_1_of_isCP (G : Type) [Group G] [Finite G] (hcp : IsCP G) :
    ∃ (H : Type) (_ : Group H), IsCyclic H ∧
      ∃ f : G → H, Function.Bijective f ∧ ∀ x : G, orderOf x ∣ orderOf (f x) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  refine ⟨Multiplicative (ZMod (Fintype.card G)), inferInstance, inferInstance, ?_⟩
  exact hall_reduction (by simp [ZMod.card]) (counting_of_isCP G hcp)

end K181
