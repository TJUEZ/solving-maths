import Mathlib
import FormalConjectures.Kourovka.«18_1»

/-!
# Kourovka 18.1: reduction to a counting inequality (Hall's marriage theorem)

`sol G ds` is the set of `x : G` with `x ^ d = 1` for some `d ∈ ds`.
If every such union of solution sets is at least as large in `G` as in the cyclic group
`Multiplicative (ZMod |G|)`, then Hall's marriage theorem gives a bijection
`f : G → Multiplicative (ZMod |G|)` with `orderOf x ∣ orderOf (f x)`.
The counting inequality itself (Amiri's theorem in Hall form) is *not* proved here.
-/

open Finset

namespace K181

/-- Solutions of `x ^ d = 1` for some `d ∈ ds`. -/
def sol (G : Type*) [Group G] [Fintype G] [DecidableEq G] (ds : Finset ℕ) : Finset G :=
  univ.filter (fun x : G => ∃ d ∈ ds, x ^ d = 1)

theorem hall_reduction {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (hcard : Fintype.card G = Fintype.card H)
    (hsol : ∀ ds : Finset ℕ, (sol H ds).card ≤ (sol G ds).card) :
    ∃ f : G → H, Function.Bijective f ∧ ∀ x, orderOf x ∣ orderOf (f x) := by
  classical
  let t : G → Finset H := fun x => univ.filter (fun y => orderOf x ∣ orderOf y)
  have hall : ∀ s : Finset G, s.card ≤ (s.biUnion t).card := by
    intro s
    let ds : Finset ℕ :=
      (Nat.divisors (Fintype.card H)).filter (fun d => ∀ x ∈ s, ¬ orderOf x ∣ d)
    have h1 : (s.biUnion t)ᶜ = sol H ds := by
      ext y
      simp only [mem_compl, mem_biUnion, mem_filter, mem_univ, true_and, sol, t, ds,
        Nat.mem_divisors, not_exists, not_and]
      constructor
      · intro hy
        exact ⟨orderOf y, ⟨⟨orderOf_dvd_card, Fintype.card_ne_zero⟩, fun x hx => hy x hx⟩,
          pow_orderOf_eq_one y⟩
      · rintro ⟨d, ⟨_, hd⟩, hyd⟩ x hx hxy
        exact hd x hx (hxy.trans (orderOf_dvd_of_pow_eq_one hyd))
    have h2 : s ⊆ (sol G ds)ᶜ := by
      intro x hx
      simp only [mem_compl, sol, mem_filter, mem_univ, true_and, not_exists, not_and, ds,
        Nat.mem_divisors]
      rintro d ⟨_, hd⟩ hxd
      exact hd x hx (orderOf_dvd_of_pow_eq_one hxd)
    have h3 := card_le_card h2
    rw [card_compl] at h3
    have h4 : (s.biUnion t)ᶜ.card = (sol H ds).card := by rw [h1]
    rw [card_compl] at h4
    have h5 := hsol ds
    have h6 : (s.biUnion t).card ≤ Fintype.card H := card_le_univ _
    have h7 : (sol H ds).card ≤ Fintype.card H := card_le_univ _
    have h8 : (sol G ds).card ≤ Fintype.card G := card_le_univ _
    omega
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨f, (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩, fun x => ?_⟩
  simpa [t] using hft x

/-- The counting inequality that remains to be proved (Amiri's theorem in Hall form). -/
def CountingInequality : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (ds : Finset ℕ),
    (sol (Multiplicative (ZMod (Fintype.card G))) ds).card ≤ (sol G ds).card

/-- The counting inequality implies the upstream statement of Kourovka 18.1. -/
theorem kourovka_18_1_of_counting (hc : CountingInequality) :
    ∀ (G : Type) (_ : Group G), Finite G → ∃ (H : Type) (_ : Group H), IsCyclic H ∧
      ∃ f : G → H, Function.Bijective f ∧ ∀ x : G, orderOf x ∣ orderOf (f x) := by
  intro G _ hG
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  refine ⟨Multiplicative (ZMod (Fintype.card G)), inferInstance, inferInstance, ?_⟩
  exact hall_reduction (by simp [ZMod.card]) (hc G)

/-- Sanity check that the conclusion is literally the upstream statement. -/
example (hc : CountingInequality) : type_of% @Kourovka.«18.1».kourovka_18_1 :=
  kourovka_18_1_of_counting hc

end K181

#print axioms K181.kourovka_18_1_of_counting
