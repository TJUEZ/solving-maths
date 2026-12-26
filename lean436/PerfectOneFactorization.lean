import FormalConjectures.Wikipedia.OneFactorization

/-!
Perfect 1-factorizations of K_{p+1} and K_{2p}, p an odd prime.

Upstream: FormalConjectures/Wikipedia/OneFactorization.lean,
`perfect_one_factorization_conjecture.variants.prime_add_one` and `.variants.two_mul_prime`.

K_{p+1} (Kotzig's GK): vertices `ZMod p` and a point `∞`; the edge `xy` has colour `x + y`, the
edge `x∞` has colour `2x`.

K_{2p} (Anderson, Nakamura; GA): vertices `ZMod p × Bool`; the edge from `(x, a)` to `(y, b)` has
colour `inl (x + y)` if `a = b` or `x = y`, and otherwise `inr (y - x)`, where `x` is the
coordinate of the end in layer `false`.

Connectedness: a set closed under two colour classes is closed under a nonzero translation of
`ZMod p`, hence contains a whole layer.
-/

open SimpleGraph OneFactorization

namespace PerfectOneFactorizationProof

/-- Transfer from an abstract vertex set and colour set to `Fin m` and `Fin (m - 1)`. Connectedness
is stated through sets `S` closed under the edges of colours `i` and `j`. -/
theorem transfer {m : ℕ} {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (hV : Fintype.card V = m) (hC : Fintype.card C = m - 1) (f : V → V → C)
    (hs : ∀ u v, f u v = f v u)
    (h1 : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → f u v ≠ f u w)
    (h2 : ∀ i j, i ≠ j → ∀ S : V → Prop,
      (∀ u v, u ≠ v → (f u v = i ∨ f u v = j) → S u → S v) → ∀ u v, S u → S v) :
    ∃ c : Sym2 (Fin m) → Fin (m - 1), IsPerfectOneFactorization c := by
  let e : Fin m ≃ V := (Fintype.equivFinOfCardEq hV).symm
  let g : C ≃ Fin (m - 1) := Fintype.equivFinOfCardEq hC
  refine ⟨Sym2.lift ⟨fun u v ↦ g (f (e u) (e v)), fun u v ↦ congrArg g (hs _ _)⟩, ?_, ?_⟩
  · intro u v w huv huw hvw h
    simp only [Sym2.lift_mk] at h
    exact h1 _ _ _ (e.injective.ne huv) (e.injective.ne huw) (e.injective.ne hvw) (g.injective h)
  · intro i j hij
    have : Nonempty (Fin m) := ⟨e.symm (Classical.arbitrary V)⟩
    refine (connected_iff _).2 ⟨fun u v ↦ ?_, inferInstance⟩
    set G := SimpleGraph.fromRel _ with hG
    have key := h2 (g.symm i) (g.symm j) (g.symm.injective.ne hij)
      (fun x ↦ G.Reachable u (e.symm x)) (fun x y hxy hc hx ↦ hx.trans (Adj.reachable ?_))
      (e u) (e v) (by simp)
    · simpa using key
    · rw [hG, fromRel_adj]
      refine ⟨e.symm.injective.ne hxy, Or.inl ?_⟩
      simp only [Sym2.lift_mk, Equiv.apply_symm_apply]
      rcases hc with h | h <;> simp [h]

/-- A subset of `ZMod p` closed under a nonzero translation is everything or empty. -/
theorem of_shift {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0) {S : ZMod p → Prop}
    (h : ∀ x, S x → S (x + d)) (x y : ZMod p) (hx : S x) : S y := by
  have h' : ∀ k : ℕ, S (x + k * d) := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih => have := h _ ih; push_cast; convert this using 1; ring
  have := h' ((y - x) / d).val
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd] at this
  simpa using this

/-- `2 ≠ 0` in `ZMod p` for odd `p`. -/
theorem two_ne {p : ℕ} [Fact p.Prime] (hodd : Odd p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
  have := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this
  subst this
  exact absurd hodd (by decide)

/- ### `K_{p+1}` -/

/-- Edge colours of `K_{p+1}` on `ZMod p ∪ {∞}`. -/
def fK (p : ℕ) : Option (ZMod p) → Option (ZMod p) → ZMod p
  | some x, some y => x + y
  | some x, none => 2 * x
  | none, some x => 2 * x
  | none, none => 0

theorem prime_add_one (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ∃ c : Sym2 (Fin (p + 1)) → Fin (p + 1 - 1), IsPerfectOneFactorization c := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne hodd
  refine transfer (V := Option (ZMod p)) (C := ZMod p) (by simp [ZMod.card]) (by simp [ZMod.card])
    (fK p) ?_ ?_ ?_
  · rintro (_ | x) (_ | y) <;> simp [fK, add_comm]
  · rintro (_ | x) (_ | y) (_ | z) h h' h'' <;> simp_all [fK, two_mul, eq_comm]
    exact fun hh ↦ h'' (mul_left_cancel₀ (two_ne hodd) (by rw [two_mul, two_mul, hh]))
  · intro i j hij S hS
    -- `S` is closed under the reflections `x ↦ c - x`
    have refl : ∀ c, (c = i ∨ c = j) → ∀ x, S (some x) → S (some (c - x)) := by
      intro c hc x hx
      by_cases hxc : x = c - x
      · rwa [← hxc]
      · exact hS _ _ (by simpa using hxc) (by simpa [fK] using hc) hx
    have hsh : ∀ x y, S (some x) → S (some y) := by
      refine of_shift (d := j - i) (sub_ne_zero.2 hij.symm) (S := fun x ↦ S (some x)) ?_
      intro x hx
      have := refl j (.inr rfl) _ (refl i (.inl rfl) x hx)
      convert this using 2; ring
    have hi : 2 * (i / 2) = i := mul_div_cancel₀ _ h2
    have h0 : S none → S (some (i / 2)) := hS _ _ (by simp) (.inl hi)
    have h0' : S (some (i / 2)) → S none := hS _ _ (by simp) (.inl hi)
    rintro (_ | x) (_ | y) h
    · exact h
    · exact hsh _ _ (h0 h)
    · exact h0' (hsh _ _ h)
    · exact hsh _ _ h

/- ### `K_{2p}` -/

/-- Edge colours of `K_{2p}` on `ZMod p × Bool`. -/
def fA (p : ℕ) (u v : ZMod p × Bool) : ZMod p ⊕ {d : ZMod p // d ≠ 0} :=
  if h : u.2 = v.2 ∨ u.1 = v.1 then .inl (u.1 + v.1)
  else if u.2 then .inr ⟨u.1 - v.1, sub_ne_zero.2 fun e ↦ h (.inr e)⟩
  else .inr ⟨v.1 - u.1, sub_ne_zero.2 fun e ↦ h (.inr e.symm)⟩

theorem two_mul_prime (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ∃ c : Sym2 (Fin (2 * p)) → Fin (2 * p - 1), IsPerfectOneFactorization c := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne hodd
  have hp1 := hp.one_lt
  refine transfer (V := ZMod p × Bool) (C := ZMod p ⊕ {d : ZMod p // d ≠ 0})
    (by simp [ZMod.card, mul_comm]) ?_ (fA p) ?_ ?_ ?_
  · rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]; omega
  · rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ <;> simp [fA, add_comm, eq_comm]
  · rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ ⟨z, _ | _⟩ h h' h'' <;> by_cases hy : x = y <;>
      by_cases hz : x = z <;> simp_all [fA] <;> exact fun e ↦ h e.symm
  · intro i j hij S hS
    -- closed under the reflections of a sum colour, within a layer
    have refl : ∀ c, (.inl c = i ∨ .inl c = j) → ∀ x a, S (x, a) → S (c - x, a) := by
      intro c hc x a hx
      by_cases hxc : x = c - x
      · rwa [← hxc]
      · exact hS _ _ (by simpa using hxc) (by simpa [fA] using hc) hx
    -- a sum colour joins the two layers
    have cross : ∀ c, (.inl c = i ∨ .inl c = j) → ∀ a b, S (c / 2, a) → S (c / 2, b) := by
      intro c hc a b hx
      by_cases hab : a = b
      · rwa [← hab]
      · refine hS _ _ (by simpa using hab) ?_ hx
        have : c / 2 + c / 2 = c := by rw [← two_mul]; exact mul_div_cancel₀ _ h2
        simpa [fA, this] using hc
    -- a difference colour moves between the layers
    have up : ∀ d, (.inr d = i ∨ .inr d = j) → ∀ x, S (x, false) → S (x + d.1, true) := by
      intro d hd x hx
      refine hS _ _ (by simp) ?_ hx
      simpa [fA, d.2] using hd
    have down : ∀ d, (.inr d = i ∨ .inr d = j) → ∀ x, S (x, true) → S (x - d.1, false) := by
      intro d hd x hx
      refine hS _ _ (by simp) ?_ hx
      have : x ≠ x - d.1 := fun h ↦ d.2 (by linear_combination h)
      simpa [fA, this] using hd
    -- a difference colour together with connected bottom layer suffices
    have fin_of : ∀ d, (.inr d = i ∨ .inr d = j) →
        (∀ x y, S (x, false) → S (y, false)) → ∀ u v, S u → S v := by
      intro d hd hb
      have h0 : ∀ u, S u → S (0, false) := by
        rintro ⟨x, _ | _⟩ h
        · exact hb _ _ h
        · exact hb _ _ (down d hd _ h)
      rintro u ⟨y, _ | _⟩ h
      · exact hb _ _ (h0 u h)
      · simpa using up d hd _ (hb _ (y - d.1) (h0 u h))
    -- a sum colour and a difference colour
    have mixed : ∀ c d, (.inl c = i ∨ .inl c = j) → (.inr d = i ∨ .inr d = j) →
        ∀ u v, S u → S v := by
      intro c d hc hd
      refine fin_of d hd (of_shift (d := 2 * d.1) (mul_ne_zero h2 d.2)
        (S := fun x ↦ S (x, false)) fun x hx ↦ ?_)
      have := refl c hc _ _ (down d hd _ (refl c hc _ _ (up d hd x hx)))
      convert this using 2; ring
    rcases i with i | i <;> rcases j with j | j
    · have hij' : j - i ≠ 0 := sub_ne_zero.2 fun h ↦ hij (by rw [h])
      have hsh : ∀ a x y, S (x, a) → S (y, a) := by
        intro a
        refine of_shift hij' (S := fun x ↦ S (x, a)) fun x hx ↦ ?_
        have := refl j (.inr rfl) _ _ (refl i (.inl rfl) x a hx)
        convert this using 2; ring
      rintro ⟨x, a⟩ ⟨y, b⟩ h
      exact hsh _ _ _ (cross i (.inl rfl) a b (hsh _ _ _ h))
    · exact mixed i j (.inl rfl) (.inr rfl)
    · exact mixed j i (.inr rfl) (.inl rfl)
    · have hij' : i.1 - j.1 ≠ 0 := sub_ne_zero.2 fun h ↦ hij (by rw [Subtype.ext h])
      refine fin_of i (.inl rfl) (of_shift hij' (S := fun x ↦ S (x, false)) fun x hx ↦ ?_)
      have := down j (.inr rfl) _ (up i (.inl rfl) x hx)
      convert this using 2; ring

end PerfectOneFactorizationProof

example : type_of% @perfect_one_factorization_conjecture.variants.prime_add_one :=
  PerfectOneFactorizationProof.prime_add_one

example : type_of% @perfect_one_factorization_conjecture.variants.two_mul_prime :=
  PerfectOneFactorizationProof.two_mul_prime

#print axioms PerfectOneFactorizationProof.prime_add_one
#print axioms PerfectOneFactorizationProof.two_mul_prime
