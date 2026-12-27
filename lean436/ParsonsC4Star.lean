import FormalConjectures.ErdosProblems.«552»

/-!
Parsons (1975): `R(C₄, K_{1, q² + 1}) = q² + q + 2` for `q = 1` and for every prime power `q`.

Upstream: FormalConjectures/ErdosProblems/552.lean, `erdos_552.variants.parsons_prime_power_sq_succ`.

Lower bound: the polarity graph of the projective plane over `F_q` has `q² + q + 1` vertices, no
4-cycle and minimum degree at least `q`.

Upper bound (every `q ≥ 1`): let `G` have `q² + q + 2` vertices, no 4-cycle and minimum degree at
least `q + 1`, with `q ≥ 2`.
* Counting paths of length two shows that `G` is `(q + 1)`-regular and that every `x` has exactly one
  vertex `P x` with which it has no common neighbour. So `A² = q I + J - P`, `P` is an involution and
  commutes with `A`.
* Triangles at `x` pair off its neighbours other than `P x`, so `x ~ P x` for all `x` if `q` is even,
  and for no `x` if `q` is odd.
* `S = A (1 - P)` satisfies `S³ = 4 (q + 1) S`, and `T = A (1 + P) - c J` satisfies
  `T³ = 4 (q - 1) T`. Their traces are therefore integer multiples of `2 √(q + 1)` and
  `2 √(q - 1)`. This leaves only `q = 5`.
* `q = 5` (Parsons omits the details): the six neighbours of `x` form a 6-cycle, alternately with
  true edges and with edges up to `P`. Following it around produces two 4-cycle corners `w ≠ w'`
  with two common neighbours, a contradiction.
-/

open Finset
open scoped Classical

namespace Parsons

/-- No two distinct vertices have two distinct common neighbours. -/
def C4F {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d, a ≠ b → G.Adj a c → G.Adj b c → G.Adj a d → G.Adj b d → c = d

/-- The non-neighbours of `v`, other than `v` itself. -/
noncomputable def non {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  univ.filter fun w => v ≠ w ∧ ¬ G.Adj v w

theorem mem_non {V : Type*} [Fintype V] {G : SimpleGraph V} {v w : V} :
    w ∈ non G v ↔ v ≠ w ∧ ¬ G.Adj v w := by simp [non]

/-- The structure forced on an extremal graph: `P x` is the only vertex having no common
neighbour with `x`. -/
structure Sys {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) (P : V → V) : Prop where
  c4 : C4F G
  ne : ∀ v, P v ≠ v
  inv : ∀ v, P (P v) = v
  aut : ∀ x y, G.Adj x y → G.Adj (P x) (P y)
  deg : ∀ x, (univ.filter (G.Adj x)).card = q + 1
  no : ∀ x z, G.Adj x z → ¬ G.Adj (P x) z
  ex : ∀ x y, y ≠ x → y ≠ P x → ∃ z, G.Adj x z ∧ G.Adj y z

theorem exists_sys {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) (hq : 2 ≤ q)
    (hV : Fintype.card V = q ^ 2 + q + 2) (hc : C4F G)
    (hmin : ∀ x, q + 1 ≤ (univ.filter (G.Adj x)).card) : ∃ P, Sys G q P := by
  set N : V → Finset V := fun x => univ.filter (G.Adj x) with hN
  have mN : ∀ x y, y ∈ N x ↔ G.Adj x y := by intro x y; simp [hN]
  let W : V → Finset V := fun v => (N v).biUnion fun u => (N u).erase v
  have cW : ∀ v, (W v).card = ∑ u ∈ N v, ((N u).card - 1) := by
    intro v
    rw [card_biUnion]
    · refine sum_congr rfl fun u hu => ?_
      rw [card_erase_of_mem]
      exact (mN _ _).2 ((mN _ _).1 hu).symm
    · intro a ha b hb hab
      change Disjoint ((N a).erase v) ((N b).erase v)
      rw [disjoint_left]
      intro z hz hz'
      simp only [mem_erase, mN] at hz hz'
      exact hab (hc v z a b (Ne.symm hz.1) ((mN _ _).1 ha) hz.2.symm ((mN _ _).1 hb) hz'.2.symm)
  have sW : ∀ v, W v ⊆ univ.erase v := by
    intro v z hz
    simp only [W, mem_biUnion, mem_erase] at hz
    obtain ⟨u, _, h, _⟩ := hz
    simp [h]
  have cE : ∀ v : V, (univ.erase v).card = q ^ 2 + q + 1 := by
    intro v; rw [card_erase_of_mem (mem_univ v), card_univ, hV]; omega
  have hdeg : ∀ v, (N v).card = q + 1 := by
    intro v
    by_contra h
    have h2 : q + 2 ≤ (N v).card := by have := hmin v; simp only [hN] at *; omega
    have h3 := card_le_card (sW v)
    rw [cW, cE] at h3
    have h4 : (N v).card * q ≤ ∑ u ∈ N v, ((N u).card - 1) := by
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun u _ => ?_
      have := hmin u; simp only [hN] at *; omega
    nlinarith
  have cW' : ∀ v, (W v).card = q ^ 2 + q := by
    intro v
    rw [cW, sum_congr rfl (fun u _ => by rw [hdeg u])]
    simp [hdeg]; ring
  have h1 : ∀ v, ∃ p, univ.erase v \ W v = {p} := by
    intro v
    rw [← card_eq_one, card_sdiff_of_subset (sW v), cE, cW']; omega
  choose P hP using h1
  have key : ∀ v y, y = P v ↔ y ≠ v ∧ ∀ z, G.Adj v z → ¬ G.Adj y z := by
    intro v y
    rw [← mem_singleton, ← hP v]
    simp only [W, mem_sdiff, mem_erase, mem_univ, and_true, mem_biUnion, mN, not_exists, not_and]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h, fun z hz hz' => h' z hz h hz'.symm⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, fun z hz _ hz' => h' z hz hz'.symm⟩
  have hne : ∀ v, P v ≠ v := fun v => ((key v _).1 rfl).1
  have hno : ∀ x z, G.Adj x z → ¬ G.Adj (P x) z := fun v => ((key v _).1 rfl).2
  have hinv : ∀ v, P (P v) = v := by
    intro v
    exact ((key (P v) v).2 ⟨(hne v).symm, fun z h h' => hno v z h' h⟩).symm
  have hex : ∀ x y, y ≠ x → y ≠ P x → ∃ z, G.Adj x z ∧ G.Adj y z := by
    intro x y h h'
    by_contra hcon
    push Not at hcon
    exact h' ((key x y).2 ⟨h, hcon⟩)
  let a : V → V → ℤ := fun x y => if G.Adj x y then 1 else 0
  have as : ∀ x y, a x y = a y x := by intro x y; simp only [a, G.adj_comm]
  have hdega : ∀ x, ∑ w, a x w = q + 1 := by
    intro x
    have := hdeg x
    simp only [a, sum_boole]
    exact_mod_cast this
  have hcc : ∀ x z, ∑ w, a x w * a w z
      = 1 + (if z = x then (q : ℤ) else 0) - (if z = P x then 1 else 0) := by
    intro x z
    by_cases hzx : z = x
    · subst hzx
      have : ∀ w, a z w * a w z = a z w := by
        intro w; rw [as w z]; simp only [a]; split_ifs <;> simp
      simp only [this, hdega, if_neg (hne z).symm]; simp; ring
    by_cases hzp : z = P x
    · have : ∀ w, a x w * a w z = 0 := by
        intro w
        simp only [a]
        by_cases h : G.Adj x w
        · have h2 : ¬ G.Adj w z := by rw [hzp]; exact fun h' => hno x w h h'.symm
          simp [h2]
        · simp [h]
      rw [sum_eq_zero fun w _ => this w, if_neg hzx, if_pos hzp]; norm_num
    · obtain ⟨m, hm, hm'⟩ := hex x z hzx hzp
      rw [sum_eq_single m]
      · simp [a, hm, hm'.symm, hzx, hzp]
      · intro w _ hw
        simp only [a]
        by_cases h : G.Adj x w
        · by_cases h' : G.Adj w z
          · exact absurd (hc x z w m (Ne.symm hzx) h h'.symm hm hm') hw
          · simp [h']
        · simp [h]
      · simp
  have hcomm : ∀ x y, a (P x) y = a x (P y) := by
    intro x y
    have e : ∑ z, (∑ w, a x w * a w z) * a z y = ∑ w, a x w * ∑ z, a w z * a z y := by
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      simp only [mul_assoc]
    have e1 : ∑ z, (∑ w, a x w * a w z) * a z y = (q + 1) + q * a x y - a (P x) y := by
      simp only [hcc, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ite_mul, zero_mul,
        one_mul, sum_ite_eq', mem_univ, if_true]
      rw [sum_congr rfl fun z _ => as z y, hdega]
    have e2 : ∑ w, a x w * ∑ z, a w z * a z y = (q + 1) + q * a x y - a x (P y) := by
      have h : ∀ w, ∑ z, a w z * a z y
          = 1 + (if w = y then (q : ℤ) else 0) - (if w = P y then 1 else 0) := by
        intro w
        rw [← hcc y w]
        exact sum_congr rfl fun z _ => by rw [as w z, as z y, mul_comm]
      simp only [h, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_ite, mul_zero,
        mul_one, sum_ite_eq', mem_univ, if_true, hdega]
      ring
    rw [e1, e2] at e
    linarith
  refine ⟨P, hc, hne, hinv, ?_, hdeg, hno, hex⟩
  intro x y hxy
  have h := hcomm x (P y)
  rw [hinv] at h
  by_contra hcon
  simp [a, hxy, hcon] at h

/-- Neighbours of `x` other than `P x` are paired off by triangles. -/
theorem Sys.even {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} {P : V → V}
    (S : Sys G q P) (x : V) : Even ((univ.filter (G.Adj x)).erase (P x)).card := by
  have h : ∀ y ∈ (univ.filter (G.Adj x)).erase (P x), ∃ z, G.Adj x z ∧ G.Adj y z := by
    intro y hy
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hy
    exact S.ex x y hy.2.ne' hy.1
  choose! g hg using h
  have hmem : ∀ y ∈ (univ.filter (G.Adj x)).erase (P x),
      g y ∈ (univ.filter (G.Adj x)).erase (P x) := by
    intro y hy
    have h1 := hg y hy
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hy ⊢
    refine ⟨fun h => ?_, h1.1⟩
    rw [h] at h1
    exact S.no x y hy.2 h1.2.symm
  have := Finset.sum_involution (s := (univ.filter (G.Adj x)).erase (P x))
    (f := fun _ => (1 : ZMod 2)) (fun y _ => g y) (fun _ _ => by decide)
    (fun y hy _ h => by have := (hg y hy).2; rw [h] at this; exact G.loopless.irrefl _ this)
    hmem
    (fun y hy => by
      have h1 := hg y hy
      have h2 := hg _ (hmem y hy)
      have h3 := hy
      simp only [mem_erase, mem_filter, mem_univ, true_and] at h3
      exact S.c4 x (g y) _ _ h1.1.ne h2.1 h2.2 h3.2 h1.2.symm)
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  exact (ZMod.natCast_eq_zero_iff_even).1 this

theorem Sys.parity {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} {P : V → V}
    (S : Sys G q P) (x : V) : G.Adj x (P x) ↔ Even q := by
  have h := S.even x
  have hd := S.deg x
  constructor
  · intro hx
    rw [card_erase_of_mem (by simpa using hx), hd] at h
    simpa using h
  · intro hq
    by_contra hx
    rw [erase_eq_of_notMem (by simpa using hx), hd] at h
    exact (Nat.even_add_one.1 h) hq

theorem trace_cube {V : Type*} [Fintype V] (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (c : ℝ) (hc : 0 ≤ c) (h : M * M * M = c • M) : ∃ k : ℤ, M.trace = k * Real.sqrt c := by
  have h1 : ∀ i, ∃ k : ℤ, hM.eigenvalues i = k * Real.sqrt c := by
    intro i
    set l := hM.eigenvalues i with hl
    set v : V → ℝ := ⇑(hM.eigenvectorBasis i) with hv
    have hev : M.mulVec v = l • v := hM.mulVec_eigenvectorBasis i
    have hv0 : v ≠ 0 := by
      intro h0
      have : hM.eigenvectorBasis i = 0 := by ext j; exact congrFun h0 j
      exact hM.eigenvectorBasis.toBasis.ne_zero i (by simpa using this)
    have e := congrArg (fun X => Matrix.mulVec X v) h
    simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hev, Matrix.mulVec_smul,
      smul_smul] at e
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
    have e' := congrFun e j
    simp only [Pi.smul_apply, smul_eq_mul] at e'
    have e2 : l * l * l = c * l := mul_right_cancel₀ hj (by linear_combination e')
    have hs := Real.mul_self_sqrt hc
    have : l * ((l - Real.sqrt c) * (l + Real.sqrt c)) = 0 := by linear_combination e2 - l * hs
    rcases mul_eq_zero.1 this with h0 | h0
    · exact ⟨0, by simp [h0]⟩
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact ⟨1, by push_cast; linarith⟩
    · exact ⟨-1, by push_cast; linarith⟩
  choose k hk using h1
  refine ⟨∑ i, k i, ?_⟩
  rw [hM.trace_eq_sum_eigenvalues]
  simp [hk, sum_mul]

section
variable {V : Type*} [Fintype V] (A Q J : Matrix V V ℝ) (q n c : ℝ)

theorem alg_minus (h1 : A * A = q • 1 + J - Q) (h2 : A * Q = Q * A) (h3 : Q * Q = 1)
    (h4 : J * Q = J) :
    (A - A * Q) * (A - A * Q) * (A - A * Q) = (4 * (q + 1)) • (A - A * Q) := by
  have e1 : A * Q * A = A * A * Q := by rw [mul_assoc, ← h2, ← mul_assoc]
  have e2 : (A - A * Q) * (A - A * Q) = (2 * (q + 1)) • (1 - Q) := by
    have : (A - A * Q) * (A - A * Q) = A * A - A * A * Q - A * Q * A + A * Q * A * Q := by
      noncomm_ring
    rw [this, e1, mul_assoc (A * A) Q Q, h3, h1]
    simp only [sub_mul, add_mul, h3, h4, smul_mul_assoc, one_mul, mul_one]
    module
  have e3 : (1 - Q) * (A - A * Q) = (2 : ℝ) • (A - A * Q) := by
    have : (1 - Q) * (A - A * Q) = A - A * Q - Q * A + Q * A * Q := by noncomm_ring
    rw [this, ← h2, mul_assoc A Q Q, h3, mul_one]
    module
  rw [e2, smul_mul_assoc, e3, smul_smul]
  congr 1; ring

theorem alg_plus (h1 : A * A = q • 1 + J - Q) (h2 : A * Q = Q * A) (h3 : Q * Q = 1)
    (h4 : J * Q = J) (h5 : Q * J = J) (h6 : A * J = (q + 1) • J) (h7 : J * A = (q + 1) • J)
    (h8 : J * J = n • J) (hc : c * n = 2 * (q + 1)) :
    (A + A * Q - c • J) * (A + A * Q - c • J) * (A + A * Q - c • J)
      = (4 * (q - 1)) • (A + A * Q - c • J) := by
  have e1 : A * Q * A = A * A * Q := by rw [mul_assoc, ← h2, ← mul_assoc]
  have eJ : J * (A + A * Q - c • J) = 0 := by
    rw [mul_sub, mul_add, ← mul_assoc, h7, smul_mul_assoc, h4, mul_smul_comm, h8, smul_smul, hc]
    module
  have eU : (A + A * Q) * J = (2 * (q + 1)) • J := by
    rw [add_mul, mul_assoc, h5, h6]; module
  have e2 : (A + A * Q - c • J) * (A + A * Q - c • J)
      = (2 * (q - 1)) • (1 + Q) + (4 - 2 * c * (q + 1)) • J := by
    have : (A + A * Q - c • J) * (A + A * Q - c • J)
        = (A * A + A * A * Q + A * Q * A + A * Q * A * Q) - (A + A * Q) * (c • J)
          - c • (J * (A + A * Q - c • J)) := by
      rw [sub_mul, smul_mul_assoc]; noncomm_ring
    rw [this, eJ, mul_smul_comm, eU, e1, mul_assoc (A * A) Q Q, h3, h1]
    simp only [sub_mul, add_mul, h3, h4, smul_mul_assoc, one_mul, mul_one]
    module
  have e3 : (1 + Q) * (A + A * Q - c • J) = (2 : ℝ) • (A + A * Q - c • J) := by
    have : ∀ Z, (1 + Q) * (A + A * Q - Z)
        = A + A * Q - Z + (Q * A + Q * A * Q - Q * Z) := by intro Z; noncomm_ring
    rw [this, ← h2, mul_assoc A Q Q, h3, mul_smul_comm, h5, mul_one]
    module
  rw [e2, add_mul, smul_mul_assoc, smul_mul_assoc, eJ, e3, smul_smul, smul_zero, add_zero]
  congr 1; ring
end

theorem Sys.numeric {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} {P : V → V}
    (S : Sys G q P) (hq : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 2) :
    ((∀ x, G.Adj x (P x)) → ∃ k : ℤ, ((q : ℤ) ^ 2 + q + 2) ^ 2 = 4 * (q + 1) * k ^ 2) ∧
    ((∀ x, ¬ G.Adj x (P x)) → ∃ k : ℤ, ((q : ℤ) + 1) ^ 2 = (q - 1) * k ^ 2) := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let A : Matrix V V ℝ := Matrix.of fun x y => if G.Adj x y then 1 else 0
  let Q : Matrix V V ℝ := Matrix.of fun x y => if y = P x then 1 else 0
  let J : Matrix V V ℝ := Matrix.of fun _ _ => 1
  have hsw : ∀ x y, y = P x ↔ x = P y := fun x y =>
    ⟨fun h => by rw [h, S.inv], fun h => by rw [h, S.inv]⟩
  have aut' : ∀ x y, G.Adj x (P y) ↔ G.Adj (P x) y := fun x y =>
    ⟨fun h => by simpa [S.inv] using S.aut _ _ h, fun h => by simpa [S.inv] using S.aut _ _ h⟩
  have hAs : ∀ x y, A x y = A y x := by intro x y; simp [A, G.adj_comm]
  have hrow : ∀ x, ∑ w, A x w = q + 1 := by
    intro x
    have := S.deg x
    simp only [A, Matrix.of_apply, sum_boole]
    exact_mod_cast this
  have hAQ : ∀ x y, (A * Q) x y = A x (P y) := by
    intro x y
    simp only [Matrix.mul_apply, Q, Matrix.of_apply, hsw _ y, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, if_true]
  have h1 : A * A = (q : ℝ) • 1 + J - Q := by
    ext x z
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, J, Q,
      Matrix.of_apply, Matrix.mul_apply]
    by_cases hzx : z = x
    · subst hzx
      have : ∀ w, A z w * A w z = A z w := by
        intro w; rw [hAs w z]; simp only [A, Matrix.of_apply]; split_ifs <;> simp
      simp only [this, hrow, if_neg (S.ne z).symm]; simp
    by_cases hzp : z = P x
    · have : ∀ w, A x w * A w z = 0 := by
        intro w
        simp only [A, Matrix.of_apply]
        by_cases h : G.Adj x w
        · have h2 : ¬ G.Adj w z := by rw [hzp]; exact fun h' => S.no x w h h'.symm
          simp [h2]
        · simp [h]
      rw [sum_eq_zero fun w _ => this w, if_neg (Ne.symm hzx), if_pos hzp]; norm_num
    · obtain ⟨m, hm, hm'⟩ := S.ex x z hzx hzp
      rw [sum_eq_single m]
      · simp [A, hm, hm'.symm, Ne.symm hzx, hzp]
      · intro w _ hw
        simp only [A, Matrix.of_apply]
        by_cases h : G.Adj x w
        · by_cases h' : G.Adj w z
          · exact absurd (S.c4 x z w m (Ne.symm hzx) h h'.symm hm hm') hw
          · simp [h']
        · simp [h]
      · simp
  have h2 : A * Q = Q * A := by
    ext x y
    rw [hAQ]
    simp only [Matrix.mul_apply, Q, Matrix.of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, if_true]
    simp only [A, Matrix.of_apply, aut']
  have h3 : Q * Q = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Q, Matrix.of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, if_true, S.inv, Matrix.one_apply, eq_comm]
  have h4 : J * Q = J := by
    ext x y
    simp only [Matrix.mul_apply, J, Q, Matrix.of_apply, hsw _ y, one_mul, sum_ite_eq', mem_univ,
      if_true]
  have h5 : Q * J = J := by
    ext x y
    simp only [Matrix.mul_apply, J, Q, Matrix.of_apply, mul_one, sum_ite_eq', mem_univ, if_true]
  have h6 : A * J = ((q : ℝ) + 1) • J := by
    ext x y
    simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one, hrow, Matrix.smul_apply, smul_eq_mul]
  have h7 : J * A = ((q : ℝ) + 1) • J := by
    ext x y
    simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul, Matrix.smul_apply, smul_eq_mul,
      mul_one]
    rw [sum_congr rfl fun z _ => hAs z y, hrow]
  have h8 : J * J = ((q : ℝ) ^ 2 + q + 2) • J := by
    ext x y
    simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul, Matrix.smul_apply, smul_eq_mul,
      mul_one, sum_const, card_univ, hV, nsmul_eq_mul]
    push_cast; ring
  have hsym : ∀ x y, A x (P y) = A y (P x) := by
    intro x y; simp only [A, Matrix.of_apply, aut' x y, G.adj_comm (P x) y]
  have hherm : ∀ e c : ℝ, (A + e • (A * Q) - c • J).IsHermitian := by
    intro e c
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      hAQ, J, Matrix.of_apply, star_trivial, hAs y x, hsym y x]
  have htA : ∀ x, A x x = 0 := by intro x; simp [A]
  constructor
  · intro had
    have hM := hherm (-1) 0
    have eM : A + (-1 : ℝ) • (A * Q) - (0 : ℝ) • J = A - A * Q := by module
    rw [eM] at hM
    obtain ⟨k, hk⟩ := trace_cube _ hM (4 * (q + 1)) (by positivity) (alg_minus A Q J q h1 h2 h3 h4)
    have ht : (A - A * Q).trace = -((q : ℝ) ^ 2 + q + 2) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, htA, hAQ]
      have : ∀ x, A x (P x) = 1 := by intro x; simp [A, had x]
      simp only [this, sum_const, card_univ, hV]
      push_cast [nsmul_eq_mul]; ring
    refine ⟨k, ?_⟩
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 4 * (q + 1) by positivity)
    have : ((q : ℝ) ^ 2 + q + 2) ^ 2 = 4 * (q + 1) * k ^ 2 := by
      rw [ht] at hk
      calc ((q : ℝ) ^ 2 + q + 2) ^ 2 = (-((q : ℝ) ^ 2 + q + 2)) ^ 2 := by ring
        _ = _ := by rw [hk, mul_pow, hs]; ring
    exact_mod_cast this
  · intro had
    set n : ℝ := (q : ℝ) ^ 2 + q + 2 with hn
    have hn0 : n ≠ 0 := by positivity
    set c : ℝ := 2 * (q + 1) / n with hc
    have hcn : c * n = 2 * (q + 1) := by rw [hc]; field_simp
    have hM := hherm 1 c
    rw [one_smul] at hM
    obtain ⟨k, hk⟩ := trace_cube _ hM (4 * (q - 1)) (by linarith)
      (alg_plus A Q J q n c h1 h2 h3 h4 h5 h6 h7 h8 hcn)
    have ht : (A + A * Q - c • J).trace = -(2 * ((q : ℝ) + 1)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.add_apply, htA, hAQ,
        Matrix.smul_apply, J, Matrix.of_apply]
      have : ∀ x, A x (P x) = 0 := by intro x; simp [A, had x]
      simp only [this, sum_const, card_univ, hV]
      push_cast [nsmul_eq_mul, smul_eq_mul]
      linear_combination -hcn
    refine ⟨k, ?_⟩
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 4 * (q - 1) by linarith)
    have : ((q : ℝ) + 1) ^ 2 = (q - 1) * k ^ 2 := by
      rw [ht] at hk
      have h9 : (-(2 * ((q : ℝ) + 1))) ^ 2 = (4 * (q - 1)) * k ^ 2 := by
        rw [hk, mul_pow, hs]; ring
      linarith
    exact_mod_cast this

/-- The divisibility argument: only `q = 5` survives. -/
theorem Sys.eq_five {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} {P : V → V}
    (S : Sys G q P) (hq : 2 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 2)
    (hpar : ∀ x, G.Adj x (P x) ↔ Even q) : q = 5 := by
  obtain ⟨h1, h2⟩ := S.numeric (by omega) hV
  rcases Nat.even_or_odd q with he | ho
  · exfalso
    obtain ⟨k, hk⟩ := h1 fun x => (hpar x).2 he
    have hd : ((q : ℤ) + 1) ∣ 4 := by
      refine ⟨4 * k ^ 2 - q ^ 2 * (q + 1) - 4 * q, ?_⟩
      linear_combination hk
    have hd' : q + 1 ∣ 4 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by norm_num) hd'
    have hq3 : q ≤ 3 := by omega
    obtain ⟨r, hr⟩ := he
    interval_cases q <;> omega
  · obtain ⟨k, hk⟩ := h2 fun x => fun h => (Nat.not_even_iff_odd.2 ho) ((hpar x).1 h)
    have hd : ((q : ℤ) - 1) ∣ 4 := ⟨k ^ 2 - (q + 3), by linear_combination hk⟩
    have := Int.le_of_dvd (by norm_num) hd
    have hq5 : q ≤ 5 := by omega
    obtain ⟨r, hr⟩ := ho
    interval_cases q
    · omega
    · exfalso
      norm_num at hk
      have h8 : k ^ 2 = 8 := by linarith
      have : k ≤ 3 := by nlinarith
      have : -3 ≤ k := by nlinarith
      interval_cases k <;> omega
    · omega
    · rfl

/-- Two fixed point free involutions on six points that never agree form a single 6-cycle. -/
theorem six_cycle {V : Type*} (N : Finset V) (hN : N.card = 6) (t s : V → V)
    (ht : ∀ a ∈ N, t a ∈ N) (hs : ∀ a ∈ N, s a ∈ N) (htt : ∀ a ∈ N, t (t a) = a)
    (hss : ∀ a ∈ N, s (s a) = a) (ht0 : ∀ a ∈ N, t a ≠ a) (hs0 : ∀ a ∈ N, s a ≠ a)
    (hts : ∀ a ∈ N, t a ≠ s a) (a : V) (ha : a ∈ N) :
    ∃ b c d e f, b = t a ∧ c = s b ∧ d = t c ∧ e = s d ∧ f = t e ∧ a = s f ∧
      [a, b, c, d, e, f].Nodup ∧ ∀ z ∈ N, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = f := by
  obtain ⟨b, hb⟩ : ∃ b, b = t a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = s b := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = t c := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = s d := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = t e := ⟨_, rfl⟩
  have mb : b ∈ N := hb ▸ ht a ha
  have mc : c ∈ N := hc ▸ hs b mb
  have md : d ∈ N := hd ▸ ht c mc
  have me : e ∈ N := he ▸ hs d md
  have mf : f ∈ N := hf ▸ ht e me
  have ab : a ≠ b := by grind
  have ac : a ≠ c := by grind
  have bc : b ≠ c := by grind
  have ad : a ≠ d := by grind
  have bd : b ≠ d := by grind
  have cd : c ≠ d := by grind
  have be : b ≠ e := by grind
  have ce : c ≠ e := by grind
  have de : d ≠ e := by grind
  have ae : a ≠ e := by
    intro hae
    have hlt : ({a, b, c, d} : Finset V).card < N.card := by
      have : ({a, b, c, d} : Finset V).card ≤ 4 := Finset.card_le_four
      omega
    obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_insert, mem_singleton, not_or] at hz'
    obtain ⟨z1, z2, z3, z4⟩ := hz'
    have m1 := ht z hz
    have m2 := hs z hz
    have n0 := ht0 z hz
    have n1 := hs0 z hz
    have n2 := hts z hz
    have t1 := htt z hz
    have t2 := hss z hz
    have ta := htt a ha
    have tc := htt c mc
    have sb := hss b mb
    have sd := hss d md
    have hsub : ({a, b, c, d, z, t z, s z} : Finset V) ⊆ N := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with h | h | h | h | h | h | h <;> rw [h] <;> assumption
    have h7 := card_le_card hsub
    have : ({a, b, c, d, z, t z, s z} : Finset V).card = 7 := by
      have hnd : [a, b, c, d, z, t z, s z].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        grind
      simpa using List.toFinset_card_of_nodup hnd
    omega
  have af : a ≠ f := by grind
  have bf : b ≠ f := by grind
  have cf : c ≠ f := by grind
  have df : d ≠ f := by grind
  have ef : e ≠ f := by grind
  have hnd : [a, b, c, d, e, f].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨ab, ac, ad, ae, af⟩, ⟨bc, bd, be, bf⟩, ⟨cd, ce, cf⟩, ⟨de, df⟩, ef⟩
  have hall : ({a, b, c, d, e, f} : Finset V) = N := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with h | h | h | h | h | h <;> rw [h] <;> assumption
    · rw [hN]
      have : ({a, b, c, d, e, f} : Finset V).card = 6 := by
        simpa using List.toFinset_card_of_nodup hnd
      omega
  have hall' : ∀ z ∈ N, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = f := by
    intro z hz
    rw [← hall] at hz
    simpa using hz
  refine ⟨b, c, d, e, f, hb, hc, hd, he, hf, ?_, hnd, hall'⟩
  have h := hall' (s f) (hs f mf)
  have := hss f mf
  have := hss b mb
  have := hss d md
  have := hs0 f mf
  have := hts f mf
  have := htt e me
  grind

/-- The six neighbours of `x` in cyclic order: consecutive ones are alternately adjacent and
adjacent up to `P`. -/
structure Hex {V : Type*} (G : SimpleGraph V) (P : V → V) (x a b c d e f : V) : Prop where
  xa : G.Adj x a
  xb : G.Adj x b
  xc : G.Adj x c
  xd : G.Adj x d
  xe : G.Adj x e
  xf : G.Adj x f
  ab : G.Adj a b
  bc : G.Adj (P b) c
  cd : G.Adj c d
  de : G.Adj (P d) e
  ef : G.Adj e f
  fa : G.Adj (P f) a
  nd : [a, b, c, d, e, f].Nodup
  all : ∀ z, G.Adj x z → z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = f

section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : V → V}

theorem Sys.flip (S : Sys G 5 P) {x y : V} (h : G.Adj (P x) y) : G.Adj x (P y) := by
  simpa [S.inv] using S.aut _ _ h

theorem Sys.flip' (S : Sys G 5 P) {x y : V} (h : G.Adj x (P y)) : G.Adj (P x) y := by
  simpa [S.inv] using S.aut _ _ h

theorem Sys.hex (S : Sys G 5 P) (hp : ∀ x, ¬ G.Adj x (P x)) (x a : V) (ha : G.Adj x a) :
    ∃ b c d e f, Hex G P x a b c d e f := by
  have h1 : ∀ y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z := fun y hy =>
    S.ex x y hy.ne' (fun h => hp x (h ▸ hy))
  have h2 : ∀ y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj (P y) z := fun y hy =>
    S.ex x (P y) (fun h => hp y (by rw [h]; exact hy.symm))
      (fun h => hy.ne (by rw [← S.inv x, ← h, S.inv]))
  choose! t ht ht' using h1
  choose! s hs hs' using h2
  have mN : ∀ y, y ∈ univ.filter (G.Adj x) ↔ G.Adj x y := by simp
  obtain ⟨b, c, d, e, f, hb, hc, hd, he, hf, hfa, hnd, hall⟩ :=
    six_cycle (univ.filter (G.Adj x)) (S.deg x) t s
      (fun a h => (mN _).2 (ht a ((mN _).1 h))) (fun a h => (mN _).2 (hs a ((mN _).1 h)))
      (fun a h => by
        have h := (mN _).1 h
        exact S.c4 x (t a) _ _ (ht a h).ne (ht _ (ht a h)) (ht' _ (ht a h)) h (ht' a h).symm)
      (fun a h => by
        have h := (mN _).1 h
        refine S.c4 x (P (s a)) _ _ ?_ (hs _ (hs a h)) (hs' _ (hs a h)) h
          (S.flip (hs' a h)).symm
        intro e
        exact hp (s a) (by rw [← e]; exact (hs a h).symm))
      (fun a h e => by have := ht' a ((mN _).1 h); rw [e] at this; exact G.loopless.irrefl _ this)
      (fun a h e => by have := hs' a ((mN _).1 h); rw [e] at this; exact hp a this.symm)
      (fun a h e => by
        have h1 := ht' a ((mN _).1 h); have h2 := hs' a ((mN _).1 h)
        rw [← e] at h2; exact S.no _ _ h1 h2)
      a ((mN _).2 ha)
  have xb : G.Adj x b := hb ▸ ht a ha
  have xc : G.Adj x c := hc ▸ hs b xb
  have xd : G.Adj x d := hd ▸ ht c xc
  have xe : G.Adj x e := he ▸ hs d xd
  have xf : G.Adj x f := hf ▸ ht e xe
  exact ⟨b, c, d, e, f, ha, xb, xc, xd, xe, xf, hb ▸ ht' a ha, hc ▸ hs' b xb, hd ▸ ht' c xc,
    he ▸ hs' d xd, hf ▸ ht' e xe, by have := hs' f xf; rwa [← hfa] at this, hnd,
    fun z hz => hall z ((mN _).2 hz)⟩

theorem Hex.rot (S : Sys G 5 P) {x a b c d e f : V} (H : Hex G P x a b c d e f) :
    Hex G P x c d e f a b := by
  have nd := H.nd
  refine ⟨H.xc, H.xd, H.xe, H.xf, H.xa, H.xb, H.cd, H.de, H.ef, H.fa, H.ab, H.bc, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at nd ⊢
    grind
  · intro z hz; have := H.all z hz; tauto

/-- Around a neighbour `a` of `x`, whose neighbours in the cyclic order at `x` are `b` and
`f`. -/
theorem Sys.around (S : Sys G 5 P) (hp : ∀ x, ¬ G.Adj x (P x)) {x a b f : V}
    (xa : G.Adj x a) (xb : G.Adj x b) (xf : G.Adj x f) (ab : G.Adj a b) (fa : G.Adj (P f) a) :
    ∃ s w t, G.Adj a s ∧ G.Adj (P f) s ∧ G.Adj a w ∧ G.Adj (P s) w ∧ G.Adj a t ∧ G.Adj w t ∧
      G.Adj (P t) b ∧ w ≠ x ∧
      ∀ z, G.Adj a z → z = b ∨ z = x ∨ z = P f ∨ z = s ∨ z = w ∨ z = t := by
  obtain ⟨b1, c, d, e, g, H⟩ := S.hex hp a b ab
  have h1 : b1 = x := S.c4 a b _ _ ab.ne H.xb H.ab xa.symm xb.symm
  subst h1
  have h2 : c = P f := by
    refine S.c4 a (P b1) _ _ ?_ H.xc H.bc fa.symm (S.aut _ _ xf)
    intro e; exact hp b1 (e ▸ xa)
  subst h2
  have nd := H.nd
  refine ⟨d, e, g, H.xd, H.cd, H.xe, H.de, H.xf, H.ef, H.fa, ?_, H.all⟩
  rintro rfl
  simp at nd

/-- The vertex `w` opposite to `x` across `a` and `d`. -/
theorem Sys.opp (S : Sys G 5 P) (hp : ∀ x, ¬ G.Adj x (P x)) {x a b c d e f : V}
    (H : Hex G P x a b c d e f) :
    ∃ w, G.Adj w a ∧ w ≠ x ∧ (∃ t, G.Adj t a ∧ G.Adj t (P b) ∧ G.Adj w t) ∧
      (∃ t, G.Adj t c ∧ G.Adj t (P d) ∧ G.Adj w t) ∧
      (∃ t, G.Adj t d ∧ G.Adj t (P e) ∧ G.Adj w t) ∧
      (∃ t, G.Adj t f ∧ G.Adj t (P a) ∧ G.Adj w t) := by
  have nd := H.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at nd
  obtain ⟨⟨nab, nac, nad, nae, naf⟩, ⟨nbc, nbd, nbe, nbf⟩, ⟨ncd, nce, ncf⟩, ⟨nde, ndf⟩, nef⟩ := nd
  -- a vertex adjacent to `P u` and `P v` for two neighbours `u`, `v` of `x` is `P x`
  have key : ∀ u v z, G.Adj x u → G.Adj x v → u ≠ v → G.Adj z (P u) → G.Adj z (P v) →
      z = P x := by
    intro u v z hu hv huv h1 h2
    refine S.c4 (P u) (P v) _ _ ?_ h1.symm h2.symm (S.aut _ _ hu.symm) (S.aut _ _ hv.symm)
    intro e; exact huv (by rw [← S.inv u, e, S.inv])
  have key' : ∀ u v z, G.Adj x u → G.Adj x v → u ≠ v → G.Adj z u → G.Adj z v → z = x :=
    fun u v z hu hv huv h1 h2 => S.c4 u v _ _ huv h1.symm h2.symm hu.symm hv.symm
  have noP : ∀ u, G.Adj x u → ¬ G.Adj (P x) u := fun u h => S.no x u h
  have noP' : ∀ u, G.Adj x u → ¬ G.Adj x (P u) := fun u h h' => S.no x u h (S.flip' h')
  obtain ⟨s, w, t, as, fs, aw, sw, at', wt, tb, wx, hall⟩ :=
    S.around hp H.xa H.xb H.xf H.ab H.fa
  obtain ⟨s', w', t', ds', es', dw', sw', dt', wt', tc', wx', hall'⟩ :=
    S.around hp H.xd H.xc H.xe H.cd.symm (S.flip H.de).symm
  have hda : P d ≠ a := fun h => noP' d H.xd (h ▸ H.xa)
  have hdpa : P d ≠ P a := fun h => nad (by rw [← S.inv a, ← h, S.inv])
  obtain ⟨m, hm, hm'⟩ := S.ex a (P d) hda hdpa
  have hmw : m = w := by
    rcases hall m hm with h | h | h | h | h | h
    · rw [h] at hm'
      have := key c d b H.xc H.xd ncd (S.flip H.bc) hm'.symm
      exact absurd (this ▸ H.xb) (hp x)
    · rw [h] at hm'; exact absurd hm'.symm (noP' d H.xd)
    · rw [h] at hm'
      have h3 := S.aut _ _ hm'; rw [S.inv, S.inv] at h3
      have := key' d e f H.xd H.xe nde h3.symm H.ef.symm
      exact absurd H.xf (this ▸ G.loopless.irrefl _)
    · rw [h] at hm'
      have := key f d s H.xf H.xd (Ne.symm ndf) fs.symm hm'.symm
      exact absurd (this ▸ as.symm) (noP a H.xa)
    · exact h
    · rw [h] at hm'
      have := key b d t H.xb H.xd nbd (S.flip tb) hm'.symm
      exact absurd (this ▸ at'.symm) (noP a H.xa)
  rw [hmw] at hm'
  have hdw : G.Adj d (P w) := S.flip hm'
  have hpa : G.Adj (P w) (P a) := S.aut _ _ aw.symm
  have hww : P w = w' := by
    rcases hall' (P w) hdw with h | h | h | h | h | h
    · rw [h] at hpa
      have := key a b c H.xa H.xb nab hpa (S.flip' (S.flip H.bc)).symm
      exact absurd (this ▸ H.xc) (hp x)
    · rw [h] at hpa; exact absurd hpa (noP' a H.xa)
    · rw [h] at hpa
      have h3 := S.aut _ _ hpa; rw [S.inv, S.inv] at h3
      have := key' a f e H.xa H.xf naf h3 H.ef
      exact absurd H.xe (this ▸ G.loopless.irrefl _)
    · rw [h] at hpa
      have := key e a s' H.xe H.xa (Ne.symm nae) es'.symm hpa
      exact absurd (this ▸ ds'.symm) (noP d H.xd)
    · exact h
    · rw [h] at hpa
      have := key c a t' H.xc H.xa (Ne.symm nac) (S.flip tc') hpa
      exact absurd (this ▸ dt'.symm) (noP d H.xd)
  subst hww
  refine ⟨w, aw.symm, wx, ⟨t, at'.symm, S.flip tb, wt⟩, ⟨P t', tc', S.aut _ _ dt'.symm, S.flip wt'⟩,
    ⟨s', ds'.symm, es'.symm, ?_⟩, ⟨P s, (S.flip fs).symm, S.aut _ _ as.symm, sw.symm⟩⟩
  have := S.aut _ _ sw'; rw [S.inv, S.inv] at this; exact this.symm

/-- The case `q = 5`, whose details are omitted in Parsons's paper. -/
theorem Sys.not_five (S : Sys G 5 P) (hp : ∀ x, ¬ G.Adj x (P x)) (x : V) : False := by
  have hpos : 0 < (univ.filter (G.Adj x)).card := by rw [S.deg x]; norm_num
  obtain ⟨a, ha⟩ := card_pos.1 hpos
  obtain ⟨b, c, d, e, f, H⟩ := S.hex hp x a (by simpa using ha)
  obtain ⟨w, wa, wx, -, ⟨t, tc, td, wt⟩, -, ⟨r, rf, ra, wr⟩⟩ := S.opp hp H
  obtain ⟨w', wc, wx', ⟨t', tc', td', wt'⟩, -, ⟨r', rf', ra', wr'⟩, -⟩ := S.opp hp (H.rot S)
  have nd := H.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at nd
  have ne1 : ∀ u v, G.Adj x u → G.Adj x v → u ≠ P v := by
    rintro u v hu hv rfl
    exact S.no x v hv (S.flip' hu)
  have ht : t = t' := S.c4 c (P d) _ _ (ne1 c d H.xc H.xd) tc.symm td.symm tc'.symm td'.symm
  have hr : r = r' := S.c4 f (P a) _ _ (ne1 f a H.xf H.xa) rf.symm ra.symm rf'.symm ra'.symm
  subst ht hr
  have htr : t ≠ r := by
    rintro rfl
    have : t = x := S.c4 c f _ _ (by tauto) tc.symm rf.symm H.xc.symm H.xf.symm
    subst this
    exact S.no _ d H.xd (S.flip' td)
  have hw : w = w' := S.c4 t r _ _ htr wt.symm wr.symm wt'.symm wr'.symm
  subst hw
  exact wx (S.c4 a c _ _ (by tauto) wa.symm wc.symm H.xa.symm H.xc.symm)
end

/-- The polarity graph of the projective plane over a field with `q` elements. -/
theorem exists_polarity (q : ℕ) (hq : IsPrimePow q) :
    ∃ G : SimpleGraph (Fin (q ^ 2 + q + 1)), C4F G ∧ ∀ x, q ≤ (univ.filter (G.Adj x)).card := by
  obtain ⟨p, n, hp, hn, rfl⟩ := hq
  haveI : Fact p.Prime := ⟨hp.nat_prime⟩
  set q := p ^ n with hqd
  let K := GaloisField p n
  haveI : Finite K := inferInstance
  have hK : Nat.card K = q := GaloisField.card p n hn.ne'
  let T := Projectivization K (Fin 3 → K)
  haveI : Finite T := inferInstance
  letI : Fintype T := Fintype.ofFinite T
  have hT : Nat.card T = q ^ 2 + q + 1 := by
    have := Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp)
    rw [this, hK]; simp [sum_range_succ]; ring
  have hord : Configuration.ProjectivePlane.order T T = q := by
    have h := Configuration.ProjectivePlane.card_points T T
    rw [← Nat.card_eq_fintype_card, hT] at h
    nlinarith [sq_nonneg (Configuration.ProjectivePlane.order T T - q : ℤ),
      lt_trichotomy (Configuration.ProjectivePlane.order T T) q]
  have hsym : ∀ a b : T, a ∈ b → b ∈ a := fun a b h => Projectivization.orthogonal_comm.1 h
  let G : SimpleGraph T :=
    { Adj := fun a b => a ≠ b ∧ a ∈ b
      symm := ⟨fun a b h => ⟨h.1.symm, hsym a b h.2⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have hc : C4F G := by
    intro a b c d hab h1 h2 h3 h4
    exact (Configuration.Nondegenerate.eq_or_eq h1.2 h2.2 h3.2 h4.2).resolve_left hab
  have hd : ∀ x, q ≤ (univ.filter (G.Adj x)).card := by
    intro x
    have h1 := Configuration.ProjectivePlane.pointCount_eq T x
    rw [hord, Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    have h2 : (univ.filter fun p : T => p ∈ x).erase x ⊆ univ.filter (G.Adj x) := by
      intro y hy
      simp only [mem_erase, mem_filter, mem_univ, true_and] at hy ⊢
      exact ⟨hy.1.symm, hsym _ _ hy.2⟩
    have h3 := card_le_card h2
    have h4 := pred_card_le_card_erase (s := univ.filter fun p : T => p ∈ x) (a := x)
    omega
  have e : T ≃ Fin (q ^ 2 + q + 1) := Finite.equivFinOfCardEq hT
  refine ⟨G.comap e.symm, ?_, ?_⟩
  · intro a b c d hab h1 h2 h3 h4
    exact e.symm.injective (hc _ _ _ _ (fun h => hab (e.symm.injective h)) h1 h2 h3 h4)
  · intro x
    refine (hd (e.symm x)).trans (le_of_eq ?_)
    refine card_bij (fun a _ => e a) ?_ (fun a _ b _ h => e.injective h) ?_
    · intro a ha; simpa using ha
    · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩

theorem cycle_iff {V : Type*} (G : SimpleGraph V) :
    (SimpleGraph.cycleGraph 4).IsContained G ↔ ¬ C4F G := by
  constructor
  · rintro ⟨f⟩ hc
    have hf := f.injective
    have h : ∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j → G.Adj (f i) (f j) :=
      fun i j h => f.toHom.map_adj h
    have := hc (f 0) (f 2) (f 1) (f 3) (fun h => by have := hf h; simp at this)
      (h _ _ (by decide)) (h _ _ (by decide)) (h _ _ (by decide)) (h _ _ (by decide))
    have := hf this
    simp at this
  · intro h
    simp only [C4F] at h
    push Not at h
    obtain ⟨a, b, c, d, hab, h1, h2, h3, h4, hcd⟩ := h
    have hadj : ∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j →
        G.Adj ((![a, c, b, d] : Fin 4 → V) i) ((![a, c, b, d] : Fin 4 → V) j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | (exfalso; revert hij; decide)
        | simp [h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm]
    refine ⟨⟨⟨(![a, c, b, d] : Fin 4 → V), fun {i j} h => hadj i j h⟩, ?_⟩⟩
    intro i j hij
    have := h1.ne; have := h2.ne; have := h3.ne; have := h4.ne
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

theorem star_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Gᶜ ↔
      ∃ v, n ≤ (non G v).card := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f (Sum.inl 0), ?_⟩
    have hinj : Function.Injective fun i : Fin n => f (Sum.inr i) :=
      fun a b h => Sum.inr_injective (f.injective h)
    have hcard : (univ.image fun i : Fin n => f (Sum.inr i)).card = n := by
      rw [card_image_of_injective _ hinj]; simp
    refine hcard.symm.le.trans (card_le_card ?_)
    intro w hw
    simp only [mem_image, mem_univ, true_and] at hw
    obtain ⟨i, rfl⟩ := hw
    have := f.toHom.map_adj (show (completeBipartiteGraph (Fin 1) (Fin n)).Adj (Sum.inl 0)
      (Sum.inr i) by simp)
    simpa [mem_non] using this
  · rintro ⟨v, hv⟩
    obtain ⟨s, hs, hsc⟩ := exists_subset_card_eq hv
    let e : Fin n ≃ s := (s.equivFinOfCardEq hsc).symm
    have he : ∀ i, v ≠ (e i : V) ∧ ¬ G.Adj v (e i) := by
      intro i; exact mem_non.1 (hs (e i).2)
    refine ⟨⟨⟨Sum.elim (fun _ => v) (fun i => (e i : V)), ?_⟩, ?_⟩⟩
    · rintro (i | i) (j | j) h
      · simp at h
      · simpa using he j
      · have := he i
        simpa [G.adj_comm, eq_comm] using this
      · simp at h
    · rintro (i | i) (j | j) h
      · exact congrArg _ (Subsingleton.elim i j)
      · exact absurd h (he j).1
      · exact absurd h.symm (he i).1
      · exact congrArg _ (e.injective (Subtype.ext h))

theorem split_card {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    (non G v).card + (univ.filter (G.Adj v)).card + 1
      = Fintype.card V := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset V).erase v) (G.Adj v)
  rw [card_erase_of_mem (mem_univ v), card_univ] at h
  have h1 : ((univ : Finset V).erase v).filter (G.Adj v) = univ.filter (G.Adj v) := by
    ext w; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, and_iff_right_iff_imp]
    exact fun h => h.ne'
  have h2 : ((univ : Finset V).erase v).filter (fun w => ¬ G.Adj v w)
      = non G v := by
    ext w; simp [mem_non, eq_comm]
  rw [h1, h2] at h
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  omega

theorem small_case (G : SimpleGraph (Fin 4)) (hc : C4F G)
    (h : ∀ x, 2 ≤ (univ.filter (G.Adj x)).card) : False := by
  have f : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → G.Adj x y ∨ G.Adj x z := by
    intro x y z hxy hxz hyz
    by_contra hcon
    push Not at hcon
    have h1 := split_card G x
    have h2 := h x
    have h3 : ({y, z} : Finset (Fin 4)) ⊆ non G x := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [mem_non, *]
    have h4 := card_le_card h3
    rw [card_pair hyz] at h4
    simp only [Fintype.card_fin] at h1
    omega
  have a1 := f 0 1 2 (by decide) (by decide) (by decide)
  have a2 := f 0 1 3 (by decide) (by decide) (by decide)
  have a3 := f 0 2 3 (by decide) (by decide) (by decide)
  have b1 := f 1 0 2 (by decide) (by decide) (by decide)
  have b2 := f 1 0 3 (by decide) (by decide) (by decide)
  have b3 := f 1 2 3 (by decide) (by decide) (by decide)
  have c1 := f 2 0 1 (by decide) (by decide) (by decide)
  have c2 := f 2 0 3 (by decide) (by decide) (by decide)
  have c3 := f 2 1 3 (by decide) (by decide) (by decide)
  have d1 := f 3 0 1 (by decide) (by decide) (by decide)
  have d2 := f 3 0 2 (by decide) (by decide) (by decide)
  have d3 := f 3 1 2 (by decide) (by decide) (by decide)
  have e1 := hc 0 1 2 3 (by decide)
  have e2 := hc 0 2 1 3 (by decide)
  have e3 := hc 0 3 1 2 (by decide)
  have n1 : (2 : Fin 4) ≠ 3 := by decide
  have n2 : (1 : Fin 4) ≠ 3 := by decide
  have n3 : (1 : Fin 4) ≠ 2 := by decide
  rw [G.adj_comm 1 0] at b1 b2
  rw [G.adj_comm 2 0] at c1 c2
  rw [G.adj_comm 2 1] at c1 c3 e2
  rw [G.adj_comm 3 0] at d1 d2
  rw [G.adj_comm 3 1] at d1 d3 e3
  rw [G.adj_comm 3 2] at d2 d3 e3
  clear f h hc
  by_cases p1 : G.Adj 0 1 <;> by_cases p2 : G.Adj 0 2 <;> by_cases p3 : G.Adj 0 3 <;>
    by_cases p4 : G.Adj 1 2 <;> by_cases p5 : G.Adj 1 3 <;> by_cases p6 : G.Adj 2 3 <;>
    simp only [p1, p2, p3, p4, p5, p6, or_true, or_false, true_or, or_self, true_imp_iff,
      n1, n2, n3] at a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 e1 e2 e3

/-- Upper bound, for every `q ≥ 1`. -/
theorem upper (q : ℕ) (hq : 1 ≤ q) (G : SimpleGraph (Fin (q ^ 2 + q + 2))) (hc : C4F G) :
    ∃ v, q ^ 2 + 1 ≤ (non G v).card := by
  by_contra hcon
  push Not at hcon
  have hmin : ∀ x, q + 1 ≤ (univ.filter (G.Adj x)).card := by
    intro x
    have h1 := split_card G x
    have h2 := hcon x
    rw [Fintype.card_fin] at h1
    omega
  rcases Nat.lt_or_ge q 2 with h | h
  · obtain rfl : q = 1 := by omega
    exact small_case G hc hmin
  · obtain ⟨P, S⟩ := exists_sys G q h (Fintype.card_fin _) hc hmin
    have h5 := S.eq_five h (Fintype.card_fin _) S.parity
    subst h5
    exact S.not_five (fun x hx => absurd ((S.parity x).1 hx) (by decide)) 0

/-- Lower bound: a graph on `q ^ 2 + q + 1` vertices with neither subgraph. -/
theorem lower (q : ℕ) (hq : q = 1 ∨ IsPrimePow q) :
    ∃ G : SimpleGraph (Fin (q ^ 2 + q + 1)), C4F G ∧
      ∀ v, (non G v).card ≤ q ^ 2 := by
  have h : ∃ G : SimpleGraph (Fin (q ^ 2 + q + 1)), C4F G ∧
      ∀ x, q ≤ (univ.filter (G.Adj x)).card := by
    rcases hq with rfl | hq
    · refine ⟨⊤, ?_, ?_⟩
      · intro a b c d h1 h2 h3 h4 h5
        simp only [SimpleGraph.top_adj] at h2 h3 h4 h5
        change Fin 3 at a b c d
        omega
      · intro x
        have h1 := split_card (⊤ : SimpleGraph (Fin (1 ^ 2 + 1 + 1))) x
        have h2 : non (⊤ : SimpleGraph (Fin (1 ^ 2 + 1 + 1))) x = ∅ := by
          ext w; simp [mem_non]
        rw [h2, card_empty, Fintype.card_fin] at h1
        omega
    · exact exists_polarity q hq
  obtain ⟨G, hc, hd⟩ := h
  refine ⟨G, hc, fun v => ?_⟩
  have h1 := split_card G v
  have h2 := hd v
  rw [Fintype.card_fin] at h1
  omega

/-- Parsons (1975): `R(C₄, K_{1, q² + 1}) = q² + q + 2` for `q = 1` and for prime powers `q`. -/
theorem parsons_sq_succ (q : ℕ) (hq : q = 1 ∨ IsPrimePow q) :
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin (q ^ 2 + 1))) = q ^ 2 + q + 2 := by
  have hq1 : 1 ≤ q := by
    rcases hq with rfl | hq
    · exact le_rfl
    · exact hq.pos
  have hmem : q ^ 2 + q + 2 ∈ { n : ℕ | ∀ C : SimpleGraph (Fin n),
      (SimpleGraph.cycleGraph 4).IsContained C ∨
        (completeBipartiteGraph (Fin 1) (Fin (q ^ 2 + 1))).IsContained Cᶜ } := by
    intro C
    rw [cycle_iff, star_iff]
    by_cases hc : C4F C
    · exact Or.inr (upper q hq1 C hc)
    · exact Or.inl hc
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun n hn => ?_)
  by_contra hlt
  obtain ⟨G, hc, hd⟩ := lower q hq
  let i : Fin n ↪ Fin (q ^ 2 + q + 1) := Fin.castLEEmb (by omega)
  rcases hn (G.comap i) with h | h
  · rw [cycle_iff] at h
    exact h fun a b c d hab h1 h2 h3 h4 =>
      i.injective (hc _ _ _ _ (fun e => hab (i.injective e)) h1 h2 h3 h4)
  · rw [star_iff] at h
    obtain ⟨v, hv⟩ := h
    have h1 : ((non (G.comap i) v).map i).card
        ≤ (non G (i v)).card := by
      refine card_le_card fun w hw => ?_
      simp only [mem_map, mem_non] at hw ⊢
      obtain ⟨u, ⟨h1, h2⟩, rfl⟩ := hw
      exact ⟨fun e => h1 (i.injective e), h2⟩
    rw [card_map] at h1
    have := hd (i v)
    omega

end Parsons

example : type_of% @Erdos552.erdos_552.variants.parsons_prime_power_sq_succ :=
  Parsons.parsons_sq_succ

#print axioms Parsons.parsons_sq_succ
