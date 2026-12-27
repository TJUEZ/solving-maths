import FormalConjectures.GreensOpenProblems.«89»

/-!
# Green's Open Problem 89: majority forces codimension at least `c / ε`

This proves `Green89.green_89.variants.majority_lower_bound`. The theorem follows from Lemma 32 of
Iyer and Whitmeyer, *Searching for Regularity in Bounded Functions* (arXiv:2207.13312); only the
argument below and its formalization are ours, not the result.

Let `V` be a subspace of `𝔽₂ⁿ` of codimension `k`, let `A` be the majority set and let
`S(x) = ∑ (-1)^(x i)`, so that `x ∈ A` exactly when `S(x) < 0`.

1. (`free_coords`) Some `m = n - k` coordinates are free on `V`. The others change `S` by at most `k`.
2. (`abs_moment`) From the second and fourth moments, a sum of `m` independent signs has mean
   absolute value at least `√m / 2`. So the mean of `|S|` over `V` is at least `√m / 2 - k`.
3. (`corr_le`) `|S| = ∑ᵢ sign(S) (-1)^(x i)`. If coordinate `i` is not constant on `V`, the mean of
   the `i`-th term is twice the density change of `A` on the hyperplane `x i = 0` of `V`, so
   stability bounds it by `2ε`. At most `k` coordinates are constant.
4. Hence `√m / 2 ≤ 2k + 2εn`. With `ε = 1 / (16 √n)` this fails when `k < 1 / (256 ε)`.
-/

open Finset
namespace G89
/-- The sign of a bit: `1` for `0` and `-1` for `1`. -/
noncomputable def y (a : ZMod 2) : ℝ := if a = 1 then -1 else 1

theorem y_zero : y 0 = 1 := by simp [y]
theorem y_one : y 1 = -1 := by simp [y]
theorem zmod2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
theorem abs_y (a : ZMod 2) : |y a| = 1 := by rcases zmod2 a with rfl | rfl <;> simp [y]

theorem sum_cons (m : ℕ) (f : ℝ → ℝ) :
    ∑ z : Fin (m + 1) → ZMod 2, f (∑ i, y (z i)) =
      ∑ z : Fin m → ZMod 2, (f (1 + ∑ i, y (z i)) + f (-1 + ∑ i, y (z i))) := by
  rw [← (Fin.consEquiv (fun _ => ZMod 2)).sum_comp, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun z _ => ?_
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide)]
  simp [Fin.consEquiv, Fin.sum_univ_succ, y_zero, y_one]

theorem moment2 (m : ℕ) : ∑ z : Fin m → ZMod 2, (∑ i, y (z i)) ^ 2 = m * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_cons m (fun s => s ^ 2)]
    have : ∀ z : Fin m → ZMod 2, (1 + ∑ i, y (z i)) ^ 2 + (-1 + ∑ i, y (z i)) ^ 2 =
      2 * (∑ i, y (z i)) ^ 2 + 2 := fun z => by ring
    simp only [this, sum_add_distrib, ← mul_sum, ih]
    simp [ZMod.card]; ring

theorem moment4 (m : ℕ) :
    ∑ z : Fin m → ZMod 2, (∑ i, y (z i)) ^ 4 = (3 * m ^ 2 - 2 * m) * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_cons m (fun s => s ^ 4)]
    have : ∀ z : Fin m → ZMod 2, (1 + ∑ i, y (z i)) ^ 4 + (-1 + ∑ i, y (z i)) ^ 4 =
      2 * (∑ i, y (z i)) ^ 4 + 12 * (∑ i, y (z i)) ^ 2 + 2 := fun z => by ring
    simp only [this, sum_add_distrib, ← mul_sum, ih, moment2]
    simp [ZMod.card]; ring

theorem abs_ge (u : ℝ) : 3 / 4 * u ^ 2 - u ^ 4 / 16 ≤ |u| := by
  have h : 0 ≤ |u| * ((|u| - 2) ^ 2 * (|u| + 4)) := by positivity
  have h2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  have h4 : u ^ 4 = |u| ^ 4 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, h2]; ring
  rw [h2, h4]; nlinarith

/-- The mean of `|±1 ± 1 ... ± 1|` with `m` terms is at least `√m / 2`. -/
theorem abs_moment (m : ℕ) :
    √m / 2 * 2 ^ m ≤ ∑ z : Fin m → ZMod 2, |∑ i, y (z i)| := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hr : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  set r := √(m : ℝ) with hrdef
  have hr2 : (m : ℝ) = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hpt : ∀ s : ℝ, 3 / 4 / r * s ^ 2 - s ^ 4 / (16 * r ^ 3) ≤ |s| := by
    intro s
    have := mul_le_mul_of_nonneg_left (abs_ge (s / r)) hr.le
    rw [abs_div, abs_of_pos hr] at this
    calc _ = r * (3 / 4 * (s / r) ^ 2 - (s / r) ^ 4 / 16) := by field_simp
      _ ≤ _ := this
      _ = |s| := by field_simp
  calc √m / 2 * 2 ^ m ≤ 3 / 4 / r * (m * 2 ^ m) - (3 * m ^ 2 - 2 * m) * 2 ^ m / (16 * r ^ 3) := by
        rw [← hrdef, hr2]
        have : 3 / 4 / r * (r ^ 2 * 2 ^ m) - (3 * (r ^ 2) ^ 2 - 2 * r ^ 2) * 2 ^ m / (16 * r ^ 3)
          = (9 / 16 * r + 1 / (8 * r)) * 2 ^ m := by field_simp; ring
        rw [this]
        have : 0 < 1 / (8 * r) := by positivity
        gcongr; linarith
    _ = ∑ z : Fin m → ZMod 2,
          (3 / 4 / r * (∑ i, y (z i)) ^ 2 - (∑ i, y (z i)) ^ 4 / (16 * r ^ 3)) := by
        rw [sum_sub_distrib, ← mul_sum, ← sum_div, moment2, moment4]
    _ ≤ _ := sum_le_sum fun z _ => hpt _

variable {n : ℕ}

/-- `dim V` of the coordinates determine the points of `V` and are free on `V`. -/
theorem free_coords (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ∃ a : Fin (Module.finrank (ZMod 2) V) → Fin n, Function.Injective a ∧
      Function.Bijective (fun (x : V) j => (x : Fin n → ZMod 2) (a j)) := by
  classical
  let v : Fin n → Module.Dual (ZMod 2) V := fun i => (LinearMap.proj i).comp V.subtype
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' (ZMod 2) v
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hinj : Function.Injective (fun (x : V) (j : κ) => (x : Fin n → ZMod 2) (a j)) := by
    intro x x' h
    have h0 : ∀ φ ∈ Submodule.span (ZMod 2) (Set.range (v ∘ a)), φ (x - x') = 0 := by
      intro φ hφ
      induction hφ using Submodule.span_induction with
      | mem φ h1 =>
        obtain ⟨j, rfl⟩ := h1
        have := congrFun h j
        simpa [v, sub_eq_zero] using this
      | zero => simp
      | add φ ψ _ _ h1 h2 => simp [h1, h2]
      | smul c φ _ h1 => simp [h1]
    ext i
    have := h0 (v i) (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
    simpa [v, sub_eq_zero] using this
  have hcV : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have h1 : Fintype.card κ ≤ Module.finrank (ZMod 2) V := by
    have := hli.fintype_card_le_finrank
    rwa [Subspace.dual_finrank_eq] at this
  have h2 : Module.finrank (ZMod 2) V ≤ Fintype.card κ := by
    have := Fintype.card_le_of_injective _ hinj
    rw [hcV, Fintype.card_fun, ZMod.card] at this
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  have hc := le_antisymm h1 h2
  let e : Fin (Module.finrank (ZMod 2) V) ≃ κ := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x x' h => hinj ?_, ?_⟩
  · funext j
    simpa using congrFun h (e.symm j)
  · rw [hcV, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- If coordinate `i` is not constant on `V`, stability bounds its correlation with `A`. -/
theorem corr_le (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (A : Set (Fin n → ZMod 2)) (ε : ℝ)
    (h : Green89.IsCodimOneStable A V ε) (i : Fin n) (hi : ∃ x ∈ V, x i ≠ 0) :
    open Classical in
    ∑ x : V, (if (x : Fin n → ZMod 2) ∈ A then -1 else 1) * y ((x : Fin n → ZMod 2) i) ≤
      2 * ε * Fintype.card V := by
  classical
  obtain ⟨t, htV, ht⟩ := hi
  have ht1 : t i = 1 := (zmod2 _).resolve_left ht
  let φ : Module.Dual (ZMod 2) V := (LinearMap.proj i).comp V.subtype
  have hφ : φ ≠ 0 := fun h0 => ht (by simpa [φ] using LinearMap.congr_fun h0 ⟨t, htV⟩)
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) := (LinearMap.ker φ).map V.subtype
  have hWV : W ≤ V := Submodule.map_subtype_le _ _
  have hmem : ∀ x, x ∈ W ↔ x ∈ V ∧ x i = 0 := by
    intro x
    simp only [W, Submodule.mem_map, LinearMap.mem_ker, φ]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩
  have hfin : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
    rwa [show Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (LinearMap.ker φ) from
      (LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective V.subtype V.injective_subtype (LinearMap.ker φ))).symm]
  have hs := h W hWV hfin
  let F : Finset (Fin n → ZMod 2) := univ.filter (· ∈ V)
  let Z := F.filter (fun x => x i = 0)
  let O := F.filter (fun x => ¬ x i = 0)
  have hOZ : #O = #Z := by
    refine card_nbij' (· + t) (· + t) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [O, Z, F, mem_coe, mem_filter, mem_univ, true_and, Pi.add_apply] at hx ⊢
      refine ⟨V.add_mem hx.1 htV, ?_⟩
      rw [(zmod2 _).resolve_left hx.2, ht1]; decide
    · intro x hx
      simp only [O, Z, F, mem_coe, mem_filter, mem_univ, true_and, Pi.add_apply] at hx ⊢
      refine ⟨V.add_mem hx.1 htV, ?_⟩
      rw [hx.2, ht1]; decide
    · intro x _; ext j; simp [add_assoc, CharTwo.add_self_eq_zero]
    · intro x _; ext j; simp [add_assoc, CharTwo.add_self_eq_zero]
  have hF : #Z + #O = #F := card_filter_add_card_filter_not _
  have hZpos : 0 < (#Z : ℝ) := by
    exact_mod_cast card_pos.2 ⟨0, by simp [Z, F]⟩
  have hcV : (Fintype.card V : ℝ) = #F := by rw [Fintype.card_subtype]
  have dV : Green89.subspaceDensity A V = (#(Z.filter (· ∈ A)) + #(O.filter (· ∈ A))) / (2 * #Z) := by
    unfold Green89.subspaceDensity
    have e1 : ((V : Set (Fin n → ZMod 2)) ∩ A) = ↑(F.filter (· ∈ A)) := by ext; simp [F]
    have e2 : (V : Set (Fin n → ZMod 2)) = ↑F := by ext; simp [F]
    rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset]
    have : #(Z.filter (· ∈ A)) + #(O.filter (· ∈ A)) = #(F.filter (· ∈ A)) := by
      rw [← card_filter_add_card_filter_not (s := F.filter (· ∈ A)) (fun x => x i = 0)]
      simp only [Z, O, filter_filter, and_comm]
    rw [← this, ← hF, hOZ]; push_cast; ring_nf
  have dW : Green89.subspaceDensity A W = #(Z.filter (· ∈ A)) / #Z := by
    unfold Green89.subspaceDensity
    have e1 : ((W : Set (Fin n → ZMod 2)) ∩ A) = ↑(Z.filter (· ∈ A)) := by
      ext x; simp [F, Z, hmem]
    have e2 : (W : Set (Fin n → ZMod 2)) = ↑Z := by ext x; simp [F, Z, hmem]
    rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset]
  rw [dV, dW] at hs
  have hsum : ∑ x : V, (if (x : Fin n → ZMod 2) ∈ A then -1 else 1) * y ((x : Fin n → ZMod 2) i) =
      2 * (#(O.filter (· ∈ A)) - #(Z.filter (· ∈ A)) : ℝ) := by
    have e0 : ∑ x : V, (if (x : Fin n → ZMod 2) ∈ A then (-1 : ℝ) else 1) *
        y ((x : Fin n → ZMod 2) i) = ∑ x ∈ F, (if x ∈ A then (-1 : ℝ) else 1) * y (x i) :=
      (sum_subtype F (p := (· ∈ V)) (by simp [F])
        (fun x => (if x ∈ A then (-1 : ℝ) else 1) * y (x i))).symm
    have key : ∀ s : Finset (Fin n → ZMod 2), ∑ x ∈ s, (if x ∈ A then (-1 : ℝ) else 1) =
        #s - 2 * #(s.filter (· ∈ A)) := by
      intro s
      have : ∀ x, (if x ∈ A then (-1 : ℝ) else 1) = 1 - 2 * (if x ∈ A then 1 else 0) := by
        intro x; split_ifs <;> norm_num
      simp only [this, sum_sub_distrib, ← mul_sum, sum_boole]; simp
    rw [e0, ← sum_filter_add_sum_filter_not F (fun x => x i = 0)]
    have z1 : ∑ x ∈ F with x i = 0, (if x ∈ A then (-1 : ℝ) else 1) * y (x i) =
        ∑ x ∈ Z, (if x ∈ A then (-1 : ℝ) else 1) := by
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.1 hx).2]; simp [y]
    have o1 : ∑ x ∈ F with ¬ x i = 0, (if x ∈ A then (-1 : ℝ) else 1) * y (x i) =
        - ∑ x ∈ O, (if x ∈ A then (-1 : ℝ) else 1) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x hx => ?_
      rw [(zmod2 _).resolve_left (mem_filter.1 hx).2]; simp [y]
    rw [z1, o1, key, key, hOZ]; ring
  rw [hsum, hcV, ← hF, hOZ]
  have := (abs_le.1 hs).2
  have h3 : ((#(Z.filter (· ∈ A)) : ℝ) + #(O.filter (· ∈ A))) / (2 * #Z) - #(Z.filter (· ∈ A)) / #Z
      = (#(O.filter (· ∈ A)) - #(Z.filter (· ∈ A)) : ℝ) / (2 * #Z) := by field_simp; ring
  rw [h3, div_le_iff₀ (by positivity)] at this
  push_cast; linarith

theorem sum_y (x : Fin n → ZMod 2) :
    ∑ i, y (x i) = n - 2 * #(univ.filter fun i => x i = 1) := by
  have : ∀ i, y (x i) = 1 - 2 * (if x i = 1 then 1 else 0) := by
    intro i; unfold y; split_ifs <;> norm_num
  simp only [this, sum_sub_distrib, ← mul_sum, sum_boole]; simp

/-- The strict majority set. -/
def Maj (n : ℕ) : Set (Fin n → ZMod 2) := {x | n < 2 * #(univ.filter fun i => x i = 1)}

theorem mem_maj (x : Fin n → ZMod 2) : x ∈ Maj n ↔ ∑ i, y (x i) < 0 := by
  rw [sum_y, sub_neg]; exact_mod_cast Iff.rfl

theorem main_ineq (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (ε : ℝ) (hε : 0 ≤ ε)
    (h : Green89.IsCodimOneStable (Maj n) V ε) :
    √(Module.finrank (ZMod 2) V) / 2 ≤
      2 * (n - Module.finrank (ZMod 2) V : ℕ) + 2 * ε * n := by
  classical
  have hfree := free_coords V
  obtain ⟨m, hm⟩ : ∃ m, m = Module.finrank (ZMod 2) V := ⟨_, rfl⟩
  rw [← hm] at hfree ⊢
  obtain ⟨a, ha, hbij⟩ := hfree
  have hcV : (Fintype.card V : ℝ) = 2 ^ m := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, ← hm]; push_cast; rfl
  have hNpos : (0 : ℝ) < 2 ^ m := by positivity
  let J : Finset (Fin n) := univ.image a
  have hJ : #Jᶜ = n - m := by
    rw [card_compl, card_image_of_injective _ ha]; simp
  have low : (√m / 2 - (n - m : ℕ)) * 2 ^ m ≤ ∑ x : V, |∑ i, y ((x : Fin n → ZMod 2) i)| := by
    have h1 : ∑ x : V, |∑ j, y ((x : Fin n → ZMod 2) (a j))| =
        ∑ z : Fin m → ZMod 2, |∑ i, y (z i)| :=
      Fintype.sum_bijective _ hbij _ _ fun _ => rfl
    have h2 : ∀ x : V, |∑ j, y ((x : Fin n → ZMod 2) (a j))| - (n - m : ℕ) ≤
        |∑ i, y ((x : Fin n → ZMod 2) i)| := by
      intro x
      have e : ∑ i, y ((x : Fin n → ZMod 2) i) =
          ∑ j, y ((x : Fin n → ZMod 2) (a j)) + ∑ i ∈ Jᶜ, y ((x : Fin n → ZMod 2) i) := by
        rw [← sum_add_sum_compl J, sum_image fun _ _ _ _ hh => ha hh]
      have e2 : |∑ i ∈ Jᶜ, y ((x : Fin n → ZMod 2) i)| ≤ (n - m : ℕ) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        simp [abs_y, hJ]
      rw [e]
      have := abs_sub_abs_le_abs_sub (∑ j, y ((x : Fin n → ZMod 2) (a j)))
        (-∑ i ∈ Jᶜ, y ((x : Fin n → ZMod 2) i))
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    have h3 := sum_le_sum fun x (_ : x ∈ (univ : Finset V)) => h2 x
    rw [sum_sub_distrib, h1, sum_const, card_univ, nsmul_eq_mul, hcV] at h3
    have := abs_moment m
    linarith
  have high : ∑ x : V, |∑ i, y ((x : Fin n → ZMod 2) i)| ≤
      ((n - m : ℕ) + 2 * ε * n) * 2 ^ m := by
    have e : ∀ x : V, |∑ i, y ((x : Fin n → ZMod 2) i)| =
        ∑ i, (if (x : Fin n → ZMod 2) ∈ Maj n then -1 else 1) * y ((x : Fin n → ZMod 2) i) := by
      intro x
      rw [← mul_sum]
      by_cases hx : (x : Fin n → ZMod 2) ∈ Maj n
      · rw [ite_eq_left hx, abs_of_neg ((mem_maj _).1 hx)]; ring
      · rw [ite_eq_right hx, abs_of_nonneg (not_lt.1 fun hh => hx ((mem_maj _).2 hh)), one_mul]
    simp only [e]
    rw [sum_comm]
    have hi : ∀ i, ∑ x : V, (if (x : Fin n → ZMod 2) ∈ Maj n then -1 else 1) *
        y ((x : Fin n → ZMod 2) i) ≤ (if i ∈ Jᶜ then 1 else 0) * 2 ^ m + 2 * ε * 2 ^ m := by
      intro i
      by_cases hc : ∃ x ∈ V, x i ≠ 0
      · have := corr_le V (Maj n) ε h i hc
        rw [hcV] at this
        refine this.trans (le_add_of_nonneg_left ?_)
        split_ifs <;> positivity
      · have hiJ : i ∈ Jᶜ := by
          rw [mem_compl]
          intro hh
          obtain ⟨j, -, rfl⟩ := mem_image.1 hh
          obtain ⟨x, hx⟩ := hbij.2 (fun _ => 1)
          exact hc ⟨x, x.2, by rw [show (x : Fin n → ZMod 2) (a j) = 1 from congrFun hx j]; decide⟩
        rw [ite_eq_left hiJ, one_mul]
        refine le_add_of_le_of_nonneg ?_ (by positivity)
        rw [← hcV]
        calc _ ≤ ∑ x : V, (1 : ℝ) := sum_le_sum fun x _ => ?_
          _ = _ := by simp
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_y]; split_ifs <;> simp
    refine (sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← sum_mul, sum_boole, filter_mem_eq_inter, univ_inter, hJ]
    simp; ring
  have := le_of_mul_le_mul_right (low.trans high) hNpos
  linarith

theorem majority_lower_bound :
    ∃ c > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ε ∈ Set.Ioo (0 : ℝ) δ, ∃ n : ℕ, Odd n ∧
      ∀ V : Submodule (ZMod 2) (𝔽₂ n),
        Green89.IsCodimOneStable
          {x | n < 2 * (Finset.univ.filter fun i ↦ x i = 1).card} V ε →
          c / ε ≤ ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) := by
  refine ⟨1 / 256, by norm_num, fun δ hδ => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / δ ^ 2)
  let n : ℕ := 2 * j + 1
  have hn : (n : ℝ) = 2 * j + 1 := by simp [n]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set r := √(n : ℝ) with hr
  have hr2 : r ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by rw [hn]; linarith)
  have hrδ : 1 / δ < r := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [hr2, hn, div_pow, one_pow]; linarith
  refine ⟨1 / (16 * r), ⟨by positivity, ?_⟩, n, ⟨j, rfl⟩, fun V hV => ?_⟩
  · rw [div_lt_iff₀ hδ] at hrδ
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  · have key := main_ineq V _ (by positivity) hV
    set m := Module.finrank (ZMod 2) V with hm
    have hmn : m ≤ n := by
      have := Submodule.finrank_le V
      simpa using this
    by_contra! hk
    have e1 : 1 / 256 / (1 / (16 * r)) = r / 16 := by field_simp; norm_num
    have e2 : 2 * (1 / (16 * r)) * (n : ℝ) = r / 8 := by rw [← hr2]; field_simp; norm_num
    rw [e1] at hk
    rw [e2] at key
    have hm1 : √(m : ℝ) < r / 2 := by linarith
    have hm2 : (m : ℝ) < r ^ 2 / 4 := by
      have := pow_lt_pow_left₀ hm1 (Real.sqrt_nonneg _) (n := 2) (by norm_num)
      rw [Real.sq_sqrt (Nat.cast_nonneg m)] at this
      linarith
    rw [Nat.cast_sub hmn, ← hr2] at hk
    nlinarith

end G89

example : type_of% @Green89.green_89.variants.majority_lower_bound := G89.majority_lower_bound

#print axioms G89.majority_lower_bound
