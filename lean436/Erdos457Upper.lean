import FormalConjectures.ErdosProblems.«457»
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Erdős 457: the upper bound `q(n, log n) ≤ (1 + o(1)) (log n)²`

This proves `Erdos457.erdos_457.variants.upper`. The argument is the one noted in the upstream docstring
(and at erdosproblems.com/1181). It is not new.

Write `L = log n`, `k = ⌊L⌋`, `P = ∏_{1 ≤ i ≤ k} (n + i)` and `Q = q(n, L)`.
1. (`primorial_dvd`) Every prime `p < Q` divides `P`, so the primorial `(Q - 1)#` divides `P`.
2. (`log_prod_le`) `P ≤ (2n)^k`, so `log P ≤ L (L + log 2)`.
3. The prime number theorem in Mathlib (`Nat.tendsto_log_primorial_div_atTop`) gives
   `log (m#) ≥ (1 - δ) m` for large `m`. Hence `Q ≤ 1 + L (L + log 2) / (1 - δ)`, which is at most
   `(1 + ε) L²` once `L` is large.
-/

open Filter Real Erdos457
open scoped Topology Asymptotics

namespace E457

/-- The product `∏_{1 ≤ i ≤ k} (n + i)` with `k = ⌊L⌋`. -/
noncomputable abbrev P (n : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i)

lemma P_ne_zero (n : ℕ) : P n ≠ 0 := Finset.prod_ne_zero_iff.2 fun a ha => by aesop

/-- Every prime below `q n (log n)` divides `P n`. -/
lemma dvd_of_lt {n p : ℕ} (hp : p.Prime) (hlt : p < q n (Real.log n)) : p ∣ P n := by
  by_contra h
  exact Nat.find_min (Nat.exists_prime_not_dvd (P_ne_zero n)) hlt ⟨hp, h⟩

lemma primorial_dvd (n : ℕ) : primorial (q n (Real.log n) - 1) ∣ P n := by
  rw [primorial_eq_prod_primesLE]
  refine Finset.prod_primes_dvd _ (fun a ha => ?_) (fun a ha => ?_)
  · exact (Nat.mem_primesLE.1 ha).2.prime
  · obtain ⟨h1, h2⟩ := Nat.mem_primesLE.1 ha
    exact dvd_of_lt h2 (by have := h2.two_le; omega)

lemma log_prod_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (P n) ≤ Real.log n * (Real.log n + Real.log 2) := by
  set k := ⌊Real.log n⌋₊
  have hkL : (k : ℝ) ≤ Real.log n := Nat.floor_le (Real.log_nonneg (by exact_mod_cast hn))
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := hkL.trans ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
    exact_mod_cast this
  have hle : P n ≤ (2 * n) ^ k := by
    have := Finset.prod_le_pow_card (Finset.Icc 1 k) (fun i => n + i) (2 * n) (fun i hi => by
      have := (Finset.mem_Icc.1 hi).2; show n + i ≤ 2 * n; omega)
    simpa using this
  have hpos : (0 : ℝ) < P n := by exact_mod_cast Nat.pos_of_ne_zero (P_ne_zero n)
  have h2n : (1 : ℝ) ≤ 2 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc Real.log (P n) ≤ Real.log (((2 * n : ℕ) : ℝ) ^ k) :=
        Real.log_le_log hpos (by exact_mod_cast hle)
    _ = k * Real.log (2 * n) := by rw [Real.log_pow]; push_cast; ring
    _ ≤ Real.log n * Real.log (2 * n) :=
        mul_le_mul_of_nonneg_right hkL (Real.log_nonneg h2n)
    _ = Real.log n * (Real.log n + Real.log 2) := by
        have hn0 : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                                     linarith
        rw [Real.log_mul (by norm_num) hn0]
        ring

/-- For every `ε > 0`, eventually `q n (log n) ≤ (1 + ε) (log n)²`. -/
lemma eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (q n (Real.log n) : ℝ) ≤ (1 + ε) * Real.log n ^ 2 := by
  set δ := ε / (2 + ε)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hinv : 1 / (1 - δ) = 1 + ε / 2 := by
    have : 1 - δ = 2 / (2 + ε) := by simp only [δ]; field_simp; ring
    rw [this]; field_simp
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((tendsto_order.1 Nat.tendsto_log_primorial_div_atTop).1 (1 - δ) (by linarith))
  set c := 1 + ε / 2
  set T : ℝ := max 1 (max ((M + 1 : ℕ) : ℝ) (2 * (1 + c) / ε))
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop T, eventually_ge_atTop 1] with n hT hn
  set L := Real.log n
  set Q := q n L
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hT
  have hLM : ((M + 1 : ℕ) : ℝ) ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hLe : 2 * (1 + c) / ε ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hc : 0 < c := by positivity
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkey : 1 + c * (L * Real.log 2) ≤ ε / 2 * L ^ 2 := by
    have h1 : 2 * (1 + c) ≤ ε * L := by rw [div_le_iff₀ hε] at hLe; linarith
    have h2 : c * (L * Real.log 2) ≤ c * L := by
      apply mul_le_mul_of_nonneg_left _ hc.le; nlinarith
    nlinarith
  have hε2 : L ^ 2 ≤ (1 + ε) * L ^ 2 := by nlinarith
  rcases lt_or_ge (Q - 1) (M + 1) with hQ | hQ
  · -- `Q` is small
    have : (Q : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (show Q ≤ M + 1 by omega)
    linarith
  · -- the prime number theorem applies to `Q - 1`
    have hpnt := hM (Q - 1) (by omega)
    have hQ1 : (0 : ℝ) < ((Q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < Q - 1 by omega)
    rw [lt_div_iff₀ hQ1] at hpnt
    have hdiv : primorial (Q - 1) ≤ P n :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (P_ne_zero n)) (primorial_dvd n)
    have hlogle : Real.log (primorial (Q - 1)) ≤ Real.log (P n) :=
      Real.log_le_log (by exact_mod_cast primorial_pos _) (by exact_mod_cast hdiv)
    have hlp := log_prod_le hn
    -- `(1 - δ) (Q - 1) ≤ L (L + log 2)`
    have hA : (1 - δ) * ((Q - 1 : ℕ) : ℝ) ≤ L * (L + Real.log 2) := by linarith
    have hB : ((Q - 1 : ℕ) : ℝ) ≤ c * (L * (L + Real.log 2)) := by
      have h := (le_div_iff₀' (by linarith : (0 : ℝ) < 1 - δ)).2 hA
      rw [div_eq_mul_one_div, hinv] at h
      linarith
    have hQc : (Q : ℝ) = ((Q - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e1 : c * (L * (L + Real.log 2)) = c * L ^ 2 + c * (L * Real.log 2) := by ring
    have e2 : (1 + ε) * L ^ 2 = c * L ^ 2 + ε / 2 * L ^ 2 := by simp only [c]; ring
    rw [hQc]
    linarith

theorem upper : ∃ error : ℕ → ℝ,
    error =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in Filter.atTop,
      (q n (Real.log n) : ℝ) ≤ (1 + error n) * Real.log n ^ 2 := by
  refine ⟨fun n => max 0 ((q n (Real.log n) : ℝ) / Real.log n ^ 2 - 1), ?_, ?_⟩
  · rw [Asymptotics.isLittleO_one_iff]
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (le_max_left _ _),
      fun a ha => ?_⟩
    have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_le (half_pos ha), hlog.eventually_ge_atTop 1] with n hn hL
    have hL' : (1 : ℝ) ≤ Real.log n := hL
    have hL2 : 0 < Real.log n ^ 2 := pow_pos (by linarith) 2
    refine max_lt ha ?_
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hL2]
    nlinarith
  · filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with n hL
    have hL' : (1 : ℝ) ≤ Real.log n := hL
    have hne : Real.log n ≠ 0 := by linarith
    have hL2 : 0 < Real.log n ^ 2 := pow_pos (by linarith) 2
    calc (q n (Real.log n) : ℝ)
        = (1 + ((q n (Real.log n) : ℝ) / Real.log n ^ 2 - 1)) * Real.log n ^ 2 := by
          field_simp; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end E457

example : type_of% @Erdos457.erdos_457.variants.upper := @E457.upper

#print axioms E457.upper
