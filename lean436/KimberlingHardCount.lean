import Mathlib

/-!
Clark Kimberling, "Unsolved Problems and Rewards", problem 4 ("A Hard Count"), general form.

A page holds some positive integers. One stage counts everything on the page and then writes, for each
number `i` on the page, how many copies there are, and `i` itself. Kimberling asks to prove or disprove
that every positive integer is eventually written, for every initial counting: `a i` copies of `b i`, with
positive entries and distinct `b i` (the special case is "one 1").

This file disproves the general form: from "four 1s, one 2" only 1 and even numbers are ever written.
The special case (one 1) is not decided here.
-/

namespace HardCount

/-- One stage: append the counts and the counted numbers. -/
def step (l : List ℕ) : List ℕ := l ++ (l.dedup.map (l.count ·) ++ l.dedup)

/-- The page described by the counting "`a i` copies of `b i`". -/
def page (ab : List (ℕ × ℕ)) : List ℕ := ab.flatMap fun x => List.replicate x.1 x.2

/-- Sizes of the first rows on Kimberling's page, from "one 1". -/
example : ((step^[4] (page [(1, 1)])).count 1, (step^[4] (page [(1, 1)])).count 2,
    (step^[4] (page [(1, 1)])).count 3, (step^[4] (page [(1, 1)])).count 4,
    (step^[4] (page [(1, 1)])).count 6) = (8, 1, 3, 2, 1) := by decide +kernel

/-- Number of copies of `i` after `n` stages: `2n+4` ones, one `2n+2`, and `2(n+1-k)` copies of `2k`. -/
def C (n i : ℕ) : ℕ :=
  if i = 1 then 2 * n + 4 else if i = 2 * n + 2 then 1
  else if i % 2 = 0 ∧ 0 < i ∧ i < 2 * n + 2 then 2 * n + 2 - i else 0

lemma count_step (l : List ℕ) (i : ℕ) : (step l).count i =
    l.count i + ((l.toFinset.filter fun j => l.count j = i).card + if i ∈ l then 1 else 0) := by
  have h1 : (l.dedup.map (l.count ·)).count i = (l.toFinset.filter fun j => l.count j = i).card := by
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (l.nodup_dedup.filter _)]
    congr 1
    ext j; simp
  rw [step, List.count_append, List.count_append, h1]
  by_cases h : i ∈ l
  · rw [List.count_eq_one_of_mem l.nodup_dedup (List.mem_dedup.2 h), if_pos h]
  · rw [List.count_eq_zero_of_not_mem (fun h' => h (List.mem_dedup.1 h')), if_neg h]

lemma inv (n : ℕ) : ∀ i, (step^[n] (page [(4, 1), (1, 2)])).count i = C n i := by
  induction n with
  | zero =>
    intro i
    simp only [Function.iterate_zero, id, page, C]
    by_cases h1 : i = 1
    · subst h1; decide
    by_cases h2 : i = 2
    · subst h2; decide
    rw [List.count_eq_zero_of_not_mem (by simp [h1, h2]), if_neg h1, if_neg (by omega), if_neg (by omega)]
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    set l := step^[n] (page [(4, 1), (1, 2)])
    have hm : ∀ j, j ∈ l ↔ C n j ≠ 0 := fun j => by
      rw [← ih j, ← Nat.pos_iff_ne_zero, List.count_pos_iff]
    rw [count_step, ih]
    simp only [ih]
    -- which counted number has count `i`
    have key : ∀ j0, (∀ j, (C n j ≠ 0 ∧ C n j = i) ↔ j = j0) →
        (l.toFinset.filter fun j => C n j = i).card = 1 := fun j0 h => by
      rw [Finset.card_eq_one]
      exact ⟨j0, by ext j; simp only [Finset.mem_filter, List.mem_toFinset, hm, h, Finset.mem_singleton]⟩
    have key0 : (∀ j, ¬ (C n j ≠ 0 ∧ C n j = i)) →
        (l.toFinset.filter fun j => C n j = i).card = 0 := fun h => by
      rw [Finset.card_eq_zero]
      ext j; simp only [Finset.mem_filter, List.mem_toFinset, hm, h, Finset.notMem_empty]
    by_cases h1 : i = 1
    · rw [key (2 * n + 2) (fun j => by unfold C; split_ifs <;> omega)]
      simp only [hm]; unfold C; split_ifs <;> omega
    by_cases h2 : i = 2 * n + 4
    · rw [key 1 (fun j => by unfold C; split_ifs <;> omega)]
      simp only [hm]; unfold C; split_ifs <;> omega
    by_cases h3 : i % 2 = 0 ∧ 0 < i ∧ i < 2 * n + 2
    · rw [key (2 * n + 2 - i) (fun j => by unfold C; split_ifs <;> omega)]
      simp only [hm]; unfold C; split_ifs <;> omega
    · rw [key0 (fun j => by unfold C; split_ifs <;> omega)]
      simp only [hm]; unfold C; split_ifs <;> omega

/-- Exactly which numbers are on the page after `n` stages. -/
theorem mem_iff (n i : ℕ) : i ∈ step^[n] (page [(4, 1), (1, 2)]) ↔
    i = 1 ∨ (Even i ∧ 0 < i ∧ i ≤ 2 * n + 2) := by
  rw [← List.count_pos_iff, inv, Nat.even_iff]
  unfold C; split_ifs <;> omega

/-- The general form of the problem is false. -/
theorem general_form_false : ¬ ∀ ab : List (ℕ × ℕ), ab ≠ [] → (∀ x ∈ ab, 0 < x.1 ∧ 0 < x.2) →
    (ab.map Prod.snd).Nodup → ∀ k > 0, ∃ n, k ∈ step^[n] (page ab) := by
  intro h
  obtain ⟨n, hn⟩ := h [(4, 1), (1, 2)] (by simp) (by simp) (by simp) 3 (by norm_num)
  rw [mem_iff] at hn
  rcases hn with h | ⟨h, -⟩
  · omega
  · exact absurd h (by decide)

end HardCount

#print axioms HardCount.general_form_false
#print axioms HardCount.mem_iff
