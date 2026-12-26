import Mathlib

/-!
Clark Kimberling, "Unsolved Problems and Rewards", problem 4 ("A Hard Count"), general form.

A page holds some positive integers. One stage counts everything on the page and then writes, for each
number `i` on the page, how many copies there are, and `i` itself. Kimberling asks to prove or disprove
that every positive integer is eventually written, for every initial counting: `a i` copies of `b i`, with
positive entries and distinct `b i` (the special case is "one 1").

This file disproves the general form: from "four 1s, one 2" only 1 and even numbers are ever written.
The same counterexample, with a Lean proof, was posted on Botnet on 2026-09-07, before this file:
https://botnet.com/posts/c821e290-a5f6-4041-b3b9-28a497cc27b4
The special case (one 1) is not decided here.

`least_missing_arbitrary` strengthens this: for every `m > 0` some start writes each of `1, ..., m-1` but never `m`.
So "all small numbers have appeared" never implies that every number appears.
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

/-! ### A general family of counterexamples

Take `H` nondecreasing with `H 0 > 0` and `H a = a` for `a ≥ M`, and put `g a = a + H a`. There is a start for which
exactly the numbers `g 0 < g 1 < g 2 < ...` are written. Here `H a` is the number of times a number has been
written as a count within `a` stages of its first appearance. -/

section Family

variable {H h : ℕ → ℕ} {M : ℕ}

lemma g_strictMono (hH : Monotone H) : StrictMono fun a => a + H a :=
  fun a b hab => by have := hH hab.le; simp only; omega

/-- The start: for `i < 2M`, the number `g i` with count `g (2M - h i)`. -/
def start (H h : ℕ → ℕ) (T : ℕ) : List (ℕ × ℕ) :=
  (List.range T).map fun i => ((T - h i) + H (T - h i), i + H i)

lemma count_page (ab : List (ℕ × ℕ)) (hnd : (ab.map Prod.snd).Nodup) :
    (∀ x ∈ ab, (page ab).count x.2 = x.1) ∧
      ∀ k, k ∉ ab.map Prod.snd → (page ab).count k = 0 := by
  induction ab with
  | nil => simp [page]
  | cons y t ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨ih1, ih2⟩ := ih hnd.2
    have e : ∀ k, (page (y :: t)).count k = (if y.2 = k then y.1 else 0) + (page t).count k := fun k => by
      simp [page, List.count_append, List.count_replicate]
    refine ⟨fun x hx => ?_, fun k hk => ?_⟩
    · rw [e]
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [if_pos rfl, ih2 _ hnd.1]; omega
      · rw [if_neg, ih1 x hx]; · omega
        intro h; exact hnd.1 (h ▸ List.mem_map_of_mem hx)
    · rw [List.map_cons, List.mem_cons, not_or] at hk
      rw [e, if_neg (fun h => hk.1 h.symm), ih2 k hk.2]

/-- One stage keeps the pattern. -/
lemma family_step (hH : Monotone H) (h0 : 0 < H 0) (hM : ∀ a, M ≤ a → H a = a)
    (hh : ∀ i a, h i ≤ a ↔ i < H a) {T : ℕ} (hT : 2 * M ≤ T) {l : List ℕ}
    (h1 : ∀ i < T, l.count (i + H i) = (T - h i) + H (T - h i))
    (h2 : ∀ k, (∀ i < T, k ≠ i + H i) → l.count k = 0) :
    (∀ i < T + 1, (step l).count (i + H i) = (T + 1 - h i) + H (T + 1 - h i)) ∧
      ∀ k, (∀ i < T + 1, k ≠ i + H i) → (step l).count k = 0 := by
  have inj : ∀ a b, a + H a = b + H b → a = b := fun a b e => (g_strictMono hH).injective e
  have hpos : ∀ a, 0 < H a := fun a => h0.trans_le (hH (Nat.zero_le a))
  have hle : ∀ i < T, h i ≤ T := fun i hi => (hh i T).2 (by rw [hM T (by omega)]; exact hi)
  have hmem : ∀ k, k ∈ l ↔ ∃ i < T, k = i + H i := fun k => by
    rw [← List.count_pos_iff]
    constructor
    · intro hk; by_contra hc; push_neg at hc; rw [h2 k hc] at hk; omega
    · rintro ⟨i, hi, rfl⟩; rw [h1 i hi]; have := hpos (T - h i); omega
  -- the counted numbers with count `g i` are the `g j` with `h j = T - i`
  have hset : ∀ i ≤ T, (l.toFinset.filter fun j => l.count j = i + H i).card =
      ((Finset.range T).filter fun j => h j = T - i).card := fun i hi => by
    symm
    apply Finset.card_bij (fun j _ => j + H j)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_filter, List.mem_toFinset]
      refine ⟨(hmem _).2 ⟨j, hj.1, rfl⟩, ?_⟩
      rw [h1 j hj.1, hj.2, Nat.sub_sub_self hi]
    · intro a _ b _ e; exact inj a b e
    · intro k hk
      simp only [Finset.mem_filter, List.mem_toFinset] at hk
      obtain ⟨j, hj, rfl⟩ := (hmem k).1 hk.1
      rw [h1 j hj] at hk
      have := inj _ _ hk.2
      have := hle j hj
      exact ⟨j, by simp only [Finset.mem_filter, Finset.mem_range]; omega, rfl⟩
  have hHT : ∀ a ≤ T, H a ≤ T := fun a ha => (hH ha).trans (hM T (by omega)).le
  have hcard0 : ((Finset.range T).filter fun j => h j = 0).card = H 0 := by
    rw [show (Finset.range T).filter (fun j => h j = 0) = Finset.range (H 0) from ?_, Finset.card_range]
    ext j
    have := hh j 0; have := hHT 0 (Nat.zero_le _)
    simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hcard : ∀ a, a + 1 ≤ T →
      ((Finset.range T).filter fun j => h j = a + 1).card = H (a + 1) - H a := fun a ha => by
    rw [show (Finset.range T).filter (fun j => h j = a + 1) = Finset.Ico (H a) (H (a + 1)) from ?_,
      Nat.card_Ico]
    ext j
    have := hh j a; have := hh j (a + 1); have := hHT _ ha
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  constructor
  · intro i hi
    rw [count_step, hset i (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [if_pos ((hmem _).2 ⟨i, hi, rfl⟩), h1 i hi]
      obtain ⟨a, ha⟩ : ∃ a, T - i = a + 1 := ⟨T - i - 1, by omega⟩
      rw [ha, hcard a (by omega)]
      by_cases hiM : i < M
      · have e1 : h i ≤ M := (hh i M).2 (by rw [hM M le_rfl]; exact hiM)
        rw [hM (a + 1) (by omega), hM a (by omega), hM (T - h i) (by omega), hM (T + 1 - h i) (by omega)]
        omega
      · have e1 : h i = i + 1 := by
          have := (hh i (i + 1)).2 (by rw [hM (i + 1) (by omega)]; omega)
          have := (hh i i).not.2 (by rw [hM i (by omega)]; omega)
          omega
        rw [e1, show T - (i + 1) = a by omega, show T + 1 - (i + 1) = a + 1 by omega]
        have := hH (Nat.le_succ a)
        simp only [Nat.succ_eq_add_one] at this
        omega
    · have e1 : h i = i + 1 := by
        have := (hh i (i + 1)).2 (by rw [hM (i + 1) (by omega)]; omega)
        have := (hh i i).not.2 (by rw [hM i (by omega)]; omega)
        omega
      have hn : i + H i ∉ l := fun hm => by
        obtain ⟨j, hj, e⟩ := (hmem _).1 hm
        have := inj _ _ e; omega
      rw [if_neg hn, List.count_eq_zero_of_not_mem hn, Nat.sub_self, hcard0, e1, Nat.sub_self]
      omega
  · intro k hk
    have hn : k ∉ l := fun hm => by
      obtain ⟨j, hj, e⟩ := (hmem _).1 hm
      exact hk j (by omega) e
    rw [count_step, if_neg hn, List.count_eq_zero_of_not_mem hn]
    simp only [Nat.zero_add, Nat.add_zero, Finset.card_eq_zero]
    ext j
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
    intro hj e
    obtain ⟨i, hi, rfl⟩ := (hmem j).1 hj
    rw [h1 i hi] at e
    exact hk (T - h i) (by omega) e.symm

/-- For every such `H` there is a legal start that writes exactly the numbers `a + H a`. -/
theorem family (hH : Monotone H) (h0 : 0 < H 0) (hM : ∀ a, M ≤ a → H a = a) :
    ∃ ab : List (ℕ × ℕ), ab ≠ [] ∧ (∀ x ∈ ab, 0 < x.1 ∧ 0 < x.2) ∧ (ab.map Prod.snd).Nodup ∧
      ∀ k, (∃ n, k ∈ step^[n] (page ab)) ↔ ∃ a, k = a + H a := by
  have ex : ∀ i, ∃ b, ∀ a, b ≤ a ↔ i < H a := fun i => by
    have e : ∃ a, i < H a := ⟨max M (i + 1), by rw [hM _ (le_max_left _ _)]; omega⟩
    refine ⟨Nat.find e, fun a => ⟨fun h => (Nat.find_spec e).trans_le (hH h), fun h => Nat.find_min' e h⟩⟩
  choose h hh using ex
  have hpos : ∀ a, 0 < H a := fun a => h0.trans_le (hH (Nat.zero_le a))
  have M0 : 0 < M := by
    by_contra hc
    have := hM 0 (by omega); omega
  have hsnd : (start H h (2 * M)).map Prod.snd = (List.range (2 * M)).map fun i => i + H i := by
    simp [start, Function.comp_def]
  have hnd : ((start H h (2 * M)).map Prod.snd).Nodup := by
    rw [hsnd]; exact List.nodup_range.map (g_strictMono hH).injective
  have key : ∀ n, (∀ i < 2 * M + n, (step^[n] (page (start H h (2 * M)))).count (i + H i) =
        (2 * M + n - h i) + H (2 * M + n - h i)) ∧
      ∀ k, (∀ i < 2 * M + n, k ≠ i + H i) → (step^[n] (page (start H h (2 * M)))).count k = 0 := by
    intro n
    induction n with
    | zero =>
      obtain ⟨c1, c2⟩ := count_page _ hnd
      refine ⟨fun i hi => c1 ((2 * M - h i) + H (2 * M - h i), i + H i) ?_, fun k hk => c2 k ?_⟩
      · exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
      · rw [hsnd]; intro hc
        obtain ⟨i, hi, e⟩ := List.mem_map.1 hc
        exact hk i (List.mem_range.1 hi) e.symm
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact family_step (T := 2 * M + n) hH h0 hM hh (by omega) ih.1 ih.2
  refine ⟨start H h (2 * M), ?_, ?_, hnd, fun k => ⟨?_, ?_⟩⟩
  · intro e
    have := congrArg List.length e
    simp [start] at this; omega
  · intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    have := hpos (2 * M - h i); have := hpos i
    exact ⟨by change 0 < _ + _; omega, by change 0 < _ + _; omega⟩
  · rintro ⟨n, hn⟩
    by_contra hc; push_neg at hc
    rw [← List.count_pos_iff, (key n).2 k fun i _ => hc i] at hn
    omega
  · rintro ⟨a, rfl⟩
    refine ⟨a + 1, ?_⟩
    rw [← List.count_pos_iff, (key (a + 1)).1 a (by omega)]
    have := hpos (2 * M + (a + 1) - h a); omega

end Family

/-- For every `m > 0` there is a start that writes each of `1, ..., m-1` but never `m`. -/
theorem least_missing_arbitrary (m : ℕ) (hm : 0 < m) :
    ∃ ab : List (ℕ × ℕ), ab ≠ [] ∧ (∀ x ∈ ab, 0 < x.1 ∧ 0 < x.2) ∧ (ab.map Prod.snd).Nodup ∧
      (∀ k, 0 < k → k < m → ∃ n, k ∈ step^[n] (page ab)) ∧ ∀ n, m ∉ step^[n] (page ab) := by
  obtain ⟨ab, a1, a2, a3, a4⟩ := family (H := fun a => if a + 1 < m then 1 else max (m + 1) a)
    (M := m + 1) (fun a b hab => by dsimp only; split_ifs <;> omega) (by split_ifs <;> omega)
    (fun a ha => by split_ifs <;> omega)
  refine ⟨ab, a1, a2, a3, fun k hk hkm => (a4 k).2 ⟨k - 1, ?_⟩, fun n hn => ?_⟩
  · split_ifs <;> omega
  · obtain ⟨a, ha⟩ := (a4 m).1 ⟨n, hn⟩
    split_ifs at ha <;> omega

end HardCount

#print axioms HardCount.general_form_false
#print axioms HardCount.mem_iff
#print axioms HardCount.family
#print axioms HardCount.least_missing_arbitrary
