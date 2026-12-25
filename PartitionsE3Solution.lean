/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 TJUEZ.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

/-!
# Proof of the Ballantine–Beck–Merca inequality $o_3(n) \ge d_3(n)$, $n \ge 21$

`F k n` is the number of sets of integers `> k` with sum `n`; so `F 0 n` counts partitions into distinct parts.

* **Lower bound** (`O_lower`). On partitions into odd parts with at least two ones, `pre 3` is injective.
  With Euler's theorem and the empty multiset this gives `1 + F 0 (n-2) ≤ o₃(n)`.
* **Upper bound** (`D_upper`). Partitions of length at most 3 give at most `1 + T3 n` multisets. In a longer
  one the parts are distinct, and from length 5 on no four parts satisfy `a * d = b * c`, because a fifth part
  would give two equal products. These are the sets counted by `QS n`.
* **`n ≥ 180`** (`big_case`). Only the condition on the parts up to 15 is used (`QS_good`). This case also
  rests on kernel computation, for the coefficients below; details follow the list.
* **`64 ≤ n < 180`** (`chkC_ok`): the same bound, evaluated by the kernel from tables of `F 0` and `F 15`.
* **`48 ≤ n < 64`** (`chkB_ok`): the sets in `QS n` are counted by a depth-first search (`dfs`).
* **`21 ≤ n < 48`** (`chkA_ok`): as before, and `o₃(n)` is bounded below by listing odd partitions and counting
  different values of an injective-enough key (`O_low`); equal keys can only lower the count.

## The case `n ≥ 180`

1. *Coefficients.* Split each set by its elements up to 15. Then `F 0 (n-2)` and the bound for `QS n` become
   `∑ aᵢ F 15 (n-i)` and `∑ bᵢ F 15 (n-i)`, `0 ≤ i ≤ 122`. Here `aᵢ` (`allH`) counts all subsets of `{1,…,15}`
   with sum `i - 2`, and `bᵢ` (`goodH`) counts the subsets with sum `i` that have no `a * d = b * c`. The kernel
   checks both lists (`allH_eq`, `goodH_eq`). It remains to bound `∑ Wᵢ F 15 (n-i)` below, where `Wᵢ = aᵢ - bᵢ`.
2. *Why a preliminary step is needed.* `F 15 (n-i)` is nonincreasing in `i`, so Abel summation gives a lower
   bound when all partial sums `W₀ + ⋯ + Wᵢ` are nonnegative. They are not: `W₀ = -1`, and the least one is -193.
3. *Transforming the coefficients.* `F_growth` states, for `m ≥ 16 + 2t`,
   `F 15 m ≤ F 15 (m-t) + ∑_{1 ≤ i ≤ t} F 15 (m-15-2i)`.
   A triple `(j, t, c)` in the list `cs` means: use this at `m = n-j`, multiplied by `c`. It adds `c` to the
   coefficient at `j` and subtracts `c` from those at `j+t` and at `j+15+2i`, `1 ≤ i ≤ t` (`step`). The value of
   the sum can only decrease (`ev_step`, `ev_steps`), so a lower bound for the new sum holds for the old one.
   The 50 triples were found by computer; the proof does not depend on how they were found.
4. *Certificate.* After all 50 steps the kernel evaluates the new coefficient list and verifies that every
   partial sum is nonnegative and that the total is 9180 (`V_ok`, by `decide +kernel`; `chk` tests the partial
   sums). It also checks that all indices used stay in the list (`cs_ok`).
5. *Conclusion.* Abel summation (`abel`) now applies and gives `∑ Wᵢ F 15 (n-i) ≥ 9180 * F 15 (n-122)`
   (`main_growth`). With `u = ⌊(n-168)/5⌋`, three-element sets give `F 15 (n-122) ≥ u²` (`F15_lower`), and
   `T3 n ≤ n²/6 ≤ 9180 u²` for `n ≥ 180`. So the surplus covers the partitions of length 3.

## Origin

The lower bound, the condition on four parts and the Abel summation over small parts follow the outline published
by n1ghtr1der365 (https://github.com/n1ghtr1der365/partitions_e3), whose Lean theorem covers `n ≥ 100000`.
The use of all parts up to 15, the growth bounds, the threshold 180 and the kernel checks below it are new.
-/

namespace PartitionsE3
open Finset

/-- finite sets of integers `> k` with sum `n` -/
def RS (k n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Ioc k n).powerset.filter (fun S => ∑ x ∈ S, x = n)

def F (k n : ℕ) : ℕ := (RS k n).card

theorem mem_RS {k n : ℕ} {S : Finset ℕ} : S ∈ RS k n ↔ (∀ x ∈ S, k < x) ∧ ∑ x ∈ S, x = n := by
  unfold RS
  rw [mem_filter, mem_powerset]
  constructor
  · rintro ⟨h, h2⟩
    exact ⟨fun x hx => (mem_Ioc.1 (h hx)).1, h2⟩
  · rintro ⟨h, h2⟩
    refine ⟨fun x hx => mem_Ioc.2 ⟨h x hx, ?_⟩, h2⟩
    rw [← h2]
    exact Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hx

theorem F_zero (k : ℕ) : F k 0 = 1 := by
  unfold F
  rw [card_eq_one]
  refine ⟨∅, ?_⟩
  ext S
  rw [mem_RS, mem_singleton]
  constructor
  · rintro ⟨h, h2⟩
    rw [Finset.sum_eq_zero_iff] at h2
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have := h x hx
    have := h2 x hx
    omega
  · rintro rfl
    simp

theorem F_big {k m : ℕ} (h0 : 0 < m) (h : m ≤ k) : F k m = 0 := by
  unfold F
  rw [card_eq_zero]
  ext S
  rw [mem_RS]
  constructor
  · rintro ⟨h1, h2⟩
    exfalso
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp at h2; omega
    · have := h1 x hx
      have := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hx
      omega
  · intro h; simp at h

theorem F_rec {k m : ℕ} (h : k + 1 ≤ m) : F k m = F (k+1) m + F (k+1) (m - (k+1)) := by
  unfold F
  have h1 : RS k m = RS (k+1) m ∪ (RS (k+1) (m-(k+1))).image (insert (k+1)) := by
    ext S
    rw [mem_union, mem_image, mem_RS, mem_RS]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hk : k + 1 ∈ S
      · right
        refine ⟨S.erase (k+1), ?_, insert_erase hk⟩
        rw [mem_RS]
        constructor
        · intro x hx
          rw [mem_erase] at hx
          have := h1 x hx.2
          have := hx.1
          omega
        · have := Finset.add_sum_erase S (fun x => x) hk
          omega
      · left
        refine ⟨fun x hx => ?_, h2⟩
        have := h1 x hx
        have : x ≠ k + 1 := by rintro rfl; exact hk hx
        omega
    · rintro (⟨h1, h2⟩ | ⟨T, hT, rfl⟩)
      · exact ⟨fun x hx => by have := h1 x hx; omega, h2⟩
      · rw [mem_RS] at hT
        have hk : k + 1 ∉ T := fun hh => by have := hT.1 _ hh; omega
        constructor
        · intro x hx
          rw [mem_insert] at hx
          rcases hx with rfl | hx
          · omega
          · have := hT.1 x hx; omega
        · rw [sum_insert hk, hT.2]; omega
  rw [h1, card_union_of_disjoint, card_image_of_injOn]
  · intro A hA B hB hAB
    have hA' : k + 1 ∉ A := fun hh => by have := (mem_RS.1 hA).1 _ hh; omega
    have hB' : k + 1 ∉ B := fun hh => by have := (mem_RS.1 hB).1 _ hh; omega
    rw [← erase_insert hA', hAB, erase_insert hB']
  · rw [Finset.disjoint_left]
    intro S hS hS2
    rw [mem_image] at hS2
    obtain ⟨T, _, rfl⟩ := hS2
    have := (mem_RS.1 hS).1 (k+1) (mem_insert_self _ _)
    omega

theorem F_anti (k m : ℕ) : F (k+1) m ≤ F k m := by
  by_cases h : k + 1 ≤ m
  · rw [F_rec h]; omega
  · rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp [F_zero]
    · rw [F_big h0 (by omega)]; omega

theorem F_sub1 (d : ℕ) : ∀ k m : ℕ, m ≤ k + d → 1 ≤ m → F (k+1) m ≤ F k (m-1) := by
  induction d with
  | zero => intro k m h h1; rw [F_big (by omega) (by omega)]; omega
  | succ d ih =>
    intro k m h h1
    by_cases h2 : k + 2 ≤ m
    · rw [F_rec (k := k+1) (by omega), F_rec (k := k) (m := m-1) (by omega)]
      have a := ih (k+1) m (by omega) h1
      have b := F_anti (k+1) (m-(k+2))
      have e1 : m - (k+1+1) = m - (k+2) := by omega
      have e2 : m - 1 - (k+1) = m - (k+2) := by omega
      rw [e1, e2]
      omega
    · rw [F_big (by omega) (by omega)]; omega

theorem F_sub (t k m : ℕ) (h : t + 1 ≤ m) : F (k+t) m ≤ F k (m-t) := by
  induction t generalizing m with
  | zero => simp
  | succ t ih =>
    have a := F_sub1 m (k+t) m (by omega) (by omega)
    have b := ih (m-1) (by omega)
    have e : m - 1 - t = m - (t+1) := by omega
    rw [e] at b
    rw [← add_assoc]
    omega

theorem F_mono (d : ℕ) : ∀ k m : ℕ, m ≤ k + d → 1 ≤ m → F k m ≤ F k (m+1) := by
  induction d with
  | zero => intro k m h h1; rw [F_big (by omega) (by omega)]; omega
  | succ d ih =>
    intro k m h h1
    by_cases h2 : k + 1 ≤ m
    · rw [F_rec h2, F_rec (m := m+1) (by omega)]
      have a := ih (k+1) m (by omega) h1
      by_cases h3 : m = k + 1
      · subst h3
        have b : F (k+1) (k+1) = 0 := F_big (by omega) le_rfl
        have c : 1 ≤ F (k+1) (k+1+1) := by
          rw [F_rec (k := k+1) le_rfl]
          have : F (k+1+1) (k+1+1 - (k+1+1)) = 1 := by rw [Nat.sub_self, F_zero]
          omega
        have d : F (k+1) (k+1-(k+1)) = 1 := by rw [Nat.sub_self, F_zero]
        omega
      · have b := ih (k+1) (m-(k+1)) (by omega) (by omega)
        have e : m + 1 - (k+1) = m - (k+1) + 1 := by omega
        rw [e]; omega
    · rw [F_big (by omega) (by omega)]; omega

/-- growth bound -/
theorem F_exp (k t m : ℕ) (h : k + t ≤ m) :
    F k m = F (k+t) m + ∑ i ∈ range t, F (k+1+i) (m-(k+1+i)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ih (by omega), F_rec (k := k+t) (by omega), sum_range_succ]
    have e : k + t + 1 = k + 1 + t := by omega
    have e' : k + (t+1) = k + 1 + t := by omega
    rw [e, e']; omega

theorem F_growth (k t m : ℕ) (h : k + 2*t + 1 ≤ m) :
    F k m ≤ F k (m-t) + ∑ i ∈ range t, F k (m-(k+2*(i+1))) := by
  rw [F_exp k t m (by omega)]
  have a := F_sub t k m (by omega)
  refine Nat.add_le_add a (sum_le_sum fun i hi => ?_)
  rw [mem_range] at hi
  have b := F_sub (i+1) k (m-(k+1+i)) (by omega)
  have e : k + (i+1) = k + 1 + i := by omega
  have e2 : m - (k+1+i) - (i+1) = m - (k + 2*(i+1)) := by omega
  rw [e, e2] at b
  exact b


/-  evaluation of coefficient lists-/

def ev (g : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: p, i => c * g i + ev g p (i+1)

def bump : List ℤ → ℕ → ℤ → List ℤ
  | [], _, _ => []
  | c :: p, 0, a => (c + a) :: p
  | c :: p, i+1, a => c :: bump p i a

theorem bump_length (p : List ℤ) (i : ℕ) (a : ℤ) : (bump p i a).length = p.length := by
  induction p generalizing i with
  | nil => rfl
  | cons c p ih => cases i <;> simp [bump, ih]

theorem ev_bump (g : ℕ → ℤ) (p : List ℤ) (i k : ℕ) (a : ℤ) (h : i < p.length) :
    ev g (bump p i a) k = ev g p k + a * g (k+i) := by
  induction p generalizing i k with
  | nil => simp at h
  | cons c p ih =>
    cases i with
    | zero => simp [bump, ev]; ring
    | succ i =>
      simp only [bump, ev]
      rw [ih i (k+1) (by simpa using h)]
      have : k + 1 + i = k + (i+1) := by omega
      rw [this]; ring

def subs (p : List ℤ) (j : ℕ) (c : ℤ) : ℕ → List ℤ
  | 0 => p
  | t+1 => bump (subs p j c t) (j + (15+2*(t+1))) (-c)

theorem subs_length (p : List ℤ) (j : ℕ) (c : ℤ) (t : ℕ) : (subs p j c t).length = p.length := by
  induction t with
  | zero => rfl
  | succ t ih => simp [subs, bump_length, ih]

theorem ev_subs (g : ℕ → ℤ) (p : List ℤ) (j : ℕ) (c : ℤ) (t : ℕ)
    (h : j + (15+2*t) < p.length) :
    ev g (subs p j c t) 0 = ev g p 0 - c * ∑ i ∈ range t, g (j + (15+2*(i+1))) := by
  induction t with
  | zero => simp [subs]
  | succ t ih =>
    rw [subs, ev_bump _ _ _ _ _ (by rw [subs_length]; exact h), ih (by omega), sum_range_succ]
    simp only [zero_add]; ring

def step (p : List ℤ) (x : ℕ × ℕ × ℕ) : List ℤ :=
  subs (bump (bump p x.1 x.2.2) (x.1 + x.2.1) (-(x.2.2 : ℤ))) x.1 x.2.2 x.2.1

theorem step_length (p : List ℤ) (x) : (step p x).length = p.length := by
  simp [step, subs_length, bump_length]

theorem ev_step (n : ℕ) (p : List ℤ) (x : ℕ × ℕ × ℕ) (h : x.1 + (15+2*x.2.1) < p.length)
    (hn : p.length ≤ n) :
    ev (fun i => (F 15 (n-i) : ℤ)) (step p x) 0 ≤ ev (fun i => (F 15 (n-i) : ℤ)) p 0 := by
  obtain ⟨j, t, c⟩ := x
  simp only at h
  unfold step
  simp only
  rw [ev_subs _ _ _ _ _ (by rw [bump_length, bump_length]; exact h),
    ev_bump _ _ _ _ _ (by rw [bump_length]; omega), ev_bump _ _ _ _ _ (by omega)]
  have a := F_growth 15 t (n-j) (by omega)
  have a' : (F 15 (n-j) : ℤ) ≤ F 15 (n-(j+t)) + ∑ i ∈ range t, (F 15 (n-(j+(15+2*(i+1)))) : ℤ) := by
    have e : ∀ s, n - j - s = n - (j + s) := fun s => by omega
    simp only [e] at a
    exact_mod_cast a
  have hc : (0:ℤ) ≤ c := by positivity
  simp only [zero_add]
  nlinarith [mul_le_mul_of_nonneg_left a' hc]

theorem ev_steps (n : ℕ) (L : List (ℕ × ℕ × ℕ)) (p : List ℤ)
    (h : ∀ x ∈ L, x.1 + (15+2*x.2.1) < p.length) (hn : p.length ≤ n) :
    ev (fun i => (F 15 (n-i) : ℤ)) (L.foldl step p) 0 ≤ ev (fun i => (F 15 (n-i) : ℤ)) p 0 := by
  induction L generalizing p with
  | nil => simp
  | cons x L ih =>
    simp only [List.foldl_cons]
    refine le_trans (ih _ ?_ ?_) (ev_step n p x (h x (by simp)) hn)
    · intro y hy; rw [step_length]; exact h y (by simp [hy])
    · rw [step_length]; exact hn

def chk : ℤ → List ℤ → Bool
  | _, [] => true
  | a, c :: p => decide (0 ≤ a + c) && chk (a+c) p

theorem abel (g : ℕ → ℤ) (p : List ℤ) (a : ℤ) (i : ℕ) (ha : 0 ≤ a) (hc : chk a p = true)
    (hg : ∀ m, m < i + p.length → g (m+1) ≤ g m) :
    (a + p.sum) * g (i + p.length) ≤ a * g i + ev g p (i+1) := by
  induction p generalizing a i with
  | nil => simp [ev]
  | cons c p ih =>
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
    have h1 := ih (a+c) (i+1) hc.1 hc.2 (fun m hm => hg m (by simp; omega))
    have h2 := hg i (by simp)
    simp only [ev, List.sum_cons, List.length_cons]
    have e : i + (p.length + 1) = i + 1 + p.length := by omega
    have e2 : a + (c + p.sum) = a + c + p.sum := by ring
    rw [e, e2]
    nlinarith [mul_le_mul_of_nonneg_left h2 ha]

/-- `W = (all subsets of 1..15, shifted by 2) - (good subsets of 1..15)`, by sum -/
def goodH : List ℕ := [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 14, 18, 22, 25, 30, 35, 41, 48, 52, 59, 69, 81, 86, 96, 109, 119, 130, 145, 155, 168, 182, 194, 210, 216, 233, 249, 258, 270, 282, 294, 305, 310, 316, 322, 330, 339, 338, 330, 339, 340, 336, 328, 326, 321, 311, 303, 294, 282, 267, 265, 249, 231, 221, 210, 193, 181, 166, 152, 140, 133, 120, 102, 95, 91, 74, 62, 57, 51, 45, 35, 32, 25, 23, 21, 17, 13, 10, 7, 5, 5, 2, 2, 2, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def allH : List ℕ := [0, 0, 1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 31, 36, 43, 49, 57, 66, 75, 85, 97, 109, 122, 137, 152, 168, 186, 203, 222, 243, 263, 285, 308, 330, 353, 378, 401, 425, 450, 473, 496, 521, 542, 564, 586, 605, 624, 642, 657, 671, 685, 695, 704, 712, 716, 719, 722, 719, 716, 712, 704, 695, 685, 671, 657, 642, 624, 605, 586, 564, 542, 521, 496, 473, 450, 425, 401, 378, 353, 330, 308, 285, 263, 243, 222, 203, 186, 168, 152, 137, 122, 109, 97, 85, 75, 66, 57, 49, 43, 36, 31, 27, 22, 18, 15, 12, 10, 8, 6, 5, 4, 3, 2, 2, 1, 1, 1]
def W : List ℤ := List.zipWith (fun a b : ℕ => (a:ℤ) - b) allH goodH
def cs : List (ℕ × ℕ × ℕ) := [(0, 18, 1), (1, 18, 1), (3, 18, 1), (4, 18, 1), (5, 18, 1), (6, 18, 2), (7, 18, 2), (8, 18, 2), (9, 18, 3), (10, 18, 4), (11, 18, 4), (12, 18, 4), (13, 18, 6), (14, 18, 7), (15, 18, 7), (16, 18, 8), (17, 18, 9), (18, 18, 12), (19, 18, 14), (20, 17, 11), (21, 17, 13), (22, 17, 16), (23, 15, 20), (24, 14, 18), (25, 13, 19), (26, 12, 22), (27, 12, 23), (28, 11, 13), (28, 16, 11), (29, 17, 1), (29, 18, 25), (30, 18, 25), (31, 14, 19), (31, 18, 8), (32, 18, 28), (33, 13, 16), (33, 18, 11), (34, 18, 30), (35, 3, 3), (35, 8, 7), (35, 13, 3), (35, 15, 7), (35, 16, 3), (36, 16, 30), (37, 12, 41), (38, 13, 36), (38, 15, 70), (39, 11, 9), (39, 13, 2), (39, 15, 65)]

theorem cs_ok : ∀ x ∈ cs, x.1 + (15+2*x.2.1) < 123 := by decide +kernel
theorem W_len : W.length = 123 := by decide +kernel
theorem V_ok : ∃ v p, cs.foldl step W = v :: p ∧ 0 ≤ v ∧ chk v p = true ∧ v + p.sum = 9180 ∧
    p.length = 122 := by
  refine ⟨(cs.foldl step W).headD 0, (cs.foldl step W).tail, ?_⟩
  decide +kernel

theorem main_growth (n : ℕ) (hn : 124 ≤ n) :
    9180 * (F 15 (n-122) : ℤ) ≤ ev (fun i => (F 15 (n-i) : ℤ)) W 0 := by
  refine le_trans ?_ (ev_steps n cs W (by rw [W_len]; exact cs_ok) (by rw [W_len]; omega))
  obtain ⟨v, p, h, hv, hc, hs, hl⟩ := V_ok
  rw [h]
  have := abel (fun i => (F 15 (n-i) : ℤ)) p v 0 hv hc (fun m hm => by
    have := F_mono n 15 (n-(m+1)) (by omega) (by omega)
    have e : n - (m+1) + 1 = n - m := by omega
    rw [e] at this
    exact_mod_cast this)
  rw [hs, hl] at this
  exact this

theorem F15_lower (u m : ℕ) (h : 46 + 5*u ≤ m) : u*u ≤ F 15 m := by
  unfold F
  have : u*u = (range u ×ˢ range u).card := by simp
  rw [this]
  refine card_le_card_of_injOn (fun x => {16+x.1, 16+u+x.2, m-(32+u+x.1+x.2)}) ?_ ?_
  · rintro ⟨i, j⟩ hx
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hx
    rw [mem_coe, mem_RS]
    constructor
    · intro x hx'
      simp only [mem_insert, mem_singleton] at hx'
      omega
    · rw [sum_insert, sum_insert, sum_singleton]
      · omega
      · simp only [mem_singleton]; omega
      · simp only [mem_insert, mem_singleton]; omega
  · rintro ⟨i, j⟩ hx ⟨i', j'⟩ hx' he
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hx hx'
    simp only at he
    have h1 : 16 + i ∈ ({16+i', 16+u+j', m-(32+u+i'+j')} : Finset ℕ) := by rw [← he]; simp
    have h2 : 16 + u + j ∈ ({16+i', 16+u+j', m-(32+u+i'+j')} : Finset ℕ) := by rw [← he]; simp
    simp only [mem_insert, mem_singleton] at h1 h2
    ext <;> simp only <;> omega

/- tables of `F` -/
def stepRow (k : ℕ) (r : List ℕ) : List ℕ := List.zipWith (· + ·) r (List.replicate (k+1) 0 ++ r)
def rowD (N : ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate (N-1) 0
  | d+1 => stepRow (N-(d+1)) (rowD N d)

theorem rowD_spec (N d : ℕ) (hN : 0 < N) (hd : d ≤ N) :
    (rowD N d).length = N ∧ ∀ m < N, (rowD N d).getD m 0 = F (N-d) m := by
  induction d with
  | zero =>
    refine ⟨by simp [rowD]; omega, fun m hm => ?_⟩
    cases m with
    | zero => simp [rowD, F_zero]
    | succ m =>
      rw [F_big (by omega) (by omega)]
      simp only [rowD, List.getD_cons_succ]
      rw [List.getD_replicate _ (by omega)]
  | succ d ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hl : (rowD N (d+1)).length = N := by
      simp [rowD, stepRow, h1]
    refine ⟨hl, fun m hm => ?_⟩
    have e : N - (d+1) + 1 = N - d := by omega
    have hz : (rowD N (d+1)).getD m 0
        = (rowD N d).getD m 0 + (List.replicate (N-(d+1)+1) 0 ++ rowD N d).getD m 0 := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
        List.getD_eq_getElem _ _ (by simp [h1]; omega)]
      simp [rowD, stepRow]
    rw [hz, h2 m hm]
    by_cases h : N - (d+1) + 1 ≤ m
    · rw [F_rec h, List.getD_append_right _ _ _ _ (by simpa using h), List.length_replicate,
        h2 _ (by omega), e]
    · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_replicate _ (by omega), add_zero]
      rcases Nat.eq_zero_or_pos m with rfl | h0
      · simp [F_zero]
      · rw [F_big h0 (by omega), F_big h0 (by omega)]

def t15 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 12, 12, 14, 15, 17, 18, 21, 22, 25, 27, 30, 32, 36, 38, 42, 45, 49, 52, 57, 61, 66, 71, 77, 83, 90, 97, 105, 114, 123, 133, 144, 156, 168, 182, 196, 212, 228, 246, 264, 286, 306, 330, 354, 382, 409, 441, 472, 509, 545, 587, 628, 677, 724, 779, 834, 897, 959, 1031, 1102, 1184, 1266, 1358, 1451, 1557, 1663, 1782, 1904, 2039, 2177, 2331, 2488, 2662, 2842, 3038, 3242, 3466, 3697, 3949, 4213, 4498, 4796, 5119, 5457, 5821, 6205, 6615, 7048, 7513, 8002, 8525, 9079, 9668, 10292, 10957, 11661, 12409, 13204, 14045, 14939, 15888, 16894, 17959, 19093, 20290, 21563, 22910, 24340, 25851, 27459, 29154, 30957, 32861, 34883, 37016, 39285, 41675, 44215, 46895, 49739, 52738, 55924, 59279, 62841, 66597, 70580, 74777, 79231, 83921, 88894]
def t0 : List ℕ := [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590, 2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792, 10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992, 36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698, 111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874, 317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640, 855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290, 2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688, 5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934, 12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421, 29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704, 65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702]
theorem t15_eq : rowD 180 165 = t15 := by decide +kernel
theorem t0_eq : rowD 180 180 = t0 := by decide +kernel
theorem t15_spec (m : ℕ) (hm : m < 180) : t15.getD m 0 = F 15 m := by
  rw [← t15_eq]; exact (rowD_spec 180 165 (by omega) (by omega)).2 m hm
theorem t0_spec (m : ℕ) (hm : m < 180) : t0.getD m 0 = F 0 m := by
  rw [← t0_eq]; exact (rowD_spec 180 180 (by omega) (by omega)).2 m hm


/- combinatorial part -/
def HasBad (S : Finset ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ a * d = b * c

theorem HasBad.mono {S T : Finset ℕ} (h : S ⊆ T) (hS : HasBad S) : HasBad T := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, H⟩ := hS
  exact ⟨a, h ha, b, h hb, c, h hc, d, h hd, H⟩

def hb (x : ℕ) (l : List ℕ) : Bool :=
  l.any fun b => l.any fun c => !(Nat.beq b c) && (Nat.beq ((b*c)%x) 0 && l.any (Nat.beq (b*c/x)))

theorem hb_sound {x : ℕ} {l : List ℕ} (hx : x ∉ l) (h0 : ∀ y ∈ l, 0 < y) (h : hb x l = true) :
    HasBad (insert x l.toFinset) := by
  unfold hb at h
  rw [List.any_eq_true] at h
  obtain ⟨b, hbl, h⟩ := h
  rw [List.any_eq_true] at h
  obtain ⟨c, hcl, h⟩ := h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at h
  obtain ⟨h1, h2, d, hdl, h3⟩ := h
  have h1' : b ≠ c := Nat.ne_of_beq_eq_false h1
  have h2' : (b*c) % x = 0 := Nat.eq_of_beq_eq_true h2
  have h3' : b*c/x = d := Nat.eq_of_beq_eq_true h3
  have hm : x * d = b * c := by rw [← h3']; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2')
  have xb : x ≠ b := fun e => hx (e ▸ hbl)
  have xc : x ≠ c := fun e => hx (e ▸ hcl)
  have xd : x ≠ d := fun e => hx (e ▸ hdl)
  refine ⟨x, by simp, b, by simp [hbl], c, by simp [hcl], d, by simp [hdl], xb, xc, xd, h1', ?_, ?_, hm⟩
  · rintro rfl
    rw [mul_comm] at hm
    exact xc (Nat.eq_of_mul_eq_mul_left (h0 _ hbl) hm)
  · rintro rfl
    exact xb (Nat.eq_of_mul_eq_mul_right (h0 _ hcl) hm)

/- histograms -/
def evN (g : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: p, i => c * g i + evN g p (i+1)

def addL : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: addL p q

theorem evN_add (g : ℕ → ℕ) (p q : List ℕ) (i : ℕ) :
    evN g (addL p q) i = evN g p i + evN g q i := by
  induction p generalizing q i with
  | nil => simp [addL, evN]
  | cons a p ih =>
    cases q with
    | nil => simp [addL, evN]
    | cons b q => simp only [addL, evN, ih]; ring

def shf (k : ℕ) (p : List ℕ) : List ℕ := List.replicate k 0 ++ p

theorem evN_shf (g : ℕ → ℕ) (k : ℕ) (p : List ℕ) (i : ℕ) :
    evN g (shf k p) i = evN g p (i+k) := by
  unfold shf
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, evN, ih]
    have : i + 1 + k = i + (k+1) := by omega
    rw [this]; simp

theorem evN_comp (g : ℕ → ℕ) (k : ℕ) (p : List ℕ) (i : ℕ) :
    evN g p (i+k) = evN (fun s => g (s+k)) p i := by
  induction p generalizing i with
  | nil => rfl
  | cons c p ih =>
    simp only [evN]
    rw [← ih (i+1)]
    have : i + k + 1 = i + 1 + k := by omega
    rw [this]

theorem evN_congr {g g' : ℕ → ℕ} (p : List ℕ) (i : ℕ) (h : ∀ s < i + p.length, g s = g' s) :
    evN g p i = evN g' p i := by
  induction p generalizing i with
  | nil => rfl
  | cons c p ih =>
    simp only [evN]
    rw [h i (by simp), ih (i+1) (fun s hs => h s (by simp; omega))]

/-- histogram of sums of good extensions of `l` by elements of `[1,k]` -/
def gh : ℕ → List ℕ → List ℕ
  | 0, _ => [1]
  | k+1, l => bif hb (k+1) l then gh k l else addL (gh k l) (shf (k+1) (gh k ((k+1) :: l)))

theorem powerset_Icc_succ_sum {β : Type*} [AddCommMonoid β] (k : ℕ) (P : Finset ℕ → Prop) [DecidablePred P]
    (h : Finset ℕ → β) :
    ∑ A ∈ (Icc 1 (k+1)).powerset with P A, h A =
      ∑ A ∈ (Icc 1 k).powerset with P A, h A +
      ∑ A ∈ (Icc 1 k).powerset with P (insert (k+1) A), h (insert (k+1) A) := by
  have e : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by ext; simp only [mem_Icc, mem_insert]; omega
  have hn : k + 1 ∉ Icc 1 k := by simp
  rw [sum_filter, e, sum_powerset_insert hn, sum_filter, sum_filter]

open Classical in
theorem gh_spec (k : ℕ) (l : List ℕ) (hl : ∀ y ∈ l, k < y) (h : ℕ → ℕ) :
    ∑ A ∈ (Icc 1 k).powerset with ¬ HasBad (A ∪ l.toFinset), h (∑ x ∈ A, x) ≤ evN h (gh k l) 0 := by
  induction k generalizing l h with
  | zero =>
    have : (Icc 1 0 : Finset ℕ) = ∅ := by simp
    rw [this, powerset_empty]
    refine le_trans (sum_le_sum_of_subset (filter_subset _ _)) ?_
    simp [gh, evN]
  | succ k ih =>
    rw [powerset_Icc_succ_sum]
    have h1 := ih l (fun y hy => by have := hl y hy; omega) h
    have hs : ∀ A ∈ (Icc 1 k).powerset, h (∑ x ∈ insert (k+1) A, x) = h ((∑ x ∈ A, x) + (k+1)) := by
      intro A hA
      rw [sum_insert, add_comm]
      intro hh
      have := mem_Icc.1 (mem_powerset.1 hA hh)
      omega
    have hu : ∀ A : Finset ℕ, insert (k+1) A ∪ l.toFinset = A ∪ ((k+1) :: l).toFinset := by
      intro A; ext; simp only [mem_union, mem_insert, List.toFinset_cons, List.mem_toFinset]; tauto
    rw [gh]
    cases hc : hb (k+1) l with
    | true =>
      simp only [Bool.cond_true]
      rw [filter_false_of_mem (p := fun A => ¬ HasBad (insert (k+1) A ∪ l.toFinset)), sum_empty, add_zero]
      · exact h1
      · intro A _ hA
        refine hA ((hb_sound (fun hh => by have := hl _ hh; omega)
          (fun y hy => by have := hl y hy; omega) hc).mono ?_)
        intro z; simp only [mem_union, mem_insert]; tauto
    | false =>
      simp only [Bool.cond_false]
      rw [evN_add, evN_shf, evN_comp]
      refine Nat.add_le_add h1 ?_
      have h2 := ih ((k+1) :: l) (fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · omega
        · have := hl y hy; omega) (fun s => h (s + (k+1)))
      refine le_trans (le_of_eq ?_) h2
      simp only [hu]
      refine sum_congr rfl fun A hA => hs A (mem_filter.1 hA).1

/-- all subset sums -/
def allP : ℕ → List ℕ
  | 0 => [1]
  | k+1 => addL (allP k) (shf (k+1) (allP k))

theorem allP_spec (k m L : ℕ) (hL : ∀ j ≤ k, (allP j).length + j ≤ L) (hm : L ≤ m) :
    F 0 m = evN (fun s => F k (m-s)) (allP k) 0 := by
  induction k with
  | zero => simp [allP, evN]
  | succ k ih =>
    rw [ih (fun j hj => hL j (by omega)), allP, evN_add, evN_shf, evN_comp]
    have key : ∀ s < (allP k).length, F k (m-s) = F (k+1) (m-s) + F (k+1) (m-(s+(k+1))) := by
      intro s hs
      have := hL k (by omega)
      rw [F_rec (k := k) (by omega)]
      have e : m - s - (k+1) = m - (s+(k+1)) := by omega
      rw [e]
    rw [evN_congr (g' := fun s => F (k+1) (m-s) + F (k+1) (m-(s+(k+1)))) _ _ (by simpa using key)]
    have : ∀ (g g' : ℕ → ℕ) (p : List ℕ) (i : ℕ),
        evN (fun s => g s + g' s) p i = evN g p i + evN g' p i := by
      intro g g' p
      induction p with
      | nil => intro i; rfl
      | cons c p ih => intro i; simp only [evN, ih]; ring
    exact this _ _ _ _

theorem goodH_eq : addL (gh 15 []) (List.replicate 123 0) = goodH := by decide +kernel
theorem allH_eq : shf 2 (allP 15) = allH := by decide +kernel

/- depth-first count; products are kept as bit masks -/
/-- bit mask of the products `x * d`, `d ∈ l` -/
def row (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: l => Nat.lor (Nat.shiftLeft 1 (x*d)) (row x l)

/-- bit mask of the products of two entries of `l` -/
def pr : List ℕ → ℕ
  | [] => 0
  | x :: l => Nat.lor (pr l) (row x l)

theorem testBit_row {x i : ℕ} {l : List ℕ} (h : (row x l).testBit i = true) : ∃ d ∈ l, x * d = i := by
  induction l with
  | nil => simp [row] at h
  | cons d l ih =>
    have h' : ((1 <<< (x*d)) ||| row x l).testBit i = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h'
      exact ⟨d, by simp, by simpa using h'⟩
    · obtain ⟨e, he, h2⟩ := ih h'
      exact ⟨e, by simp [he], h2⟩

theorem testBit_pr {i : ℕ} {l : List ℕ} (hd : l.Nodup) (h : (pr l).testBit i = true) :
    ∃ b ∈ l, ∃ c ∈ l, b ≠ c ∧ b * c = i := by
  induction l with
  | nil => simp [pr] at h
  | cons x l ih =>
    have h' : (pr l ||| row x l).testBit i = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rw [List.nodup_cons] at hd
    rcases h' with h' | h'
    · obtain ⟨b, hb, c, hc, h1, h2⟩ := ih hd.2 h'
      exact ⟨b, by simp [hb], c, by simp [hc], h1, h2⟩
    · obtain ⟨e, he, h2⟩ := testBit_row h'
      exact ⟨x, by simp, e, by simp [he], fun hh => hd.1 (hh ▸ he), h2⟩

theorem hb_of_mask {x : ℕ} {l : List ℕ} (hx : 0 < x) (hd : l.Nodup)
    (h : (!Nat.beq (Nat.land (row x l) (pr l)) 0) = true) : hb x l = true := by
  have h0 : row x l &&& pr l ≠ 0 := by
    apply Nat.ne_of_beq_eq_false; simpa using h
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h0
  rw [Nat.testBit_and, Bool.and_eq_true] at hi
  obtain ⟨d, hdl, h1⟩ := testBit_row hi.1
  obtain ⟨b, hb', c, hc, h2, h3⟩ := testBit_pr hd hi.2
  unfold hb
  rw [List.any_eq_true]
  refine ⟨b, hb', ?_⟩
  rw [List.any_eq_true]
  refine ⟨c, hc, ?_⟩
  have e : b * c = x * d := by rw [h3, h1]
  have e1 : (b * c) % x = 0 := by rw [e]; exact Nat.mul_mod_right x d
  have e2 : b * c / x = d := by rw [e]; exact Nat.mul_div_cancel_left d hx
  rw [e1, e2]
  have e3 : Nat.beq b c = false := by
    cases hh : Nat.beq b c with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hh) h2
  rw [e3]
  simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, List.any_eq_true]
  exact ⟨rfl, d, hdl, Nat.beq_refl d⟩

def dfs : ℕ → ℕ → List ℕ → ℕ → Bool → ℕ
  | 0, rem, cur, _, _ => bif Nat.beq rem 0 && Nat.ble 4 cur.length then 1 else 0
  | k+1, rem, cur, M, bad =>
    bif Nat.beq rem 0 then (bif Nat.ble 4 cur.length then 1 else 0)
    else bif Nat.blt ((k+1)*(k+2)) (2*rem) then 0
    else dfs k rem cur M bad + bif Nat.ble (k+1) rem then
        (bif bad || !Nat.beq (Nat.land (row (k+1) cur) M) 0 then
          (bif Nat.ble 4 cur.length || !(Nat.beq rem (k+1)) then 0
            else dfs k (rem-(k+1)) ((k+1) :: cur) (Nat.lor M (row (k+1) cur)) true)
        else dfs k (rem-(k+1)) ((k+1) :: cur) (Nat.lor M (row (k+1) cur)) false)
      else 0

def Q (T : Finset ℕ) : Prop := 4 ≤ T.card ∧ (T.card = 4 ∨ ¬ HasBad T)

theorem sum_Icc_le (k : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 k) : 2 * ∑ x ∈ A, x ≤ k*(k+1) := by
  have h1 : ∑ x ∈ A, x ≤ ∑ x ∈ range (k+1), x :=
    sum_le_sum_of_subset (fun x hx => by have := mem_Icc.1 (hA hx); rw [mem_range]; omega)
  have h2 := Finset.sum_range_id_mul_two (k+1)
  simp only [Nat.add_sub_cancel] at h2
  nlinarith

open Classical in
theorem dfs_leaf (cur : List ℕ) (hd : cur.Nodup) (k : ℕ) :
    (((Icc 1 k).powerset).filter (fun A => ∑ x ∈ A, x = 0 ∧ Q (A ∪ cur.toFinset))).card
      ≤ bif Nat.ble 4 cur.length then 1 else 0 := by
  have hsub : (((Icc 1 k).powerset).filter (fun A => ∑ x ∈ A, x = 0 ∧ Q (A ∪ cur.toFinset)))
      ⊆ {∅} := by
    intro A hA
    rw [mem_filter, mem_powerset] at hA
    rw [mem_singleton]
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have := (Finset.sum_eq_zero_iff.1 hA.2.1) x hx
    have := mem_Icc.1 (hA.1 hx)
    omega
  by_cases h4 : 4 ≤ cur.length
  · rw [Nat.ble_eq_true_of_le h4]
    exact le_trans (card_le_card hsub) (by simp)
  · have : Nat.ble 4 cur.length = false := by
      by_contra hh; exact h4 (Nat.le_of_ble_eq_true (by simpa using hh))
    rw [this, Bool.cond_false, Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro A hA
    have hA' := mem_singleton.1 (hsub hA)
    subst hA'
    have := (mem_filter.1 hA).2.2.1
    rw [empty_union, List.toFinset_card_of_nodup hd] at this
    exact h4 this

open Classical in
theorem dfs_spec (k rem : ℕ) (cur : List ℕ) (bad : Bool) (hl : ∀ y ∈ cur, k < y) (hd : cur.Nodup)
    (hbad : bad = true → HasBad cur.toFinset) :
    (((Icc 1 k).powerset).filter (fun A => ∑ x ∈ A, x = rem ∧ Q (A ∪ cur.toFinset))).card
      ≤ dfs k rem cur (pr cur) bad := by
  induction k generalizing rem cur bad with
  | zero =>
    rw [dfs]
    cases h0 : Nat.beq rem 0 with
    | true =>
      have := Nat.eq_of_beq_eq_true h0
      subst this
      simpa using dfs_leaf cur hd 0
    | false =>
      have h0' : rem ≠ 0 := Nat.ne_of_beq_eq_false h0
      simp only [Bool.false_and, Bool.cond_false, Nat.le_zero, card_eq_zero]
      rw [eq_empty_iff_forall_notMem]
      intro A hA
      rw [mem_filter, mem_powerset] at hA
      have : A = ∅ := by simpa using hA.1
      subst this
      exact h0' (by simpa using hA.2.1.symm)
  | succ k ih =>
    rw [dfs]
    cases h0 : Nat.beq rem 0 with
    | true =>
      have := Nat.eq_of_beq_eq_true h0
      subst this
      simpa using dfs_leaf cur hd (k+1)
    | false =>
      simp only [Bool.cond_false]
      cases hlt : Nat.blt ((k+1)*(k+2)) (2*rem) with
      | true =>
        have hlt' : (k+1)*(k+2) < 2*rem := by simpa [Nat.blt_eq] using hlt
        simp only [Bool.cond_true, Nat.le_zero, card_eq_zero]
        rw [eq_empty_iff_forall_notMem]
        intro A hA
        rw [mem_filter, mem_powerset] at hA
        have := sum_Icc_le (k+1) A hA.1
        rw [hA.2.1] at this
        have e : (k+1)*(k+1+1) = (k+1)*(k+2) := rfl
        rw [e] at this
        omega
      | false =>
        simp only [Bool.cond_false]
        have hsum := powerset_Icc_succ_sum k
          (fun A => ∑ x ∈ A, x = rem ∧ Q (A ∪ cur.toFinset)) (fun _ => 1)
        rw [← card_eq_sum_ones, ← card_eq_sum_ones, ← card_eq_sum_ones] at hsum
        rw [hsum]
        have hu : ∀ A : Finset ℕ, insert (k+1) A ∪ cur.toFinset = A ∪ ((k+1) :: cur).toFinset := by
          intro A; ext; simp only [mem_union, mem_insert, List.toFinset_cons, List.mem_toFinset]; tauto
        have hnc : k + 1 ∉ cur := fun hh => by have := hl _ hh; omega
        have hs : ∀ A ∈ (Icc 1 k).powerset, ∑ x ∈ insert (k+1) A, x = (k+1) + ∑ x ∈ A, x := by
          intro A hA
          rw [sum_insert]
          intro hh
          have := mem_Icc.1 (mem_powerset.1 hA hh)
          omega
        refine Nat.add_le_add (ih rem cur bad (fun y hy => by have := hl y hy; omega) hd hbad) ?_
        have hsubs : ((Icc 1 k).powerset).filter
              (fun A => ∑ x ∈ insert (k+1) A, x = rem ∧ Q (insert (k+1) A ∪ cur.toFinset)) ⊆
            ((Icc 1 k).powerset).filter
              (fun A => ∑ x ∈ A, x = rem - (k+1) ∧ Q (A ∪ ((k+1) :: cur).toFinset)) := by
          intro A hA
          rw [mem_filter] at hA ⊢
          rw [hs A hA.1, hu] at hA
          exact ⟨hA.1, by omega, hA.2.2⟩
        cases hle : Nat.ble (k+1) rem with
        | false =>
          have hle' : ¬ (k+1 ≤ rem) := fun hh => by
            rw [Nat.ble_eq_true_of_le hh] at hle; exact absurd hle (by simp)
          simp only [Bool.cond_false, Nat.le_zero, card_eq_zero]
          rw [eq_empty_iff_forall_notMem]
          intro A hA
          rw [mem_filter] at hA
          rw [hs A hA.1] at hA
          omega
        | true =>
          have hle' : k + 1 ≤ rem := Nat.le_of_ble_eq_true hle
          simp only [Bool.cond_true]
          have hl' : ∀ y ∈ (k+1) :: cur, k < y := by
            intro y hy
            rcases List.mem_cons.1 hy with rfl | hy
            · omega
            · have := hl y hy; omega
          have hd' : ((k+1) :: cur).Nodup := List.nodup_cons.2 ⟨hnc, hd⟩
          have main : ∀ b : Bool, (b = true → HasBad ((k+1) :: cur).toFinset) →
              (((Icc 1 k).powerset).filter
              (fun A => ∑ x ∈ insert (k+1) A, x = rem ∧ Q (insert (k+1) A ∪ cur.toFinset))).card ≤
              dfs k (rem-(k+1)) ((k+1) :: cur) (Nat.lor (pr cur) (row (k+1) cur)) b := by
            intro b hb'
            refine le_trans (card_le_card hsubs) (ih _ _ b hl' hd' hb')
          cases hc : (bad || !Nat.beq (Nat.land (row (k+1) cur) (pr cur)) 0) with
          | false => simpa using main false (by simp)
          | true =>
            have hB : HasBad ((k+1) :: cur).toFinset := by
              rw [Bool.or_eq_true] at hc
              rcases hc with hc | hc
              · exact (hbad hc).mono (by intro z; simp; tauto)
              · have := hb_sound hnc (fun y hy => by have := hl y hy; omega) (hb_of_mask (by omega) hd hc)
                simpa using this
            simp only [Bool.cond_true]
            cases hx : (Nat.ble 4 cur.length || !(Nat.beq rem (k+1))) with
            | false => simpa using main true (fun _ => hB)
            | true =>
              simp only [Bool.cond_true, Nat.le_zero, card_eq_zero]
              rw [eq_empty_iff_forall_notMem]
              intro A hA
              have hA2 := hA
              rw [mem_filter] at hA
              rw [hs A hA.1, hu] at hA
              have hB2 : HasBad (A ∪ ((k+1) :: cur).toFinset) := hB.mono subset_union_right
              have hQ := hA.2.2
              have hc4 : (A ∪ ((k+1) :: cur).toFinset).card = 4 := by
                rcases hQ.2 with h | h
                · exact h
                · exact absurd hB2 h
              have hB4 : 4 ≤ ((k+1) :: cur).toFinset.card := by
                obtain ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4, h5, h6, _⟩ := hB
                have : ({a, b, c, d} : Finset ℕ).card = 4 := by
                  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
                    simp_all
                rw [← this]
                refine card_le_card ?_
                intro z hz
                simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl <;> assumption
              have hle4 : ((k+1) :: cur).toFinset.card ≤ 4 := by
                rw [← hc4]; exact card_le_card subset_union_right
              have hEq : A ∪ ((k+1) :: cur).toFinset = ((k+1) :: cur).toFinset :=
                (eq_of_subset_of_card_le subset_union_right (by omega)).symm
              have hA0 : A = ∅ := by
                rw [eq_empty_iff_forall_notMem]
                intro z hz
                have h1 : z ∈ ((k+1) :: cur).toFinset := by rw [← hEq]; exact mem_union_left _ hz
                have h2 := hl' z (List.mem_toFinset.1 h1)
                have h3 := mem_Icc.1 (mem_powerset.1 hA.1 hz)
                omega
              rw [Bool.or_eq_true] at hx
              rcases hx with hx | hx
              · have := Nat.le_of_ble_eq_true hx
                rw [List.toFinset_card_of_nodup hd', List.length_cons] at hle4
                omega
              · have hx' : rem ≠ k + 1 := by
                  apply Nat.ne_of_beq_eq_false; simpa using hx
                have := hA.2.1
                rw [hA0] at this
                simp at this
                omega


/- partitions -/
def P (j : ℕ) (s : Multiset ℕ) : Multiset ℕ := (s.powersetCard j).map Multiset.prod

theorem P_cons (j : ℕ) (a : ℕ) (s : Multiset ℕ) :
    P (j+1) (a ::ₘ s) = P (j+1) s + (P j s).map (a * ·) := by
  simp only [P, Multiset.powersetCard_cons, Multiset.map_add, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  simp

theorem P_zero (s : Multiset ℕ) : P 0 s = {1} := by simp [P]
theorem P_succ_zero (j : ℕ) : P (j+1) 0 = 0 := by simp [P, Multiset.powersetCard_zero_right]
theorem P_one (s : Multiset ℕ) : P 1 s = s := by
  simp [P, Multiset.powersetCard_one, Multiset.map_map]

theorem P_mono (j : ℕ) {s t : Multiset ℕ} (h : s ≤ t) : P j s ≤ P j t :=
  Multiset.map_le_map (Multiset.powersetCard_mono j h)

theorem P_pos (j : ℕ) {s : Multiset ℕ} (h : ∀ x ∈ s, 0 < x) : ∀ y ∈ P j s, 0 < y := by
  intro y hy
  simp only [P, Multiset.mem_map, Multiset.mem_powersetCard] at hy
  obtain ⟨u, ⟨hu, _⟩, rfl⟩ := hy
  exact Nat.pos_of_ne_zero (Multiset.prod_ne_zero (fun h0 => by
    have := h 0 (Multiset.mem_of_le hu h0); omega))

theorem P3_extra (b : ℕ) (Q t : Multiset ℕ) (hQ : ∀ x ∈ Q, 0 < x) (ht : ∀ x ∈ t, 0 < x ∧ b ≤ x) :
    ∃ E, P 3 (t + Q) = P 3 Q + E ∧ ∀ e ∈ E, b ≤ e := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons c t ih =>
    obtain ⟨E, h1, h2⟩ := ih (fun x hx => ht x (Multiset.mem_cons_of_mem hx))
    refine ⟨E + (P 2 (t+Q)).map (c * ·), ?_, ?_⟩
    · rw [Multiset.cons_add, P_cons, h1, add_assoc]
    · intro e he
      rw [Multiset.mem_add] at he
      rcases he with he | he
      · exact h2 e he
      · rw [Multiset.mem_map] at he
        obtain ⟨y, hy, rfl⟩ := he
        have h3 : 0 < y := P_pos 2 (fun x hx => by
          rcases Multiset.mem_add.1 hx with hx | hx
          · exact (ht x (Multiset.mem_cons_of_mem hx)).1
          · exact hQ x hx) y hy
        have h4 := (ht c (Multiset.mem_cons_self _ _)).2
        nlinarith

theorem one_mem_P2 (R : Multiset ℕ) (t : Multiset ℕ) : 1 ∈ P 2 (t + 1 ::ₘ 1 ::ₘ R) := by
  have h : ({1, 1} : Multiset ℕ) ≤ t + 1 ::ₘ 1 ::ₘ R := by
    refine le_trans ?_ (Multiset.le_add_left _ _)
    exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))
  refine Multiset.mem_of_le (P_mono 2 h) ?_
  simp only [P, Multiset.mem_map, Multiset.mem_powersetCard]
  exact ⟨{1,1}, ⟨le_rfl, rfl⟩, rfl⟩

theorem exists_min {s : Multiset ℕ} (h : s ≠ 0) : ∃ a s', s = a ::ₘ s' ∧ ∀ x ∈ s, a ≤ x := by
  have hne : s.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]; exact h
  have hm := Finset.min'_mem _ hne
  obtain ⟨s', hs'⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.1 hm)
  exact ⟨_, s', hs', fun x hx => Finset.min'_le _ _ (Multiset.mem_toFinset.2 hx)⟩

theorem P3_count {a b : ℕ} (hab : a < b) (R s' t : Multiset ℕ) (hR : ∀ x ∈ R, 0 < x)
    (hs : ∀ x ∈ s', 0 < x) (ht : ∀ x ∈ t, 0 < x ∧ b ≤ x) :
    P 3 (a ::ₘ s' + 1 ::ₘ 1 ::ₘ R) ≠ P 3 (t + 1 ::ₘ 1 ::ₘ R) := by
  intro h
  have hQ : ∀ x ∈ 1 ::ₘ 1 ::ₘ R, 0 < x := by
    intro x hx
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · exact hR x hx
  obtain ⟨E, h1, h2⟩ := P3_extra b _ t hQ ht
  obtain ⟨E', h3, _⟩ := P3_extra 1 _ s' hQ (fun x hx => ⟨hs x hx, hs x hx⟩)
  rw [Multiset.cons_add, P_cons, h3, h1, add_assoc] at h
  have h4 := add_left_cancel h
  have h5 : a ∈ E := by
    rw [← h4, Multiset.mem_add]
    right
    rw [Multiset.mem_map]
    exact ⟨1, one_mem_P2 R s', by simp⟩
  have := h2 a h5
  omega

theorem P3_ne {b : ℕ} (R t' : Multiset ℕ) (hR : ∀ x ∈ R, 0 < x) (ht : ∀ x ∈ t', 0 < x) :
    P 3 (b ::ₘ t' + 1 ::ₘ 1 ::ₘ R) ≠ P 3 (0 + 1 ::ₘ 1 ::ₘ R) :=
  P3_count (b := b+1) (by omega) R t' 0 hR ht (by simp)

theorem P3_inj (N : ℕ) : ∀ s t R : Multiset ℕ, s.card ≤ N → (∀ x ∈ s, 0 < x) → (∀ x ∈ t, 0 < x) →
    (∀ x ∈ R, 0 < x) → P 3 (s + 1 ::ₘ 1 ::ₘ R) = P 3 (t + 1 ::ₘ 1 ::ₘ R) → s = t := by
  induction N with
  | zero =>
    intro s t R hN hs ht hR h
    have : s = 0 := by rw [← Multiset.card_eq_zero]; omega
    subst this
    by_contra hne
    obtain ⟨b, t', rfl, _⟩ := exists_min (Ne.symm hne)
    exact P3_ne R t' hR (fun x hx => ht x (Multiset.mem_cons_of_mem hx)) h.symm
  | succ N ih =>
    intro s t R hN hs ht hR h
    by_cases hs0 : s = 0
    · exact ih s t R (by rw [hs0]; simp) hs ht hR h
    obtain ⟨a, s', rfl, ha⟩ := exists_min hs0
    have hs' : ∀ x ∈ s', 0 < x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    by_cases ht0 : t = 0
    · subst ht0
      exact absurd h (P3_ne R s' hR hs')
    obtain ⟨b, t', rfl, hb⟩ := exists_min ht0
    have ht' : ∀ x ∈ t', 0 < x := fun x hx => ht x (Multiset.mem_cons_of_mem hx)
    have hab : a = b := by
      rcases lt_trichotomy a b with hlt | he | hlt
      · exact absurd h (P3_count hlt R s' _ hR hs' (fun x hx => ⟨ht x hx, hb x hx⟩))
      · exact he
      · exact absurd h.symm (P3_count hlt R t' _ hR ht' (fun x hx => ⟨hs x hx, ha x hx⟩))
    subst hab
    have hre : ∀ u : Multiset ℕ, a ::ₘ u + 1 ::ₘ 1 ::ₘ R = u + 1 ::ₘ 1 ::ₘ (a ::ₘ R) := by
      intro u
      rw [Multiset.cons_add, ← Multiset.add_cons, Multiset.cons_swap a 1, Multiset.cons_swap a 1]
    rw [hre, hre] at h
    have := ih s' t' (a ::ₘ R) (by rw [Multiset.card_cons] at hN; omega) hs' ht'
      (by
        intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact hs _ (Multiset.mem_cons_self _ _)
        · exact hR x hx) h
    rw [this]

def Oset (n : ℕ) : Set (Multiset ℕ) := {m | (∃ p : Nat.Partition n, P 3 p.parts = m) ∧ ∀ x ∈ m, Odd x}
def Dset (n : ℕ) : Set (Multiset ℕ) := {m | (∃ p : Nat.Partition n, P 3 p.parts = m) ∧ m.Nodup}

theorem Oset_finite (n : ℕ) : (Oset n).Finite :=
  (Set.finite_range (fun p : Nat.Partition n => P 3 p.parts)).subset (fun _ hm => hm.1)

theorem mem_Oset {n : ℕ} (s : Multiset ℕ) (h : ∀ x ∈ s, Odd x) (hs : s.sum = n) :
    P 3 s ∈ Oset n := by
  refine ⟨⟨⟨s, fun {i} hi => (h i hi).pos, hs⟩, rfl⟩, ?_⟩
  intro x hx
  simp only [P, Multiset.mem_map, Multiset.mem_powersetCard] at hx
  obtain ⟨u, ⟨hu, hcu⟩, rfl⟩ := hx
  have : ∀ x ∈ u, Odd x := fun x hx => h x (Multiset.mem_of_le hu hx)
  clear hu hcu
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a u ih =>
    rw [Multiset.prod_cons]
    exact (this a (Multiset.mem_cons_self _ _)).mul (ih (fun x hx => this x (Multiset.mem_cons_of_mem hx)))

theorem empty_mem_Oset {n : ℕ} (hn : 0 < n) : (0 : Multiset ℕ) ∈ Oset n := by
  refine ⟨⟨⟨{n}, by simp [hn], by simp⟩, ?_⟩, by simp⟩
  simp [P, Multiset.powersetCard_eq_empty]

theorem F_le_odds (m : ℕ) : F 0 m ≤ (Nat.Partition.odds m).card := by
  rw [Nat.Partition.card_odds_eq_card_distincts]
  unfold F
  refine card_le_card_of_surjOn (fun p => p.parts.toFinset) ?_
  intro S hS
  rw [mem_coe, mem_RS] at hS
  refine ⟨⟨S.val, fun {i} hi => hS.1 i hi, by simpa using hS.2⟩, ?_, ?_⟩
  · simp [Nat.Partition.distincts, S.nodup]
  · ext; simp

theorem O_lower (n : ℕ) (hn : 3 ≤ n) : 1 + F 0 (n-2) ≤ (Oset n).ncard := by
  have h1 := F_le_odds (n-2)
  let f : Nat.Partition (n-2) → Multiset ℕ := fun p => P 3 (p.parts + 1 ::ₘ 1 ::ₘ 0)
  have hinj : Set.InjOn f (Nat.Partition.odds (n-2)) := by
    intro p _ q _ h
    have := P3_inj _ p.parts q.parts 0 le_rfl (fun x hx => p.parts_pos hx) (fun x hx => q.parts_pos hx)
      (by simp) h
    exact Nat.Partition.ext this
  have hsub : (insert 0 ((Nat.Partition.odds (n-2)).image f) : Finset (Multiset ℕ)) ≤ (Oset_finite n).toFinset := by
    intro m hm
    rw [Set.Finite.mem_toFinset]
    rw [mem_insert, mem_image] at hm
    rcases hm with rfl | ⟨p, hp, rfl⟩
    · exact empty_mem_Oset (by omega)
    · refine mem_Oset _ ?_ ?_
      · intro x hx
        simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with hx | rfl | rfl
        · have := (mem_filter.1 hp).2 x hx
          exact Nat.not_even_iff_odd.1 this
        · exact odd_one
        · exact odd_one
      · simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_zero, p.parts_sum]; omega
  have hn0 : (0 : Multiset ℕ) ∉ (Nat.Partition.odds (n-2)).image f := by
    rw [mem_image]
    rintro ⟨p, _, hp⟩
    by_cases hp0 : p.parts = 0
    · have := p.parts_sum
      rw [hp0] at this; simp at this; omega
    · obtain ⟨a, s', hs, _⟩ := exists_min hp0
      have hh : (a * 1) ∈ f p := by
        simp only [f, hs, Multiset.cons_add, P_cons 2 a, Multiset.mem_add, Multiset.mem_map]
        exact Or.inr ⟨1, one_mem_P2 0 s', rfl⟩
      rw [hp] at hh; simp at hh
  have := card_le_card hsub
  rw [card_insert_of_notMem hn0, card_image_of_injOn hinj] at this
  rw [Set.ncard_eq_toFinset_card _ (Oset_finite n)]
  omega

/- upper bound for `Dset` -/
theorem P3_four (a b c d : ℕ) :
    P 3 (a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0) = {b*(c*d), a*(c*d), a*(b*d), a*(b*c)} := by
  simp only [P_cons, P_succ_zero, P_zero, zero_add, Multiset.map_zero, Multiset.map_add,
    Multiset.map_singleton, mul_one, add_zero]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]

theorem not_nodup_of_two {s u : Multiset ℕ} {x : ℕ} (h : x ::ₘ x ::ₘ 0 ≤ P 3 u) (hu : u ≤ s) :
    ¬ (P 3 s).Nodup := by
  intro hn
  have := Multiset.nodup_of_le (le_trans h (P_mono 3 hu)) hn
  simp at this

theorem parts_nodup {s : Multiset ℕ} (h4 : 4 ≤ s.card) (hn : (P 3 s).Nodup) : s.Nodup := by
  by_contra hs
  rw [Multiset.nodup_iff_le] at hs
  push Not at hs
  obtain ⟨a, ha⟩ := hs
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.1 ha
  have hc : 2 ≤ r.card := by
    have := congrArg Multiset.card hr
    simp at this; omega
  obtain ⟨c, r1, h1, _⟩ := exists_min (s := r) (by rintro rfl; simp at hc)
  obtain ⟨d, r2, h2, _⟩ := exists_min (s := r1) (by rintro rfl; rw [h1] at hc; simp at hc)
  refine not_nodup_of_two (x := a*(c*d)) (u := a ::ₘ a ::ₘ c ::ₘ d ::ₘ 0) ?_ ?_ hn
  · rw [P3_four]
    exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))
  · rw [hr, h1, h2]
    rw [Multiset.le_iff_exists_add]
    refine ⟨r2, ?_⟩
    simp only [← Multiset.singleton_add, add_zero]
    abel_nf

theorem parts_good {S : Finset ℕ} (h5 : 5 ≤ S.card) (hn : (P 3 S.val).Nodup) : ¬ HasBad S := by
  rintro ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, hm⟩
  have hx : ∃ x ∈ S, x ∉ ({a, b, c, d} : Finset ℕ) := by
    by_contra hh
    push Not at hh
    have h1 := card_le_card (show S ⊆ {a,b,c,d} from fun z hz => hh z hz)
    have h2 : ({a, b, c, d} : Finset ℕ).card ≤ 4 := card_le_four
    omega
  obtain ⟨x, hxS, hx⟩ := hx
  simp only [mem_insert, mem_singleton, not_or] at hx
  refine not_nodup_of_two (x := a*(d*x)) (u := a ::ₘ d ::ₘ b ::ₘ c ::ₘ x ::ₘ 0) ?_ ?_ hn
  · have e : b*(c*x) = a*(d*x) := by rw [← mul_assoc, ← hm, mul_assoc]
    simp only [P_cons, P_succ_zero, P_zero, zero_add, Multiset.map_zero, Multiset.map_add,
      Multiset.map_singleton, mul_one, add_zero]
    rw [e, Multiset.le_iff_count]
    intro z
    simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton, Multiset.count_zero]
    omega
  · rw [Multiset.le_iff_subset]
    · intro z hz
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> simpa
    · simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false,
        Multiset.nodup_zero, not_or, not_false_eq_true, and_true]
      refine ⟨⟨had, hab, hac, Ne.symm hx.1⟩, ⟨Ne.symm hbd, Ne.symm hcd, Ne.symm hx.2.2.2⟩, ⟨hbc, Ne.symm hx.2.1⟩, Ne.symm hx.2.2.1⟩

def T3a (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => T3a n i + ((n-(i+1))/2 + 1 - (i+1))
def T3 (n : ℕ) : ℕ := T3a n (n/3)

theorem T3a_eq (n i : ℕ) : T3a n i = ∑ a ∈ range i, (Icc (a+1) ((n-(a+1))/2)).card := by
  induction i with
  | zero => rfl
  | succ i ih => rw [T3a, sum_range_succ, ih, Nat.card_Icc]

def set3 (n : ℕ) : Finset (Multiset ℕ) :=
  (range (n/3)).biUnion fun a => (Icc (a+1) ((n-(a+1))/2)).image fun b => {(a+1)*(b*(n-(a+1)-b))}

theorem set3_card (n : ℕ) : (set3 n).card ≤ T3 n := by
  rw [T3, T3a_eq]
  exact le_trans card_biUnion_le (sum_le_sum fun a _ => card_image_le)

theorem mem_set3 {n : ℕ} {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) (hn : s.sum = n) (h3 : s.card = 3) :
    P 3 s ∈ set3 n := by
  obtain ⟨a, s1, rfl, ha⟩ := exists_min (s := s) (by rintro rfl; simp at h3)
  obtain ⟨b, s2, rfl, hb⟩ := exists_min (s := s1) (by rintro rfl; simp at h3)
  have h1 : s2.card = 1 := by simpa using h3
  obtain ⟨c, rfl⟩ := Multiset.card_eq_one.1 h1
  have hab : a ≤ b := ha b (by simp)
  have hbc : b ≤ c := hb c (by simp)
  have ha0 := hs a (by simp)
  simp only [Multiset.sum_cons, Multiset.sum_singleton] at hn
  rw [set3, mem_biUnion]
  refine ⟨a-1, by rw [mem_range]; omega, ?_⟩
  rw [mem_image]
  refine ⟨b, by rw [mem_Icc]; omega, ?_⟩
  have e1 : a - 1 + 1 = a := by omega
  have e2 : n - a - b = c := by omega
  rw [e1, e2]
  have : ({c} : Multiset ℕ) = c ::ₘ 0 := rfl
  rw [this]
  simp only [P_cons, P_succ_zero, P_zero, zero_add, Multiset.map_zero, Multiset.map_add,
    Multiset.map_singleton, mul_one, add_zero]

open Classical in
noncomputable def QS (n : ℕ) : Finset (Finset ℕ) :=
  ((Icc 1 n).powerset).filter (fun A => ∑ x ∈ A, x = n ∧ Q A)

theorem D_upper (n : ℕ) : (Dset n).ncard ≤ 1 + T3 n + (QS n).card := by
  classical
  have hsub : Dset n ⊆ ((insert 0 (set3 n) ∪ (QS n).image (fun S => P 3 S.val) : Finset (Multiset ℕ)) : Set _) := by
    rintro m ⟨⟨p, rfl⟩, hm⟩
    rw [mem_coe, mem_union, mem_insert]
    by_cases h3 : p.parts.card < 3
    · left; left
      simp [P, Multiset.powersetCard_eq_empty _ h3]
    by_cases h4 : p.parts.card = 3
    · left; right
      exact mem_set3 (fun x hx => p.parts_pos hx) p.parts_sum h4
    right
    have hnd := parts_nodup (by omega) hm
    rw [mem_image]
    refine ⟨⟨p.parts, hnd⟩, ?_, rfl⟩
    have hsum : ∑ x ∈ (⟨p.parts, hnd⟩ : Finset ℕ), x = n := by
      have := p.parts_sum
      simpa [Finset.sum] using this
    rw [QS, mem_filter, mem_powerset]
    refine ⟨?_, hsum, ?_, ?_⟩
    · intro x hx
      rw [mem_Icc]
      refine ⟨p.parts_pos hx, ?_⟩
      have := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hx
      rw [hsum] at this
      exact this
    · change 4 ≤ p.parts.card; omega
    · by_cases h5 : p.parts.card = 4
      · left; exact h5
      · right; exact parts_good (S := ⟨p.parts, hnd⟩) (by change 5 ≤ p.parts.card; omega) hm
  have h := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h
  have h1 := card_union_le (insert 0 (set3 n)) ((QS n).image (fun S => P 3 S.val))
  have h2 := card_insert_le (0 : Multiset ℕ) (set3 n)
  have h3 := set3_card n
  have h4 : ((QS n).image (fun S => P 3 S.val)).card ≤ (QS n).card := card_image_le
  omega

open Classical in
theorem QS_dfs (n : ℕ) : (QS n).card ≤ dfs n n [] 0 false := by
  have := dfs_spec n n [] false (by simp) (by simp) (by simp)
  refine le_trans (card_le_card ?_) this
  intro A hA
  rw [QS, mem_filter] at hA
  rw [mem_filter]
  exact ⟨hA.1, hA.2.1, by simpa using hA.2.2⟩


/- exact lower bound for small `n` through keys -/
def tr : List ℕ → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | a :: l => match tr l with
    | (x, y, z) => (x + a, y + a * x, z + a * y)

theorem tr_spec (l : List ℕ) :
    tr l = ((P 1 (l : Multiset ℕ)).sum, (P 2 (l : Multiset ℕ)).sum, (P 3 (l : Multiset ℕ)).sum) := by
  induction l with
  | nil => simp [tr, P_succ_zero 0, P_succ_zero 1, P_succ_zero 2]
  | cons a l ih =>
    rw [tr, ih, ← Multiset.cons_coe, P_cons 0, P_cons 1, P_cons 2]
    have hh : ∀ m : Multiset ℕ, (m.map (fun x => a * x)).sum = a * m.sum := fun m =>
      Multiset.induction_on m (by simp) (fun b m h => by simp [h, mul_add])
    simp only [Multiset.sum_add, hh]
    simp [P_zero]

def sq (a : ℕ) : ℕ := a * a

theorem P_map_sq (j : ℕ) (s : Multiset ℕ) : P j (s.map sq) = (P j s).map sq := by
  induction s using Multiset.induction_on generalizing j with
  | empty => cases j <;> simp [P_zero, P_succ_zero, sq]
  | cons a s ih =>
    cases j with
    | zero => simp [P_zero, sq]
    | succ j =>
      rw [Multiset.map_cons, P_cons, P_cons, ih, ih, Multiset.map_add, Multiset.map_map, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun x _ => ?_
      simp only [Function.comp, sq]; ring

def key (l : List ℕ) : ℕ := (tr l).2.2 * 1000000000000000 + (tr (l.map sq)).2.2
def kap (m : Multiset ℕ) : ℕ := m.sum * 1000000000000000 + (m.map sq).sum

theorem key_eq (l : List ℕ) : key l = kap (P 3 (l : Multiset ℕ)) := by
  rw [key, tr_spec, tr_spec, kap, ← P_map_sq]
  simp

def oL : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | f+1, k, rem => bif Nat.beq rem 0 then [[]] else
    match k with
    | 0 => []
    | k+1 => oL f k rem ++ bif Nat.ble (2*k+1) rem then
        (oL f (k+1) (rem - (2*k+1))).map (List.cons (2*k+1)) else []

theorem oL_spec (f : ℕ) : ∀ k rem, ∀ l ∈ oL f k rem, l.sum = rem ∧ ∀ x ∈ l, Odd x := by
  induction f with
  | zero => intro k rem l hl; simp [oL] at hl
  | succ f ih =>
    intro k rem l hl
    cases h0 : Nat.beq rem 0 with
    | true =>
      have h0' := Nat.eq_of_beq_eq_true h0
      have : l = [] := by
        cases k <;> rw [oL, h0] at hl <;> simpa using hl
      subst this
      simp [h0']
    | false =>
      cases k with
      | zero => rw [oL, h0] at hl; simp at hl
      | succ k =>
        rw [oL, h0] at hl
        simp only [Bool.cond_false, List.mem_append] at hl
        rcases hl with hl | hl
        · exact ih k rem l hl
        · cases hb : Nat.ble (2*k+1) rem with
          | false => rw [hb] at hl; simp at hl
          | true =>
            have hb' := Nat.le_of_ble_eq_true hb
            rw [hb] at hl
            simp only [Bool.cond_true, List.mem_map] at hl
            obtain ⟨l', hl', rfl⟩ := hl
            obtain ⟨h1, h2⟩ := ih _ _ l' hl'
            refine ⟨by rw [List.sum_cons, h1]; omega, ?_⟩
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨k, rfl⟩
            · exact h2 x hx

def mrg : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | _+1, [], q => q
  | _+1, p, [] => p
  | f+1, a :: p, b :: q => bif Nat.ble a b then a :: mrg f p (b :: q) else b :: mrg f (a :: p) q

theorem mem_mrg (f : ℕ) : ∀ p q x, x ∈ mrg f p q → x ∈ p ∨ x ∈ q := by
  induction f with
  | zero => intro p q x h; simp [mrg] at h
  | succ f ih =>
    intro p q x h
    cases p with
    | nil => right; simpa [mrg] using h
    | cons a p =>
      cases q with
      | nil => left; simpa [mrg] using h
      | cons b q =>
        rw [mrg] at h
        cases hc : Nat.ble a b <;> rw [hc] at h <;> simp only [Bool.cond_true, Bool.cond_false, List.mem_cons] at h ⊢
        · rcases h with h | h
          · tauto
          · have := ih _ _ _ h; simp only [List.mem_cons] at this; tauto
        · rcases h with h | h
          · tauto
          · have := ih _ _ _ h; simp only [List.mem_cons] at this; tauto

def ev2 : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | a :: l => match ev2 l with
    | (p, q) => (a :: q, p)

theorem mem_ev2 (l : List ℕ) (x : ℕ) : (x ∈ (ev2 l).1 ∨ x ∈ (ev2 l).2) → x ∈ l := by
  induction l with
  | nil => simp [ev2]
  | cons a l ih =>
    simp only [ev2, List.mem_cons]
    tauto

def ms (N : ℕ) : ℕ → List ℕ → List ℕ
  | 0, l => l
  | f+1, l => match ev2 l with
    | (p, q) => mrg N (ms N f p) (ms N f q)

theorem mem_ms (N f : ℕ) : ∀ l x, x ∈ ms N f l → x ∈ l := by
  induction f with
  | zero => intro l x h; exact h
  | succ f ih =>
    intro l x h
    rw [ms] at h
    refine mem_ev2 l x ?_
    rcases mem_mrg _ _ _ _ h with h | h
    · exact Or.inl (ih _ _ h)
    · exact Or.inr (ih _ _ h)

def cntS : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: l, last => bif Nat.blt last a then cntS l a + 1 else cntS l last

theorem cntS_le (l : List ℕ) (last : ℕ) : cntS l last ≤ (l.toFinset.filter (last < ·)).card := by
  induction l generalizing last with
  | nil => simp [cntS]
  | cons a l ih =>
    rw [cntS]
    cases h : Nat.blt last a with
    | false =>
      refine le_trans (ih last) (card_le_card ?_)
      intro x; simp only [mem_filter, List.toFinset_cons, mem_insert]; tauto
    | true =>
      have h' : last < a := by simpa [Nat.blt_eq] using h
      have h1 : insert a (l.toFinset.filter (a < ·)) ⊆ ((a :: l).toFinset.filter (last < ·)) := by
        intro x
        simp only [mem_filter, List.toFinset_cons, mem_insert]
        rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, h'⟩
        · exact ⟨Or.inr h1, by omega⟩
      have h2 := card_le_card h1
      rw [card_insert_of_notMem (by simp)] at h2
      have := ih a
      simp only [Bool.cond_true]
      omega

def low (n : ℕ) : ℕ := cntS (ms 4000 12 ((oL (2*n+2) ((n+1)/2) n).map key)) 0

theorem O_low (n : ℕ) (hn : 0 < n) : 1 + low n ≤ (Oset n).ncard := by
  have h1 := cntS_le (ms 4000 12 ((oL (2*n+2) ((n+1)/2) n).map key)) 0
  set A := ((ms 4000 12 ((oL (2*n+2) ((n+1)/2) n).map key)).toFinset.filter (0 < ·)) with hA
  have hsub : insert 0 A ⊆ (Oset_finite n).toFinset.image kap := by
    intro x hx
    rw [mem_image]
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨0, (Set.Finite.mem_toFinset _).2 (empty_mem_Oset hn), by simp [kap]⟩
    · rw [hA, mem_filter, List.mem_toFinset] at hx
      have h2 := mem_ms _ _ _ _ hx.1
      rw [List.mem_map] at h2
      obtain ⟨l, hl, rfl⟩ := h2
      obtain ⟨h3, h4⟩ := oL_spec _ _ _ l hl
      exact ⟨P 3 (l : Multiset ℕ), (Set.Finite.mem_toFinset _).2 (mem_Oset _ (by simpa using h4) (by simpa using h3)),
        (key_eq l).symm⟩
  have h2 := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hA])] at h2
  have h3 : ((Oset_finite n).toFinset.image kap).card ≤ (Oset_finite n).toFinset.card := card_image_le
  rw [Set.ncard_eq_toFinset_card _ (Oset_finite n)]
  unfold low
  omega

def chkA (n : ℕ) : Bool := Nat.ble (T3 n + dfs n n [] 0 false) (low n)
def chkB (n : ℕ) : Bool := Nat.ble (T3 n + dfs n n [] 0 false) (t0.getD (n-2) 0)
def allF (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => f (a+d) && allF f a d
theorem allF_spec {f : ℕ → Bool} {a d : ℕ} (h : allF f a d = true) (n : ℕ) (h1 : a ≤ n) (h2 : n < a + d) :
    f n = true := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [allF, Bool.and_eq_true] at h
    by_cases e : n = a + d
    · rw [e]; exact h.1
    · exact ih h.2 (by omega)

theorem chkA_ok : allF chkA 21 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chkB_48 : chkB 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chkB_49 : chkB 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chkB_50 : chkB 50 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chkB_51 : chkB 51 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chkB_52 : chkB 52 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chkB_53 : chkB 53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chkB_54 : chkB 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chkB_55 : chkB 55 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chkB_56 : chkB 56 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chkB_57 : chkB 57 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chkB_58 : chkB 58 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chkB_59 : chkB 59 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chkB_60 : chkB 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chkB_61 : chkB 61 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chkB_62 : chkB 62 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem chkB_63 : chkB 63 = true := by decide +kernel
theorem chkB_ok (n : ℕ) (h1 : 48 ≤ n) (h2 : n < 64) : chkB n = true := by
  interval_cases n
  · exact chkB_48
  · exact chkB_49
  · exact chkB_50
  · exact chkB_51
  · exact chkB_52
  · exact chkB_53
  · exact chkB_54
  · exact chkB_55
  · exact chkB_56
  · exact chkB_57
  · exact chkB_58
  · exact chkB_59
  · exact chkB_60
  · exact chkB_61
  · exact chkB_62
  · exact chkB_63

/- the good-subset bound -/
def hF (n s : ℕ) : ℕ := bif Nat.ble s n then F 15 (n-s) else 0

theorem four_small {S : Finset ℕ} (h4 : S.card = 4) (h : HasBad (S ∩ Icc 1 15)) : ∑ x ∈ S, x ≤ 60 := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4', h5, h6, _⟩ := h
  have hc4 : ({a, b, c, d} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp_all
  have hsub : ({a, b, c, d} : Finset ℕ) ⊆ S ∩ Icc 1 15 := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have h5 := card_le_card hsub
  have h6 : S ∩ Icc 1 15 = S := eq_of_subset_of_card_le inter_subset_left (by omega)
  have : ∀ x ∈ S, x ≤ 15 := fun x hx => by
    rw [← h6] at hx; exact (mem_Icc.1 (mem_inter.1 hx).2).2
  have := Finset.sum_le_card_nsmul S (fun x => x) 15 this
  rw [h4] at this
  simpa using this

open Classical in
theorem QS_good (n : ℕ) (hn : 61 ≤ n) : (QS n).card ≤ evN (hF n) goodH 0 := by
  have hg : evN (hF n) goodH 0 = evN (hF n) (gh 15 []) 0 := by
    rw [← goodH_eq, evN_add]
    have : ∀ N i, evN (hF n) (List.replicate N 0) i = 0 := by
      intro N
      induction N with
      | zero => intro i; rfl
      | succ N ih => intro i; rw [List.replicate_succ, evN, ih]; simp
    rw [this, add_zero]
  rw [hg]
  refine le_trans ?_ (gh_spec 15 [] (by simp) (hF n))
  have hmaps : ∀ S ∈ QS n, S ∩ Icc 1 15 ∈
      ((Icc 1 15 : Finset ℕ).powerset.filter (fun A => ¬ HasBad (A ∪ ([] : List ℕ).toFinset))) := by
    intro S hS
    rw [QS, mem_filter] at hS
    rw [mem_filter, mem_powerset]
    refine ⟨inter_subset_right, ?_⟩
    simp only [List.toFinset_nil, union_empty]
    intro hB
    rcases hS.2.2.2 with h | h
    · have := four_small h hB
      omega
    · exact h (hB.mono inter_subset_left)
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_le_sum fun A hA => ?_
  have hA15 : A ⊆ Icc 1 15 := mem_powerset.1 (mem_filter.1 hA).1
  unfold hF
  cases hle : Nat.ble (∑ x ∈ A, x) n with
  | false =>
    rw [Bool.cond_false, Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro S hS
    rw [mem_filter, QS, mem_filter] at hS
    have h1 : ∑ x ∈ A, x ≤ ∑ x ∈ S, x := by
      rw [← hS.2]; exact sum_le_sum_of_subset inter_subset_left
    rw [hS.1.2.1] at h1
    rw [Nat.ble_eq_true_of_le h1] at hle
    exact absurd hle (by simp)
  | true =>
    rw [Bool.cond_true]
    unfold F
    refine card_le_card_of_injOn (fun S => S \ Icc 1 15) ?_ ?_
    · intro S hS
      rw [mem_coe, mem_filter, QS, mem_filter, mem_powerset] at hS
      rw [mem_coe, mem_RS]
      constructor
      · intro x hx
        rw [mem_sdiff, mem_Icc] at hx
        have := mem_Icc.1 (hS.1.1 hx.1)
        omega
      · have h1 := sum_sdiff (f := fun x => x) (inter_subset_left : S ∩ Icc 1 15 ⊆ S)
        rw [sdiff_inter_self_left, hS.2, hS.1.2.1] at h1
        change ∑ x ∈ S \ Icc 1 15, x = _
        omega
    · intro S hS T hT h
      rw [mem_coe, mem_filter] at hS hT
      simp only at h
      rw [← sdiff_union_inter S (Icc 1 15), ← sdiff_union_inter T (Icc 1 15), h, hS.2, hT.2]

def hT (n s : ℕ) : ℕ := bif Nat.ble s n then t15.getD (n-s) 0 else 0
def chkC (n : ℕ) : Bool := Nat.ble (evN (hT n) goodH 0 + T3 n) (t0.getD (n-2) 0)
theorem chkC_ok : allF chkC 64 116 = true := by decide +kernel

theorem evN_cast (g : ℕ → ℕ) (p q : List ℕ) (i : ℕ) (h : p.length = q.length) :
    ev (fun s => (g s : ℤ)) (List.zipWith (fun a b : ℕ => (a:ℤ) - b) p q) i
      = (evN g p i : ℤ) - evN g q i := by
  induction p generalizing q i with
  | nil => cases q with
    | nil => rfl
    | cons b q => simp at h
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.zipWith_cons_cons, ev, evN]
      rw [ih q (i+1) (by simpa using h)]
      push_cast; ring

theorem T3_le (n : ℕ) : 6 * T3 n ≤ n * n := by
  have : ∀ i, 2 * T3a n i ≤ i * n := by
    intro i
    induction i with
    | zero => simp [T3a]
    | succ i ih =>
      rw [T3a, add_mul]
      have : 2 * ((n-(i+1))/2 + 1 - (i+1)) ≤ n := by omega
      omega
  have h1 := this (n/3)
  have h2 : n/3 * 3 ≤ n := Nat.div_mul_le_self n 3
  unfold T3
  nlinarith

theorem allP_len : ∀ j ≤ 15, (allP j).length + j ≤ 136 := by decide +kernel
theorem allH_len : allH.length = goodH.length := by decide +kernel
theorem goodH_len : goodH.length = 123 := by decide +kernel

theorem big_case (n : ℕ) (hn : 180 ≤ n) : evN (hF n) goodH 0 + T3 n ≤ F 0 (n-2) := by
  have h1 := main_growth n (by omega)
  have h2 := evN_cast (fun i => F 15 (n-i)) allH goodH 0 allH_len
  have h3 : evN (fun i => F 15 (n-i)) allH 0 = F 0 (n-2) := by
    rw [← allH_eq, evN_shf, evN_comp, allP_spec 15 (n-2) 136 allP_len (by omega)]
    refine evN_congr _ _ fun s _ => ?_
    have : n - (s+2) = n - 2 - s := by omega
    simp only [this]
  have h4 : evN (hF n) goodH 0 = evN (fun i => F 15 (n-i)) goodH 0 := by
    refine evN_congr _ _ fun s hs => ?_
    rw [goodH_len] at hs
    unfold hF
    rw [Nat.ble_eq_true_of_le (by omega)]; rfl
  rw [h3] at h2
  rw [h4]
  have h5 : ev (fun i => (F 15 (n-i) : ℤ)) W 0 = (F 0 (n-2) : ℤ) - evN (fun i => F 15 (n-i)) goodH 0 := h2
  rw [h5] at h1
  have h6 := F15_lower ((n-168)/5) (n-122) (by omega)
  have h7 := T3_le n
  have h8 : n ≤ 5 * ((n-168)/5) + 172 := by omega
  have h9 : 2 ≤ (n-168)/5 := by omega
  generalize (n-168)/5 = u at *
  have h10 : T3 n ≤ 9180 * (u*u) := by
    have : n * n ≤ (5*u+172) * (5*u+172) := Nat.mul_le_mul h8 h8
    nlinarith
  have h11 : (T3 n : ℤ) ≤ 9180 * F 15 (n-122) := by
    have : T3 n ≤ 9180 * F 15 (n-122) := le_trans h10 (Nat.mul_le_mul_left _ h6)
    exact_mod_cast this
  have h12 : ((evN (fun i => F 15 (n-i)) goodH 0 + T3 n : ℕ) : ℤ) ≤ (F 0 (n-2) : ℤ) := by
    push_cast; linarith
  exact_mod_cast h12

theorem final (n : ℕ) (hn : 21 ≤ n) : (Dset n).ncard ≤ (Oset n).ncard := by
  have hD := D_upper n
  by_cases h1 : n < 48
  · have h := Nat.le_of_ble_eq_true (allF_spec chkA_ok n hn (by omega))
    have a := O_low n (by omega)
    have b := QS_dfs n
    omega
  have a := O_lower n (by omega)
  by_cases h2 : n < 64
  · have h := Nat.le_of_ble_eq_true (chkB_ok n (by omega) h2)
    rw [t0_spec _ (by omega)] at h
    have b := QS_dfs n
    omega
  have b := QS_good n (by omega)
  by_cases h3 : n < 180
  · have h := Nat.le_of_ble_eq_true (allF_spec chkC_ok n (by omega) (by omega))
    rw [t0_spec _ (by omega)] at h
    have e : evN (hF n) goodH 0 = evN (hT n) goodH 0 := by
      refine evN_congr _ _ fun s _ => ?_
      unfold hF hT
      rw [t15_spec _ (by omega)]
    omega
  · have := big_case n (by omega)
    omega

end PartitionsE3

namespace Arxiv2408_13346

/-- $\mathrm{pre}_j(\lambda)$: the multiset of products of $j$ parts of $\lambda$ chosen at
distinct positions, that is, the monomials of $e_j$ evaluated at the parts of $\lambda$. -/
def pre (j : ℕ) {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  (p.parts.powersetCard j).map Multiset.prod

/-- $o_j(n)$: the number of elements of $\mathrm{pre}_j(\mathcal P(n))$ with only odd parts. -/
noncomputable def oddCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ ∀ x ∈ m, Odd x}.ncard

/-- $d_j(n)$: the number of elements of $\mathrm{pre}_j(\mathcal P(n))$ with distinct parts. -/
noncomputable def distinctCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ m.Nodup}.ncard

/-- **Conjecture 1 (ii)** of Ballantine, Beck and Merca: $o_3(n) \ge d_3(n)$ for every $n \ge 21$. -/
theorem oddCount_three_ge_distinctCount_three (n : ℕ) (hn : 21 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  exact PartitionsE3.final n hn

end Arxiv2408_13346
