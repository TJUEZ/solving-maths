/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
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

Attribution and changes (Apache License 2.0, section 4):
* The definitions `Set.HasFiniteTransversal`, `Hypergraph.subfamilyTransversalBound` and the
  statement are copied from google-deepmind/formal-conjectures, commit
  9e65053d426dfe6967822a57e05a82ccb234c328 (Copyright The Formal Conjectures Authors).
* The lemmas `six_small`, `six_lower` and `six_cover` are copied, with `private lemma` changed to
  `theorem` and one line rewrapped, from Left to Solve (https://lefttosolve.com), repository
  lefttosolve2/open-math-agents, file `proofs/Erdos644.erdos_644.parts.ii.R1.H1.R2.H3.lean`,
  commit 34a5a2858e1cd84c9f91fce6a0b99f997261deb9 (proof contributed by xor2k; Copyright 2026
  Guillaume Baud and the Left to Solve contributors).
* Everything from `section OddCase` to the end is new (TJUEZ/solving-maths, 2026-12-30).
-/
module

public import Mathlib

/-!
# Proof of $f(k, 6) = k$ (Erdős Problem 644)

The definitions and the statement are identical to `Erdos644Challenge.lean`, which explains them.

`Hypergraph.subfamilyTransversalBound k 6 2` is the least `b` such that every `k`-uniform family
whose subfamilies of at most six members have transversals of at most two points has a
transversal of at most `b` points. Erdős, Fon-Der-Flaass, Kostochka and Tuza (1992) proved that
it equals `k` for `k ≥ 2`. We could not obtain their paper. The proof below of the case of odd
`k` was found without it.

* Lower bound (`six_lower`): the family of all `k`-subsets of a `(2k - 1)`-set has property
  `(6, 2)` (`six_small`) and needs `k` points. Taken from open-math-agents.
* Upper bound for even `k = 2m` (`six_cover`): take two disjoint edges `A`, `B` and split each
  into two halves of at most `m` points. If no `2m` points meet every edge, then for each of the
  four unions of a half of `A` and a half of `B` some edge misses it. Those four edges, `A` and
  `B` have no transversal of two points. Taken from open-math-agents.
* Upper bound for odd `k = 2n + 1`, `n ≥ 1` (section `OddCase`, new). Suppose no `k` points
  meet every edge (`Ctx`). Then every set of at most `k` points misses some edge.
  1. `pair_of_six`: a two-point transversal of at most six edges, two of which are disjoint
     edges `P` and `Q`, consists of a point of `P` and a point of `Q`.
  2. `frame`: for disjoint edges `P`, `Q`, every edge `G` has at least `n + 1` points in `P` or
     at least `n + 1` points in `Q`. Otherwise choose halves `P₁ ⊆ P` and `Q₁ ⊆ Q` of `n`
     points containing `G ∩ P` and `G ∩ Q`, with complements `P₂`, `Q₂` of `n + 1` points.
     Edges missing `P₁ ∪ Q₁`, `P₁ ∪ Q₂` and `P₂ ∪ Q₁`, together with `P`, `Q` and `G`, have no
     transversal of two points.
  3. `swap_step`, `swap`, `cone`: let `P`, `E` be disjoint edges and `Y ∪ R` an edge with
     `Y ⊆ E`, `|Y| = n + 1` and `R` disjoint from `E`. Then `Z ∪ R'` is an edge whenever
     `Z ⊆ E`, `R' ⊆ R` and `|Z| + |R'| = k`. Each step queries an edge missing a suitable set
     of at most `k` points and locates it with `frame`.
  4. `tight_exists`, `tight_meets`, `tight_inside`: for disjoint edges `A`, `B`, an edge with
     exactly `n + 1` points in `A` has its other `n` points in `B`.
  5. `complete_half`, `complete`: hence every `k`-subset of `A ∪ B` is an edge.
  6. `design`: but no `2k`-set can have all its `k`-subsets in the family. Give the `2k`
     points types, which are `3`-subsets of `{0, …, 5}`: the six types `Gt` once each and the
     four types `Ht` each `n - 1` times. For each `j`, exactly `k` of the `2k` points have a
     type containing `j` (`ty_count`), so the six sets "points whose type does not contain `j`"
     are `k`-sets, hence edges. Any two types intersect (`ty_inter`, by `decide`), so no two
     points meet all six sets.
  7. `upper_odd`: take an edge `A` and an edge `B` disjoint from it; steps 5 and 6 contradict
     each other.
-/

@[expose] public section

namespace Set

/-- `F.HasFiniteTransversal k`: some finite set `S` of at most `k` points of `V` meets every
member of the family `F`. Such an `S` is a transversal (hitting set) of `F` of size at most
`k`. -/
def HasFiniteTransversal {V : Type*} (F : Set (Finset V)) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧ ∀ e ∈ F, ∃ v ∈ S, v ∈ e

end Set

namespace Hypergraph

/-- `subfamilyTransversalBound k q a` is the least natural number `b` with the following
property, as an element of `ℕ∞` (it is `⊤` if no natural number has the property).

For every type `V` and every family `F` of `k`-element finite subsets of `V`, finite or
infinite: if every finite subfamily `E ⊆ F` with at most `q` members has a transversal of at
most `a` points, then `F` has a transversal of at most `b` points.

For `a = 2` and `q = r` this is the function `f(k, r)` of Erdős Problem 644. -/
noncomputable def subfamilyTransversalBound (k q a : ℕ) : ℕ∞ :=
  ⨅ (b : ℕ) (_ : ∀ (V : Type) (F : Set (Finset V)),
    (∀ e ∈ F, e.card = k) →
    (∀ E : Finset (Finset V), (↑E : Set _) ⊆ F → E.card ≤ q →
      (E : Set (Finset V)).HasFiniteTransversal a) → F.HasFiniteTransversal b), (b : ℕ∞)

end Hypergraph

open Finset

namespace Erdos644R6

/- ## Lower bound and even case (adapted from open-math-agents) -/

/-- Double counting the misses gives a vertex missing at most two edges. The remaining
edges have a common point by a complement-union argument. -/
theorem six_small {k : ℕ} (hk : 0 < k) (E : Finset (Finset (Fin (2 * k - 1))))
    (hu : ∀ e ∈ E, e.card = k) (hE : E.card ≤ 6) :
    (E : Set (Finset (Fin (2 * k - 1)))).HasFiniteTransversal 2 := by
  classical
  let misses (v : Fin (2 * k - 1)) := E.filter (fun e => v ∉ e)
  have hcompl (e) (he : e ∈ E) : (eᶜ).card = k - 1 := by
    rw [card_compl, Fintype.card_fin, hu e he]
    omega
  have hsum : (∑ v, (misses v).card) = E.card * (k - 1) := by
    calc
      _ = ∑ v : Fin (2 * k - 1), ∑ e ∈ E, (if v ∉ e then 1 else 0) := by
        simp only [misses, card_filter]
      _ = ∑ e ∈ E, ∑ v : Fin (2 * k - 1), (if v ∉ e then 1 else 0) := sum_comm
      _ = ∑ _e ∈ E, (k - 1) := by
        refine sum_congr rfl fun e he => ?_
        rw [← card_filter]
        have hfilter : univ.filter (fun v => v ∉ e) = eᶜ := by ext v; simp
        rw [hfilter, hcompl e he]
      _ = _ := by simp [smul_eq_mul]
  obtain ⟨v, hv⟩ : ∃ v, (misses v).card ≤ 2 := by
    by_contra! h
    have hlow : (2 * k - 1) * 3 ≤ ∑ v, (misses v).card := by
      calc
        _ = ∑ _v : Fin (2 * k - 1), (3 : ℕ) := by simp [smul_eq_mul]
        _ ≤ _ := sum_le_sum fun v _ => h v
    have hhigh := Nat.mul_le_mul_right (k - 1) hE
    rw [hsum] at hlow
    omega
  have hcard : ((misses v).biUnion fun e => eᶜ).card <
      (univ : Finset (Fin (2 * k - 1))).card := by
    calc
      _ ≤ ∑ e ∈ misses v, (eᶜ).card := card_biUnion_le
      _ = ∑ _e ∈ misses v, (k - 1) :=
        sum_congr rfl fun e he => hcompl e (mem_filter.mp he).1
      _ = (misses v).card * (k - 1) := by simp [smul_eq_mul]
      _ ≤ 2 * (k - 1) := Nat.mul_le_mul_right _ hv
      _ < _ := by simp; omega
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨{v, w}, card_le_two, ?_⟩
  intro e he
  by_cases hve : v ∈ e
  · exact ⟨v, by simp, hve⟩
  · refine ⟨w, by simp, ?_⟩
    by_contra hwe
    exact hw (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hve⟩, mem_compl.mpr hwe⟩)

/-- The complete `k`-uniform family on `2 * k - 1` vertices needs at least `k` points. -/
theorem six_lower {k : ℕ} (hk : 0 < k) :
    (k : ℕ∞) ≤ Hypergraph.subfamilyTransversalBound k 6 2 := by
  classical
  unfold Hypergraph.subfamilyTransversalBound
  refine le_iInf₂ fun b hb => ?_
  let F : Set (Finset (Fin (2 * k - 1))) := {e | e.card = k}
  obtain ⟨S, hS, hhit⟩ := hb _ F (fun _ he => he)
    (fun E hEF hE => six_small hk E (fun _ he => hEF he) hE)
  suffices k ≤ b by exact_mod_cast this
  by_contra! h
  have hsize : k ≤ Sᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨e, he, hek⟩ := exists_subset_card_eq hsize
  obtain ⟨v, hv, hve⟩ := hhit e hek
  exact (mem_compl.mp (he hve)) hv

/-- Split each of two disjoint edges into two parts of size at most `m`. Any two-point
transversal must choose one point in each edge. An edge disjoint from each union of two
halves rules out all four possibilities. -/
theorem six_cover {V : Type} {m : ℕ} {F : Set (Finset V)}
    (hu : ∀ e ∈ F, e.card ≤ 2 * m)
    (hl : ∀ E : Finset (Finset V), (E : Set (Finset V)) ⊆ F →
      E.card ≤ 6 → (E : Set (Finset V)).HasFiniteTransversal 2) :
    F.HasFiniteTransversal (2 * m) := by
  classical
  by_cases hempty : F = ∅
  · subst F
    exact ⟨∅, by simp, by simp⟩
  by_contra hF
  have avoid (T : Finset V) (hT : T.card ≤ 2 * m) : ∃ e ∈ F, Disjoint T e := by
    by_contra! h
    exact hF ⟨T, hT, fun e he => not_disjoint_iff.mp (h e he)⟩
  obtain ⟨A, hA⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨B, hB, hAB⟩ := avoid A (hu A hA)
  have split (e : Finset V) (he : e ∈ F) : ∃ t, t.card ≤ m ∧ (e \ t).card ≤ m := by
    by_cases h : e.card ≤ m
    · exact ⟨e, h, by simp⟩
    obtain ⟨t, hte, ht⟩ := exists_subset_card_eq (show m ≤ e.card by omega)
    refine ⟨t, ht.le, ?_⟩
    have hcard := hu e he
    rw [card_sdiff_of_subset hte, ht]
    omega
  obtain ⟨A₀, hA₀, hA₁⟩ := split A hA
  obtain ⟨B₀, hB₀, hB₁⟩ := split B hB
  let A₁ := A \ A₀
  let B₁ := B \ B₀
  have small_union {s t : Finset V} (hs : s.card ≤ m) (ht : t.card ≤ m) :
      (s ∪ t).card ≤ 2 * m := (card_union_le s t).trans (by omega)
  obtain ⟨E₀₀, hE₀₀, hd₀₀⟩ := avoid (A₀ ∪ B₀) (small_union hA₀ hB₀)
  obtain ⟨E₀₁, hE₀₁, hd₀₁⟩ := avoid (A₀ ∪ B₁) (small_union hA₀ hB₁)
  obtain ⟨E₁₀, hE₁₀, hd₁₀⟩ := avoid (A₁ ∪ B₀) (small_union hA₁ hB₀)
  obtain ⟨E₁₁, hE₁₁, hd₁₁⟩ := avoid (A₁ ∪ B₁) (small_union hA₁ hB₁)
  let sample : Finset (Finset V) := {A, B, E₀₀, E₀₁, E₁₀, E₁₁}
  have hsample : (sample : Set (Finset V)) ⊆ F := by
    simp [sample, Set.insert_subset_iff, hA, hB, hE₀₀, hE₀₁, hE₁₀, hE₁₁]
  obtain ⟨S, hS, hhit⟩ := hl sample hsample card_le_six
  obtain ⟨x, hxS, hxA⟩ := hhit A (by simp [sample])
  obtain ⟨y, hyS, hyB⟩ := hhit B (by simp [sample])
  have hxy : x ≠ y := fun h => disjoint_left.mp hAB hxA (h.symm ▸ hyB)
  have hpair : ({x, y} : Finset V) ⊆ S := by
    simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hxS hyS
  have hSeq : S = {x, y} := (eq_of_subset_of_card_le hpair (by simpa [hxy] using hS)).symm
  have misses {T e : Finset V} (he : e ∈ sample) (hd : Disjoint T e)
      (hx : x ∈ T) (hy : y ∈ T) : False := by
    obtain ⟨z, hzS, hze⟩ := hhit e he
    have hz : z = x ∨ z = y := by simpa [hSeq] using hzS
    exact disjoint_left.mp hd (hz.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)) hze
  by_cases hx : x ∈ A₀ <;> by_cases hy : y ∈ B₀
  · exact misses (by simp [sample]) hd₀₀ (mem_union_left _ hx) (mem_union_right _ hy)
  · exact misses (by simp [sample]) hd₀₁ (mem_union_left _ hx)
      (mem_union_right _ (mem_sdiff.mpr ⟨hyB, hy⟩))
  · exact misses (by simp [sample]) hd₁₀ (mem_union_left _ (mem_sdiff.mpr ⟨hxA, hx⟩))
      (mem_union_right _ hy)
  · exact misses (by simp [sample]) hd₁₁ (mem_union_left _ (mem_sdiff.mpr ⟨hxA, hx⟩))
      (mem_union_right _ (mem_sdiff.mpr ⟨hyB, hy⟩))

/- ## The odd case -/

section OddCase

variable {V : Type} [DecidableEq V]

/-- A putative counterexample of odd rank `2 * n + 1`: a uniform family with the `(6,2)`
property such that every set of at most `2 * n + 1` points misses some edge. -/
structure Ctx (F : Set (Finset V)) (n : ℕ) : Prop where
  card : ∀ e ∈ F, e.card = 2 * n + 1
  six : ∀ E : Finset (Finset V), (E : Set (Finset V)) ⊆ F → E.card ≤ 6 →
    (E : Set (Finset V)).HasFiniteTransversal 2
  query : ∀ T : Finset V, T.card ≤ 2 * n + 1 → ∃ e ∈ F, Disjoint T e

variable {F : Set (Finset V)} {n : ℕ}

/-- A transversal of size at most two of a family containing two disjoint sets `P`, `Q`
consists of a point of `P` and a point of `Q`. -/
theorem pair_of_six (h : Ctx F n) {P Q : Finset V} (hPQ : Disjoint P Q)
    (E : Finset (Finset V)) (hEF : (E : Set (Finset V)) ⊆ F) (hE : E.card ≤ 6)
    (hPE : P ∈ E) (hQE : Q ∈ E) : ∃ x ∈ P, ∃ y ∈ Q, ∀ e ∈ E, x ∈ e ∨ y ∈ e := by
  obtain ⟨S, hS, hhit⟩ := h.six E hEF hE
  obtain ⟨x, hxS, hxP⟩ := hhit P hPE
  obtain ⟨y, hyS, hyQ⟩ := hhit Q hQE
  have hxy : x ≠ y := fun hxy => disjoint_left.mp hPQ hxP (hxy ▸ hyQ)
  have hsub : ({x, y} : Finset V) ⊆ S := by
    simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hxS hyS
  have hSeq : S = {x, y} := (eq_of_subset_of_card_le hsub (by rw [card_pair hxy]; exact hS)).symm
  refine ⟨x, hxP, y, hyQ, fun e he => ?_⟩
  obtain ⟨z, hzS, hze⟩ := hhit e he
  rw [hSeq, mem_insert, mem_singleton] at hzS
  rcases hzS with rfl | rfl
  · exact Or.inl hze
  · exact Or.inr hze

/-- **Frame lemma.** For disjoint edges `P`, `Q`, every edge has at least `n + 1` points in
`P` or in `Q`; otherwise `P`, `Q`, `G` and three edges avoiding unions of halves of `P`, `Q`
have no transversal of size two. -/
theorem frame (h : Ctx F n) {P Q G : Finset V} (hP : P ∈ F) (hQ : Q ∈ F) (hG : G ∈ F)
    (hPQ : Disjoint P Q) : n + 1 ≤ (G ∩ P).card ∨ n + 1 ≤ (G ∩ Q).card := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hPc := h.card P hP
  have hQc := h.card Q hQ
  have hPG : n + 1 ≤ (P \ G).card := by
    have := card_sdiff_add_card_inter P G
    rw [inter_comm] at this
    omega
  have hQG : n + 1 ≤ (Q \ G).card := by
    have := card_sdiff_add_card_inter Q G
    rw [inter_comm] at this
    omega
  obtain ⟨P1, hP1s, hP1c⟩ := exists_subset_card_eq hPG
  obtain ⟨Q1, hQ1s, hQ1c⟩ := exists_subset_card_eq hQG
  have hP1P : P1 ⊆ P := hP1s.trans sdiff_subset
  have hQ1Q : Q1 ⊆ Q := hQ1s.trans sdiff_subset
  have hP2c : (P \ P1).card = n := by rw [card_sdiff_of_subset hP1P]; omega
  have hQ2c : (Q \ Q1).card = n := by rw [card_sdiff_of_subset hQ1Q]; omega
  obtain ⟨H1, hH1, hd1⟩ := h.query (P1 ∪ (Q \ Q1)) ((card_union_le _ _).trans (by omega))
  obtain ⟨H2, hH2, hd2⟩ := h.query ((P \ P1) ∪ Q1) ((card_union_le _ _).trans (by omega))
  obtain ⟨H3, hH3, hd3⟩ := h.query ((P \ P1) ∪ (Q \ Q1)) ((card_union_le _ _).trans (by omega))
  let E : Finset (Finset V) := {P, Q, G, H1, H2, H3}
  have hEF : (E : Set (Finset V)) ⊆ F := by
    simp [E, Set.insert_subset_iff, hP, hQ, hG, hH1, hH2, hH3]
  obtain ⟨x, hxP, y, hyQ, hxy⟩ :=
    pair_of_six h hPQ E hEF card_le_six (by simp [E]) (by simp [E])
  have miss : ∀ e ∈ E, x ∉ e → y ∉ e → False := fun e he hx hy => (hxy e he).elim hx hy
  by_cases hx : x ∈ P1 <;> by_cases hy : y ∈ Q1
  · exact miss G (by simp [E]) (fun h' => (mem_sdiff.mp (hP1s hx)).2 h')
      (fun h' => (mem_sdiff.mp (hQ1s hy)).2 h')
  · exact miss H1 (by simp [E]) (fun h' => disjoint_left.mp hd1 (mem_union_left _ hx) h')
      (fun h' => disjoint_left.mp hd1 (mem_union_right _ (mem_sdiff.mpr ⟨hyQ, hy⟩)) h')
  · exact miss H2 (by simp [E])
      (fun h' => disjoint_left.mp hd2 (mem_union_left _ (mem_sdiff.mpr ⟨hxP, hx⟩)) h')
      (fun h' => disjoint_left.mp hd2 (mem_union_right _ hy) h')
  · exact miss H3 (by simp [E])
      (fun h' => disjoint_left.mp hd3 (mem_union_left _ (mem_sdiff.mpr ⟨hxP, hx⟩)) h')
      (fun h' => disjoint_left.mp hd3 (mem_union_right _ (mem_sdiff.mpr ⟨hyQ, hy⟩)) h')

/-- One swap step. Let `P`, `E` be disjoint edges and `Y ∪ R` an edge with `Y ⊆ E`,
`|Y| = n + 1`, `R` disjoint from `E`. Then for `y ∈ Y`, `insert y (E \ Y) ∪ R` is an edge. -/
theorem swap_step (h : Ctx F n) {P E Y R : Finset V} (hP : P ∈ F) (hE : E ∈ F)
    (hPE : Disjoint P E) (hYE : Y ⊆ E) (hY : Y.card = n + 1) (hRE : Disjoint R E)
    (hG : Y ∪ R ∈ F) {y : V} (hy : y ∈ Y) : insert y (E \ Y) ∪ R ∈ F := by
  have hEc := h.card E hE
  have hPc := h.card P hP
  have hGc := h.card _ hG
  have hYR : Disjoint Y R := disjoint_of_subset_left hYE hRE.symm
  have hRc : R.card = n := by rw [card_union_of_disjoint hYR] at hGc; omega
  obtain ⟨Q, hQ, hGQ⟩ := h.query (Y ∪ R) hGc.le
  have hQc := h.card Q hQ
  have hQE : (Q ∩ E).card ≤ n := by
    have hsub : Q ∩ E ⊆ E \ Y := by
      intro x hx
      rw [mem_inter] at hx
      exact mem_sdiff.mpr ⟨hx.2, fun hxY => disjoint_left.mp hGQ (mem_union_left _ hxY) hx.1⟩
    calc (Q ∩ E).card ≤ (E \ Y).card := card_le_card hsub
      _ = n := by rw [card_sdiff_of_subset hYE]; omega
  have hQP : n + 1 ≤ (Q ∩ P).card := by
    rcases frame h hP hE hQ hPE with h1 | h1
    · exact h1
    · omega
  obtain ⟨X, hXs, hXc⟩ := exists_subset_card_eq hQP
  have hXQ : X ⊆ Q := hXs.trans inter_subset_left
  have hXP : X ⊆ P := hXs.trans inter_subset_right
  have hYe : (Y.erase y).card = n := by rw [card_erase_of_mem hy]; omega
  obtain ⟨H, hH, hTH⟩ := h.query (X ∪ Y.erase y) ((card_union_le _ _).trans (by omega))
  have hHc := h.card H hH
  have hHE : n + 1 ≤ (H ∩ E).card := by
    rcases frame h hP hE hH hPE with h1 | h1
    · exfalso
      obtain ⟨z, hz⟩ := inter_nonempty_of_card_lt_card_add_card hXP
        (inter_subset_right : H ∩ P ⊆ P) (by omega)
      rw [mem_inter, mem_inter] at hz
      exact disjoint_left.mp hTH (mem_union_left _ hz.1) hz.2.1
    · exact h1
  have hHG : n + 1 ≤ (H ∩ (Y ∪ R)).card := by
    rcases frame h hQ hG hH (disjoint_comm.mp hGQ) with h1 | h1
    · exfalso
      obtain ⟨z, hz⟩ := inter_nonempty_of_card_lt_card_add_card hXQ
        (inter_subset_right : H ∩ Q ⊆ Q) (by omega)
      rw [mem_inter, mem_inter] at hz
      exact disjoint_left.mp hTH (mem_union_left _ hz.1) hz.2.1
    · exact h1
  have hyE : y ∉ E \ Y := fun h' => (mem_sdiff.mp h').2 hy
  have hyR : y ∉ R := fun h' => disjoint_left.mp hYR hy h'
  have hHE' : insert y (E \ Y) ⊆ H := by
    have hsub : H ∩ E ⊆ insert y (E \ Y) := by
      intro z hz
      rw [mem_inter] at hz
      rw [mem_insert, mem_sdiff]
      by_cases hzy : z = y
      · exact Or.inl hzy
      · right
        refine ⟨hz.2, fun hzY => ?_⟩
        exact disjoint_left.mp hTH (mem_union_right _ (mem_erase.mpr ⟨hzy, hzY⟩)) hz.1
    have hcard : (insert y (E \ Y)).card = n + 1 := by
      rw [card_insert_of_notMem hyE, card_sdiff_of_subset hYE]; omega
    have heq := eq_of_subset_of_card_le hsub (by omega)
    rw [← heq]
    exact inter_subset_left
  have hHR : R ⊆ H := by
    have hsub : H ∩ (Y ∪ R) ⊆ insert y R := by
      intro z hz
      rw [mem_inter, mem_union] at hz
      rw [mem_insert]
      rcases hz.2 with hzY | hzR
      · left
        by_contra hzy
        exact disjoint_left.mp hTH (mem_union_right _ (mem_erase.mpr ⟨hzy, hzY⟩)) hz.1
      · exact Or.inr hzR
    have hcard : (insert y R).card = n + 1 := by
      rw [card_insert_of_notMem hyR]; omega
    have heq := eq_of_subset_of_card_le hsub (by omega)
    intro z hz
    have hz' : z ∈ insert y R := mem_insert_of_mem hz
    rw [← heq] at hz'
    exact (mem_inter.mp hz').1
  have hsub : insert y (E \ Y) ∪ R ⊆ H := union_subset hHE' hHR
  have hcard : (insert y (E \ Y) ∪ R).card = 2 * n + 1 := by
    rw [card_union_of_disjoint]
    · rw [card_insert_of_notMem hyE, card_sdiff_of_subset hYE]; omega
    · rw [disjoint_insert_left]
      exact ⟨hyR, disjoint_of_subset_left sdiff_subset hRE.symm⟩
  rw [eq_of_subset_of_card_le hsub (by omega)]
  exact hH

/-- Iterated swaps: under the hypotheses of `swap_step`, `Y' ∪ R` is an edge for every
`Y' ⊆ E` with `|Y'| = n + 1` (induction on `|Y' \ Y|`). -/
theorem swap_aux (h : Ctx F n) {P E R Y' : Finset V} (hP : P ∈ F) (hE : E ∈ F)
    (hPE : Disjoint P E) (hRE : Disjoint R E) (hY'E : Y' ⊆ E) (hY' : Y'.card = n + 1) :
    ∀ d : ℕ, ∀ Y : Finset V, Y ⊆ E → Y.card = n + 1 → Y ∪ R ∈ F → (Y' \ Y).card = d →
      Y' ∪ R ∈ F := by
  intro d
  induction d with
  | zero =>
    intro Y hYE hY hG hd
    have hsub : Y' ⊆ Y := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hd
      exact hd
    rw [eq_of_subset_of_card_le hsub (by omega)]
    exact hG
  | succ d ih =>
    intro Y hYE hY hG hd
    obtain ⟨y', hy'⟩ : (Y' \ Y).Nonempty := by rw [← card_pos, hd]; omega
    have hYY' : (Y \ Y').card = d + 1 := by
      have h1 := card_sdiff_add_card_inter Y Y'
      have h2 := card_sdiff_add_card_inter Y' Y
      rw [inter_comm] at h2
      omega
    obtain ⟨y, hy⟩ : (Y \ Y').Nonempty := by rw [← card_pos, hYY']; omega
    rw [mem_sdiff] at hy hy'
    have hEc := h.card E hE
    have h1 := swap_step h hP hE hPE hYE hY hRE hG hy.1
    have hY1E : insert y (E \ Y) ⊆ E := insert_subset (hYE hy.1) sdiff_subset
    have hY1c : (insert y (E \ Y)).card = n + 1 := by
      rw [card_insert_of_notMem (fun h' => (mem_sdiff.mp h').2 hy.1),
        card_sdiff_of_subset hYE]
      omega
    have hy'1 : y' ∈ insert y (E \ Y) :=
      mem_insert_of_mem (mem_sdiff.mpr ⟨hY'E hy'.1, hy'.2⟩)
    have h2 := swap_step h hP hE hPE hY1E hY1c hRE h1 hy'1
    have hEY : E \ insert y (E \ Y) = Y.erase y := by
      ext z
      simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨hzE, hz⟩
        refine ⟨fun hzy => hz (Or.inl hzy), ?_⟩
        by_contra hzY
        exact hz (Or.inr ⟨hzE, hzY⟩)
      · rintro ⟨hzy, hzY⟩
        refine ⟨hYE hzY, ?_⟩
        rintro (hzy' | ⟨_, hzY'⟩)
        · exact hzy hzy'
        · exact hzY' hzY
    rw [hEY] at h2
    have hY2E : insert y' (Y.erase y) ⊆ E :=
      insert_subset (hY'E hy'.1) ((erase_subset _ _).trans hYE)
    have hY2c : (insert y' (Y.erase y)).card = n + 1 := by
      rw [card_insert_of_notMem (fun h' => hy'.2 (mem_of_mem_erase h')), card_erase_of_mem hy.1]
      omega
    refine ih (insert y' (Y.erase y)) hY2E hY2c h2 ?_
    have hset : Y' \ insert y' (Y.erase y) = (Y' \ Y).erase y' := by
      ext z
      simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨hz, hz2⟩
        refine ⟨fun hzy => hz2 (Or.inl hzy), hz, fun hzY => hz2 (Or.inr ⟨?_, hzY⟩)⟩
        rintro rfl
        exact hy.2 hz
      · rintro ⟨hzy', hz, hzY⟩
        refine ⟨hz, ?_⟩
        rintro (hzy | ⟨_, hzY'⟩)
        · exact hzy' hzy
        · exact hzY hzY'
    rw [hset, card_erase_of_mem (mem_sdiff.mpr hy'), hd]
    rfl

/-- **Swap lemma.** Let `P`, `E` be disjoint edges and `Y ∪ R` an edge with `Y ⊆ E`,
`|Y| = n + 1`, `R` disjoint from `E`. Then `Y' ∪ R` is an edge for every `(n+1)`-subset
`Y'` of `E`. -/
theorem swap (h : Ctx F n) {P E Y R : Finset V} (hP : P ∈ F) (hE : E ∈ F)
    (hPE : Disjoint P E) (hYE : Y ⊆ E) (hY : Y.card = n + 1) (hRE : Disjoint R E)
    (hG : Y ∪ R ∈ F) {Y' : Finset V} (hY'E : Y' ⊆ E) (hY' : Y'.card = n + 1) :
    Y' ∪ R ∈ F :=
  swap_aux h hP hE hPE hRE hY'E hY' _ Y hYE hY hG rfl

/-- **Cone lemma.** Under the hypotheses of `swap`, `Z ∪ R'` is an edge whenever `Z ⊆ E`,
`R' ⊆ R` and `|Z| + |R'| = 2 * n + 1`. (Apply `swap` once in the frame `(P, E)` and once in
a frame `(P', Y' ∪ R)` with the edge `E`.) -/
theorem cone (h : Ctx F n) {P E Y R : Finset V} (hP : P ∈ F) (hE : E ∈ F)
    (hPE : Disjoint P E) (hYE : Y ⊆ E) (hY : Y.card = n + 1) (hRE : Disjoint R E)
    (hG : Y ∪ R ∈ F) {Z R' : Finset V} (hZE : Z ⊆ E) (hR'R : R' ⊆ R)
    (hc : Z.card + R'.card = 2 * n + 1) : Z ∪ R' ∈ F := by
  have hEc := h.card E hE
  have hYR : Disjoint Y R := disjoint_of_subset_left hYE hRE.symm
  have hRc : R.card = n := by
    have := h.card _ hG
    rw [card_union_of_disjoint hYR] at this
    omega
  have hR'c : R'.card ≤ n := (card_le_card hR'R).trans hRc.le
  have hZc : Z.card ≤ E.card := card_le_card hZE
  obtain ⟨Y1, hY1Z, hY1c⟩ := exists_subset_card_eq (show Z.card - n ≤ Z.card by omega)
  have hY1E : Y1 ⊆ E := hY1Z.trans hZE
  have hY'E : Y1 ∪ (E \ Z) ⊆ E := union_subset hY1E sdiff_subset
  have hY'c : (Y1 ∪ (E \ Z)).card = n + 1 := by
    rw [card_union_of_disjoint (disjoint_of_subset_left hY1Z disjoint_sdiff),
      card_sdiff_of_subset hZE]
    omega
  have hG' : (Y1 ∪ (E \ Z)) ∪ R ∈ F := swap h hP hE hPE hYE hY hRE hG hY'E hY'c
  obtain ⟨P', hP', hP'G'⟩ := h.query ((Y1 ∪ (E \ Z)) ∪ R) (h.card _ hG').le
  have hZY1 : Disjoint (Z \ Y1) ((Y1 ∪ (E \ Z)) ∪ R) := by
    rw [disjoint_left]
    intro z hz hz'
    rw [mem_sdiff] at hz
    rw [mem_union, mem_union, mem_sdiff] at hz'
    rcases hz' with (hz1 | ⟨_, hz2⟩) | hz3
    · exact hz.2 hz1
    · exact hz2 hz.1
    · exact disjoint_left.mp hRE hz3 (hZE hz.1)
  have hEeq : (Y1 ∪ (E \ Z)) ∪ (Z \ Y1) = E := by
    ext z
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro ((hz | ⟨hz, _⟩) | ⟨hz, _⟩)
      · exact hY1E hz
      · exact hz
      · exact hZE hz
    · intro hz
      by_cases hzZ : z ∈ Z
      · by_cases hzY : z ∈ Y1
        · exact Or.inl (Or.inl hzY)
        · exact Or.inr ⟨hzZ, hzY⟩
      · exact Or.inl (Or.inr ⟨hz, hzZ⟩)
  have hsub : Y1 ∪ R' ⊆ (Y1 ∪ (E \ Z)) ∪ R :=
    union_subset (subset_union_left.trans subset_union_left) (hR'R.trans subset_union_right)
  have hY1R' : Disjoint Y1 R' := disjoint_of_subset_left hY1E (disjoint_of_subset_left hR'R hRE).symm
  have hc' : (Y1 ∪ R').card = n + 1 := by
    rw [card_union_of_disjoint hY1R']
    omega
  have h3 := swap h hP' hG' (disjoint_comm.mp hP'G') subset_union_left hY'c hZY1
    (by rw [hEeq]; exact hE) hsub hc'
  have hfin : (Y1 ∪ R') ∪ (Z \ Y1) = Z ∪ R' := by
    ext z
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro ((hz | hz) | ⟨hz, _⟩)
      · exact Or.inl (hY1Z hz)
      · exact Or.inr hz
      · exact Or.inl hz
    · rintro (hz | hz)
      · by_cases hzY : z ∈ Y1
        · exact Or.inl (Or.inl hzY)
        · exact Or.inr ⟨hz, hzY⟩
      · exact Or.inl (Or.inr hz)
  rwa [hfin] at h3

/-- `G = (G ∩ B) ∪ (G \ B)`. -/
theorem inter_union_sdiff' (G B : Finset V) : (G ∩ B) ∪ (G \ B) = G := by
  rw [union_comm]
  exact sdiff_union_inter G B

/-- Edges with prescribed `n + 1` points in `B` exist, with their points of `A` inside any
prescribed `n`-subset of `A`. -/
theorem tight_exists (h : Ctx F n) {A B : Finset V} (hA : A ∈ F) (hB : B ∈ F)
    (hAB : Disjoint A B) {X Y : Finset V} (hXA : X ⊆ A) (hX : X.card = n) (hYB : Y ⊆ B)
    (hY : Y.card = n + 1) : ∃ G ∈ F, G ∩ B = Y ∧ G ∩ A ⊆ X := by
  have hAc := h.card A hA
  have hBc := h.card B hB
  obtain ⟨H, hH, hTH⟩ := h.query ((A \ X) ∪ (B \ Y)) (by
    refine (card_union_le _ _).trans ?_
    rw [card_sdiff_of_subset hXA, card_sdiff_of_subset hYB]
    omega)
  have hHA : H ∩ A ⊆ X := by
    intro z hz
    rw [mem_inter] at hz
    by_contra hzX
    exact disjoint_left.mp hTH (mem_union_left _ (mem_sdiff.mpr ⟨hz.2, hzX⟩)) hz.1
  have hHB : H ∩ B ⊆ Y := by
    intro z hz
    rw [mem_inter] at hz
    by_contra hzY
    exact disjoint_left.mp hTH (mem_union_right _ (mem_sdiff.mpr ⟨hz.2, hzY⟩)) hz.1
  have hHB' : n + 1 ≤ (H ∩ B).card := by
    rcases frame h hA hB hH hAB with h1 | h1
    · have := card_le_card hHA
      omega
    · exact h1
  exact ⟨H, hH, eq_of_subset_of_card_le hHB (by omega), hHA⟩

/-- An edge with exactly `n + 1` points in `B` meets `A`. -/
theorem tight_meets (h : Ctx F n) (hn : 1 ≤ n) {A B G : Finset V} (hA : A ∈ F) (hB : B ∈ F)
    (hAB : Disjoint A B) (hG : G ∈ F) (hGB : (G ∩ B).card = n + 1) : (G ∩ A).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hG' : (G ∩ B) ∪ (G \ B) ∈ F := by rw [inter_union_sdiff']; exact hG
  obtain ⟨y1, hy1, y2, hy2, hne12⟩ := one_lt_card.mp (by omega : 1 < (G ∩ B).card)
  have hG1 := swap_step h hA hB hAB inter_subset_right hGB sdiff_disjoint hG' hy1
  have hG2 := swap_step h hA hB hAB inter_subset_right hGB sdiff_disjoint hG' hy2
  let E : Finset (Finset V) :=
    {A, B, G, insert y1 (B \ (G ∩ B)) ∪ (G \ B), insert y2 (B \ (G ∩ B)) ∪ (G \ B)}
  have hEF : (E : Set (Finset V)) ⊆ F := by
    intro e he
    simp only [E, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact hG
    · exact hG1
    · exact hG2
  obtain ⟨x, hxA, y, hyB, hxy⟩ :=
    pair_of_six h hAB E hEF (card_le_five.trans (by norm_num)) (by simp [E]) (by simp [E])
  have hxG : x ∉ G := fun hx => by
    have : x ∈ G ∩ A := mem_inter.mpr ⟨hx, hxA⟩
    rw [hne] at this
    exact notMem_empty x this
  have hxGi : ∀ yi ∈ G ∩ B, x ∉ insert yi (B \ (G ∩ B)) ∪ (G \ B) := by
    intro yi hyi hx
    rw [mem_union, mem_insert] at hx
    rcases hx with (hx | hx) | hx
    · rw [hx] at hxA
      exact disjoint_left.mp hAB hxA (mem_inter.mp hyi).2
    · exact disjoint_left.mp hAB hxA (mem_sdiff.mp hx).1
    · exact hxG (mem_sdiff.mp hx).1
  have hyG : y ∈ G := (hxy G (by simp [E])).resolve_left hxG
  have hyGB : y ∈ G ∩ B := mem_inter.mpr ⟨hyG, hyB⟩
  have key : ∀ yi ∈ G ∩ B, insert yi (B \ (G ∩ B)) ∪ (G \ B) ∈ E → y = yi := by
    intro yi hyi hmem
    have hy' := (hxy _ hmem).resolve_left (hxGi yi hyi)
    rw [mem_union, mem_insert] at hy'
    rcases hy' with (h' | h') | h'
    · exact h'
    · exact absurd hyGB (mem_sdiff.mp h').2
    · exact absurd hyB (mem_sdiff.mp h').2
  have e1 := key y1 hy1 (by simp [E])
  have e2 := key y2 hy2 (by simp [E])
  exact hne12 (e1.symm.trans e2)

/-- An edge with exactly `n + 1` points in `A` has its other `n` points in `B`. -/
theorem tight_inside (h : Ctx F n) (hn : 1 ≤ n) {A B G : Finset V} (hA : A ∈ F) (hB : B ∈ F)
    (hAB : Disjoint A B) (hG : G ∈ F) (hGA : (G ∩ A).card = n + 1) : (G ∩ B).card = n := by
  have hAc := h.card A hA
  have hBc := h.card B hB
  have hGc := h.card G hG
  have hle : (G ∩ A).card + (G ∩ B).card ≤ G.card := by
    rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right hAB))]
    exact card_le_card (union_subset inter_subset_left inter_subset_left)
  by_contra hne
  have hS' : (G ∩ B).card + 1 ≤ n := by omega
  -- a point `s ∈ A` lying in an edge with `n + 1` points in `B`
  obtain ⟨X0, hX0A, hX0c⟩ := exists_subset_card_eq (show n ≤ A.card by omega)
  obtain ⟨Y0, hY0B, hY0c⟩ := exists_subset_card_eq (show n + 1 ≤ B.card by omega)
  obtain ⟨G4, hG4, hG4B, -⟩ := tight_exists h hA hB hAB hX0A hX0c hY0B hY0c
  have hG4B' : (G4 ∩ B).card = n + 1 := by rw [hG4B, hY0c]
  obtain ⟨s, hs⟩ := tight_meets h hn hA hB hAB hG4 hG4B'
  rw [mem_inter] at hs
  -- a point `c ∈ B \ G` lying in an edge with `n + 1` points in `A`
  have hBS : n ≤ (B \ (G ∩ B)).card := by
    rw [card_sdiff_of_subset inter_subset_right]
    omega
  obtain ⟨Y2, hY2s, hY2c⟩ := exists_subset_card_eq hBS
  obtain ⟨X1, hX1A, hX1c⟩ := exists_subset_card_eq (show n + 1 ≤ A.card by omega)
  obtain ⟨G5, hG5, hG5A, hG5B⟩ :=
    tight_exists h hB hA hAB.symm (hY2s.trans sdiff_subset) hY2c hX1A hX1c
  have hG5A' : (G5 ∩ A).card = n + 1 := by rw [hG5A, hX1c]
  obtain ⟨c, hc⟩ := tight_meets h hn hB hA hAB.symm hG5 hG5A'
  have hcS : c ∉ G ∩ B := fun h' => (mem_sdiff.mp (hY2s (hG5B hc))).2 h'
  rw [mem_inter] at hc
  have hsc : s ≠ c := fun h' => disjoint_left.mp hAB hs.2 (h' ▸ hc.2)
  -- `E₁ = (A \ {s}) ∪ {c}` and `E₂ = (B \ {c}) ∪ {s}` are disjoint edges
  have hE1 : A.erase s ∪ {c} ∈ F := by
    have hG5' : (G5 ∩ A) ∪ (G5 \ A) ∈ F := by rw [inter_union_sdiff']; exact hG5
    refine cone h hB hA hAB.symm inter_subset_right hG5A' sdiff_disjoint hG5' (erase_subset _ _)
      ?_ ?_
    · exact singleton_subset_iff.mpr
        (mem_sdiff.mpr ⟨hc.1, fun hcA => disjoint_left.mp hAB hcA hc.2⟩)
    · rw [card_erase_of_mem hs.2, card_singleton]
      omega
  have hE2 : B.erase c ∪ {s} ∈ F := by
    have hG4' : (G4 ∩ B) ∪ (G4 \ B) ∈ F := by rw [inter_union_sdiff']; exact hG4
    refine cone h hA hB hAB inter_subset_right hG4B' sdiff_disjoint hG4' (erase_subset _ _)
      ?_ ?_
    · exact singleton_subset_iff.mpr
        (mem_sdiff.mpr ⟨hs.1, fun hsB => disjoint_left.mp hAB hs.2 hsB⟩)
    · rw [card_erase_of_mem hc.2, card_singleton]
      omega
  have hd : Disjoint (A.erase s ∪ {c}) (B.erase c ∪ {s}) := by
    rw [disjoint_left]
    intro z hz1 hz2
    simp only [mem_union, mem_erase, mem_singleton] at hz1 hz2
    rcases hz1 with ⟨hzs, hzA⟩ | hzc <;> rcases hz2 with ⟨hzc', hzB⟩ | hzs'
    · exact disjoint_left.mp hAB hzA hzB
    · exact hzs hzs'
    · exact hzc' hzc
    · exact hsc (hzs'.symm.trans hzc)
  -- `E₄ = X ∪ (G \ A)` with `s ∈ X ⊆ A`, `|X| = n + 1`
  obtain ⟨X2, hX2s, hX2c⟩ :=
    exists_subset_card_eq (show n ≤ (A.erase s).card by rw [card_erase_of_mem hs.2]; omega)
  have hsX2 : s ∉ X2 := fun h' => (mem_erase.mp (hX2s h')).1 rfl
  have hXA : insert s X2 ⊆ A := insert_subset hs.2 (hX2s.trans (erase_subset _ _))
  have hXc : (insert s X2).card = n + 1 := by rw [card_insert_of_notMem hsX2]; omega
  have hE4 : insert s X2 ∪ (G \ A) ∈ F := by
    have hG' : (G ∩ A) ∪ (G \ A) ∈ F := by rw [inter_union_sdiff']; exact hG
    exact swap h hB hA hAB.symm inter_subset_right hGA sdiff_disjoint hG' hXA hXc
  have h1 : (insert s X2 ∪ (G \ A)) ∩ (A.erase s ∪ {c}) ⊆ X2 := by
    intro z hz
    simp only [mem_inter, mem_union, mem_insert, mem_sdiff, mem_erase, mem_singleton] at hz
    rcases hz with ⟨(hzs | hzX) | ⟨hzG, hzA⟩, ⟨hzs', hzA'⟩ | hzc⟩
    · exact absurd hzs hzs'
    · exact absurd (hzs.symm.trans hzc) hsc
    · exact hzX
    · rw [hzc] at hzX
      exact absurd (hX2s hzX) (fun h' => disjoint_left.mp hAB (mem_of_mem_erase h') hc.2)
    · exact absurd hzA' hzA
    · rw [hzc] at hzG
      exact absurd (mem_inter.mpr ⟨hzG, hc.2⟩) hcS
  have h2 : (insert s X2 ∪ (G \ A)) ∩ (B.erase c ∪ {s}) ⊆ insert s (G ∩ B) := by
    intro z hz
    simp only [mem_inter, mem_union, mem_insert, mem_sdiff, mem_erase, mem_singleton] at hz
    rcases hz with ⟨(hzs | hzX) | ⟨hzG, hzA⟩, ⟨hzc, hzB⟩ | hzs'⟩
    · exact mem_insert.mpr (Or.inl hzs)
    · exact mem_insert.mpr (Or.inl hzs)
    · exact absurd hzB (fun h' => disjoint_left.mp hAB (mem_of_mem_erase (hX2s hzX)) h')
    · exact mem_insert.mpr (Or.inl hzs')
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hzG, hzB⟩)
    · exact mem_insert.mpr (Or.inl hzs')
  have c1 : ((insert s X2 ∪ (G \ A)) ∩ (A.erase s ∪ {c})).card ≤ n := by
    have := card_le_card h1
    omega
  have c2 : ((insert s X2 ∪ (G \ A)) ∩ (B.erase c ∪ {s})).card ≤ n := by
    have := card_le_card h2
    have := card_insert_le s (G ∩ B)
    omega
  rcases frame h hE1 hE2 hE4 hd with h' | h' <;> omega

/-- Half of `complete`: a `k`-subset `U` of `A ∪ B` with at most `n` points in `A`. -/
theorem complete_half (h : Ctx F n) (hn : 1 ≤ n) {A B : Finset V} (hA : A ∈ F) (hB : B ∈ F)
    (hAB : Disjoint A B) {U : Finset V} (hU : U ⊆ A ∪ B) (hUc : U.card = 2 * n + 1)
    (hUA : (U ∩ A).card ≤ n) : U ∈ F := by
  have hAc := h.card A hA
  have hBc := h.card B hB
  obtain ⟨X, hUX, hXA, hXc⟩ :=
    exists_subsuperset_card_eq (inter_subset_right : U ∩ A ⊆ A) hUA (by omega)
  obtain ⟨Y, hYB, hYc⟩ := exists_subset_card_eq (show n + 1 ≤ B.card by omega)
  obtain ⟨G, hG, hGB, hGA⟩ := tight_exists h hA hB hAB hXA hXc hYB hYc
  have hGB' : (G ∩ B).card = n + 1 := by rw [hGB, hYc]
  have hGA' : (G ∩ A).card = n := tight_inside h hn hB hA hAB.symm hG hGB'
  have hGAX : G ∩ A = X := eq_of_subset_of_card_le hGA (by omega)
  have hGc := h.card G hG
  have hGBX : G \ B = X := by
    have hsub : G ∩ A ⊆ G \ B := fun z hz =>
      mem_sdiff.mpr ⟨(mem_inter.mp hz).1, fun hzB => disjoint_left.mp hAB (mem_inter.mp hz).2 hzB⟩
    have hcard : (G \ B).card = n := by
      have := card_sdiff_add_card_inter G B
      omega
    rw [← hGAX]
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hG' : (G ∩ B) ∪ (G \ B) ∈ F := by rw [inter_union_sdiff']; exact hG
  have hsplit : (U ∩ B) ∪ (U ∩ A) = U := by
    ext z
    simp only [mem_union, mem_inter]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      rcases mem_union.mp (hU hz) with hzA | hzB
      · exact Or.inr ⟨hz, hzA⟩
      · exact Or.inl ⟨hz, hzB⟩
  have hcard : (U ∩ B).card + (U ∩ A).card = 2 * n + 1 := by
    rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right hAB.symm)), hsplit, hUc]
  have key := cone h hA hB hAB inter_subset_right hGB' sdiff_disjoint hG'
    (inter_subset_right : U ∩ B ⊆ B) (show U ∩ A ⊆ G \ B by rw [hGBX]; exact hUX) hcard
  rwa [hsplit] at key

/-- For disjoint edges `A`, `B`, every `k`-subset of `A ∪ B` is an edge. -/
theorem complete (h : Ctx F n) (hn : 1 ≤ n) {A B : Finset V} (hA : A ∈ F) (hB : B ∈ F)
    (hAB : Disjoint A B) {U : Finset V} (hU : U ⊆ A ∪ B) (hUc : U.card = 2 * n + 1) :
    U ∈ F := by
  have hsum : (U ∩ A).card + (U ∩ B).card = U.card := by
    rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right hAB))]
    congr 1
    ext z
    simp only [mem_union, mem_inter]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      rcases mem_union.mp (hU hz) with hzA | hzB
      · exact Or.inl ⟨hz, hzA⟩
      · exact Or.inr ⟨hz, hzB⟩
  by_cases hUA : (U ∩ A).card ≤ n
  · exact complete_half h hn hA hB hAB hU hUc hUA
  · exact complete_half h hn hB hA hAB.symm (by rw [union_comm]; exact hU) hUc (by omega)

/- ### Six `k`-subsets of a `2k`-set without a transversal of size two -/

/-- Types of six points. -/
def Gt : Fin 6 → Finset (Fin 6) := ![{0, 1, 4}, {2, 3, 4}, {1, 4, 5}, {0, 2, 5}, {0, 3, 5}, {1, 2, 3}]

/-- Types of four points, repeated. -/
def Ht : Fin 4 → Finset (Fin 6) := ![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}]

/-- The type of a point of `Fin 6 ⊕ (Fin p × Fin 4)`; the point lies in the `j`-th hitting set
iff `j` belongs to its type. -/
def ty {p : ℕ} : Fin 6 ⊕ (Fin p × Fin 4) → Finset (Fin 6)
  | Sum.inl i => Gt i
  | Sum.inr q => Ht q.2

theorem ty_inter {p : ℕ} (a b : Fin 6 ⊕ (Fin p × Fin 4)) : (ty a ∩ ty b).Nonempty := by
  have hGG : ∀ i j : Fin 6, (Gt i ∩ Gt j).Nonempty := by decide
  have hGH : ∀ (i : Fin 6) (j : Fin 4), (Gt i ∩ Ht j).Nonempty := by decide
  have hHG : ∀ (i : Fin 4) (j : Fin 6), (Ht i ∩ Gt j).Nonempty := by decide
  have hHH : ∀ i j : Fin 4, (Ht i ∩ Ht j).Nonempty := by decide
  rcases a with i | ⟨_, i⟩ <;> rcases b with j | ⟨_, j⟩
  · exact hGG i j
  · exact hGH i j
  · exact hHG i j
  · exact hHH i j

theorem ty_count {p : ℕ} (j : Fin 6) :
    (univ.filter (fun a : Fin 6 ⊕ (Fin p × Fin 4) => j ∈ ty a)).card = 3 + 2 * p := by
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : (∑ i : Fin 6,
      if j ∈ ty (Sum.inl i : Fin 6 ⊕ (Fin p × Fin 4)) then 1 else 0) = 3 := by
    fin_cases j <;> simp [Fin.sum_univ_six, ty, Gt]
  have h2 : ∀ c : Fin p, (∑ i : Fin 4,
      if j ∈ ty (Sum.inr (c, i) : Fin 6 ⊕ (Fin p × Fin 4)) then 1 else 0) = 2 := by
    intro c
    fin_cases j <;> simp [Fin.sum_univ_four, ty, Ht]
  rw [h1, Finset.sum_congr rfl (fun c _ => h2 c)]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- No `2k`-set has all of its `k`-subsets in `F` (`k = 2n + 1`, `n ≥ 1`). -/
theorem design (h : Ctx F n) (hn : 1 ≤ n) {W : Finset V} (hW : W.card = 2 * (2 * n + 1))
    (hall : ∀ U ⊆ W, U.card = 2 * n + 1 → U ∈ F) : False := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have hcard : Fintype.card (Fin 6 ⊕ (Fin p × Fin 4)) = Fintype.card W := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hW]
    ring
  let e : (Fin 6 ⊕ (Fin p × Fin 4)) ≃ W := Fintype.equivOfCardEq hcard
  let f : (Fin 6 ⊕ (Fin p × Fin 4)) ↪ V :=
    ⟨fun a => (e a).1, fun a b hab => e.injective (Subtype.ext hab)⟩
  let C : Fin 6 → Finset V := fun j => (univ.filter (fun a => j ∈ ty a)).map f
  let E : Fin 6 → Finset V := fun j => W \ C j
  have hCW : ∀ j, C j ⊆ W := by
    intro j z hz
    simp only [C, mem_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact (e a).2
  have hCc : ∀ j, (C j).card = 2 * (p + 1) + 1 := by
    intro j
    simp only [C, card_map]
    rw [ty_count]
    ring
  have hEc : ∀ j, (E j).card = 2 * (p + 1) + 1 := by
    intro j
    simp only [E]
    rw [card_sdiff_of_subset (hCW j), hCc, hW]
    omega
  have hEF : ∀ j, E j ∈ F := fun j => hall _ sdiff_subset (hEc j)
  let Fam : Finset (Finset V) := univ.image E
  have hFamF : (Fam : Set (Finset V)) ⊆ F := by
    intro x hx
    simp only [Fam, coe_image, coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨j, rfl⟩ := hx
    exact hEF j
  have hFamc : Fam.card ≤ 6 := card_image_le.trans (by simp)
  obtain ⟨S, hS, hhit⟩ := h.six Fam hFamF hFamc
  let M : V → Finset (Fin 6) := fun v => if hv : v ∈ W then ty (e.symm ⟨v, hv⟩) else univ
  have hM : ∀ v j, j ∈ M v → v ∉ E j := by
    intro v j hj hvE
    simp only [E, mem_sdiff] at hvE
    obtain ⟨hvW, hvC⟩ := hvE
    simp only [M, hvW, ↓reduceDIte] at hj
    apply hvC
    simp only [C, mem_map, mem_filter, mem_univ, true_and]
    refine ⟨e.symm ⟨v, hvW⟩, hj, ?_⟩
    show (e (e.symm ⟨v, hvW⟩)).1 = v
    rw [Equiv.apply_symm_apply]
  have hMM : ∀ v w, (M v ∩ M w).Nonempty := by
    intro v w
    by_cases hv : v ∈ W <;> by_cases hw : w ∈ W
    · simp only [M, hv, hw, ↓reduceDIte]
      exact ty_inter _ _
    · simp only [M, hv, hw, ↓reduceDIte, inter_univ]
      simpa using ty_inter (e.symm ⟨v, hv⟩) (e.symm ⟨v, hv⟩)
    · simp only [M, hv, hw, ↓reduceDIte, univ_inter]
      simpa using ty_inter (e.symm ⟨w, hw⟩) (e.symm ⟨w, hw⟩)
    · simp only [M, hv, hw, ↓reduceDIte, inter_univ]
      exact univ_nonempty
  have hSne : S.Nonempty := by
    obtain ⟨v, hv, -⟩ := hhit (E 0) (by simp [Fam])
    exact ⟨v, hv⟩
  obtain ⟨x, y, hSxy⟩ : ∃ x y : V, S ⊆ {x, y} := by
    rcases Nat.lt_or_ge S.card 2 with hlt | hge
    · have h1 : S.card = 1 := by have := hSne.card_pos; omega
      obtain ⟨a, ha⟩ := card_eq_one.mp h1
      exact ⟨a, a, by rw [ha]; simp⟩
    · have h2 : S.card = 2 := by omega
      obtain ⟨a, b, -, hab⟩ := card_eq_two.mp h2
      exact ⟨a, b, hab.le⟩
  obtain ⟨j, hj⟩ := hMM x y
  rw [mem_inter] at hj
  obtain ⟨v, hvS, hvE⟩ := hhit (E j) (by simp [Fam])
  have hv := hSxy hvS
  rw [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact hM _ j hj.1 hvE
  · exact hM _ j hj.2 hvE

/-- **Upper bound for odd rank.** -/
theorem upper_odd (n : ℕ) (hn : 1 ≤ n) {V : Type} (F : Set (Finset V))
    (hu : ∀ e ∈ F, e.card = 2 * n + 1)
    (hl : ∀ E : Finset (Finset V), (E : Set (Finset V)) ⊆ F → E.card ≤ 6 →
      (E : Set (Finset V)).HasFiniteTransversal 2) :
    F.HasFiniteTransversal (2 * n + 1) := by
  classical
  by_contra hno
  have hq : ∀ T : Finset V, T.card ≤ 2 * n + 1 → ∃ e ∈ F, Disjoint T e := by
    intro T hT
    by_contra! hall
    exact hno ⟨T, hT, fun e he => not_disjoint_iff.mp (hall e he)⟩
  have h : Ctx F n := ⟨hu, hl, hq⟩
  obtain ⟨A, hA, -⟩ := hq ∅ (by simp)
  obtain ⟨B, hB, hAB⟩ := hq A (hu A hA).le
  exact design h hn (W := A ∪ B)
    (by rw [card_union_of_disjoint hAB, hu A hA, hu B hB]; ring)
    (fun U hU hUc => complete h hn hA hB hAB hU hUc)

end OddCase

/-- **Erdős Problem 644, `r = 6`** (Erdős–Fon-Der-Flaass–Kostochka–Tuza): `f(k, 6) = k`. -/
theorem r_eq_six (k : ℕ) (hk : 2 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 6 2 = (k : ℕ∞) := by
  refine le_antisymm ?_ (six_lower (by omega))
  unfold Hypergraph.subfamilyTransversalBound
  refine iInf₂_le k ?_
  intro V F hu hl
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨n, hn⟩
  · have := six_cover (m := m) (F := F) (fun e he => by rw [hu e he]; omega) hl
    rwa [show 2 * m = k by omega] at this
  · subst hn
    exact upper_odd n (by omega) F hu hl

end Erdos644R6

namespace Erdos644

/-- **Erdős–Fon-Der-Flaass–Kostochka–Tuza.** For every `k ≥ 2`, `f(k, 6) = k`. -/
theorem erdos_644.variants.r_eq_six (k : ℕ) (hk : 2 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 6 2 = (k : ℕ∞) :=
  Erdos644R6.r_eq_six k hk

end Erdos644
