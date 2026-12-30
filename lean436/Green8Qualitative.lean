import FormalConjectures.GreensOpenProblems.«8»

/-!
# Green's Open Problem 8: the qualitative removal lemma for `x + y = z`

This proves `Green8.green_8.variants.qualitative`: for every `η > 0` there is `ε > 0` such that
every `A ⊆ {1, …, N}` with at most `ε N²` solutions of `x + y = z` in `A` can be made sum-free by
deleting at most `η N` elements.

The result is [Gr05, Corollary 1.6] (B. Green, *A Szemerédi-type regularity lemma in abelian groups,
with applications*, GAFA 2005). The argument is the standard deduction from the triangle removal
lemma. It uses Mathlib's `SimpleGraph.TripartiteFromTriangles` and
`SimpleGraph.FarFromTriangleFree.le_card_cliqueFinset`, in the way Mathlib's proof of the corners
theorem does.

1. (`greedy`) Delete all three elements of some solution of `x + y = z`, and repeat. This gives a
   family `F` of solutions whose element sets are pairwise disjoint, such that `A` becomes sum-free
   after deleting at most `3 |F|` elements.
2. Let `M = 2N + 1`. The triangle indices `(x, x + a, x + a + b)` for `x ∈ ℤ/Mℤ` and `(a, b) ∈ F`
   are edge-disjoint (`explicitDisjoint`), and there are `M |F|` of them (`card_tri`). So if
   `|F| > ηN/3`, the tripartite graph they span is `η/81`-far from triangle-free, and by the
   triangle removal lemma it has at least `δ (3M)³` triangles, where
   `δ = triangleRemovalBound (η/81)`.
3. (`card_cliqueFinset_le`) Since `2N < M` there is no wrap-around, so every triangle of that graph
   comes from a solution of `x + y = z` in `A` and a base point: there are at most
   `M · schurCount A ≤ M δ N²` triangles. This contradicts step 2, so `|F| ≤ ηN/3`.

The same removal lemma was already formalized, by deleting edges of a Cayley-type graph with
`SimpleGraph.triangle_removal`, as `schur_removal` in `ChironTheCentaur/formal-conjectures-proofs`
(`FormalConjecturesProofs/Erdos748CameronErdosFC.lean`) and in `lefttosolve2/open-math-agents`
(`proofs/Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown.lean`). No code was taken from
either; the argument here is different.
-/

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles Sum3

namespace G8

/-- The elements `a`, `b`, `a + b` of the solution `(a, b)` of `x + y = z`. -/
def lab (p : ℕ × ℕ) : Finset ℕ := {p.1, p.2, p.1 + p.2}

lemma mem_lab {p : ℕ × ℕ} {x : ℕ} : x ∈ lab p ↔ x = p.1 ∨ x = p.2 ∨ x = p.1 + p.2 := by
  simp [lab]

/-- If `B ⊆ A` is sum-free then `minDeletions A ≤ |A| - |B|`. -/
lemma minDeletions_le {A B : Finset ℕ} (hBA : B ⊆ A) (hB : Green8.schurCount B = 0) :
    Green8.minDeletions A ≤ A.card - B.card := by
  unfold Green8.minDeletions
  have : B.card ≤ (A.powerset.filter (fun B ↦ Green8.schurCount B = 0)).sup Finset.card :=
    le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hBA, hB⟩)
  omega

/-- Step 1: a greedy family of solutions with pairwise disjoint element sets. -/
theorem greedy (A : Finset ℕ) : ∃ F : Finset (ℕ × ℕ),
    (∀ p ∈ F, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 ∈ A) ∧
    (∀ p ∈ F, ∀ q ∈ F, ∀ x, x ∈ lab p → x ∈ lab q → p = q) ∧
    ∃ B ⊆ A, Green8.schurCount B = 0 ∧ A.card ≤ B.card + 3 * F.card := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases h : Green8.schurCount A = 0
    · exact ⟨∅, by simp, by simp, A, subset_rfl, h, by simp⟩
    · obtain ⟨p, hp⟩ : ((A.product A).filter (fun p ↦ p.1 + p.2 ∈ A)).Nonempty :=
        nonempty_iff_ne_empty.mpr (fun h' ↦ h (by rw [Green8.schurCount, h', card_empty]))
      obtain ⟨hp12, h3⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hp12
      have hss : A \ lab p ⊂ A := by
        refine ⟨sdiff_subset, fun hsub ↦ ?_⟩
        exact (mem_sdiff.mp (hsub h1)).2 (mem_lab.mpr (Or.inl rfl))
      obtain ⟨F, hFA, hFd, B, hBA, hB0, hcard⟩ := ih _ hss
      have hFlab : ∀ q ∈ F, ∀ x ∈ lab q, x ∈ A \ lab p := by
        intro q hq x hx
        obtain ⟨g1, g2, g3⟩ := hFA q hq
        rcases mem_lab.mp hx with rfl | rfl | rfl <;> assumption
      have hpF : p ∉ F := fun hpF ↦
        (mem_sdiff.mp (hFlab p hpF p.1 (mem_lab.mpr (Or.inl rfl)))).2 (mem_lab.mpr (Or.inl rfl))
      refine ⟨insert p F, ?_, ?_, B, hBA.trans sdiff_subset, hB0, ?_⟩
      · intro q hq
        rcases mem_insert.mp hq with e | hqF
        · rw [e]
          exact ⟨h1, h2, h3⟩
        · obtain ⟨g1, g2, g3⟩ := hFA q hqF
          exact ⟨(mem_sdiff.mp g1).1, (mem_sdiff.mp g2).1, (mem_sdiff.mp g3).1⟩
      · intro q hq q' hq' x hx hx'
        rcases mem_insert.mp hq with e | hqF <;> rcases mem_insert.mp hq' with e' | hq'F
        · rw [e, e']
        · rw [e] at hx
          exact absurd hx (mem_sdiff.mp (hFlab q' hq'F x hx')).2
        · rw [e'] at hx'
          exact absurd hx' (mem_sdiff.mp (hFlab q hqF x hx)).2
        · exact hFd q hqF q' hq'F x hx hx'
      · rw [card_insert_of_notMem hpF]
        have h4 : A.card ≤ (A \ lab p).card + (lab p).card := card_le_card_sdiff_add_card
        have h5 : (lab p).card ≤ 3 := card_le_three
        omega

section Graph

variable {M : ℕ} [NeZero M]

/-- The triangle indices `(x, x + a, x + a + b)` for `x : ZMod M` and `(a, b) ∈ F`. -/
def tri (M : ℕ) [NeZero M] (F : Finset (ℕ × ℕ)) : Finset (ZMod M × ZMod M × ZMod M) :=
  (univ ×ˢ F).image fun q ↦
    (q.1, q.1 + (q.2.1 : ZMod M), q.1 + (q.2.1 : ZMod M) + (q.2.2 : ZMod M))

lemma mem_tri {F : Finset (ℕ × ℕ)} {x y z : ZMod M} :
    (x, y, z) ∈ tri M F ↔
      ∃ p ∈ F, y = x + (p.1 : ZMod M) ∧ z = x + (p.1 : ZMod M) + (p.2 : ZMod M) := by
  constructor
  · intro h
    obtain ⟨⟨x', p⟩, hp, he⟩ := mem_image.mp h
    obtain ⟨-, hp⟩ := mem_product.mp hp
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨p, hp, rfl, rfl⟩
  · rintro ⟨p, hp, rfl, rfl⟩
    exact mem_image.mpr ⟨(x, p), mem_product.mpr ⟨mem_univ _, hp⟩, rfl⟩

omit [NeZero M] in
lemma natCast_inj {a b : ℕ} (ha : a < M) (hb : b < M) (h : (a : ZMod M) = (b : ZMod M)) :
    a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

/-- The explicit triangles are edge-disjoint. -/
lemma explicitDisjoint {F : Finset (ℕ × ℕ)} (hlt : ∀ p ∈ F, p.1 + p.2 < M)
    (hd : ∀ p ∈ F, ∀ q ∈ F, ∀ x, x ∈ lab p → x ∈ lab q → p = q) :
    ExplicitDisjoint (tri M F) where
  inj₀ := by
    intro a b c a' h h'
    obtain ⟨p, hp, hb, hc⟩ := mem_tri.mp h
    obtain ⟨q, hq, hb', hc'⟩ := mem_tri.mp h'
    have h2 : p.2 = q.2 := natCast_inj (M := M) (a := p.2) (b := q.2)
      (by have := hlt p hp; omega) (by have := hlt q hq; omega)
      (by linear_combination hc' - hb' - hc + hb)
    obtain rfl := hd p hp q hq p.2 (mem_lab.mpr (Or.inr (Or.inl rfl)))
      (mem_lab.mpr (Or.inr (Or.inl h2)))
    linear_combination hb' - hb
  inj₁ := by
    intro a b c b' h h'
    obtain ⟨p, hp, hb, hc⟩ := mem_tri.mp h
    obtain ⟨q, hq, hb', hc'⟩ := mem_tri.mp h'
    have h2 : p.1 + p.2 = q.1 + q.2 :=
      natCast_inj (M := M) (a := p.1 + p.2) (b := q.1 + q.2) (hlt p hp) (hlt q hq)
        (by push_cast; linear_combination hc' - hc)
    obtain rfl := hd p hp q hq (p.1 + p.2) (mem_lab.mpr (Or.inr (Or.inr rfl)))
      (mem_lab.mpr (Or.inr (Or.inr h2)))
    linear_combination hb - hb'
  inj₂ := by
    intro a b c c' h h'
    obtain ⟨p, hp, hb, hc⟩ := mem_tri.mp h
    obtain ⟨q, hq, hb', hc'⟩ := mem_tri.mp h'
    have h2 : p.1 = q.1 := natCast_inj (M := M) (a := p.1) (b := q.1)
      (by have := hlt p hp; omega) (by have := hlt q hq; omega)
      (by linear_combination hb' - hb)
    obtain rfl := hd p hp q hq p.1 (mem_lab.mpr (Or.inl rfl)) (mem_lab.mpr (Or.inl h2))
    linear_combination hc - hc'

/-- There are `M |F|` explicit triangles. -/
lemma card_tri {F : Finset (ℕ × ℕ)} (hlt : ∀ p ∈ F, p.1 + p.2 < M)
    (hd : ∀ p ∈ F, ∀ q ∈ F, ∀ x, x ∈ lab p → x ∈ lab q → p = q) :
    #(tri M F) = M * #F := by
  rw [tri, card_image_of_injOn, card_product, card_univ, ZMod.card]
  rintro ⟨x, p⟩ hp ⟨x', q⟩ hq h
  rw [mem_coe, mem_product] at hp hq
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h1, -⟩ := h
  have : p.1 = q.1 := natCast_inj (M := M) (a := p.1) (b := q.1)
    (by have := hlt p hp.2; omega) (by have := hlt q hq.2; omega) (add_left_cancel h1)
  obtain rfl := hd p hp.2 q hq.2 p.1 (mem_lab.mpr (Or.inl rfl)) (mem_lab.mpr (Or.inl this))
  rfl

/-- Every triangle of the graph comes from a solution of `x + y = z` in `A` and a base point. -/
lemma card_cliqueFinset_le {N : ℕ} {A : Finset ℕ} {F : Finset (ℕ × ℕ)} (hM : 2 * N < M)
    (hA : A ⊆ Finset.Icc 1 N) (hFA : ∀ p ∈ F, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 ∈ A) :
    #((graph (tri M F)).cliqueFinset 3) ≤ M * Green8.schurCount A := by
  have hle : ∀ a ∈ A, a ≤ N := fun a ha ↦ (mem_Icc.mp (hA ha)).2
  let φ : ZMod M × (ℕ × ℕ) → Finset (ZMod M ⊕ ZMod M ⊕ ZMod M) := fun q ↦
    {in₀ q.1, in₁ (q.1 + (q.2.1 : ZMod M)), in₂ (q.1 + (q.2.1 : ZMod M) + (q.2.2 : ZMod M))}
  have hsub : (graph (tri M F)).cliqueFinset 3 ⊆
      (univ ×ˢ (A.product A).filter (fun p ↦ p.1 + p.2 ∈ A)).image φ := by
    intro s hs
    rw [mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := hs
    obtain ⟨x, y, z, hxyz, hxy, hxz, hyz⟩ := graph_triple huv huw hvw
    obtain ⟨c', hc'⟩ := TripartiteFromTriangles.Graph.in₀₁_iff.mp hxy
    obtain ⟨b', hb'⟩ := TripartiteFromTriangles.Graph.in₀₂_iff.mp hxz
    obtain ⟨a', ha'⟩ := TripartiteFromTriangles.Graph.in₁₂_iff.mp hyz
    obtain ⟨p, hp, hp1, -⟩ := mem_tri.mp hc'
    obtain ⟨q, hq, hq1, hq2⟩ := mem_tri.mp ha'
    obtain ⟨r, hr, -, hr2⟩ := mem_tri.mp hb'
    obtain ⟨hp1A, -, -⟩ := hFA p hp
    obtain ⟨-, hq2A, -⟩ := hFA q hq
    obtain ⟨-, -, hr3A⟩ := hFA r hr
    have hsum : p.1 + q.2 = r.1 + r.2 :=
      natCast_inj (M := M) (a := p.1 + q.2) (b := r.1 + r.2)
        (by have := hle _ hp1A; have := hle _ hq2A; omega) (by have := hle _ hr3A; omega)
        (by push_cast; linear_combination hq1 - hp1 - hq2 + hr2)
    have hz : z = x + (p.1 : ZMod M) + (q.2 : ZMod M) := by
      linear_combination hq2 - hq1 + hp1
    refine mem_image.mpr ⟨(x, (p.1, q.2)), mem_product.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · refine mem_filter.mpr ⟨mem_product.mpr ⟨hp1A, hq2A⟩, ?_⟩
      show p.1 + q.2 ∈ A
      rw [hsum]
      exact hr3A
    · rw [← hxyz, hz, hp1]
  calc #((graph (tri M F)).cliqueFinset 3)
      ≤ #((univ ×ˢ (A.product A).filter (fun p ↦ p.1 + p.2 ∈ A)).image φ) := card_le_card hsub
    _ ≤ #(univ ×ˢ (A.product A).filter (fun p ↦ p.1 + p.2 ∈ A)) := card_image_le
    _ = M * Green8.schurCount A := by
      rw [card_product, card_univ, ZMod.card]
      rfl

end Graph

/-- **Green's Open Problem 8, qualitative version** [Gr05, Corollary 1.6]. -/
theorem qualitative : ∀ η > (0 : ℝ), ∃ ε > (0 : ℝ), Green8.RemovalBound ε η := by
  intro η hη
  have hε' : (0 : ℝ) < η / 81 := by positivity
  refine ⟨triangleRemovalBound (η / 81), triangleRemovalBound_pos hε', ?_⟩
  intro N A hN hA hcount
  obtain ⟨F, hFA, hFd, B, hBA, hB0, hcard⟩ := greedy A
  have hdel : (Green8.minDeletions A : ℝ) ≤ 3 * F.card := by
    have h1 := minDeletions_le hBA hB0
    have h2 : Green8.minDeletions A ≤ 3 * F.card := by omega
    exact_mod_cast h2
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * N + 1 := ⟨_, rfl⟩
  have : NeZero M := ⟨by omega⟩
  have hle : ∀ a ∈ A, a ≤ N := fun a ha ↦ (mem_Icc.mp (hA ha)).2
  have hlt : ∀ p ∈ F, p.1 + p.2 < M := fun p hp ↦ by
    have := hle _ (hFA p hp).2.2
    omega
  have := explicitDisjoint hlt hFd
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM3N : (M : ℝ) ≤ 3 * N := by exact_mod_cast (show M ≤ 3 * N by omega)
  have hNM : (N : ℝ) ≤ M := by exact_mod_cast (show N ≤ M by omega)
  have hF : η * N < 3 * F.card := lt_of_lt_of_le hcon hdel
  have hfar : (graph (tri M F)).FarFromTriangleFree (η / 81) := by
    refine farFromTriangleFree _ ?_
    rw [card_tri hlt hFd]
    simp only [ZMod.card]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hM3N) (mul_pos hη hMpos).le,
      mul_pos (sub_pos.mpr hF) hMpos]
  have h1 := hfar.le_card_cliqueFinset
  have h2 := card_cliqueFinset_le (M := M) (by omega) hA hFA
  simp only [Fintype.card_sum, ZMod.card] at h1
  push_cast at h1
  have h2' : (#((graph (tri M F)).cliqueFinset 3) : ℝ) ≤ M * Green8.schurCount A := by
    exact_mod_cast h2
  have hδ := triangleRemovalBound_pos hε'
  have key : triangleRemovalBound (η / 81) * ((M : ℝ) + (M + M)) ^ 3 ≤
      M * (triangleRemovalBound (η / 81) * N ^ 2) :=
    h1.trans (h2'.trans (mul_le_mul_of_nonneg_left hcount hMpos.le))
  have hN2 : (N : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNM 2
  have h3 : (M : ℝ) * (triangleRemovalBound (η / 81) * N ^ 2) ≤
      M * (triangleRemovalBound (η / 81) * M ^ 2) := by gcongr
  have h4 : 0 < triangleRemovalBound (η / 81) * (M : ℝ) ^ 3 := by positivity
  nlinarith

end G8

example : type_of% @Green8.green_8.variants.qualitative := G8.qualitative

#print axioms G8.qualitative
