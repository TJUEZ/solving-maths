import FormalConjecturesUtil
import FormalConjectures.WrittenOnTheWallII.GraphConjecture326

/-!
# Written on the Wall II, Conjecture 326

Upstream statement: `FormalConjectures/WrittenOnTheWallII/GraphConjecture326.lean`
(google-deepmind/formal-conjectures, `main`, Dec 2026). The theorem statement is copied verbatim.

Let `I` be the set of edges with both ends of degree 2 and `M` a maximum matching. Every edge of
`I` meets an edge of `M`, and each edge of `M` meets at most three edges of `I`. As `3|M| ≤ |I|`,
each edge of `M` meets exactly three edges of `I`, and no edge of `I` meets two edges of `M`.
For `uv ∈ M` let `x`, `y` be the other neighbours of `u`, `v`. If `x ≠ y`, replacing `uv` by `ux`
and `vy` gives a larger matching. So `x = y`, and by connectedness the graph is a triangle.
-/

namespace WrittenOnTheWallII.GraphConjecture326

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

namespace Proof

/-- A finite edge matching gives a lower bound for the matching number. -/
lemma card_le_matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] (M : Finset (Sym2 α))
    (hM : G.IsEdgeMatching M) : (M.card : ℝ) ≤ G.matchingNumber := by
  classical
  let H : Subgraph G :=
    { verts := {v | ∃ e ∈ M, v ∈ e}
      Adj := fun a b => s(a, b) ∈ M
      adj_sub := fun {a b} h => hM.1 _ h
      edge_vert := fun {a b} h => ⟨_, h, Sym2.mem_mk_left a b⟩
      symm := ⟨fun a b h => by rwa [Sym2.eq_swap]⟩ }
  have hH : H.IsMatching := by
    rintro v ⟨e, he, hv⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
    refine ⟨w, he, fun w' hw' => ?_⟩
    rcases hM.2 _ he _ hw' with h | h
    · exact (Sym2.congr_right.1 h).symm
    · exact absurd ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ (h v)
  have hE : H.edgeSet = (M : Set (Sym2 α)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b => exact Iff.rfl
  unfold matchingNumber
  refine le_csSup ⟨Fintype.card α, ?_⟩ ⟨H, hH, ?_⟩
  · rintro _ ⟨K, hK, rfl⟩
    have := matching_card_bound G K hK
    have h2 : K.edgeSet.toFinset.card ≤ Fintype.card α := by omega
    exact Nat.cast_le.2 h2
  · have : H.edgeSet.toFinset = M := by
      ext e; rw [Set.mem_toFinset, hE, Finset.mem_coe]
    simp only
    rw [this]

section
variable (G : SimpleGraph α) [DecidableRel G.Adj]

/-- The edges with both ends of degree 2. -/
def I : Finset (Sym2 α) := internalEdges G (Finset.univ.filter fun v => G.degree v = 2)

lemma mem_I {u v : α} : s(u, v) ∈ I G ↔ G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2 := by
  simp [I, internalEdges, Finset.subset_iff]

/-- The edges of `I` at `v`. -/
def At (v : α) : Finset (Sym2 α) := (I G).filter fun g => v ∈ g

lemma At_subset (v : α) : At G v ⊆ G.incidenceFinset v := by
  intro g hg
  simp only [At, Finset.mem_filter] at hg
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hg.2
  rw [mem_incidenceFinset]
  exact ⟨(mem_I G).1 hg.1 |>.1, hg.2⟩

lemma card_At_le (v : α) : (At G v).card ≤ G.degree v := by
  rw [← card_incidenceFinset_eq_degree]
  exact Finset.card_le_card (At_subset G v)

lemma card_At_le_one {u v : α} (h : G.Adj u v) (hI : s(u, v) ∉ I G) : (At G u).card ≤ 1 := by
  rcases (At G u).eq_empty_or_nonempty with he | ⟨g, hg⟩
  · simp [he]
  · have hdeg : G.degree u = 2 := by
      simp only [At, Finset.mem_filter] at hg
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hg.2
      exact ((mem_I G).1 hg.1).2.1
    have hsub : At G u ⊆ (G.incidenceFinset u).erase s(u, v) := by
      intro g hg
      refine Finset.mem_erase.2 ⟨?_, At_subset G u hg⟩
      rintro rfl
      exact hI (Finset.mem_filter.1 hg).1
    have hmem : s(u, v) ∈ G.incidenceFinset u := by
      rw [mem_incidenceFinset]; exact ⟨h, Sym2.mem_mk_left _ _⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmem, card_incidenceFinset_eq_degree, hdeg] at this
    omega

/-- An edge meets at most three edges of `I`; with equality it lies in `I`, together with all edges
at its two ends. -/
lemma card_At_union {u v : α} (h : G.Adj u v) :
    (At G u ∪ At G v).card ≤ 3 ∧
      (3 ≤ (At G u ∪ At G v).card → s(u, v) ∈ I G ∧
        (∀ w, G.Adj u w → s(u, w) ∈ I G) ∧ ∀ w, G.Adj v w → s(v, w) ∈ I G) := by
  by_cases hI : s(u, v) ∈ I G
  · have hd := (mem_I G).1 hI
    have hinter : 1 ≤ (At G u ∩ At G v).card := by
      apply Finset.card_pos.2
      exact ⟨s(u, v), by simp [At, hI]⟩
    have hsum := Finset.card_union_add_card_inter (At G u) (At G v)
    have hu := card_At_le G u
    have hv := card_At_le G v
    rw [hd.2.1] at hu
    rw [hd.2.2] at hv
    refine ⟨by omega, fun h3 => ⟨hI, ?_, ?_⟩⟩
    · have : At G u = G.incidenceFinset u := by
        apply Finset.eq_of_subset_of_card_le (At_subset G u)
        rw [card_incidenceFinset_eq_degree, hd.2.1]; omega
      intro w hw
      have hm : s(u, w) ∈ At G u := by
        rw [this, mem_incidenceFinset]; exact ⟨hw, Sym2.mem_mk_left _ _⟩
      exact (Finset.mem_filter.1 hm).1
    · have : At G v = G.incidenceFinset v := by
        apply Finset.eq_of_subset_of_card_le (At_subset G v)
        rw [card_incidenceFinset_eq_degree, hd.2.2]; omega
      intro w hw
      have hm : s(v, w) ∈ At G v := by
        rw [this, mem_incidenceFinset]; exact ⟨hw, Sym2.mem_mk_left _ _⟩
      exact (Finset.mem_filter.1 hm).1
  · have hu := card_At_le_one G h hI
    have hv := card_At_le_one G h.symm (by rwa [Sym2.eq_swap])
    have := Finset.card_union_le (At G u) (At G v)
    exact ⟨by omega, fun h3 => by omega⟩

/-- The edges of `I` sharing a vertex with `e`. -/
def Near (e : Sym2 α) : Finset (Sym2 α) := (I G).filter fun g => ∃ v, v ∈ g ∧ v ∈ e

lemma Near_eq (u v : α) : Near G s(u, v) = At G u ∪ At G v := by
  ext g
  simp only [Near, At, Finset.mem_filter, Finset.mem_union, Sym2.mem_iff]
  constructor
  · rintro ⟨hg, w, hw, rfl | rfl⟩
    · exact Or.inl ⟨hg, hw⟩
    · exact Or.inr ⟨hg, hw⟩
  · rintro (⟨hg, hw⟩ | ⟨hg, hw⟩)
    · exact ⟨hg, u, hw, Or.inl rfl⟩
    · exact ⟨hg, v, hw, Or.inr rfl⟩

lemma card_Near_le {e : Sym2 α} (he : e ∈ G.edgeSet) : (Near G e).card ≤ 3 := by
  induction e using Sym2.ind with
  | _ a b => rw [Near_eq]; exact (card_At_union G he).1

/-- A degree-2 vertex has exactly one further neighbour. -/
lemma exists_other {u v : α} (h : G.Adj u v) (hd : G.degree u = 2) :
    ∃ x, x ≠ v ∧ G.Adj u x ∧ ∀ w, G.Adj u w → w = v ∨ w = x := by
  have hm : v ∈ G.neighborFinset u := by simpa using h
  have hc : ((G.neighborFinset u).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem hm, card_neighborFinset_eq_degree, hd]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc
  have hxm : x ∈ (G.neighborFinset u).erase v := by rw [hx]; exact Finset.mem_singleton_self x
  rw [Finset.mem_erase, mem_neighborFinset] at hxm
  refine ⟨x, hxm.1, hxm.2, fun w hw => ?_⟩
  by_cases hwv : w = v
  · exact Or.inl hwv
  · right
    have : w ∈ (G.neighborFinset u).erase v := by
      rw [Finset.mem_erase, mem_neighborFinset]; exact ⟨hwv, hw⟩
    rwa [hx, Finset.mem_singleton] at this

omit [Fintype α] [DecidableRel G.Adj] in
/-- Adding an edge whose ends are not covered. -/
lemma insert_matching {M : Finset (Sym2 α)} (hM : G.IsEdgeMatching M) {a b : α} (h : G.Adj a b)
    (ha : ∀ e ∈ M, a ∉ e) (hb : ∀ e ∈ M, b ∉ e) :
    G.IsEdgeMatching (insert s(a, b) M) ∧ (insert s(a, b) M).card = M.card + 1 := by
  have hdis : ∀ e ∈ M, ∀ v, v ∈ s(a, b) → v ∉ e := by
    intro e he v hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact ha e he
    · exact hb e he
  refine ⟨⟨?_, ?_⟩, Finset.card_insert_of_notMem fun hm => ha _ hm (Sym2.mem_mk_left _ _)⟩
  · intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact h
    · exact hM.1 e he
  · intro e he f hf
    rcases Finset.mem_insert.1 he with rfl | he <;> rcases Finset.mem_insert.1 hf with rfl | hf
    · exact Or.inl rfl
    · exact Or.inr fun v hv => hdis f hf v hv.1 hv.2
    · exact Or.inr fun v hv => hdis e he v hv.2 hv.1
    · exact hM.2 e he f hf

/-- The hypothesis of the conjecture forces a triangle. -/
theorem eq_triangle (h : G.Connected) (hn : 1 < Fintype.card α)
    (hG : 3 * G.matchingNumber ≤ ((I G).card : ℝ)) :
    ∃ u v x, G.Adj u v ∧ G.Adj u x ∧ G.Adj v x ∧ ∀ w, w = u ∨ w = v ∨ w = x := by
  classical
  -- a maximum matching
  obtain ⟨M, hMm, hMmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun M : Finset (Sym2 α) => G.IsEdgeMatching M) Finset.card
    ⟨∅, by simp [IsEdgeMatching]⟩
  have hM : G.IsEdgeMatching M := (Finset.mem_filter.1 hMm).2
  have hmax : ∀ N, G.IsEdgeMatching N → N.card ≤ M.card :=
    fun N hN => hMmax N (Finset.mem_filter.2 ⟨Finset.mem_univ _, hN⟩)
  have hcard : 3 * M.card ≤ (I G).card := by
    have := card_le_matchingNumber G M hM
    have : (3 * M.card : ℝ) ≤ (I G).card := by linarith
    exact_mod_cast this
  -- every edge meets `M`
  have hmeet : ∀ a b, G.Adj a b → ∃ e ∈ M, a ∈ e ∨ b ∈ e := by
    intro a b hab
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := insert_matching G hM hab (fun e he => (hcon e he).1)
      (fun e he => (hcon e he).2)
    have := hmax _ h1
    omega
  have hcover : ∀ g ∈ I G, ∃ e ∈ M, g ∈ Near G e := by
    intro g hg
    induction g using Sym2.ind with
    | _ a b =>
      obtain ⟨e, he, hab⟩ := hmeet a b ((mem_I G).1 hg).1
      refine ⟨e, he, Finset.mem_filter.2 ⟨hg, ?_⟩⟩
      rcases hab with ha | hb
      · exact ⟨a, Sym2.mem_mk_left _ _, ha⟩
      · exact ⟨b, Sym2.mem_mk_right _ _, hb⟩
  -- each edge of `M` accounts for exactly three edges of `I`, none of them shared
  have hcount : ∀ e ∈ M, ∀ T : Finset (Sym2 α),
      (∀ g ∈ Near G e, g ∈ T ∨ ∃ e' ∈ M, e' ≠ e ∧ g ∈ Near G e') → 3 ≤ T.card := by
    intro e he T hT
    have hsub : I G ⊆ (M.erase e).biUnion (Near G) ∪ T := by
      intro g hg
      obtain ⟨e', he', hge'⟩ := hcover g hg
      rw [Finset.mem_union, Finset.mem_biUnion]
      by_cases hee : e' = e
      · subst hee
        rcases hT g hge' with h1 | ⟨e'', h1, h2, h3⟩
        · exact Or.inr h1
        · exact Or.inl ⟨e'', Finset.mem_erase.2 ⟨h2, h1⟩, h3⟩
      · exact Or.inl ⟨e', Finset.mem_erase.2 ⟨hee, he'⟩, hge'⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : ((M.erase e).biUnion (Near G)).card ≤ (M.erase e).card * 3 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun e' he' =>
        card_Near_le G (hM.1 e' (Finset.mem_of_mem_erase he'))
    rw [Finset.card_erase_of_mem he] at h2
    have h3 : 0 < M.card := Finset.card_pos.2 ⟨e, he⟩
    omega
  have hprivate : ∀ e ∈ M, ∀ e' ∈ M, ∀ g ∈ Near G e, g ∈ Near G e' → e' = e := by
    intro e he e' he' g hg hg'
    by_contra hne
    have h3 := hcount e he ((Near G e).erase g) fun g' hgg => by
      by_cases hgg' : g' = g
      · exact Or.inr ⟨e', he', hne, hgg' ▸ hg'⟩
      · exact Or.inl (Finset.mem_erase.2 ⟨hgg', hgg⟩)
    rw [Finset.card_erase_of_mem hg] at h3
    have := card_Near_le G (hM.1 e he)
    omega
  -- pick an edge of `M`
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 hn
  obtain ⟨e, he⟩ : ∃ e, e ∈ M := by
    obtain ⟨a⟩ := h.nonempty
    obtain ⟨b, hab⟩ := h.preconnected.exists_adj_of_nontrivial a
    obtain ⟨e, he, -⟩ := hmeet a b hab
    exact ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
  have huv : G.Adj u v := hM.1 _ he
  have h3 := hcount _ he (Near G s(u, v)) fun g hg => Or.inl hg
  rw [Near_eq] at h3
  obtain ⟨hI, hIu, hIv⟩ := (card_At_union G huv).2 h3
  obtain ⟨-, hdu, hdv⟩ := (mem_I G).1 hI
  obtain ⟨x, hxv, hux, hu⟩ := exists_other G huv hdu
  obtain ⟨y, hyu, hvy, hv⟩ := exists_other G huv.symm hdv
  have hdx := ((mem_I G).1 (hIu x hux)).2.2
  -- `x` and `y` are not covered by `M`
  have hnx : ∀ e' ∈ M, x ∉ e' := by
    intro e' he' hx
    have := hprivate _ he e' he' s(u, x)
      (Finset.mem_filter.2 ⟨hIu x hux, u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
      (Finset.mem_filter.2 ⟨hIu x hux, x, Sym2.mem_mk_right _ _, hx⟩)
    rw [this, Sym2.mem_iff] at hx
    rcases hx with h1 | h1
    · exact hux.ne h1.symm
    · exact hxv h1
  have hny : ∀ e' ∈ M, y ∉ e' := by
    intro e' he' hy
    have := hprivate _ he e' he' s(v, y)
      (Finset.mem_filter.2 ⟨hIv y hvy, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩)
      (Finset.mem_filter.2 ⟨hIv y hvy, y, Sym2.mem_mk_right _ _, hy⟩)
    rw [this, Sym2.mem_iff] at hy
    rcases hy with h1 | h1
    · exact hyu h1
    · exact hvy.ne h1.symm
  have hxy : x = y := by
    by_contra hxy
    set N := M.erase s(u, v) with hN
    have hNM : G.IsEdgeMatching N :=
      ⟨fun e he => hM.1 e (Finset.mem_of_mem_erase he), fun e he f hf =>
        hM.2 e (Finset.mem_of_mem_erase he) f (Finset.mem_of_mem_erase hf)⟩
    have hNd : ∀ e' ∈ N, ∀ w, w ∈ s(u, v) → w ∉ e' := by
      intro e' he' w hw hw'
      rcases hM.2 _ he e' (Finset.mem_of_mem_erase he') with h1 | h1
      · exact (Finset.mem_erase.1 he').1 h1.symm
      · exact h1 w ⟨hw, hw'⟩
    obtain ⟨h1, h2⟩ := insert_matching G hNM hux
      (fun e' he' => hNd e' he' u (Sym2.mem_mk_left _ _))
      (fun e' he' => hnx e' (Finset.mem_of_mem_erase he'))
    obtain ⟨h1', h2'⟩ := insert_matching G h1 hvy
      (fun e' he' => by
        rcases Finset.mem_insert.1 he' with rfl | he'
        · rw [Sym2.mem_iff]; rintro (h | h)
          · exact huv.ne h.symm
          · exact hxv h.symm
        · exact hNd e' he' v (Sym2.mem_mk_right _ _))
      (fun e' he' => by
        rcases Finset.mem_insert.1 he' with rfl | he'
        · rw [Sym2.mem_iff]; rintro (h | h)
          · exact hyu h
          · exact hxy h.symm
        · exact hny e' (Finset.mem_of_mem_erase he'))
    have h4 := hmax _ h1'
    have h5 : N.card = M.card - 1 := Finset.card_erase_of_mem he
    have h6 : 0 < M.card := Finset.card_pos.2 ⟨_, he⟩
    omega
  subst hxy
  -- `{u, v, x}` is closed under adjacency
  obtain ⟨z, hzu, -, hx⟩ := exists_other G hux.symm hdx
  have hzv : z = v := by
    rcases hx v hvy.symm with h1 | h1
    · exact absurd h1 huv.ne.symm
    · exact h1.symm
  subst hzv
  refine ⟨u, z, x, huv, hux, hvy, fun w => ?_⟩
  have hclosed : ∀ a b, G.Adj a b → (a = u ∨ a = z ∨ a = x) → (b = u ∨ b = z ∨ b = x) := by
    rintro a b hab (rfl | rfl | rfl)
    · exact Or.inr (hu b hab)
    · rcases hv b hab with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
    · rcases hx b hab with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
  obtain ⟨p⟩ := h.preconnected u w
  have : ∀ a b, G.Walk a b → (a = u ∨ a = z ∨ a = x) → (b = u ∨ b = z ∨ b = x) := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hadj _ ih => exact fun ha => ih (hclosed _ _ hadj ha)
  exact this u w p (Or.inl rfl)

omit [Fintype α] in
/-- In a triangle every minimal total dominating set has two elements. -/
lemma card_eq_two {u v x : α} (huv : G.Adj u v) (hux : G.Adj u x) (hvx : G.Adj v x)
    (hall : ∀ w, w = u ∨ w = v ∨ w = x) {S : Finset α}
    (hS : IsMinimalTotalDominatingSet G S) : S.card = 2 := by
  have hcomplete : ∀ a b, a ≠ b → G.Adj a b := by
    intro a b hab
    rcases hall a with rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab
      | assumption
      | exact huv.symm
      | exact hux.symm
      | exact hvx.symm
  obtain ⟨a, haS, -⟩ := hS.1 u
  obtain ⟨b, hbS, hab⟩ := hS.1 a
  have hT : IsTotalDominatingSet G {a, b} := by
    intro w
    by_cases hw : w = a
    · exact ⟨b, by simp, hw ▸ hab⟩
    · exact ⟨a, by simp, hcomplete w a hw⟩
  have hsub : ({a, b} : Finset α) ⊆ S := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact haS
    · rwa [Finset.mem_singleton.1 hw]
  have hEq : ({a, b} : Finset α) = S := by
    by_contra hne
    exact hS.2 _ (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩) hT
  rw [← hEq, Finset.card_pair hab.ne]

end

end Proof

theorem conjecture326.proof (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 1 < Fintype.card α)
    (hG : 3 * G.matchingNumber ≤
      ((internalEdges G (Finset.univ.filter fun v => G.degree v = 2)).card : ℝ)) :
    IsWellTotallyDominated G := by
  obtain ⟨u, v, x, huv, hux, hvx, hall⟩ := Proof.eq_triangle G h hn hG
  intro S T hS hT
  rw [Proof.card_eq_two G huv hux hvx hall hS, Proof.card_eq_two G huv hux hvx hall hT]



end WrittenOnTheWallII.GraphConjecture326

/-- 与上游原题语句完全一致(由 Lean 核对)。 -/
example : type_of% @WrittenOnTheWallII.GraphConjecture326.conjecture326 := @WrittenOnTheWallII.GraphConjecture326.conjecture326.proof

#print axioms WrittenOnTheWallII.GraphConjecture326.conjecture326.proof
