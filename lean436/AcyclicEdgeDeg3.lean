import FormalConjectures.Paper.AcyclicEdgeColoringConjecture

/-!
Every finite graph with maximum degree at most 3 has an acyclic edge colouring with `Δ + 2` colours.

Idea. Remove an edge `uv`, colour the rest by induction, and put `uv` back. A colour `c` that is
missing at `u` and `v` fails only if some path from `u` to `v` alternates between `c` and a colour
`a` present at both ends. If all free colours fail, the neighbours of `u` and `v` are saturated, and
either one recolouring frees a colour, or swapping the two other colours at `u` works, because an
alternating path has only two ends.
-/

open SimpleGraph Finset
open scoped Classical

namespace AEC

variable {V : Type*} {k : ℕ}

/-- The subgraph of the edges with colour `p` or `q`. -/
def sub (G : SimpleGraph V) (e : Sym2 V → Fin k) (p q : Fin k) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (e s(x, y) = p ∨ e s(x, y) = q)
  symm := ⟨fun x y (h : G.Adj x y ∧ (e s(x, y) = p ∨ e s(x, y) = q)) =>
    show G.Adj y x ∧ (e s(y, x) = p ∨ e s(y, x) = q) from ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun x (h : G.Adj x x ∧ _) => G.loopless.irrefl x h.1⟩

structure Good (G : SimpleGraph V) (e : Sym2 V → Fin k) : Prop where
  proper : ∀ x y z, G.Adj x y → G.Adj x z → e s(x, y) = e s(x, z) → y = z
  acyc : ∀ p q, (sub G e p q).IsAcyclic

lemma sub_comm (G : SimpleGraph V) (e : Sym2 V → Fin k) (p q : Fin k) :
    sub G e p q = sub G e q p := by
  ext x y; simp only [sub]; tauto

lemma Good.mono {G H : SimpleGraph V} {e : Sym2 V → Fin k} (h : Good G e) (hle : H ≤ G) :
    Good H e :=
  ⟨fun x y z a b c => h.proper x y z (hle a) (hle b) c,
   fun p q => (h.acyc p q).anti (by rintro x y ⟨h1, h2⟩; exact ⟨hle h1, h2⟩)⟩

lemma closed {G : SimpleGraph V} (S : V → Prop) (hS : ∀ x y, S x → G.Adj x y → S y) {u v : V}
    (hu : S u) (h : G.Reachable u v) : S v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | cons a _ ih => exact ih (hS _ _ hu a)

/-- Adding an edge `uv` with colour `c`. -/
lemma Good.ext {K : SimpleGraph V} {e : Sym2 V → Fin k} (h : Good K e) {u v : V} {c : Fin k}
    (huv : u ≠ v) (hu : ∀ w, K.Adj u w → e s(u, w) ≠ c)
    (hv : ∀ w, K.Adj v w → e s(v, w) ≠ c) (hr : ∀ p, ¬ (sub K e p c).Reachable u v) :
    Good (K ⊔ edge u v) (Function.update e s(u, v) c) := by
  have key : ∀ x y, (K ⊔ edge u v).Adj x y → s(x, y) = s(u, v) ∨
      (s(x, y) ≠ s(u, v) ∧ K.Adj x y ∧ Function.update e s(u, v) c s(x, y) = e s(x, y)) := by
    intro x y hxy
    by_cases hs : s(x, y) = s(u, v)
    · exact .inl hs
    · refine .inr ⟨hs, ?_, Function.update_of_ne hs _ _⟩
      rcases hxy with h1 | h1
      · exact h1
      · rw [edge_adj] at h1
        exact absurd (by rw [Sym2.eq_iff]; exact h1.1) hs
  refine ⟨?_, ?_⟩
  · intro x y z hy hz hc
    rcases key x y hy with h1 | ⟨h1, k1, e1⟩ <;> rcases key x z hz with h2 | ⟨h2, k2, e2⟩
    · rcases Sym2.eq_iff.1 (h1.trans h2.symm) with h3 | h3
      · exact h3.2
      · exact h3.2.trans h3.1
    · rw [h1, Function.update_self, e2] at hc
      rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hc.symm (hu z k2)
      · exact absurd hc.symm (hv z k2)
    · rw [h2, Function.update_self, e1] at hc
      rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hc (hu y k1)
      · exact absurd hc (hv y k1)
    · rw [e1, e2] at hc; exact h.proper x y z k1 k2 hc
  · have main : ∀ p, (sub (K ⊔ edge u v) (Function.update e s(u, v) c) p c).IsAcyclic := by
      intro p
      refine IsAcyclic.anti (G' := sub K e p c ⊔ edge u v) ?_ ((h.acyc p c).sup_edge_of_not_reachable (hr p))
      intro x y ⟨hxy, hc⟩
      rcases key x y hxy with h1 | ⟨h1, k1, e1⟩
      · right; rw [edge_adj]
        refine ⟨Sym2.eq_iff.1 h1, ?_⟩
        exact hxy.ne
      · left; exact ⟨k1, by rwa [e1] at hc⟩
    intro p q
    by_cases hq : q = c
    · subst hq; exact main p
    by_cases hp : p = c
    · subst hp; rw [sub_comm]; exact main q
    refine IsAcyclic.anti (G' := sub K e p q) ?_ (h.acyc p q)
    intro x y ⟨hxy, hc⟩
    rcases key x y hxy with h1 | ⟨h1, k1, e1⟩
    · rw [h1, Function.update_self] at hc
      rcases hc with hc | hc
      · exact absurd hc.symm hp
      · exact absurd hc.symm hq
    · exact ⟨k1, by rwa [e1] at hc⟩

/-- A vertex with none of the two colours is isolated in the two-coloured graph. -/
lemma isolated {K : SimpleGraph V} {e : Sym2 V → Fin k} {u v : V} {p c : Fin k} (huv : u ≠ v)
    (h : ∀ w, K.Adj u w → e s(u, w) ≠ p ∧ e s(u, w) ≠ c) : ¬ (sub K e p c).Reachable u v := by
  intro hr
  refine huv (closed (fun x => x = u) ?_ rfl hr).symm
  rintro x y rfl ⟨h1, h2⟩
  exact absurd h2 (by have := h y h1; tauto)

/-- Changing the colour of `uw` to `d`, when the other colours at `u` and `w` are disjoint. -/
lemma Good.recol {K : SimpleGraph V} {e : Sym2 V → Fin k} (h : Good K e) {u w : V} {d : Fin k}
    (huw : K.Adj u w) (h1 : ∀ z, K.Adj u z → z ≠ w → e s(u, z) ≠ d)
    (h2 : ∀ z, K.Adj w z → z ≠ u → e s(w, z) ≠ d)
    (h3 : ∀ z z', K.Adj u z → z ≠ w → K.Adj w z' → z' ≠ u → e s(u, z) ≠ e s(w, z')) :
    Good K (Function.update e s(u, w) d) := by
  have hK : K.deleteEdges {s(u, w)} ⊔ edge u w = K := by
    ext x y
    simp only [sup_adj, deleteEdges_adj, edge_adj, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩)
      exacts [h.1, huw, huw.symm]
    · intro hxy
      by_cases hs : s(x, y) = s(u, w)
      · exact .inr ⟨Sym2.eq_iff.1 hs, hxy.ne⟩
      · exact .inl ⟨hxy, hs⟩
  have hu : ∀ z, (K.deleteEdges {s(u, w)}).Adj u z → K.Adj u z ∧ z ≠ w := by
    intro z hz
    rw [deleteEdges_adj] at hz
    exact ⟨hz.1, by rintro rfl; exact hz.2 rfl⟩
  have hw : ∀ z, (K.deleteEdges {s(u, w)}).Adj w z → K.Adj w z ∧ z ≠ u := by
    intro z hz
    rw [deleteEdges_adj] at hz
    exact ⟨hz.1, by rintro rfl; exact hz.2 Sym2.eq_swap⟩
  rw [← hK]
  refine (h.mono (deleteEdges_le _)).ext huw.ne (fun z hz => h1 z (hu z hz).1 (hu z hz).2)
    (fun z hz => h2 z (hw z hz).1 (hw z hz).2) fun p hr => ?_
  by_cases hp : ∃ z, (K.deleteEdges {s(u, w)}).Adj u z ∧ e s(u, z) = p
  · obtain ⟨z, hz, rfl⟩ := hp
    refine isolated huw.ne.symm (fun z' hz' => ⟨?_, h2 z' (hw z' hz').1 (hw z' hz').2⟩) hr.symm
    exact (h3 z z' (hu z hz).1 (hu z hz).2 (hw z' hz').1 (hw z' hz').2).symm
  · push Not at hp
    exact isolated huw.ne (fun z hz => ⟨hp z hz, h1 z (hu z hz).1 (hu z hz).2⟩) hr

/-- Colours present at `x`. -/
noncomputable def C (K : SimpleGraph V) (e : Sym2 V → Fin k) (x : V) : Finset (Fin k) :=
  univ.filter fun c => ∃ w, K.Adj x w ∧ e s(x, w) = c

lemma mem_C {K : SimpleGraph V} {e : Sym2 V → Fin k} {x : V} {c : Fin k} :
    c ∈ C K e x ↔ ∃ w, K.Adj x w ∧ e s(x, w) = c := by simp [C]

lemma card_C [Finite V] (K : SimpleGraph V) (e : Sym2 V → Fin k) (x : V) :
    #(C K e x) ≤ (K.neighborSet x).ncard := by
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard (t := (fun w => e s(x, w)) '' K.neighborSet x) ?_
    (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  intro c hc
  obtain ⟨w, h1, h2⟩ := mem_C.1 (mem_coe.1 hc)
  exact ⟨w, h1, h2⟩

/-- The first two steps of an alternating path. -/
lemma second {K : SimpleGraph V} {e : Sym2 V → Fin k} (h : Good K e) {u v : V} {p c : Fin k}
    (huv : u ≠ v) (hn : ¬ K.Adj u v) (hc : c ∉ C K e u) (hr : (sub K e p c).Reachable u v) :
    ∃ w, K.Adj u w ∧ e s(u, w) = p ∧ c ∈ C K e w := by
  by_contra hcon
  push Not at hcon
  have := closed (fun x => x = u ∨ (K.Adj u x ∧ e s(u, x) = p)) ?_ (.inl rfl) hr
  · rcases this with h1 | h1
    · exact huv h1.symm
    · exact hn h1.1
  · rintro x y (rfl | ⟨h1, h2⟩) ⟨h3, h4⟩
    · rcases h4 with h4 | h4
      · exact .inr ⟨h3, h4⟩
      · exact absurd (mem_C.2 ⟨y, h3, h4⟩) hc
    · rcases h4 with h4 | h4
      · left
        refine h.proper x y u h3 h1.symm ?_
        rw [h4, Sym2.eq_swap, h2]
      · exact absurd (mem_C.2 ⟨y, h3, h4⟩) (hcon x h1 h2)

/-- In a graph of maximum degree at most 2, a component has at most two leaves. -/
lemma three_leaves {L : SimpleGraph V} {u v w : V}
    (hdeg : ∀ x a b c, L.Adj x a → L.Adj x b → L.Adj x c → a = b ∨ a = c ∨ b = c)
    (hu : ∀ a b, L.Adj u a → L.Adj u b → a = b) (hv : ∀ a b, L.Adj v a → L.Adj v b → a = b)
    (hw : ∀ a b, L.Adj w a → L.Adj w b → a = b) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h : L.Reachable u v) : ¬ L.Reachable u w := by
  intro h'
  obtain ⟨p, hp⟩ := h.exists_isPath
  have hlen : 0 < p.length := by
    rcases Nat.eq_zero_or_pos p.length with h0 | h0
    · exact absurd (Walk.eq_of_length_eq_zero h0) huv
    · exact h0
  have inj : ∀ i j, i ≤ p.length → j ≤ p.length → p.getVert i = p.getVert j → i = j :=
    fun i j hi hj hij => hp.getVert_injOn hi hj hij
  have hS := closed (fun x => ∃ i ≤ p.length, p.getVert i = x) ?_ ⟨0, by omega, by simp⟩ h'
  · obtain ⟨i, hi, hiw⟩ := hS
    have h0 : i ≠ 0 := by rintro rfl; simp at hiw; exact huw hiw
    have hl : i ≠ p.length := by rintro rfl; simp at hiw; exact hvw hiw
    have a1 := p.adj_getVert_succ (i := i - 1) (by omega)
    have a2 := p.adj_getVert_succ (i := i) (by omega)
    rw [show i - 1 + 1 = i by omega] at a1
    rw [hiw] at a1 a2
    have := inj _ _ (by omega) (by omega) (hw _ _ a1.symm a2)
    omega
  · rintro x y ⟨i, hi, rfl⟩ hxy
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · have a2 := p.adj_getVert_succ (i := 0) hlen
      rw [Walk.getVert_zero] at a2 hxy
      exact ⟨1, by omega, hu _ _ a2 hxy⟩
    have a1 := p.adj_getVert_succ (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at a1
    rcases Nat.lt_or_ge i p.length with hl | hl
    · have a2 := p.adj_getVert_succ (i := i) hl
      rcases hdeg _ _ _ _ a1.symm a2 hxy with h1 | h1 | h1
      · have := inj _ _ (by omega) (by omega) h1; omega
      · exact ⟨i - 1, by omega, h1⟩
      · exact ⟨i + 1, by omega, h1⟩
    · obtain rfl : i = p.length := by omega
      rw [Walk.getVert_length] at a1 hxy
      exact ⟨p.length - 1, by omega, hv _ _ a1.symm hxy⟩

/-- Every colour free at `u` and `v` is blocked, for every good colouring of `K`. -/
def Stuck (K : SimpleGraph V) (k : ℕ) (u v : V) : Prop :=
  ∀ e : Sym2 V → Fin k, Good K e → ∀ c, c ∉ C K e u → c ∉ C K e v →
    ∃ p, (sub K e p c).Reachable u v

/-- What a blocked colour gives. -/
lemma blocked {K : SimpleGraph V} {e : Sym2 V → Fin k} (h : Good K e) {u v : V} {p c : Fin k}
    (huv : u ≠ v) (hn : ¬ K.Adj u v) (hu : c ∉ C K e u) (hv : c ∉ C K e v)
    (hr : (sub K e p c).Reachable u v) : p ∈ C K e u ∧ p ∈ C K e v ∧
      (∀ w, K.Adj u w → e s(u, w) = p → c ∈ C K e w) ∧
      (∀ w, K.Adj v w → e s(v, w) = p → c ∈ C K e w) := by
  obtain ⟨w, h1, h2, h3⟩ := second h huv hn hu hr
  obtain ⟨w', h1', h2', h3'⟩ := second h huv.symm (fun a => hn a.symm) hv hr.symm
  refine ⟨mem_C.2 ⟨w, h1, h2⟩, mem_C.2 ⟨w', h1', h2'⟩, fun z hz hzp => ?_, fun z hz hzp => ?_⟩
  · rwa [h.proper u z w hz h1 (hzp.trans h2.symm)]
  · rwa [h.proper v z w' hz h1' (hzp.trans h2'.symm)]

lemma mem_C_symm {K : SimpleGraph V} {e : Sym2 V → Fin k} {x w : V} {c : Fin k}
    (h : K.Adj x w) (hc : e s(x, w) = c) : c ∈ C K e w :=
  mem_C.2 ⟨x, h.symm, by rw [Sym2.eq_swap]; exact hc⟩

/-- Recolouring in terms of colour sets: `uw` has colour `a`. -/
lemma Good.recol' {K : SimpleGraph V} {e : Sym2 V → Fin k} (h : Good K e) {u w : V} {a d : Fin k}
    (huw : K.Adj u w) (ha : e s(u, w) = a) (h1 : d ∉ (C K e u).erase a)
    (h2 : d ∉ (C K e w).erase a) (h3 : Disjoint ((C K e u).erase a) ((C K e w).erase a)) :
    Good K (Function.update e s(u, w) d) := by
  have hu : ∀ z, K.Adj u z → z ≠ w → e s(u, z) ∈ (C K e u).erase a := fun z hz hne =>
    mem_erase.2 ⟨fun hh => hne (h.proper u z w hz huw (hh.trans ha.symm)), mem_C.2 ⟨z, hz, rfl⟩⟩
  have hw : ∀ z, K.Adj w z → z ≠ u → e s(w, z) ∈ (C K e w).erase a := fun z hz hne =>
    mem_erase.2 ⟨fun hh => hne (h.proper w z u hz huw.symm
      (hh.trans (by rw [Sym2.eq_swap]; exact ha.symm))), mem_C.2 ⟨z, hz, rfl⟩⟩
  refine h.recol huw (fun z hz hne hh => h1 (hh ▸ hu z hz hne))
    (fun z hz hne hh => h2 (hh ▸ hw z hz hne)) fun z z' hz hne hz' hne' hh => ?_
  exact disjoint_left.1 h3 (hu z hz hne) (hh ▸ hw z' hz' hne')

section five

variable {K : SimpleGraph V} {u v : V}

/-- At most one common colour. -/
lemma step1 (hs : Stuck K 5 u v) (huv : u ≠ v) (hn : ¬ K.Adj u v)
    (h3 : ∀ (e : Sym2 V → Fin 5) x, #(C K e x) ≤ 3)
    (hu2 : ∀ e : Sym2 V → Fin 5, #(C K e u) ≤ 2) (hv2 : ∀ e : Sym2 V → Fin 5, #(C K e v) ≤ 2)
    {e : Sym2 V → Fin 5} (h : Good K e)
    (hcom : ∀ p q, p ∈ C K e u → p ∈ C K e v → q ∈ C K e u → q ∈ C K e v → p = q) : False := by
  set A := C K e u with hA
  set B := C K e v with hB
  have hun := card_union_add_card_inter A B
  have hAle := hu2 e
  have hBle := hv2 e
  rw [← hA] at hAle
  rw [← hB] at hBle
  have hcompl : #(A ∪ B)ᶜ = 5 - #(A ∪ B) := by rw [card_compl]; simp
  have hbl : ∀ c, c ∉ A → c ∉ B → ∃ p, (sub K e p c).Reachable u v := hs e h
  obtain ⟨c0, hc0⟩ : (A ∪ B)ᶜ.Nonempty := by rw [← card_pos]; omega
  simp only [mem_compl, mem_union, not_or] at hc0
  obtain ⟨a, ha⟩ := hbl c0 hc0.1 hc0.2
  obtain ⟨haA, haB, -, -⟩ := blocked h huv hn hc0.1 hc0.2 ha
  replace haA : a ∈ A := haA
  replace haB : a ∈ B := haB
  have hall : ∀ c, c ∉ A → c ∉ B → (sub K e a c).Reachable u v := by
    intro c h1 h2
    obtain ⟨p, hp⟩ := hbl c h1 h2
    obtain ⟨hpA, hpB, -, -⟩ := blocked h huv hn h1 h2 hp
    rwa [hcom a p haA haB hpA hpB]
  have hI : 1 ≤ #(A ∩ B) := card_pos.2 ⟨a, mem_inter.2 ⟨haA, haB⟩⟩
  obtain ⟨u', hu', hu'a⟩ := mem_C.1 haA
  obtain ⟨v', hv', hv'a⟩ := mem_C.1 haB
  have hsubu : insert a (A ∪ B)ᶜ ⊆ C K e u' := by
    intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact mem_C_symm hu' hu'a
    · simp only [mem_compl, mem_union, not_or] at hc
      exact (blocked h huv hn hc.1 hc.2 (hall c hc.1 hc.2)).2.2.1 u' hu' hu'a
  have hsubv : insert a (A ∪ B)ᶜ ⊆ C K e v' := by
    intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact mem_C_symm hv' hv'a
    · simp only [mem_compl, mem_union, not_or] at hc
      exact (blocked h huv hn hc.1 hc.2 (hall c hc.1 hc.2)).2.2.2 v' hv' hv'a
  have hins : #(insert a (A ∪ B)ᶜ) = #(A ∪ B)ᶜ + 1 := card_insert_of_notMem (by simp [haA])
  have hle := (card_le_card hsubu).trans (h3 e u')
  have hF : #(A ∪ B)ᶜ = 2 := by omega
  have hA2 : #A = 2 := by omega
  have hB2 : #B = 2 := by omega
  have hCu' : C K e u' = insert a (A ∪ B)ᶜ :=
    (eq_of_subset_of_card_le hsubu ((h3 e u').trans (by omega))).symm
  have hCv' : C K e v' = insert a (A ∪ B)ᶜ :=
    (eq_of_subset_of_card_le hsubv ((h3 e v').trans (by omega))).symm
  obtain ⟨x, hx⟩ := card_eq_one.1 (show #(A.erase a) = 1 by rw [card_erase_of_mem haA]; omega)
  obtain ⟨y, hy⟩ := card_eq_one.1 (show #(B.erase a) = 1 by rw [card_erase_of_mem haB]; omega)
  have hxA : x ∈ A ∧ x ≠ a := by have := mem_singleton_self x; rw [← hx, mem_erase] at this; tauto
  have hyB : y ∈ B ∧ y ≠ a := by have := mem_singleton_self y; rw [← hy, mem_erase] at this; tauto
  have hxB : x ∉ B := fun hh => hxA.2 (hcom x a hxA.1 hh haA haB)
  have hyA : y ∉ A := fun hh => hyB.2 (hcom y a hh hyB.1 haA haB)
  have hxy : x ≠ y := fun hh => hxB (hh ▸ hyB.1)
  have hAeq : ∀ c ∈ A, c = a ∨ c = x := fun c hc => by
    by_cases hca : c = a
    · exact .inl hca
    · right; have : c ∈ A.erase a := mem_erase.2 ⟨hca, hc⟩
      rw [hx] at this; exact mem_singleton.1 this
  have hBeq : ∀ c ∈ B, c = a ∨ c = y := fun c hc => by
    by_cases hca : c = a
    · exact .inl hca
    · right; have : c ∈ B.erase a := mem_erase.2 ⟨hca, hc⟩
      rw [hy] at this; exact mem_singleton.1 this
  have hFe : (insert a (A ∪ B)ᶜ).erase a = (A ∪ B)ᶜ := erase_insert (by simp [haA])
  have hdisj : ∀ z ∈ A ∪ B, Disjoint {z} (A ∪ B)ᶜ := fun z hz => by
    rw [disjoint_singleton_left, mem_compl, not_not]; exact hz
  obtain ⟨u'', hu'', hu''x⟩ := mem_C.1 hxA.1
  have hu12 : u' ≠ u'' := by rintro rfl; exact hxA.2 (hu''x.symm.trans hu'a)
  -- `v'` recoloured with `x` shows that `u''` is saturated
  have hsubx : insert x (A ∪ B)ᶜ ⊆ C K e u'' := by
    have g1 : Good K (Function.update e s(v, v') x) := by
      refine h.recol' hv' hv'a ?_ ?_ ?_
      · rw [← hB, hy]; simpa using hxy
      · rw [hCv', hFe]; simp [hxA.1]
      · rw [← hB, hy, hCv', hFe]; exact hdisj y (by simp [hyB.1])
    have huu : ∀ w, K.Adj u w → s(u, w) ≠ s(v, v') := by
      intro w hw hh
      rcases Sym2.eq_iff.1 hh with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact huv h1
      · exact hn (h1 ▸ hv'.symm)
    have cu : C K (Function.update e s(v, v') x) u = A := by
      ext c; rw [hA, mem_C, mem_C]
      refine exists_congr fun w => and_congr_right fun hw => ?_
      rw [Function.update_of_ne (huu w hw)]
    have cv : ∀ c ∈ C K (Function.update e s(v, v') x) v, c = x ∨ c = y := by
      intro c hc
      obtain ⟨w, hw, hwc⟩ := mem_C.1 hc
      by_cases hh : s(v, w) = s(v, v')
      · rw [hh, Function.update_self] at hwc; exact .inl hwc.symm
      · rw [Function.update_of_ne hh] at hwc
        rcases hBeq c (mem_C.2 ⟨w, hw, hwc⟩) with rfl | h1
        · exact absurd (by rw [h.proper v w v' hw hv' (hwc.trans hv'a.symm)]) hh
        · exact .inr h1
    intro c hc'
    rcases mem_insert.1 hc' with rfl | hc
    · exact mem_C_symm hu'' hu''x
    simp only [mem_compl, mem_union, not_or] at hc
    have c1 : c ∉ C K (Function.update e s(v, v') x) u := by rw [cu]; exact hc.1
    have c2 : c ∉ C K (Function.update e s(v, v') x) v := fun hh => by
      rcases cv c hh with rfl | rfl
      · exact hc.1 hxA.1
      · exact hc.2 hyB.1
    obtain ⟨p, hp⟩ := hs _ g1 c c1 c2
    obtain ⟨q1, q2, q3, -⟩ := blocked g1 huv hn c1 c2 hp
    have hpx : p = x := by
      rw [cu] at q1
      rcases cv p q2 with h1 | h1
      · exact h1
      · exact absurd (h1 ▸ q1) hyA
    subst hpx
    obtain ⟨w, hw, hwc⟩ := mem_C.1 (q3 u'' hu'' (by rw [Function.update_of_ne (huu _ hu'')]; exact hu''x))
    refine mem_C.2 ⟨w, hw, ?_⟩
    by_cases hh : s(u'', w) = s(v, v')
    · rw [hh, Function.update_self] at hwc; exact absurd (hwc ▸ hxA.1) hc.1
    · rwa [Function.update_of_ne hh] at hwc
  have hCu'' : C K e u'' = insert x (A ∪ B)ᶜ :=
    (eq_of_subset_of_card_le hsubx ((h3 e u'').trans
      (by rw [card_insert_of_notMem (by simp [hxA.1])]; omega))).symm
  have hFx : (insert x (A ∪ B)ᶜ).erase x = (A ∪ B)ᶜ := erase_insert (by simp [hxA.1])
  -- swap the colours of `uu'` and `uu''`, in three moves
  have n12 : s(u, u'') ≠ s(u, u') := fun hh => by
    rcases Sym2.eq_iff.1 hh with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact hu12 h1.symm
    · exact hu'.ne h1
  obtain ⟨e2, g2, e2a, e2x, e2o⟩ : ∃ e2 : Sym2 V → Fin 5, Good K e2 ∧ e2 s(u, u'') = a ∧
      e2 s(u, u') = x ∧ ∀ s, s ≠ s(u, u') → s ≠ s(u, u'') → e2 s = e s := by
    -- the edges at `u` are `uu'` and `uu''` only
    have onlyu : ∀ z, K.Adj u z → z = u' ∨ z = u'' := fun z hz => by
      rcases hAeq _ (mem_C.2 ⟨z, hz, rfl⟩) with h1 | h1
      · exact .inl (h.proper u z u' hz hu' (h1.trans hu'a.symm))
      · exact .inr (h.proper u z u'' hz hu'' (h1.trans hu''x.symm))
    -- the other edges at `u'`, `u''` have free colours
    have o1 : ∀ z, K.Adj u' z → z ≠ u → e s(u', z) ∈ (A ∪ B)ᶜ := fun z hz hne => by
      have : e s(u', z) ∈ C K e u' := mem_C.2 ⟨z, hz, rfl⟩
      rw [hCu'] at this
      refine (mem_insert.1 this).resolve_left fun hh => hne ?_
      exact h.proper u' z u hz hu'.symm (hh.trans (by rw [Sym2.eq_swap]; exact hu'a.symm))
    have o2 : ∀ z, K.Adj u'' z → z ≠ u → e s(u'', z) ∈ (A ∪ B)ᶜ := fun z hz hne => by
      have : e s(u'', z) ∈ C K e u'' := mem_C.2 ⟨z, hz, rfl⟩
      rw [hCu''] at this
      refine (mem_insert.1 this).resolve_left fun hh => hne ?_
      exact h.proper u'' z u hz hu''.symm (hh.trans (by rw [Sym2.eq_swap]; exact hu''x.symm))
    have nou : ∀ z z' w, z ≠ u → w ≠ u → s(w, z) ≠ s(u, z') := fun z z' w hz hw hh => by
      rcases Sym2.eq_iff.1 hh with ⟨h1, -⟩ | ⟨-, h1⟩
      · exact hw h1
      · exact hz h1
    have nF : ∀ z ∈ (A ∪ B)ᶜ, z ≠ a ∧ z ≠ x ∧ z ≠ y := fun z hz => by
      simp only [mem_compl, mem_union, not_or] at hz
      exact ⟨fun hh => hz.1 (hh ▸ haA), fun hh => hz.1 (hh ▸ hxA.1), fun hh => hz.2 (hh ▸ hyB.1)⟩
    -- general move
    have move : ∀ (f : Sym2 V → Fin 5) (w w' : V) (d d' : Fin 5), Good K f → K.Adj u w →
        (∀ z, K.Adj u z → z ≠ w → z = w') → (∀ z, K.Adj w z → z ≠ u → f s(w, z) ∈ (A ∪ B)ᶜ) →
        f s(u, w') = d' → d ∉ (A ∪ B)ᶜ → d' ∉ (A ∪ B)ᶜ → d' ≠ d →
        Good K (Function.update f s(u, w) d) := by
      intro f w w' d d' gf hw ho hF hd' hd hdF hne
      refine gf.recol hw (fun z hz hzw => ?_) (fun z hz hzu hh => hd (hh ▸ hF z hz hzu))
        (fun z z' hz hzw hz' hz'u hh => ?_)
      · rw [ho z hz hzw, hd']; exact hne
      · rw [ho z hz hzw, hd'] at hh
        exact hdF (hh ▸ hF z' hz' hz'u)
    have aF : a ∉ (A ∪ B)ᶜ := by simp [haA]
    have xF : x ∉ (A ∪ B)ᶜ := by simp [hxA.1]
    have yF : y ∉ (A ∪ B)ᶜ := by simp [hyB.1]
    have r1 : ∀ z, K.Adj u z → z ≠ u' → z = u'' := fun z hz hne => (onlyu z hz).resolve_left hne
    have r2 : ∀ z, K.Adj u z → z ≠ u'' → z = u' := fun z hz hne => (onlyu z hz).resolve_right hne
    have m1 := move e u' u'' y x h hu' r1 o1 hu''x yF xF hxy
    have m2 := move _ u'' u' a y m1 hu'' r2 (fun z hz hne => by
      rw [Function.update_of_ne (nou z u' u'' hne hu''.ne.symm)]; exact o2 z hz hne)
      (Function.update_self ..) aF yF hyB.2
    have m3 := move _ u' u'' x a m2 hu' r1 (fun z hz hne => by
      rw [Function.update_of_ne (nou z u'' u' hne hu'.ne.symm),
        Function.update_of_ne (nou z u' u' hne hu'.ne.symm)]; exact o1 z hz hne)
      (Function.update_self ..) xF aF hxA.2.symm
    refine ⟨_, m3, ?_, Function.update_self .., fun s h1 h2 => ?_⟩
    · rw [Function.update_of_ne n12, Function.update_self]
    · rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h1]
  -- the colour `c0` must be blocked for `e2` through `a`
  have cu2 : ∀ c ∈ C K e2 u, c = a ∨ c = x := by
    intro c hc
    obtain ⟨w, hw, hwc⟩ := mem_C.1 hc
    by_cases s1 : s(u, w) = s(u, u')
    · right; rw [← hwc, s1, e2x]
    by_cases s2 : s(u, w) = s(u, u'')
    · left; rw [← hwc, s2, e2a]
    rw [e2o _ s1 s2] at hwc
    exact hAeq c (mem_C.2 ⟨w, hw, hwc⟩)
  have cv2 : C K e2 v = B := by
    ext c; rw [hB, mem_C, mem_C]
    refine exists_congr fun w => and_congr_right fun hw => ?_
    have : ∀ z, K.Adj u z → s(v, w) ≠ s(u, z) := by
      intro z hz hh
      rcases Sym2.eq_iff.1 hh with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact huv h1.symm
      · exact hn (h1 ▸ hz)
    rw [e2o _ (this _ hu') (this _ hu'')]
  have f1 : c0 ∉ C K e2 u := fun hh => by
    rcases cu2 c0 hh with rfl | rfl
    · exact hc0.1 haA
    · exact hc0.1 hxA.1
  have f2 : c0 ∉ C K e2 v := by rw [cv2]; exact hc0.2
  obtain ⟨p, hp⟩ := hs e2 g2 c0 f1 f2
  obtain ⟨q1, q2, -, -⟩ := blocked g2 huv hn f1 f2 hp
  have hpa : p = a := by
    rcases cu2 p q1 with h1 | h1
    · exact h1
    · rw [cv2] at q2; exact absurd (h1 ▸ q2) hxB
  subst hpa
  -- but the old alternating path has only two ends
  have hvu'' : v ≠ u'' := by rintro rfl; exact hn hu''
  have deg2 : ∀ x' y' z' : V, ∀ c, K.Adj x' y' → K.Adj x' z' → e s(x', y') = c →
      e s(x', z') = c → y' = z' := fun x' y' z' c h1 h2 h3 h4 => h.proper x' y' z' h1 h2 (h3.trans h4.symm)
  have hleaf : ∀ (z : V) (c d : Fin 5), d ∉ C K e z → (∀ a' b', K.Adj z a' ∧ (e s(z, a') = c ∨ e s(z, a') = d) →
      K.Adj z b' ∧ (e s(z, b') = c ∨ e s(z, b') = d) → a' = b') := by
    rintro z c d hd a' b' ⟨h1, h2⟩ ⟨h3, h4⟩
    have h2' := h2.resolve_right fun hh => hd (mem_C.2 ⟨a', h1, hh⟩)
    have h4' := h4.resolve_right fun hh => hd (mem_C.2 ⟨b', h3, hh⟩)
    exact deg2 z a' b' c h1 h3 h2' h4'
  have hpu'' : p ∉ C K e u'' := by
    rw [hCu'']; simp [haA, hxA.2.symm]
  have hnot := three_leaves (L := sub K e p c0) (u := u) (v := v) (w := u'')
    (by
      rintro x' a' b' c' ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩
      rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4 <;> rcases h6 with h6 | h6
      · exact .inl (deg2 _ _ _ _ h1 h3 h2 h4)
      · exact .inl (deg2 _ _ _ _ h1 h3 h2 h4)
      · exact .inr (.inl (deg2 _ _ _ _ h1 h5 h2 h6))
      · exact .inr (.inr (deg2 _ _ _ _ h3 h5 h4 h6))
      · exact .inr (.inr (deg2 _ _ _ _ h3 h5 h4 h6))
      · exact .inr (.inl (deg2 _ _ _ _ h1 h5 h2 h6))
      · exact .inl (deg2 _ _ _ _ h1 h3 h2 h4)
      · exact .inl (deg2 _ _ _ _ h1 h3 h2 h4))
    (fun a' b' h1 h2 => hleaf u p c0 hc0.1 a' b' h1 h2)
    (fun a' b' h1 h2 => hleaf v p c0 hc0.2 a' b' h1 h2)
    (fun a' b' h1 h2 => hleaf u'' c0 p hpu'' a' b' ⟨h1.1, h1.2.symm⟩ ⟨h2.1, h2.2.symm⟩)
    huv hu''.ne hvu'' ha
  have hfin := closed (G := sub K e2 p c0)
    (fun z => z = u ∨ (sub K e p c0).Reachable u'' z) ?_ (.inl rfl) hp
  · rcases hfin with h1 | h1
    · exact huv h1.symm
    · exact hnot (ha.trans h1.symm)
  · rintro x' y' hx' ⟨h1, h2⟩
    by_cases s1 : s(x', y') = s(u, u')
    · rw [s1, e2x] at h2
      rcases h2 with h2 | h2
      · exact absurd h2 hxA.2
      · exact absurd (h2 ▸ hxA.1) hc0.1
    by_cases s2 : s(x', y') = s(u, u'')
    · rcases Sym2.eq_iff.1 s2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .inr (Reachable.refl _)
      · exact .inl rfl
    rcases hx' with rfl | hx'
    · rcases h2 with h2 | h2
      · exact absurd (by rw [g2.proper x' y' u'' h1 hu'' (h2.trans e2a.symm)]) s2
      · exact absurd (mem_C.2 ⟨y', h1, h2⟩) f1
    · right
      rw [e2o _ s1 s2] at h2
      exact hx'.trans (Adj.reachable (G := sub K e p c0) ⟨h1, h2⟩)

/-- Two common colours: recolour one edge at `u` and use `step1`. -/
lemma step2 (hs : Stuck K 5 u v) (huv : u ≠ v) (hn : ¬ K.Adj u v)
    (h3 : ∀ (e : Sym2 V → Fin 5) x, #(C K e x) ≤ 3)
    (hu2 : ∀ e : Sym2 V → Fin 5, #(C K e u) ≤ 2) (hv2 : ∀ e : Sym2 V → Fin 5, #(C K e v) ≤ 2)
    {e : Sym2 V → Fin 5} (h : Good K e) : False := by
  by_cases hcom : ∀ p q, p ∈ C K e u → p ∈ C K e v → q ∈ C K e u → q ∈ C K e v → p = q
  · exact step1 hs huv hn h3 hu2 hv2 h hcom
  push Not at hcom
  obtain ⟨a, b, ha, ha', hb, hb', hab⟩ := hcom
  have hAu : C K e u = {a, b} := (eq_of_subset_of_card_le (by
    intro c hc; simp only [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl <;> assumption)
    ((hu2 e).trans (by rw [card_pair hab]))).symm
  have hBv : C K e v = {a, b} := (eq_of_subset_of_card_le (by
    intro c hc; simp only [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl <;> assumption)
    ((hv2 e).trans (by rw [card_pair hab]))).symm
  -- colours blocked through `p`
  let F (p : Fin 5) : Finset (Fin 5) :=
    ({a, b} : Finset (Fin 5))ᶜ.filter fun c => (sub K e p c).Reachable u v
  have hF3 : #(({a, b} : Finset (Fin 5))ᶜ) = 3 := by rw [card_compl, card_pair hab]; simp
  have hcover : ({a, b} : Finset (Fin 5))ᶜ ⊆ F a ∪ F b := by
    intro c hc
    have hc1 : c ∉ C K e u := by rw [hAu]; simpa using hc
    have hc2 : c ∉ C K e v := by rw [hBv]; simpa using hc
    obtain ⟨p, hp⟩ := hs e h c hc1 hc2
    have := (blocked h huv hn hc1 hc2 hp).1
    rw [hAu, mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact mem_union_left _ (mem_filter.2 ⟨hc, hp⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hc, hp⟩)
  have hsum := (card_le_card hcover).trans (card_union_le _ _)
  have main : ∀ p q : Fin 5, p ≠ q → ({a, b} : Finset (Fin 5)) = {p, q} → 2 ≤ #(F p) → False := by
    intro p q hpq hpair hF
    obtain ⟨u', hu', hu'p⟩ := mem_C.1 (show p ∈ C K e u by rw [hAu, hpair]; simp)
    have hsub : insert p (F p) ⊆ C K e u' := by
      intro c hc
      rcases mem_insert.1 hc with rfl | hc
      · exact mem_C_symm hu' hu'p
      · obtain ⟨hc, hr⟩ := mem_filter.1 hc
        exact (blocked h huv hn (by rw [hAu]; simpa using hc) (by rw [hBv]; simpa using hc) hr).2.2.1
          u' hu' hu'p
    have hpF : p ∉ F p := fun hh => by
      have := (mem_filter.1 hh).1; rw [hpair] at this; simp at this
    have hins := card_insert_of_notMem hpF
    have hCu' : C K e u' = insert p (F p) :=
      (eq_of_subset_of_card_le hsub ((h3 e u').trans (by omega))).symm
    have hc' : #(F p) = 2 := by have := h3 e u'; rw [hCu'] at this; omega
    obtain ⟨d, hd, hdF⟩ : ∃ d ∈ ({a, b} : Finset (Fin 5))ᶜ, d ∉ F p :=
      exists_mem_notMem_of_card_lt_card (by omega)
    have hdpq : d ≠ p ∧ d ≠ q := by rw [hpair] at hd; simpa using hd
    have her : (C K e u).erase p = {q} := by
      rw [hAu, hpair]; exact erase_insert (by simpa using hpq)
    have her' : (C K e u').erase p = F p := by rw [hCu']; exact erase_insert hpF
    have hqF : q ∉ F p := fun hh => by
      have := (mem_filter.1 hh).1; rw [hpair] at this; simp at this
    have g1 : Good K (Function.update e s(u, u') d) := by
      refine h.recol' hu' hu'p ?_ ?_ ?_
      · rw [her]; simpa using hdpq.2
      · rw [her']; exact hdF
      · rw [her, her', disjoint_singleton_left]; exact hqF
    refine step1 hs huv hn h3 hu2 hv2 g1 ?_
    have cu : ∀ c ∈ C K (Function.update e s(u, u') d) u, c = d ∨ c = q := by
      intro c hc
      obtain ⟨w, hw, hwc⟩ := mem_C.1 hc
      by_cases hh : s(u, w) = s(u, u')
      · rw [hh, Function.update_self] at hwc; exact .inl hwc.symm
      · rw [Function.update_of_ne hh] at hwc
        right
        have : c ∈ (C K e u).erase p := mem_erase.2 ⟨?_, mem_C.2 ⟨w, hw, hwc⟩⟩
        · rw [her] at this; exact mem_singleton.1 this
        · rintro rfl
          exact hh (by rw [h.proper u w u' hw hu' (hwc.trans hu'p.symm)])
    have cv : ∀ c ∈ C K (Function.update e s(u, u') d) v, c ≠ d := by
      rintro c hc rfl
      obtain ⟨w, hw, hwc⟩ := mem_C.1 hc
      have hh : s(v, w) ≠ s(u, u') := by
        intro hh
        rcases Sym2.eq_iff.1 hh with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact huv h1.symm
        · exact hn (h1 ▸ hu')
      rw [Function.update_of_ne hh] at hwc
      have : c ∈ C K e v := mem_C.2 ⟨w, hw, hwc⟩
      rw [hBv] at this
      exact (mem_compl.1 hd) this
    intro r r' h1 h2 h3 h4
    rw [(cu r h1).resolve_left (cv r h2), (cu r' h3).resolve_left (cv r' h4)]
  rcases Nat.lt_or_ge (#(F a)) 2 with hlt | hge
  · exact main b a hab.symm (pair_comm a b) (by omega)
  · exact main a b hab rfl hge

end five

/-- Maximum degree `m ≤ 2`, with `m + 2` colours. -/
lemma stepSmall {K : SimpleGraph V} {u v : V} {m : ℕ} (hm : m ≤ 1) (hs : Stuck K (m + 3) u v)
    (huv : u ≠ v) (hn : ¬ K.Adj u v) (h3 : ∀ (e : Sym2 V → Fin (m + 3)) x, #(C K e x) ≤ m + 1)
    (hu2 : ∀ e : Sym2 V → Fin (m + 3), #(C K e u) ≤ m)
    (hv2 : ∀ e : Sym2 V → Fin (m + 3), #(C K e v) ≤ m)
    {e : Sym2 V → Fin (m + 3)} (h : Good K e) : False := by
  have hA := hu2 e
  have hB := hv2 e
  have hU := card_union_le (C K e u) (C K e v)
  have hUI := card_union_add_card_inter (C K e u) (C K e v)
  have hcompl : #(C K e u ∪ C K e v)ᶜ = m + 3 - #(C K e u ∪ C K e v) := by rw [card_compl]; simp
  obtain ⟨c0, hc0⟩ : (C K e u ∪ C K e v)ᶜ.Nonempty := by rw [← card_pos]; omega
  simp only [mem_compl, mem_union, not_or] at hc0
  obtain ⟨a, ha⟩ := hs e h c0 hc0.1 hc0.2
  obtain ⟨haA, haB, -, -⟩ := blocked h huv hn hc0.1 hc0.2 ha
  obtain ⟨u', hu', hu'a⟩ := mem_C.1 haA
  have hI : 1 ≤ #(C K e u ∩ C K e v) := card_pos.2 ⟨a, mem_inter.2 ⟨haA, haB⟩⟩
  have hsub : (C K e u ∪ C K e v)ᶜ ⊆ C K e u' := by
    intro c hc
    simp only [mem_compl, mem_union, not_or] at hc
    obtain ⟨p, hp⟩ := hs e h c hc.1 hc.2
    obtain ⟨h1, -, h2, -⟩ := blocked h huv hn hc.1 hc.2 hp
    have : p = a := card_le_one.1 (hA.trans hm) p h1 a haA
    exact h2 u' hu' (this ▸ hu'a)
  have := (card_le_card hsub).trans (h3 e u')
  omega

theorem exists_good [Finite V] {m : ℕ} (hm : m ≤ 3) (G : SimpleGraph V)
    (hG : ∀ x, (G.neighborSet x).ncard ≤ m) : ∃ e : Sym2 V → Fin (m + 2), Good G e := by
  induction G using WellFoundedLT.induction with
  | ind G ih =>
  by_cases hbot : ∃ u v, G.Adj u v
  swap
  · push Not at hbot
    refine ⟨fun _ => 0, fun x y z h => absurd h (hbot x y), fun p q => ?_⟩
    exact isAcyclic_bot.anti fun x y h => hbot x y h.1
  obtain ⟨u, v, huv⟩ := hbot
  set K := G.deleteEdges {s(u, v)} with hKdef
  have hle : K ≤ G := deleteEdges_le _
  have hn : ¬ K.Adj u v := by simp [hKdef]
  have hK : K ⊔ edge u v = G := by
    ext x y
    simp only [hKdef, sup_adj, deleteEdges_adj, edge_adj, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩)
      exacts [h.1, huv, huv.symm]
    · intro hxy
      by_cases hs : s(x, y) = s(u, v)
      · exact .inr ⟨Sym2.eq_iff.1 hs, hxy.ne⟩
      · exact .inl ⟨hxy, hs⟩
  have hd : ∀ x, (K.neighborSet x).ncard ≤ m := fun x =>
    (Set.ncard_le_ncard (fun y hy => hle hy) (Set.toFinite _)).trans (hG x)
  have hdu : (K.neighborSet u).ncard < m :=
    (Set.ncard_lt_ncard ⟨fun y hy => hle hy, fun hh => hn (hh huv)⟩ (Set.toFinite _)).trans_le (hG u)
  have hdv : (K.neighborSet v).ncard < m :=
    (Set.ncard_lt_ncard ⟨fun y hy => hle hy, fun hh => hn (hh huv.symm : K.Adj v u).symm⟩
      (Set.toFinite _)).trans_le (hG v)
  obtain ⟨e, he⟩ := ih K (lt_of_le_of_ne hle fun hh => hn (hh ▸ huv)) hd
  by_contra hcon
  push Not at hcon
  have hs : Stuck K (m + 2) u v := by
    intro f hf c h1 h2
    by_contra hh
    push Not at hh
    refine hcon _ (hK ▸ hf.ext huv.ne (fun w hw hc => h1 (mem_C.2 ⟨w, hw, hc⟩))
      (fun w hw hc => h2 (mem_C.2 ⟨w, hw, hc⟩)) hh)
  have b3 : ∀ (f : Sym2 V → Fin (m + 2)) x, #(C K f x) ≤ m := fun f x => (card_C K f x).trans (hd x)
  have bu : ∀ f : Sym2 V → Fin (m + 2), #(C K f u) < m := fun f => (card_C K f u).trans_lt hdu
  have bv : ∀ f : Sym2 V → Fin (m + 2), #(C K f v) < m := fun f => (card_C K f v).trans_lt hdv
  rcases Nat.lt_or_ge m 3 with hlt | hge
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    exact stepSmall (by omega) hs huv.ne hn b3 (fun f => by have := bu f; omega)
      (fun f => by have := bv f; omega) he
  · obtain rfl : m = 3 := by omega
    exact step2 hs huv.ne hn b3 (fun f => by have := bu f; omega)
      (fun f => by have := bv f; omega) he

theorem Good.acyclicEdgeColourable {G : SimpleGraph V} {e : Sym2 V → Fin k} (h : Good G e) :
    G.AcyclicEdgeColourable k := by
  let c (i : Fin k) : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ e s(x, y) = i
      symm := ⟨fun x y (h : G.Adj x y ∧ e s(x, y) = i) =>
        show G.Adj y x ∧ e s(y, x) = i from ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun x (h : G.Adj x x ∧ _) => G.loopless.irrefl x h.1⟩ }
  refine ⟨c, ⟨?_, ?_⟩, ?_, ?_⟩
  · ext x y; simp [c]
  · intro i j hij
    rw [disjoint_iff_inf_le]
    rintro x y ⟨h1, h2⟩
    exact hij (h1.2.symm.trans h2.2)
  · rintro i x y z ⟨h1, h2⟩ ⟨h3, h4⟩
    exact h.proper x y z h1 h3 (h2.trans h4.symm)
  · intro a b
    refine (h.acyc a b).anti ?_
    rintro x y (h1 | h1)
    · exact ⟨h1.1, .inl h1.2⟩
    · exact ⟨h1.1, .inr h1.2⟩

theorem maxDegree_le_three : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 3 → AcyclicEdgeColoringConjecture.AcyclicEdgeColoringConjectureFor G := by
  intro V _ G _ hG
  obtain ⟨e, he⟩ := exists_good hG G fun x => by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    exact G.degree_le_maxDegree x
  exact he.acyclicEdgeColourable

end AEC

example : type_of%
    @AcyclicEdgeColoringConjecture.acyclic_edge_coloring_conjecture.variants.maxDegree_le_three :=
  AEC.maxDegree_le_three

#print axioms AEC.maxDegree_le_three
