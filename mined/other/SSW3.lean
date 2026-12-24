import FormalConjecturesUtil

/-!
# Sands–Sauer–Woodrow for three colours, at most two at each vertex

Upstream statement: `SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours_at_each_vertex` in
`FormalConjectures/Other/SandsSauerWoodrow.lean` (google-deepmind/formal-conjectures, `main`,
Dec 2026). The definitions `MonoReachable`, `HasRainbowTriangle` and the theorem statement are
copied verbatim.

The theorem is due to Galeana-Sánchez and Rojas-Monroy [GR05]. The proof formalised here is the
short one of Georgakopoulos and Sprüssel, "On 3-coloured tournaments", arXiv:0904.1967 [GS09].
In a minimal counterexample there is a Hamilton cycle `… → v i → v (i+1) → …` such that every
vertex reaches exactly the vertices other than its predecessor, and `v i` reaches `v j` already
inside the segment from `i` to `j` (`Ctx`). Let the vertex `x` miss the colour `g`, and let `r`, `b`
be the other two colours. Any segment from an out-neighbour in colour `b` on a `b`-cycle through `x`
to an in-neighbour in colour `r` on an `r`-cycle through `x` contains a strictly shorter segment of
the same kind with `r` and `b` exchanged (`exists_shorter`): an infinite descent.
-/

namespace SandsSauerWoodrow

variable {V C : Type*}

/-- `w` is reachable from `v` by a monochromatic directed path for the arc colouring `c`: for
some colour `i` there is a directed walk from `v` to `w` using only arcs of colour `i`. -/
def MonoReachable (G : Digraph V) (c : V → V → C) (v w : V) : Prop :=
  ∃ i, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = i) v w

/-- A rainbow directed triangle: a directed $3$-cycle whose arcs have three distinct colours. -/
def HasRainbowTriangle (G : Digraph V) (c : V → V → C) : Prop :=
  ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
    c x y ≠ c y z ∧ c y z ≠ c z x ∧ c z x ≠ c x y

namespace TwoAtEach

/-- Reachability by arcs of colour `k` inside the vertex set `U`. -/
def R (A : V → V → Prop) (c : V → V → C) (U : Set V) (k : C) : V → V → Prop :=
  Relation.ReflTransGen fun a b => a ∈ U ∧ b ∈ U ∧ A a b ∧ c a b = k

/-- Paths are mapped to paths. -/
lemma rtg_map {W W' : Type*} {S : W → W → Prop} {T : W' → W' → Prop} (φ : W → W')
    (h : ∀ a b, S a b → T (φ a) (φ b)) {a b : W} (hab : Relation.ReflTransGen S a b) :
    Relation.ReflTransGen T (φ a) (φ b) := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (h _ _ hs)

/-- Paths can be reversed. -/
lemma rtg_rev {W : Type*} {S T : W → W → Prop} (h : ∀ a b, S a b → T b a) {a b : W}
    (hab : Relation.ReflTransGen S a b) : Relation.ReflTransGen T b a := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.head (h _ _ hs) ih

section
variable {A : V → V → Prop} {c : V → V → C} {U : Set V} {k : C} {a b : V}

lemma R.full (h : R A c U k a b) : R A c Set.univ k a b :=
  rtg_map id (fun _ _ h => ⟨Set.mem_univ _, Set.mem_univ _, h.2.2⟩) h

lemma R.arc (h : A a b) : R A c Set.univ (c a b) a b :=
  Relation.ReflTransGen.single ⟨Set.mem_univ _, Set.mem_univ _, h, rfl⟩

lemma R.arc' (h : A a b) (hk : c a b = k) : R A c Set.univ k a b := hk ▸ R.arc h

lemma R.rev (h : R A c U k a b) : R (fun a b => A b a) (fun a b => c b a) U k b a :=
  rtg_rev (fun _ _ h => ⟨h.2.1, h.1, h.2.2⟩) h

/-- The first arc of a nontrivial path. -/
lemma R.first (h : R A c U k a b) (hab : a ≠ b) :
    ∃ d, d ∈ U ∧ A a d ∧ c a d = k ∧ R A c U k d b := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨d, h1, h2⟩
  · exact absurd h hab
  · exact ⟨d, h1.2.1, h1.2.2.1, h1.2.2.2, h2⟩

/-- The last arc of a nontrivial path. -/
lemma R.last (h : R A c U k a b) (hab : a ≠ b) :
    ∃ d, d ∈ U ∧ A d b ∧ c d b = k ∧ R A c U k a d := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨d, h1, h2⟩
  · exact absurd h.symm hab
  · exact ⟨d, h2.1, h2.2.2.1, h2.2.2.2, h1⟩

end

/-- The segment of the cycle from `i` to `j`. -/
def Seg (v : ℤ → V) (i j : ℤ) : Set V := {y | ∃ t, i ≤ t ∧ t ≤ j ∧ v t = y}

/-- The properties of a minimal counterexample used in the descent. They are invariant under
reversing all arcs and under exchanging `r` and `b`. -/
structure Ctx (A : V → V → Prop) (c : V → V → C) (v : ℤ → V) (N : ℤ) (x : V) (r b g : C) :
    Prop where
  rb : r ≠ b
  rg : r ≠ g
  bg : b ≠ g
  third : ∀ k, k = r ∨ k = b ∨ k = g
  total : ∀ y, y ≠ x → A x y ∨ A y x
  asymm : ∀ y, A x y → ¬ A y x
  out : ∀ y, A x y → c x y = r ∨ c x y = b
  inn : ∀ y, A y x → c y x = r ∨ c y x = b
  tri : ∀ p q s, A p q → A q s → A s p → c p q ≠ c q s → c q s ≠ c s p → c s p ≠ c p q → False
  surj : ∀ y, ∃ i, v i = y
  pred : ∀ i k, ¬ R A c Set.univ k (v (i + 1)) (v i)
  seg : ∀ i j, i ≤ j → j ≤ i + N - 2 → ∃ k, R A c (Seg v i j) k (v i) (v j)
  dom : ∀ i w, w ≠ v i → ∃ k, R A c Set.univ k (v (i + 1)) w
  dom' : ∀ i w, w ≠ v (i + 1) → ∃ k, R A c Set.univ k w (v i)

namespace Ctx

variable {A : V → V → Prop} {c : V → V → C} {v : ℤ → V} {N : ℤ} {x : V} {r b g : C}

lemma swap (h : Ctx A c v N x r b g) : Ctx A c v N x b r g where
  rb := h.rb.symm
  rg := h.bg
  bg := h.rg
  third k := by rcases h.third k with h | h | h <;> simp [h]
  total := h.total
  asymm := h.asymm
  out y hy := (h.out y hy).symm
  inn y hy := (h.inn y hy).symm
  tri := h.tri
  surj := h.surj
  pred := h.pred
  seg := h.seg
  dom := h.dom
  dom' := h.dom'

lemma rev (h : Ctx A c v N x r b g) :
    Ctx (fun p q => A q p) (fun p q => c q p) (fun i => v (-i)) N x r b g where
  rb := h.rb
  rg := h.rg
  bg := h.bg
  third := h.third
  total y hy := (h.total y hy).symm
  asymm y h1 h2 := h.asymm y h2 h1
  out := h.inn
  inn := h.out
  tri p q s h1 h2 h3 h4 h5 h6 := h.tri q p s h1 h3 h2 h6.symm h5.symm h4.symm
  surj y := by
    obtain ⟨i, hi⟩ := h.surj y
    exact ⟨-i, by simpa using hi⟩
  pred i k hk := by
    have := hk.rev
    refine h.pred (-(i + 1)) k ?_
    rwa [show -(i + 1) + 1 = -i by ring]
  seg i j hij hj := by
    obtain ⟨k, hk⟩ := h.seg (-j) (-i) (by omega) (by omega)
    refine ⟨k, ?_⟩
    have hS : Seg v (-j) (-i) = Seg (fun i => v (-i)) i j := by
      ext y
      constructor
      · rintro ⟨t, h1, h2, h3⟩
        exact ⟨-t, by omega, by omega, by simpa using h3⟩
      · rintro ⟨t, h1, h2, h3⟩
        exact ⟨-t, by omega, by omega, h3⟩
    rw [← hS]
    exact hk.rev
  dom i w hw := by
    obtain ⟨k, hk⟩ := h.dom' (-(i + 1)) w (by rwa [show -(i + 1) + 1 = -i by ring])
    exact ⟨k, hk.rev⟩
  dom' i w hw := by
    obtain ⟨k, hk⟩ := h.dom (-(i + 1)) w hw
    rw [show -(i + 1) + 1 = -i by ring] at hk
    exact ⟨k, hk.rev⟩

variable (h : Ctx A c v N x r b g)
include h

/-- A nontrivial path leaving `x` has colour `r` or `b`. -/
lemma color_from {U : Set V} {k : C} {y : V} (hp : R A c U k x y) (hy : x ≠ y) :
    k = r ∨ k = b := by
  obtain ⟨d, -, h1, h2, -⟩ := hp.first hy
  exact h2 ▸ h.out d h1

/-- A nontrivial path to `x` has colour `r` or `b`. -/
lemma color_to {U : Set V} {k : C} {y : V} (hp : R A c U k y x) (hy : y ≠ x) :
    k = r ∨ k = b := by
  obtain ⟨d, -, h1, h2, -⟩ := hp.last hy
  exact h2 ▸ h.inn d h1

/-- No vertex reaches `x` both in colour `r` and in colour `b`. -/
lemma disj_to {y : V} (hy : y ≠ x) (h1 : R A c Set.univ r y x) (h2 : R A c Set.univ b y x) :
    False := by
  obtain ⟨a, ha⟩ := h.surj y
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by ring⟩
  subst ha
  obtain ⟨k, hk⟩ := h.dom' i x hy.symm
  by_cases hx : x = v i
  · exact h.pred i r (hx ▸ h1)
  · rcases h.color_from hk hx with rfl | rfl
    · exact h.pred i _ (h1.trans hk)
    · exact h.pred i _ (h2.trans hk)

/-- No vertex is reached from `x` both in colour `r` and in colour `b`. -/
lemma disj_from {y : V} (hy : y ≠ x) (h1 : R A c Set.univ r x y) (h2 : R A c Set.univ b x y) :
    False :=
  h.rev.disj_to hy h1.rev h2.rev

/-- A path of colour `g` from an out-neighbour of `x` in colour `b` cannot enter the in-neighbours
of `x` in colour `r` directly. -/
lemma g_path {U : Set V}
    (hU : ∀ u ∈ U, (A x u ∧ c x u = b) ∨ (A u x ∧ c u x = r) ∨ u = x)
    {y w : V} (hy : A x y ∧ c x y = b) (hp : R A c U g y w) : A x w ∧ c x w = b := by
  induction hp with
  | refl => exact hy
  | @tail p q _ hpq ih =>
    obtain ⟨-, hq, hA, hc⟩ := hpq
    rcases hU q hq with h1 | h1 | h1
    · exact h1
    · refine (h.tri x p q ih.1 hA h1.1 ?_ ?_ ?_).elim
      · rw [ih.2, hc]; exact h.bg
      · rw [hc, h1.2]; exact h.rg.symm
      · rw [h1.2, ih.2]; exact h.rb
    · subst h1
      rcases h.inn p hA with h2 | h2
      · exact (h.rg (h2 ▸ hc)).elim
      · exact (h.bg (h2 ▸ hc)).elim

/-- The key step [GS09, Section 3]. -/
lemma exists_first {i j : ℤ} (hij : i ≤ j) (hj : j ≤ i + N - 2)
    (hm : A x (v i) ∧ c x (v i) = b) (hmx : R A c Set.univ b (v i) x)
    (hn : A (v j) x ∧ c (v j) x = r) (hnx : R A c Set.univ r x (v j)) :
    ∃ p, i ≤ p ∧ p ≤ j ∧ (A x (v p) ∧ c x (v p) = r) ∧ R A c Set.univ r (v p) x ∧
      ∀ t, i ≤ t → t ≤ p → ¬ (A (v t) x ∧ c (v t) x = b) := by
  classical
  have hirr : ¬ A x x := fun hx => h.asymm x hx hx
  have hmne : v i ≠ x := fun he => hirr (he ▸ hm.1)
  -- a segment from `i` to a vertex of `R⁻_r` meets `R⁺` or `B⁻`
  have hAB : ∀ j', i ≤ j' → j' ≤ j → (A (v j') x ∧ c (v j') x = r) →
      R A c Set.univ r x (v j') → ∃ t, i ≤ t ∧ t ≤ j' ∧
        ((A x (v t) ∧ c x (v t) = r) ∨ (A (v t) x ∧ c (v t) x = b)) := by
    intro j' h1 h2 h3 h4
    by_contra hno
    push Not at hno
    obtain ⟨k, hk⟩ := h.seg i j' h1 (by omega)
    have hj'ne : v j' ≠ x := fun he => hirr (he ▸ h3.1)
    rcases h.third k with rfl | rfl | rfl
    · exact h.disj_to hmne (hk.full.trans (R.arc' h3.1 h3.2)) hmx
    · exact h.disj_from hj'ne h4 ((R.arc' hm.1 hm.2).trans hk.full)
    have := h.g_path (U := Seg v i j') ?_ hm hk
    · exact h.asymm _ this.1 h3.1
    · rintro _ ⟨t, ht1, ht2, rfl⟩
      by_cases htx : v t = x
      · exact Or.inr (Or.inr htx)
      · have h5 := hno t ht1 ht2
        rcases h.total _ htx with h6 | h6
        · rcases h.out _ h6 with h7 | h7
          · exact absurd h7 (h5.1 h6)
          · exact Or.inl ⟨h6, h7⟩
        · rcases h.inn _ h6 with h7 | h7
          · exact Or.inr (Or.inl ⟨h6, h7⟩)
          · exact absurd h7 (h5.2 h6)
  -- the first such vertex
  obtain ⟨t₀, ht₀1, ht₀2, ht₀3⟩ := hAB j hij le_rfl hn hnx
  obtain ⟨u, ⟨hu1, hu2, hu3⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun t => i ≤ t ∧ t ≤ j ∧
      ((A x (v t) ∧ c x (v t) = r) ∨ (A (v t) x ∧ c (v t) x = b)))
    ⟨i, fun z hz => hz.1⟩ ⟨t₀, ht₀1, ht₀2, ht₀3⟩
  have hcls : ∀ t, i ≤ t → t ≤ u - 1 → v t ≠ x →
      (A x (v t) ∧ c x (v t) = b) ∨ (A (v t) x ∧ c (v t) x = r) := by
    intro t h1 h2 htx
    have hno : ¬ ((A x (v t) ∧ c x (v t) = r) ∨ (A (v t) x ∧ c (v t) x = b)) := by
      intro h3
      have := hmin t ⟨h1, by omega, h3⟩
      omega
    push Not at hno
    rcases h.total _ htx with h6 | h6
    · rcases h.out _ h6 with h7 | h7
      · exact absurd h7 (hno.1 h6)
      · exact Or.inl ⟨h6, h7⟩
    · rcases h.inn _ h6 with h7 | h7
      · exact Or.inr ⟨h6, h7⟩
      · exact absurd h7 (hno.2 h6)
  have hiu : i ≤ u - 1 := by
    have : u ≠ i := by
      rintro rfl
      rcases hu3 with h1 | h1
      · exact h.rb (h1.2.symm.trans hm.2)
      · exact h.asymm _ hm.1 h1.1
    omega
  have hux : v u ≠ x := by
    intro he
    rw [he] at hu3
    rcases hu3 with h1 | h1 <;> exact hirr h1.1
  -- `x` does not lie between `i` and `u`
  have hxseg : ∀ t, i ≤ t → t ≤ u - 1 → v t ≠ x := by
    intro t h1 h2 htx
    obtain ⟨k, hk⟩ := h.seg i t h1 (by omega)
    rw [htx] at hk
    rcases h.color_to hk hmne with rfl | rfl
    · exact h.disj_to hmne hk.full hmx
    · obtain ⟨d, ⟨s, hs1, hs2, rfl⟩, h3, h4, -⟩ := hk.last hmne
      have hsx : v s ≠ x := fun he => hirr (he ▸ h3)
      rcases hcls s hs1 (by omega) hsx with h5 | h5
      · exact h.asymm _ h5.1 h3
      · exact h.rb (h5.2.symm.trans h4)
  have hwx := hxseg (u - 1) hiu le_rfl
  have hu1' : u - 1 + 1 = u := by ring
  -- `x` reaches the predecessor of `v u` in colour `b`
  have hxw : R A c Set.univ b x (v (u - 1)) := by
    obtain ⟨k, hk⟩ := h.dom' (u - 1) x (by rw [hu1']; exact hux.symm)
    rcases h.color_from hk hwx.symm with rfl | rfl
    · rcases hcls (u - 1) hiu le_rfl hwx with h1 | h1
      · exact R.arc' h1.1 h1.2
      · obtain ⟨t, h2, h3, h4⟩ := hAB (u - 1) hiu (by omega) h1 hk
        have := hmin t ⟨h2, by omega, h4⟩
        omega
    · exact hk
  have hpred : ¬ R A c Set.univ b (v u) x := by
    intro h1
    refine h.pred (u - 1) b ?_
    rw [hu1']
    exact h1.trans hxw
  rcases hu3 with h1 | h1
  · refine ⟨u, hu1, hu2, h1, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := h.dom (u - 1) x hwx.symm
      rw [hu1'] at hk
      rcases h.color_to hk hux with rfl | rfl
      · exact hk
      · exact absurd hk hpred
    · intro t h2 h3 h4
      have := hmin t ⟨h2, by omega, Or.inr h4⟩
      obtain rfl : t = u := by omega
      exact h.asymm _ h1.1 h4.1
  · exact absurd (R.arc' h1.1 h1.2) hpred

/-- A segment of the required kind contains a shorter one with the colours exchanged
[GS09, Section 3]. -/
lemma exists_shorter {i j : ℤ} (hij : i ≤ j) (hj : j ≤ i + N - 2)
    (hm : A x (v i) ∧ c x (v i) = b) (hmx : R A c Set.univ b (v i) x)
    (hn : A (v j) x ∧ c (v j) x = r) (hnx : R A c Set.univ r x (v j)) :
    ∃ p t, i < p ∧ p < t ∧ t ≤ j ∧
      (A x (v p) ∧ c x (v p) = r) ∧ R A c Set.univ r (v p) x ∧
      (A (v t) x ∧ c (v t) x = b) ∧ R A c Set.univ b x (v t) := by
  obtain ⟨p, hp1, hp2, hp3, hp4, hp5⟩ := h.exists_first hij hj hm hmx hn hnx
  obtain ⟨q, hq1, hq2, hq3, hq4, hq5⟩ := h.rev.swap.exists_first (i := -j) (j := -i)
    (by omega) (by omega) (by simpa using hn) (by simpa using hnx.rev)
    (by simpa using hm) (by simpa using hmx.rev)
  refine ⟨p, -q, ?_, ?_, by omega, hp3, hp4, hq3, hq4.rev⟩
  · rcases hp1.lt_or_eq with h1 | h1
    · exact h1
    · subst h1
      exact (h.rb (hp3.2.symm.trans hm.2)).elim
  · by_contra hlt
    refine hq5 (-p) (by omega) (by omega) ?_
    simpa using hp3

omit h in
/-- Infinite descent. -/
lemma no_pair (n : ℕ) : ∀ (r b : C) (i j : ℤ), Ctx A c v N x r b g → i ≤ j → j ≤ i + N - 2 →
    (A x (v i) ∧ c x (v i) = b) → R A c Set.univ b (v i) x →
    (A (v j) x ∧ c (v j) x = r) → R A c Set.univ r x (v j) → j - i ≤ n → False := by
  induction n with
  | zero =>
    intro r b i j h hij hj hm hmx hn hnx hle
    obtain rfl : i = j := by push_cast at hle; omega
    exact h.asymm _ hm.1 hn.1
  | succ n ih =>
    intro r b i j h hij hj hm hmx hn hnx hle
    obtain ⟨p, t, h1, h2, h3, h4, h5, h6, h7⟩ := h.exists_shorter hij hj hm hmx hn hnx
    exact ih b r p t h.swap h2.le (by omega) h4 h5 h6 h7 (by push_cast at hle; omega)

/-- In a minimal counterexample a pair starting the descent exists [GS09, Section 3]. -/
lemma false_of_minimal
    (hno : ∀ z, ∃ w, ∀ k, ¬ R A c Set.univ k z w)
    (hmin : ∀ U : Set V, U.Nonempty → U ≠ Set.univ → ∃ z ∈ U, ∀ w ∈ U, ∃ k, R A c U k z w)
    (hrep : ∀ m a, m ≠ v (a + 1) → ∃ i j, v i = m ∧ v j = v a ∧ i ≤ j ∧ j ≤ i + N - 2)
    {l : ℤ} (hl : v (l + 1) = x) (hr : c (v l) x = r) : False := by
  classical
  have hirr : ¬ A x x := fun hx => h.asymm x hx hx
  have hlx : v l ≠ x := by
    intro he
    refine h.pred l r ?_
    rw [hl, he]
    exact Relation.ReflTransGen.refl
  have hxl : ∀ k, ¬ R A c Set.univ k x (v l) := fun k hk => h.pred l k (hl.symm ▸ hk)
  have hlA : A (v l) x := by
    rcases h.total _ hlx with h1 | h1
    · exact absurd (R.arc h1) (hxl _)
    · exact h1
  have hdom : ∀ w, w ≠ v l → ∃ k, R A c Set.univ k x w := by
    intro w hw
    have := h.dom l w hw
    rwa [hl] at this
  -- `x` has an incoming arc of colour `b`
  have hB : ∃ y, A y x ∧ c y x = b := by
    by_contra hB
    push Not at hB
    have hin : ∀ y, A y x → c y x = r := fun y hy => (h.inn y hy).resolve_right (hB y hy)
    set D : Set V := {y | y ≠ x ∧ ¬ (A x y ∧ c x y = r)} with hD
    have hlD : v l ∈ D := ⟨hlx, fun h1 => h.asymm _ h1.1 hlA⟩
    obtain ⟨y, hyD, hy⟩ := hmin D ⟨_, hlD⟩ (fun he => by
      have : x ∈ D := by rw [he]; exact Set.mem_univ x
      exact this.1 rfl)
    -- `y` does not reach `x` in colour `r`
    have hyx : ¬ R A c Set.univ r y x := by
      intro h1
      obtain ⟨w, hw⟩ := hno y
      by_cases hwD : w ∈ D
      · obtain ⟨k, hk⟩ := hy w hwD
        exact hw k hk.full
      · by_cases hwx : w = x
        · exact hw r (hwx ▸ h1)
        · have h2 : A x w ∧ c x w = r := by
            by_contra h3
            exact hwD ⟨hwx, h3⟩
          exact hw r (h1.trans (R.arc' h2.1 h2.2))
    have hxy : A x y ∧ c x y = b := by
      rcases h.total _ hyD.1 with h1 | h1
      · rcases h.out _ h1 with h2 | h2
        · exact absurd ⟨h1, h2⟩ hyD.2
        · exact ⟨h1, h2⟩
      · exact absurd (R.arc' h1 (hin _ h1)) hyx
    obtain ⟨k, hk⟩ := hy _ hlD
    rcases h.third k with rfl | rfl | rfl
    · exact hyx (hk.full.trans (R.arc' hlA hr))
    · exact hxl _ ((R.arc' hxy.1 hxy.2).trans hk.full)
    · have := h.g_path (U := D) ?_ hxy hk
      · exact h.asymm _ this.1 hlA
      · intro u hu
        rcases h.total _ hu.1 with h1 | h1
        · rcases h.out _ h1 with h2 | h2
          · exact absurd ⟨h1, h2⟩ hu.2
          · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, hin _ h1⟩)
  -- `x` lies on a cycle of colour `b`
  obtain ⟨t, htA, htc, htx⟩ : ∃ t, A t x ∧ c t x = b ∧ R A c Set.univ b x t := by
    by_contra hcyc
    push Not at hcyc
    obtain ⟨y₀, hy₀⟩ := hB
    set F : Set V := {y | ¬ (A y x ∧ c y x = b)} with hF
    have hxF : x ∈ F := fun h1 => hirr h1.1
    have hlF : v l ∈ F := fun h1 => h.rb (hr.symm.trans h1.2)
    obtain ⟨z, hzF, hz⟩ := hmin F ⟨x, hxF⟩ (fun he => by
      have : y₀ ∈ F := by rw [he]; exact Set.mem_univ y₀
      exact this hy₀)
    have hzx : z ≠ x := by
      rintro rfl
      obtain ⟨k, hk⟩ := hz _ hlF
      exact hxl k hk.full
    obtain ⟨k, hk⟩ := hz x hxF
    obtain ⟨d, hdF, hd1, hd2, -⟩ := hk.last hzx
    have hkr : k = r := by
      rcases h.inn _ hd1 with h1 | h1
      · exact hd2.symm.trans h1
      · exact absurd ⟨hd1, h1⟩ hdF
    subst hkr
    obtain ⟨w, hw⟩ := hno z
    by_cases hwF : w ∈ F
    · obtain ⟨k', hk'⟩ := hz w hwF
      exact hw k' hk'.full
    · have hwB : A w x ∧ c w x = b := not_not.1 hwF
      have hwl : w ≠ v l := fun he => hwF (he ▸ hlF)
      obtain ⟨k', hk'⟩ := hdom w hwl
      have hwx : x ≠ w := fun he => hwF (he ▸ hxF)
      rcases h.color_from hk' hwx with rfl | rfl
      · exact hw _ (hk.full.trans hk')
      · exact hcyc w hwB.1 hwB.2 hk'
  have htne : t ≠ x := fun he => hirr (he ▸ htA)
  obtain ⟨m, -, hmA, hmc, hmt⟩ := htx.first htne.symm
  have hmx : R A c Set.univ b m x := hmt.trans (R.arc' htA htc)
  -- `x` lies on a cycle of colour `r`
  set K : Set V := {y | ¬ (A y x ∧ c y x = r) ∧ ¬ (A x y ∧ c x y = b)} with hK
  have hxK : x ∈ K := ⟨fun h1 => hirr h1.1, fun h1 => hirr h1.1⟩
  have htK : t ∈ K := ⟨fun h1 => h.rb (h1.2.symm.trans htc), fun h1 => h.asymm _ h1.1 htA⟩
  obtain ⟨z, hzK, hz⟩ := hmin K ⟨x, hxK⟩ (fun he => by
    have : v l ∈ K := by rw [he]; exact Set.mem_univ _
    exact this.1 ⟨hlA, hr⟩)
  have hzx : z ≠ x := by
    rintro rfl
    obtain ⟨k, hk⟩ := hz t htK
    obtain ⟨d, hdK, hd1, hd2, -⟩ := hk.first htne.symm
    rcases h.out _ hd1 with h1 | h1
    · obtain rfl : k = r := hd2.symm.trans h1
      exact h.disj_from htne hk.full htx
    · exact hdK.2 ⟨hd1, h1⟩
  obtain ⟨k, hk⟩ := hz x hxK
  obtain ⟨d, hdK, hd1, hd2, -⟩ := hk.last hzx
  have hkb : k = b := by
    rcases h.inn _ hd1 with h1 | h1
    · exact absurd ⟨hd1, h1⟩ hdK.1
    · exact hd2.symm.trans h1
  subst hkb
  obtain ⟨a', ha'⟩ := h.surj z
  obtain ⟨a, rfl⟩ : ∃ a, a' = a + 1 := ⟨a' - 1, by ring⟩
  have hzpred : ∀ k', ¬ R A c Set.univ k' z (v a) := fun k' hk' => h.pred a k' (ha'.symm ▸ hk')
  have hax : v a ≠ x := fun he => hzpred _ (he.symm ▸ hk.full)
  obtain ⟨k', hk'⟩ := h.dom' a x (by rw [ha']; exact hzx.symm)
  have hk'r : k' = r := by
    rcases h.color_from hk' hax.symm with h1 | h1
    · exact h1
    · exact absurd (hk.full.trans (h1 ▸ hk')) (hzpred _)
  subst hk'r
  have hnA : A (v a) x ∧ c (v a) x = k' := by
    by_contra h1
    have h2 : A x (v a) ∧ c x (v a) = k := by
      by_contra h3
      obtain ⟨k'', hk''⟩ := hz (v a) ⟨h1, h3⟩
      exact hzpred _ hk''.full
    exact hzpred _ (hk.full.trans (R.arc' h2.1 h2.2))
  have hmz : m ≠ v (a + 1) := by
    rw [ha']
    rintro rfl
    exact hzK.2 ⟨hmA, hmc⟩
  obtain ⟨i, j, hi, hj, hij, hjN⟩ := hrep m a hmz
  refine no_pair (j - i).toNat k' k i j h hij hjN ?_ ?_ ?_ ?_ (by omega)
  · rw [hi]; exact ⟨hmA, hmc⟩
  · rw [hi]; exact hmx
  · rw [hj]; exact hnA
  · rw [hj]; exact hk'

end Ctx

/-- The induction step: a minimal counterexample gives a `Ctx`. -/
theorem step {V C : Type*} [Fintype V] (A : V → V → Prop) (c : V → V → C) (x : V) (r b g : C)
    (hrb : r ≠ b) (hrg : r ≠ g) (hbg : b ≠ g) (hthird : ∀ k, k = r ∨ k = b ∨ k = g)
    (htot : ∀ p q, p ≠ q → A p q ∨ A q p) (hasymm : ∀ p q, A p q → ¬ A q p)
    (hout : ∀ y, A x y → c x y ≠ g) (hinn : ∀ y, A y x → c y x ≠ g)
    (htri : ∀ p q s, A p q → A q s → A s p → c p q ≠ c q s → c q s ≠ c s p → c s p ≠ c p q →
      False)
    (hmin : ∀ U : Set V, U.Nonempty → U ≠ Set.univ → ∃ z ∈ U, ∀ w ∈ U, ∃ k, R A c U k z w) :
    ∃ z, ∀ w, ∃ k, R A c Set.univ k z w := by
  classical
  by_contra hno
  push Not at hno
  -- `f p` reaches everything except `p`
  have key : ∀ p, ∃ z, (∀ w, w ≠ p → ∃ k, R A c Set.univ k z w) ∧
      ∀ k, ¬ R A c Set.univ k z p := by
    intro p
    obtain ⟨w₀, hw₀⟩ := hno p
    have hne : w₀ ≠ p := by
      rintro rfl
      exact hw₀ r Relation.ReflTransGen.refl
    obtain ⟨z, -, hz⟩ := hmin {p}ᶜ ⟨w₀, hne⟩ (fun he => by
      have : p ∈ ({p}ᶜ : Set V) := by rw [he]; exact Set.mem_univ p
      exact this rfl)
    have hz' : ∀ w, w ≠ p → ∃ k, R A c Set.univ k z w := fun w hw => by
      obtain ⟨k, hk⟩ := hz w hw
      exact ⟨k, hk.full⟩
    refine ⟨z, hz', fun k hk => ?_⟩
    obtain ⟨w, hw⟩ := hno z
    by_cases hwp : w = p
    · exact hw k (hwp ▸ hk)
    · obtain ⟨k', hk'⟩ := hz' w hwp
      exact hw k' hk'
  choose f hf hfn using key
  have hinj : Function.Injective f := by
    intro p q hpq
    by_contra hne
    obtain ⟨k, hk⟩ := hf p q (Ne.symm hne)
    exact hfn q k (hpq ▸ hk)
  let e : Equiv.Perm V := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  let v : ℤ → V := fun i => (e ^ i) x
  have hv : ∀ i, v (i + 1) = f (v i) := by
    intro i
    change (e ^ (i + 1)) x = e ((e ^ i) x)
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
  have hpred : ∀ i k, ¬ R A c Set.univ k (v (i + 1)) (v i) := fun i k => by
    rw [hv]; exact hfn _ k
  have hsurj : ∀ y, ∃ i, v i = y := by
    by_contra hns
    push Not at hns
    obtain ⟨y, hy⟩ := hns
    obtain ⟨z, ⟨i, hi⟩, hz⟩ := hmin (Set.range v) ⟨_, 0, rfl⟩ (fun he => by
      have : y ∈ Set.range v := by rw [he]; exact Set.mem_univ y
      obtain ⟨i, hi⟩ := this
      exact hy i hi)
    obtain ⟨k, hk⟩ := hz (v (i - 1)) ⟨_, rfl⟩
    refine hpred (i - 1) k ?_
    rw [show i - 1 + 1 = i by ring, hi]
    exact hk.full
  have hctx : Ctx A c v (Fintype.card V) x r b g := by
    refine ⟨hrb, hrg, hbg, hthird, fun y hy => htot x y hy.symm, fun y => hasymm x y, ?_, ?_, htri,
      hsurj, hpred, ?_, ?_, ?_⟩
    · intro y hy
      rcases hthird (c x y) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (hout y hy)
    · intro y hy
      rcases hthird (c y x) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (hinn y hy)
    · intro i j hij hj
      obtain ⟨z, ⟨t, ht1, ht2, rfl⟩, hz⟩ := hmin (Seg v i j) ⟨v i, i, le_rfl, hij, rfl⟩
        (fun he => by
          have h1 : (Finset.univ : Finset V) ⊆ (Finset.Icc i j).image v := by
            intro y _
            have : y ∈ Seg v i j := by rw [he]; exact Set.mem_univ y
            obtain ⟨t, h1, h2, h3⟩ := this
            exact Finset.mem_image.2 ⟨t, Finset.mem_Icc.2 ⟨h1, h2⟩, h3⟩
          have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
          rw [Finset.card_univ, Int.card_Icc] at h2
          omega)
      rcases ht1.lt_or_eq with h1 | rfl
      · obtain ⟨k, hk⟩ := hz (v (t - 1)) ⟨t - 1, by omega, by omega, rfl⟩
        refine absurd hk.full ?_
        have := hpred (t - 1) k
        rwa [show t - 1 + 1 = t by ring] at this
      · exact hz (v j) ⟨j, hij, le_rfl, rfl⟩
    · intro i w hw
      rw [hv]; exact hf _ w hw
    · intro i w hw
      obtain ⟨a, rfl⟩ := hsurj w
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by ring⟩
      rw [hv a]
      refine hf _ _ fun he => hw ?_
      rw [hv, hv, he]
  -- periodicity
  obtain ⟨d, hd1, hdN, hdx⟩ : ∃ d : ℤ, 1 ≤ d ∧ d ≤ Fintype.card V ∧ (e ^ d) x = x := by
    obtain ⟨a, a', hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun n : Fin (Fintype.card V + 1) => v (n : ℕ)) (by simp)
    have main : ∀ p q : Fin (Fintype.card V + 1), p < q → v (p : ℕ) = v (q : ℕ) →
        ∃ d : ℤ, 1 ≤ d ∧ d ≤ Fintype.card V ∧ (e ^ d) x = x := by
      intro p q hpq hEq
      have hpq' : (p : ℕ) < (q : ℕ) := hpq
      have hq := q.2
      refine ⟨((q : ℕ) : ℤ) - ((p : ℕ) : ℤ), by omega, by omega, ?_⟩
      rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply]
      change (e ^ (-((p : ℕ) : ℤ))) (v (q : ℕ)) = x
      rw [← hEq]
      change (e ^ (-((p : ℕ) : ℤ))) ((e ^ ((p : ℕ) : ℤ)) x) = x
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    rcases lt_or_gt_of_ne hne with h | h
    · exact main a a' h hEq
    · exact main a' a h hEq.symm
  have hper : ∀ t q : ℤ, v (t + d * q) = v t := by
    intro t q
    change (e ^ (t + d * q)) x = (e ^ t) x
    rw [zpow_add, Equiv.Perm.mul_apply, zpow_mul,
      Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hdx]
  have hrep : ∀ m a, m ≠ v (a + 1) →
      ∃ i j, v i = m ∧ v j = v a ∧ i ≤ j ∧ j ≤ i + (Fintype.card V : ℤ) - 2 := by
    intro m a hm
    obtain ⟨i, rfl⟩ := hsurj m
    have h1 := Int.emod_nonneg (a - i) (show d ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (a - i) (show 0 < d by omega)
    have h3 := Int.emod_add_mul_ediv (a - i) d
    have hj : v (i + (a - i) % d) = v a := by
      rw [← hper (i + (a - i) % d) ((a - i) / d)]
      congr 1
      linarith
    refine ⟨i, i + (a - i) % d, rfl, hj, by omega, ?_⟩
    have h4 : (a - i) % d ≠ d - 1 := by
      intro h4
      apply hm
      rw [hv, ← hj, ← hv, h4, show i + (d - 1) + 1 = i + d * 1 by ring, hper]
    omega
  obtain ⟨l', hl'⟩ := hsurj x
  obtain ⟨l, rfl⟩ : ∃ l, l' = l + 1 := ⟨l' - 1, by ring⟩
  have hlx : v l ≠ x := by
    intro he
    refine hpred l r ?_
    rw [hl', he]
    exact Relation.ReflTransGen.refl
  have hlA : A (v l) x := by
    rcases htot _ _ hlx with h1 | h1
    · exact h1
    · refine absurd (R.arc (c := c) h1) ?_
      have := hpred l (c x (v l))
      rwa [hl'] at this
  rcases hctx.inn _ hlA with h1 | h1
  · exact hctx.false_of_minimal hno hmin hrep hl' h1
  · exact hctx.swap.false_of_minimal hno hmin hrep hl' h1

/-- The theorem for all tournaments with at most `n` vertices. -/
theorem main (n : ℕ) : ∀ {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 3),
    Fintype.card V ≤ n → G.IsTournament → ¬ HasRainbowTriangle G c →
    (∀ x, ∃ i, ∀ y, (G.Adj x y → c x y ≠ i) ∧ (G.Adj y x → c y x ≠ i)) →
    ∃ z, ∀ w, ∃ k, R G.Adj c Set.univ k z w := by
  induction n with
  | zero =>
    intro V _ _ G c hn
    have := Fintype.card_pos (α := V)
    omega
  | succ n ih =>
    intro V _ _ G c hn hG hcyc hx
    classical
    obtain ⟨x⟩ := ‹Nonempty V›
    obtain ⟨g, hg⟩ := hx x
    have hcol : ∀ g : Fin 3, ∃ r b : Fin 3, r ≠ b ∧ r ≠ g ∧ b ≠ g ∧
        ∀ k, k = r ∨ k = b ∨ k = g := by decide
    obtain ⟨r, b, hrb, hrg, hbg, hthird⟩ := hcol g
    have hasymm : ∀ p q, G.Adj p q → ¬ G.Adj q p := by
      intro p q hpq
      have hne : p ≠ q := by
        rintro rfl
        exact hG.1 _ hpq
      exact (hG.2 p q hne).1 hpq
    have hneq : ∀ p q, G.Adj p q → p ≠ q := by
      rintro p q hpq rfl
      exact hG.1 _ hpq
    refine step G.Adj c x r b g hrb hrg hbg hthird ?_ hasymm (fun y => (hg y).1)
      (fun y => (hg y).2) ?_ ?_
    · intro p q hpq
      by_cases h : G.Adj q p
      · exact Or.inr h
      · exact Or.inl ((hG.2 p q hpq).2 h)
    · intro p q s h1 h2 h3 h4 h5 h6
      exact hcyc ⟨p, q, s, hneq _ _ h1, hneq _ _ h2, hneq _ _ h3, h1, h2, h3, h4, h5, h6⟩
    · intro U hU hU'
      have : Nonempty U := hU.to_subtype
      have hcard : Fintype.card U < Fintype.card V := by
        obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem U).1 hU'
        exact Fintype.card_subtype_lt hy
      obtain ⟨z, hz⟩ := ih (V := U) ⟨fun a b => G.Adj a b⟩ (fun a b => c a b) (by omega)
        ⟨fun a => hG.1 a, fun a b hab => hG.2 a b fun h => hab (Subtype.ext h)⟩
        (by
          rintro ⟨p, q, s, h1, h2, h3, h4⟩
          exact hcyc ⟨p, q, s, fun h => h1 (Subtype.ext h), fun h => h2 (Subtype.ext h),
            fun h => h3 (Subtype.ext h), h4⟩)
        (fun a => by
          obtain ⟨i, hi⟩ := hx a
          exact ⟨i, fun y => hi y⟩)
      refine ⟨z, z.2, fun w hw => ?_⟩
      obtain ⟨k, hk⟩ := hz ⟨w, hw⟩
      exact ⟨k, rtg_map Subtype.val
        (fun a b h => ⟨a.2, b.2, h.2.2.1, h.2.2.2⟩) hk⟩

end TwoAtEach

theorem sands_sauer_woodrow.variants.two_colours_at_each_vertex {V : Type} [Fintype V]
    [Nonempty V] (G : Digraph V) (c : V → V → Fin 3) (hG : G.IsTournament)
    (hcyc : ¬ HasRainbowTriangle G c)
    (hv : ∀ x, ∃ i, ∀ y, (G.Adj x y → c x y ≠ i) ∧ (G.Adj y x → c y x ≠ i)) :
    ∃ v, ∀ w, MonoReachable G c v w := by
  obtain ⟨z, hz⟩ := TwoAtEach.main _ G c le_rfl hG hcyc hv
  refine ⟨z, fun w => ?_⟩
  obtain ⟨k, hk⟩ := hz w
  exact ⟨k, TwoAtEach.rtg_map id (fun _ _ h => h.2.2) hk⟩

#print axioms sands_sauer_woodrow.variants.two_colours_at_each_vertex

end SandsSauerWoodrow
