import FormalConjecturesUtil

/-!
# Sands–Sauer–Woodrow for tournaments with two colours

Upstream statement: `SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours` in
`FormalConjectures/Other/SandsSauerWoodrow.lean` (google-deepmind/formal-conjectures, `main`,
Dec 2026). The definition `MonoReachable` and the theorem statement are copied verbatim.

Proof: take a minimal vertex set `S` without a vertex reaching all of `S`. For each `v ∈ S` some
`f v ∈ S` reaches all of `S \ {v}`, but not `v`; so `v → f v`, and `f` is injective. If two
consecutive arcs `v → f v → f (f v)` have different colours, the monochromatic path from `f (f v)`
to `v` extends to a path `f (f v) ⇝ f v` or `f v ⇝ v`, a contradiction. Otherwise the orbit of a
vertex under `f` is a monochromatic cycle, so `f v` reaches `v`, again a contradiction.
-/

namespace SandsSauerWoodrow

variable {V C : Type*}

/-- `w` is reachable from `v` by a monochromatic directed path for the arc colouring `c`: for
some colour `i` there is a directed walk from `v` to `w` using only arcs of colour `i`. -/
def MonoReachable (G : Digraph V) (c : V → V → C) (v w : V) : Prop :=
  ∃ i, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = i) v w

/-- Any set of vertices contains a vertex reaching the whole set (paths may leave the set). -/
theorem exists_reaching (G : Digraph V) (c : V → V → Fin 2) (hG : G.IsTournament)
    (S : Finset V) : S.Nonempty → ∃ v ∈ S, ∀ w ∈ S, MonoReachable G c v w := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
  intro hS
  by_contra hno
  push Not at hno
  have key : ∀ v : S, ∃ u : S, (∀ w ∈ S, w ≠ v.1 → MonoReachable G c u.1 w) ∧
      ¬ MonoReachable G c u.1 v.1 := by
    rintro ⟨v, hv⟩
    have hne : (S.erase v).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      obtain ⟨w, hw, hvw⟩ := hno v hv
      have hwv : w = v := by
        by_contra h
        have : w ∈ S.erase v := Finset.mem_erase.2 ⟨h, hw⟩
        rw [he] at this
        exact absurd this (Finset.notMem_empty w)
      exact hvw (hwv ▸ ⟨0, Relation.ReflTransGen.refl⟩)
    obtain ⟨u, hu, hur⟩ := ih _ (Finset.erase_ssubset hv) hne
    have huS := Finset.mem_of_mem_erase hu
    have h1 : ∀ w ∈ S, w ≠ v → MonoReachable G c u w :=
      fun w hw hwv => hur w (Finset.mem_erase.2 ⟨hwv, hw⟩)
    refine ⟨⟨u, huS⟩, h1, fun h2 => ?_⟩
    obtain ⟨w, hw, huw⟩ := hno u huS
    by_cases hwv : w = v
    · exact huw (hwv ▸ h2)
    · exact huw (h1 w hw hwv)
  choose f hf hfn using key
  -- `f v ≠ v` and `v → f v`
  have hadj : ∀ v : S, G.Adj v.1 (f v).1 := by
    intro v
    have hne : v.1 ≠ (f v).1 := by
      intro h
      apply hfn v
      rw [← h]
      exact ⟨0, Relation.ReflTransGen.refl⟩
    refine (hG.2 _ _ hne).2 fun h => hfn v ⟨_, Relation.ReflTransGen.single ⟨h, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro v w hvw
    by_contra hne
    apply hfn w
    rw [← hvw]
    exact hf v w.1 w.2 fun h => hne (Subtype.ext h.symm)
  -- consecutive arcs have the same colour
  have hcol : ∀ v : S, c (f v).1 (f (f v)).1 = c v.1 (f v).1 := by
    intro v
    by_contra hne
    have hback : MonoReachable G c (f (f v)).1 v.1 := by
      refine hf (f v) v.1 v.2 fun h => ?_
      have h' := hadj v
      rw [← h] at h'
      exact hG.1 _ h'
    obtain ⟨i, hi⟩ := hback
    have hcase : i = c v.1 (f v).1 ∨ i = c (f v).1 (f (f v)).1 := by omega
    rcases hcase with rfl | rfl
    · exact hfn (f v) ⟨_, hi.tail ⟨hadj v, rfl⟩⟩
    · exact hfn v ⟨_, Relation.ReflTransGen.head ⟨hadj (f v), rfl⟩ hi⟩
  -- so orbits are monochromatic, and they are cycles
  obtain ⟨s, hs⟩ := hS
  let v : S := ⟨s, hs⟩
  have hcolk : ∀ k : ℕ, c (f^[k] v).1 (f (f^[k] v)).1 = c v.1 (f v).1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ihk =>
      rw [Function.iterate_succ_apply', hcol, ihk]
  have hreach : ∀ k : ℕ, Relation.ReflTransGen
      (fun a b ↦ G.Adj a b ∧ c a b = c v.1 (f v).1) (f v).1 (f^[k + 1] v).1 := by
    intro k
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ihk =>
      rw [Function.iterate_succ_apply']
      exact ihk.tail ⟨hadj _, hcolk _⟩
  obtain ⟨n, hn, hper⟩ := hinj.mem_periodicPts v
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := hreach k
  rw [show f^[k + 1] v = v from hper] at this
  exact hfn v ⟨_, this⟩

theorem sands_sauer_woodrow.variants.two_colours {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) (c : V → V → Fin 2) (hG : G.IsTournament) :
    ∃ v, ∀ w, MonoReachable G c v w := by
  obtain ⟨v, -, hv⟩ := exists_reaching G c hG Finset.univ Finset.univ_nonempty
  exact ⟨v, fun w => hv w (Finset.mem_univ w)⟩

#print axioms sands_sauer_woodrow.variants.two_colours

end SandsSauerWoodrow
