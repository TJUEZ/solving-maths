import FormalConjectures.ErdosProblems.«834»

/-!
# Erdős Problem 834 (i): a proof

A 3-uniform hypergraph that is 3-critical for the transversal number has at most 10 edges, so it
has a vertex of degree at most 6. This is the argument of R. Li, arXiv:2512.24850, Theorem 3.1.
The Bollobás set-pair inequality it relies on is proved here by induction on the ground set.
-/

namespace Erdos834Proof

open Finset

/-- One step of the averaging argument in `bollobas`. -/
lemma weight_step (n a b : ℕ) (hb : 0 < b) :
    ((n : ℚ) - a - b) * (1 / ((a + b).choose a : ℚ)) + b * (1 / ((a + (b - 1)).choose a : ℚ))
      = n * (1 / ((a + b).choose a : ℚ)) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have h : (a + c + 1) * (a + c).choose a = (a + c + 1).choose a * (c + 1) := by
    have := Nat.choose_mul_succ_eq (a + c) a
    rw [show a + c + 1 - a = c + 1 by omega] at this
    linarith
  have h1 : ((a + c).choose a : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h2 : ((a + c + 1).choose a : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h' : ((a : ℚ) + c + 1) * (a + c).choose a = (a + c + 1).choose a * (c + 1) := by
    exact_mod_cast h
  simp only [Nat.add_sub_cancel, ← add_assoc]
  push_cast
  field_simp
  linarith

/-- **Bollobás's set-pair inequality.** -/
theorem bollobas {V ι : Type*} [DecidableEq V] [DecidableEq ι] (n : ℕ) :
    ∀ (X : Finset V), X.card = n → ∀ (I : Finset ι) (A B : ι → Finset V),
      (∀ i ∈ I, A i ⊆ X) → (∀ i ∈ I, B i ⊆ X) → (∀ i ∈ I, Disjoint (A i) (B i)) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j)) →
      ∑ i ∈ I, (1 / (((A i).card + (B i).card).choose (A i).card : ℚ)) ≤ 1 := by
  induction n with
  | zero =>
    intro X hX I A B hA hB _ hc
    have hX0 : X = ∅ := card_eq_zero.mp hX
    subst hX0
    have hI : I.card ≤ 1 := card_le_one.mpr fun i hi j hj ↦ by
      by_contra hij
      exact hc i hi j hj hij (by simp [subset_empty.mp (hA i hi)])
    calc _ = ∑ i ∈ I, (1 : ℚ) := sum_congr rfl fun i hi ↦ by
            simp [subset_empty.mp (hA i hi)]
      _ ≤ 1 := by simpa using hI
  | succ n ih =>
    intro X hX I A B hA hB hd hc
    by_cases hne : ∃ j ∈ I, B j = ∅
    · obtain ⟨j, hj, hBj⟩ := hne
      have hI : I = {j} := by
        refine eq_singleton_iff_unique_mem.mpr ⟨hj, fun i hi ↦ ?_⟩
        by_contra hij
        exact hc i hi j hj hij (by simp [hBj])
      simp [hI, hBj]
    push Not at hne
    have key : ∀ x ∈ X, ∑ i ∈ I with x ∉ A i,
        (1 / (((A i).card + ((B i).erase x).card).choose (A i).card : ℚ)) ≤ 1 := by
      intro x hx
      refine ih (X.erase x) (by rw [card_erase_of_mem hx, hX]; rfl) _ A (fun i ↦ (B i).erase x)
        ?_ ?_ ?_ ?_
      · intro i hi
        rw [mem_filter] at hi
        exact subset_erase.mpr ⟨hA i hi.1, hi.2⟩
      · intro i hi
        exact erase_subset_erase x (hB i (mem_filter.mp hi).1)
      · intro i hi
        exact (hd i (mem_filter.mp hi).1).mono_right (erase_subset _ _)
      · intro i hi j hj hij hdis
        rw [mem_filter] at hi hj
        refine hc i hi.1 j hj.1 hij (disjoint_left.mpr fun y hy hy' ↦ ?_)
        exact disjoint_left.mp hdis hy (mem_erase.mpr ⟨fun h ↦ hi.2 (h ▸ hy), hy'⟩)
    have hsum : ∑ x ∈ X, ∑ i ∈ I with x ∉ A i,
        (1 / (((A i).card + ((B i).erase x).card).choose (A i).card : ℚ))
        = ((n + 1 : ℕ) : ℚ) * ∑ i ∈ I, (1 / (((A i).card + (B i).card).choose (A i).card : ℚ)) := by
      simp_rw [sum_filter]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [← sum_filter]
      have hBpos : 0 < (B i).card := card_pos.mpr (hne i hi)
      have hsplit : X.filter (fun x ↦ x ∉ A i) = (X \ (A i ∪ B i)) ∪ B i := by
        ext x
        have h1 := @hB i hi x
        have h2 : x ∈ B i → x ∉ A i := fun h h' ↦ disjoint_left.mp (hd i hi) h' h
        simp only [mem_filter, mem_union, mem_sdiff]
        tauto
      have hdj : Disjoint (X \ (A i ∪ B i)) (B i) :=
        disjoint_left.mpr fun x hx hx' ↦ (mem_sdiff.mp hx).2 (mem_union_right _ hx')
      rw [hsplit, sum_union hdj]
      have e1 : ∑ x ∈ X \ (A i ∪ B i),
          (1 / (((A i).card + ((B i).erase x).card).choose (A i).card : ℚ))
          = ((n + 1 : ℕ) - (A i).card - (B i).card : ℚ) *
            (1 / (((A i).card + (B i).card).choose (A i).card : ℚ)) := by
        rw [sum_congr rfl (g := fun _ ↦
          (1 / (((A i).card + (B i).card).choose (A i).card : ℚ))) fun x hx ↦ by
            rw [erase_eq_of_notMem fun h ↦ (mem_sdiff.mp hx).2 (mem_union_right _ h)]]
        rw [sum_const, nsmul_eq_mul]
        congr 1
        have hc1 := card_sdiff_add_card_eq_card (union_subset (hA i hi) (hB i hi))
        rw [card_union_of_disjoint (hd i hi), hX] at hc1
        have : ((X \ (A i ∪ B i)).card : ℚ) + ((A i).card + (B i).card) = ((n + 1 : ℕ) : ℚ) := by
          exact_mod_cast hc1
        linarith
      have e2 : ∑ x ∈ B i,
          (1 / (((A i).card + ((B i).erase x).card).choose (A i).card : ℚ))
          = (B i).card * (1 / (((A i).card + ((B i).card - 1)).choose (A i).card : ℚ)) := by
        rw [sum_congr rfl (g := fun _ ↦
          (1 / (((A i).card + ((B i).card - 1)).choose (A i).card : ℚ))) fun x hx ↦ by
            rw [card_erase_of_mem hx]]
        rw [sum_const, nsmul_eq_mul]
      rw [e1, e2]
      exact weight_step _ _ _ hBpos
    have hle := sum_le_sum key
    rw [hsum, sum_const, nsmul_eq_mul, mul_one, hX] at hle
    have hpos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
    exact le_of_mul_le_mul_left (by linarith) hpos

/-- A transversally 3-critical 3-uniform hypergraph has at most 10 edges. -/
theorem card_le_ten {V : Type*} [Fintype V] [DecidableEq V] (H : Finset (Finset V))
    (hu : H.IsUniform 3) (h2 : ¬ (H : Set (Finset V)).HasFiniteTransversal 2)
    (hcrit : ∀ e ∈ H, (H.erase e : Set (Finset V)).HasFiniteTransversal 2) : H.card ≤ 10 := by
  have hex : ∀ e : Finset V, ∃ S : Finset V, e ∈ H →
      S.card ≤ 2 ∧ Disjoint e S ∧ ∀ f ∈ H, f ≠ e → ¬ Disjoint f S := by
    intro e
    by_cases he : e ∈ H
    · obtain ⟨S, hS, hhit⟩ := hcrit e he
      have hhit' : ∀ f ∈ H, f ≠ e → ¬ Disjoint f S := by
        intro f hf hfe hdis
        obtain ⟨v, hv, hvf⟩ := hhit f (by simp [hf, hfe])
        exact disjoint_left.mp hdis hvf hv
      refine ⟨S, fun _ ↦ ⟨hS, ?_, hhit'⟩⟩
      by_contra hne
      refine h2 ⟨S, hS, fun f hf ↦ ?_⟩
      have hnd : ¬ Disjoint f S := by
        by_cases hfe : f = e
        · rwa [hfe]
        · exact hhit' f hf hfe
      obtain ⟨v, hvf, hvS⟩ := not_disjoint_iff.mp hnd
      exact ⟨v, hvS, hvf⟩
    · exact ⟨∅, fun h ↦ absurd h he⟩
  choose B hB using hex
  have hb := bollobas _ (univ : Finset V) rfl H id B (fun _ _ ↦ subset_univ _)
    (fun _ _ ↦ subset_univ _) (fun e he ↦ (hB e he).2.1)
    (fun f hf e he hfe ↦ (hB e he).2.2 f hf hfe)
  have hw : ∀ e ∈ H, (1 / 10 : ℚ) ≤
      1 / (((id e).card + (B e).card).choose (id e).card : ℚ) := by
    intro e he
    have h3 : (id e).card = 3 := hu e he
    have := (hB e he).1
    rw [h3]
    interval_cases (B e).card <;> norm_num [Nat.choose]
  have := (sum_le_sum hw).trans hb
  rw [sum_const, nsmul_eq_mul] at this
  have h10 : (H.card : ℚ) ≤ 10 := by linarith
  exact_mod_cast h10

end Erdos834Proof

/-- **Erdős Problem 834 (i)**, as stated in formal-conjectures, holds. -/
theorem Erdos834.erdos_834.parts.i.proof : type_of% @Erdos834.erdos_834.parts.i := by
  rintro ⟨n, H, hu, -, h2, hcrit, hdeg⟩
  have h10 := Erdos834Proof.card_le_ten H hu h2 hcrit
  have hcount : ∑ v : Fin n, H.hypergraphDegree v = 3 * H.card := by
    unfold Finset.hypergraphDegree
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_congr rfl hu, Finset.sum_const, smul_eq_mul, mul_comm]
  have hge : 7 * n ≤ 3 * H.card := by
    rw [← hcount]
    calc 7 * n = ∑ _v : Fin n, 7 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v _ ↦ hdeg v
  have hch : H.card ≤ n.choose 3 := by
    have hsub : H ⊆ Finset.univ.powersetCard 3 := fun e he ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu e he⟩
    simpa using Finset.card_le_card hsub
  have hn : n ≤ 4 := by omega
  have h0 : H.card = 0 := by
    clear hcount h10 hdeg hcrit h2 hu
    generalize H.card = c at hge hch ⊢
    interval_cases n <;> norm_num [Nat.choose] at hch <;> omega
  rw [Finset.card_eq_zero] at h0
  exact h2 ⟨∅, by simp, by simp [h0]⟩

#print axioms Erdos834.erdos_834.parts.i.proof
