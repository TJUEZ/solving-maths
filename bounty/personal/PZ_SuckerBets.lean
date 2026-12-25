import Mathlib

/-!
Ekhad and Zeilberger, "A Treatise on Sucker's Bets" (arXiv:1710.10344), conjecture on the joint
limit law of the three pairwise statistics on words with `n` copies of each of three letters.
Main result: `SuckerBets.suckers_bets`. The letters 1, 2, 3 of the paper are 0, 1, 2 here;
`stat w 0 1 = s₁`, `stat w 1 2 = s₂`, `stat w 2 0 = s₃`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BoundedContinuousFunction

namespace SuckerBets

/-! ### Combinatorial definitions -/

/-- Words with `n` copies of each of three letters. -/
def words (n : ℕ) : Finset (Fin (3 * n) → Fin 3) :=
  univ.filter fun w => ∀ p, #{i | w i = p} = n

/-- (number of `q` before `p`) minus (number of `p` before `q`). -/
def stat {m : ℕ} (w : Fin m → Fin 3) (p q : Fin 3) : ℤ :=
  (#{x : Fin m × Fin m | x.1 < x.2 ∧ w x.1 = q ∧ w x.2 = p} : ℤ) -
    #{x : Fin m × Fin m | x.1 < x.2 ∧ w x.1 = p ∧ w x.2 = q}

/-- signed comparison -/
noncomputable def sg (x y : ℝ) : ℝ := if y < x then 1 else if x < y then -1 else 0

noncomputable def T (n : ℕ) (u : ℕ × Fin 3 → ℝ) (p q : Fin 3) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, sg (u (i, p)) (u (j, q))

noncomputable def TF (n : ℕ) (u : Fin n × Fin 3 → ℝ) (p q : Fin 3) : ℝ :=
  ∑ i, ∑ j, sg (u (i, p)) (u (j, q))

lemma stat_eq {m : ℕ} (w : Fin m → Fin 3) (p q : Fin 3) :
    (stat w p q : ℝ) = ∑ a, ∑ b, if w a = p ∧ w b = q then sg (a : ℕ) (b : ℕ) else 0 := by
  have h1 : ((#{x : Fin m × Fin m | x.1 < x.2 ∧ w x.1 = q ∧ w x.2 = p} : ℤ) : ℝ) =
      ∑ a, ∑ b, if b < a ∧ w b = q ∧ w a = p then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type'
      (f := fun b a => if b < a ∧ w b = q ∧ w a = p then (1 : ℝ) else 0)]
    simp
  have h2 : ((#{x : Fin m × Fin m | x.1 < x.2 ∧ w x.1 = p ∧ w x.2 = q} : ℤ) : ℝ) =
      ∑ a, ∑ b, if a < b ∧ w a = p ∧ w b = q then (1 : ℝ) else 0 := by
    rw [← Fintype.sum_prod_type'
      (f := fun a b => if a < b ∧ w a = p ∧ w b = q then (1 : ℝ) else 0)]
    simp
  unfold stat
  rw [Int.cast_sub, h1, h2, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · by_cases hp : w a = p <;> by_cases hq : w b = q <;> simp [sg, h, h.not_gt, hp, hq]
  · subst h; simp [sg]
  · by_cases hp : w a = p <;> by_cases hq : w b = q <;> simp [sg, h, h.not_gt, hp, hq]

lemma stat_equiv {n : ℕ} (e : Fin n × Fin 3 ≃ Fin (3 * n)) (p q : Fin 3) :
    (stat (fun a => (e.symm a).2) p q : ℝ) = TF n (fun x => ((e x : ℕ) : ℝ)) p q := by
  rw [stat_eq, ← e.sum_comp]
  simp_rw [← e.sum_comp (fun b => ite _ _ _)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, TF]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p (by intro b _ hb; simp [hb]) (by simp)]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single q (by intro b _ hb; simp [hb]) (by simp)]
  simp

lemma snd_mem_words {n : ℕ} (e : Fin n × Fin 3 ≃ Fin (3 * n)) :
    (fun a => (e.symm a).2) ∈ words n := by
  simp only [words, mem_filter, mem_univ, true_and]
  intro p
  have : ({i | (e.symm i).2 = p} : Finset (Fin (3 * n))) =
      (univ.image fun i : Fin n => e (i, p)) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro rfl; exact ⟨(e.symm a).1, by simp⟩
    · rintro ⟨i, rfl⟩; simp
  rw [this, card_image_of_injective _ (fun i j h => by simpa using h)]
  simp

/-- all fibres of `e ↦ word` have the same size -/
lemma fiber_card {n : ℕ} {w w' : Fin (3 * n) → Fin 3} (hw : w ∈ words n) (hw' : w' ∈ words n) :
    #{e : Fin n × Fin 3 ≃ Fin (3 * n) | (fun a => (e.symm a).2) = w} =
    #{e : Fin n × Fin 3 ≃ Fin (3 * n) | (fun a => (e.symm a).2) = w'} := by
  simp only [words, mem_filter, mem_univ, true_and] at hw hw'
  have hσ : ∀ p, Nonempty ({i // w i = p} ≃ {i // w' i = p}) := fun p =>
    Fintype.card_eq.1 (by rw [Fintype.card_subtype, Fintype.card_subtype, hw, hw'])
  let σ : Fin (3 * n) ≃ Fin (3 * n) :=
    (Equiv.sigmaFiberEquiv w).symm.trans
      ((Equiv.sigmaCongrRight fun p => (hσ p).some).trans (Equiv.sigmaFiberEquiv w'))
  have hs : ∀ a, w' (σ a) = w a := fun a => ((hσ (w a)).some ⟨a, rfl⟩).2
  refine card_bij (fun e _ => e.trans σ) ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    ext a
    have := hs (σ.symm a)
    rw [Equiv.apply_symm_apply] at this
    rw [this, ← he]; simp
  · intro e _ e' _ h
    ext x
    have := congrArg (fun g => g x) h
    simpa using congrArg Fin.val (σ.injective (by simpa using this))
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    refine ⟨e.trans σ.symm, ?_, by ext; simp⟩
    simp only [mem_filter, mem_univ, true_and]
    ext a
    rw [← hs a, ← he]; simp

/-- Average over words = average over labelled bijections. -/
lemma avg_words (n : ℕ) (G : (Fin (3 * n) → Fin 3) → ℝ) :
    (∑ w ∈ words n, G w) / #(words n) =
    (∑ e : Fin n × Fin 3 ≃ Fin (3 * n), G (fun a => (e.symm a).2)) /
      Fintype.card (Fin n × Fin 3 ≃ Fin (3 * n)) := by
  classical
  have e0 : Fin n × Fin 3 ≃ Fin (3 * n) :=
    Fintype.equivOfCardEq (by simp [mul_comm])
  set w0 := fun a => (e0.symm a).2
  have hw0 : w0 ∈ words n := snd_mem_words e0
  set c := #{e : Fin n × Fin 3 ≃ Fin (3 * n) | (fun a => (e.symm a).2) = w0} with hc
  have hcpos : 0 < c := card_pos.2 ⟨e0, by simp [w0]⟩
  have key : ∀ H : (Fin (3 * n) → Fin 3) → ℝ,
      ∑ e : Fin n × Fin 3 ≃ Fin (3 * n), H (fun a => (e.symm a).2) = c * ∑ w ∈ words n, H w := by
    intro H
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := words n)
      (g := fun e : Fin n × Fin 3 ≃ Fin (3 * n) => fun a => (e.symm a).2)
      (fun e _ => snd_mem_words e), mul_sum]
    refine sum_congr rfl fun w hw => ?_
    rw [sum_congr rfl (g := fun _ => H w) (fun e he => by rw [(mem_filter.1 he).2]), sum_const,
      nsmul_eq_mul, fiber_card hw hw0]
  have h1 := key fun _ => 1
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
  rw [key G, h1, mul_div_mul_left _ _ (by exact_mod_cast hcpos.ne')]

/-- For injective real labels, averaging over relabelings gives the average over bijections. -/
lemma avg_perm {n : ℕ} (u : Fin n × Fin 3 → ℝ) (hu : Function.Injective u)
    (g : (Fin 3 → Fin 3 → ℝ) → ℝ) :
    ∑ τ : Equiv.Perm (Fin n × Fin 3), g (TF n (u ∘ τ)) =
    ∑ e : Fin n × Fin 3 ≃ Fin (3 * n), g (TF n (fun x => ((e x : ℕ) : ℝ))) := by
  classical
  have hcard : #(univ.image u) = 3 * n := by
    rw [card_image_of_injective _ hu]; simp [mul_comm]
  let o := (univ.image u).orderIsoOfFin hcard
  let e0 : Fin n × Fin 3 ≃ Fin (3 * n) :=
    (Equiv.ofBijective (fun x => (⟨u x, by simp⟩ : univ.image u))
      ⟨fun x y h => hu (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        obtain ⟨x, -, rfl⟩ := mem_image.1 hy; exact ⟨x, rfl⟩⟩).trans o.symm.toEquiv
  have hlt : ∀ x y, u x < u y ↔ e0 x < e0 y := by
    intro x y
    simp only [e0, Equiv.trans_apply, Equiv.ofBijective_apply]
    exact (o.symm.lt_iff_lt (x := ⟨u x, by simp⟩) (y := ⟨u y, by simp⟩)).symm
  have hsg : ∀ x y, sg (u x) (u y) = sg ((e0 x : ℕ) : ℝ) ((e0 y : ℕ) : ℝ) := by
    intro x y
    simp only [sg, hlt, Nat.cast_lt, Fin.lt_def]
  refine Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) e0) _ _ fun τ => ?_
  congr 1
  ext p q
  simp only [TF, Function.comp, hsg]
  rfl


/-! ### Probability -/

abbrev I := unitInterval
abbrev Ω := ℕ × Fin 3 → I
noncomputable abbrev P : Measure Ω := Measure.infinitePi fun _ => (volume : Measure I)

noncomputable def xi (u : Ω) (a : ℕ × Fin 3) : ℝ := 2 * (u a : ℝ) - 1

noncomputable def h (x y : ℝ) : ℝ := sg x y - (2 * x - 1) + (2 * y - 1)

lemma h_antisymm (x y : ℝ) : h x y = -h y x := by
  unfold h sg
  rcases lt_trichotomy x y with H | H | H
  · simp [H, H.not_gt]; ring
  · subst H; simp
  · simp [H, H.not_gt]; ring

lemma sg_meas : Measurable fun z : ℝ × ℝ => sg z.1 z.2 := by
  unfold sg
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
      measurable_const)

lemma h_meas : Measurable fun z : ℝ × ℝ => h z.1 z.2 := by
  unfold h
  exact (sg_meas.sub (by fun_prop)).add (by fun_prop)

lemma sg_abs (x y : ℝ) : |sg x y| ≤ 1 := by
  unfold sg; split_ifs <;> simp

lemma h_abs (x y : I) : |h x y| ≤ 3 := by
  have h1 := abs_le.1 (sg_abs x y)
  have := x.2.1; have := x.2.2; have := y.2.1; have := y.2.2
  unfold h
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2]

lemma integral_I (f : ℝ → ℝ) : ∫ x : I, f x = ∫ x in (0:ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact integral_subtype_comap measurableSet_Icc f

lemma sg_integral (y : I) : ∫ x : I, sg x y = 1 - 2 * (y : ℝ) := by
  rw [integral_I (fun x => sg x y)]
  have hy0 := y.2.1; have hy1 := y.2.2
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x => sg x y) volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun
      ((sg_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by simpa using sg_abs x y
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 y) (hint y 1)]
  have e1 : ∫ x in (0:ℝ)..y, sg x y = ∫ x in (0:ℝ)..y, (-1:ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (y:ℝ)] with x hx hx'
    rw [Set.uIoc_of_le hy0] at hx'
    have : x < y := lt_of_le_of_ne hx'.2 hx
    simp [sg, this, this.not_gt]
  have e2 : ∫ x in (y:ℝ)..1, sg x y = ∫ x in (y:ℝ)..1, (1:ℝ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx' => ?_)
    rw [Set.uIoc_of_le hy1] at hx'
    simp [sg, hx'.1]
  rw [e1, e2]; simp; ring

lemma I_integrable {f : I → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f := .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

lemma id_integral : ∫ x : I, (2 * (x:ℝ) - 1) = 0 := by
  rw [integral_I (fun x => 2 * x - 1), intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop) (by simp),
    intervalIntegral.integral_const_mul, integral_id]
  norm_num

lemma id_sq_integral : ∫ x : I, (2 * (x:ℝ) - 1) ^ 2 = 1 / 3 := by
  rw [integral_I (fun x => (2 * x - 1) ^ 2)]
  have : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun x : ℝ => (2 * x - 1) ^ 3 / 6)
      ((2 * x - 1) ^ 2) x := by
    intro x _
    have := (((hasDerivAt_id x).const_mul 2).sub_const 1).pow 3 |>.div_const 6
    convert! this using 1; simp only [id]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

lemma h_integral (y : I) : ∫ x : I, h x y = 0 := by
  have i1 : Integrable fun x : I => sg x y :=
    I_integrable (sg_meas.comp (measurable_subtype_coe.prodMk measurable_const))
      fun x => sg_abs x y
  have i2 : Integrable fun x : I => (2 * (x:ℝ) - 1) :=
    I_integrable (by fun_prop) (C := 1) fun x => by
      have := x.2.1; have := x.2.2; rw [abs_le]; constructor <;> linarith
  unfold h
  have i3 : Integrable fun x : I => sg x y - (2 * (x:ℝ) - 1) := i1.sub i2
  rw [integral_add i3 (integrable_const _), integral_sub i1 i2, sg_integral, id_integral]
  simp

lemma indepP : iIndepFun (fun (a : ℕ × Fin 3) (u : Ω) => u a) P :=
  iIndepFun_infinitePi (P := fun _ : ℕ × Fin 3 => (volume : Measure I)) (X := fun _ x => x)
    fun _ => measurable_id

lemma mapP (a : ℕ × Fin 3) : P.map (fun u : Ω => u a) = volume :=
  Measure.infinitePi_map_eval _ a

lemma ortho {a b c d : ℕ × Fin 3} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ∫ u, h (u a) (u b) * h (u c) (u d) ∂P = 0 := by
  classical
  let S : Finset (ℕ × Fin 3) := {b, c, d}
  have hind : IndepFun (fun u : Ω => u a) (fun u : Ω => (u b, u c, u d)) P := by
    have := indepP.indepFun_finset {a} S (by simp [S, hab, hac, had]) (fun _ => by fun_prop)
    exact this.comp (φ := fun f : ({a} : Finset (ℕ × Fin 3)) → I => f ⟨a, by simp⟩)
      (ψ := fun f : S → I => (f ⟨b, by simp [S]⟩, f ⟨c, by simp [S]⟩, f ⟨d, by simp [S]⟩))
      (measurable_pi_apply _) ((measurable_pi_apply _).prodMk
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply a).aemeasurable (Measurable.aemeasurable (by fun_prop))).1 hind
  let F : I × I × I × I → ℝ := fun z => h z.1 z.2.1 * h z.2.2.1 z.2.2.2
  have hF : Measurable F :=
    (h_meas.comp (by fun_prop : Measurable fun z : I × I × I × I => ((z.1:ℝ), (z.2.1:ℝ)))).mul
    (h_meas.comp (by fun_prop : Measurable fun z : I × I × I × I => ((z.2.2.1:ℝ), (z.2.2.2:ℝ))))
  have : ∫ u, h (u a) (u b) * h (u c) (u d) ∂P =
      ∫ z, F z ∂(P.map fun u : Ω => (u a, u b, u c, u d)) := by
    rw [integral_map (by fun_prop) hF.aestronglyMeasurable]
  rw [this, hmap, mapP, integral_prod_symm]
  · simp only [F, integral_mul_const, h_integral, zero_mul, integral_zero]
  · refine .of_bound hF.aestronglyMeasurable 9 (ae_of_all _ fun z => ?_)
    simp only [F, Real.norm_eq_abs, abs_mul]
    nlinarith [h_abs z.1 z.2.1, h_abs z.2.2.1 z.2.2.2, abs_nonneg (h z.1 z.2.1),
      abs_nonneg (h z.2.2.1 z.2.2.2)]

noncomputable def R (n : ℕ) (u : Ω) (p q : Fin 3) : ℝ :=
  ∑ x ∈ range n ×ˢ range n, h (u (x.1, p)) (u (x.2, q))

lemma hu_meas (a b : ℕ × Fin 3) : Measurable fun u : Ω => h (u a) (u b) :=
  h_meas.comp (by fun_prop : Measurable fun u : Ω => ((u a : ℝ), (u b : ℝ)))

lemma R_meas (n : ℕ) (p q : Fin 3) : Measurable fun u => R n u p q :=
  Finset.measurable_fun_sum _ fun _ _ => hu_meas _ _

lemma hh_int (a b c d : ℕ × Fin 3) : Integrable (fun u : Ω => h (u a) (u b) * h (u c) (u d)) P := by
  refine .of_bound ((hu_meas a b).mul (hu_meas c d)).aestronglyMeasurable 9 (ae_of_all _ fun u => ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  nlinarith [h_abs (u a) (u b), h_abs (u c) (u d), abs_nonneg (h (u a) (u b)),
    abs_nonneg (h (u c) (u d))]

lemma R_sq_expand (n : ℕ) (p q : Fin 3) (u : Ω) : R n u p q ^ 2 =
    ∑ x ∈ range n ×ˢ range n, ∑ y ∈ range n ×ˢ range n,
      h (u (x.1, p)) (u (x.2, q)) * h (u (y.1, p)) (u (y.2, q)) := by
  rw [R, sq, sum_mul_sum]

lemma R_sq_int (n : ℕ) (p q : Fin 3) : Integrable (fun u => R n u p q ^ 2) P := by
  simp_rw [R_sq_expand]
  exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hh_int _ _ _ _

lemma R_sq (n : ℕ) {p q : Fin 3} (hpq : p ≠ q) : ∫ u, R n u p q ^ 2 ∂P ≤ 9 * (n:ℝ) ^ 2 := by
  simp_rw [R_sq_expand]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hh_int _ _ _ _]
  have : ∀ x ∈ range n ×ˢ range n, ∫ u, ∑ y ∈ range n ×ˢ range n,
      h (u (x.1, p)) (u (x.2, q)) * h (u (y.1, p)) (u (y.2, q)) ∂P ≤ 9 := by
    intro x hx
    rw [integral_finsetSum _ fun y _ => hh_int _ _ _ _, sum_eq_single_of_mem x hx]
    · calc _ ≤ ∫ _ : Ω, (9:ℝ) ∂P := integral_mono (hh_int _ _ _ _) (integrable_const _) fun u => by
            have := abs_le.1 (h_abs (u (x.1, p)) (u (x.2, q)))
            show _ * _ ≤ (9:ℝ)
            nlinarith [this.1, this.2]
        _ = 9 := by simp
    · intro y _ hy
      by_cases h1 : x.1 = y.1
      · have h2 : x.2 ≠ y.2 := fun h2 => hy (Prod.ext h1.symm h2.symm)
        have e : ∀ u : Ω, h (u (x.1, p)) (u (x.2, q)) * h (u (y.1, p)) (u (y.2, q)) =
            h (u (x.2, q)) (u (x.1, p)) * h (u (y.2, q)) (u (y.1, p)) := fun u => by
          rw [h_antisymm (u (x.1, p)), h_antisymm (u (y.1, p)), neg_mul_neg]
        simp_rw [e]
        exact ortho (by simp [hpq.symm]) (by simp [h2]) (by simp [hpq.symm])
      · exact ortho (by simp [hpq]) (by simp [h1]) (by simp [hpq])
  refine (sum_le_sum this).trans ?_
  simp; nlinarith

lemma T_decomp (n : ℕ) (u : Ω) (p q : Fin 3) :
    T n (fun a => (u a : ℝ)) p q =
      n * ∑ i ∈ range n, (xi u (i, p) - xi u (i, q)) + R n u p q := by
  rw [R, sum_product, T, sum_sub_distrib, mul_sub, mul_sum, mul_sum]
  have h1 : ∑ i ∈ range n, (n:ℝ) * xi u (i, p) =
      ∑ i ∈ range n, ∑ j ∈ range n, xi u (i, p) := by simp
  have h2 : ∑ i ∈ range n, (n:ℝ) * xi u (i, q) =
      ∑ i ∈ range n, ∑ j ∈ range n, xi u (j, q) := by
    rw [sum_comm]; simp
  rw [h1, h2, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp [h, xi]; ring

lemma indepRow : iIndepFun (fun (k : ℕ) (u : Ω) => fun p : Fin 3 => u (k, p)) P := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k => by fun_prop)]
  have hrow : ∀ k : ℕ, P.map (fun u : Ω => fun p : Fin 3 => u (k, p)) =
      Measure.infinitePi fun _ : Fin 3 => (volume : Measure I) := by
    intro k
    have h1 : iIndepFun (fun (p : Fin 3) (u : Ω) => u (k, p)) P :=
      indepP.precomp (g := fun p : Fin 3 => (k, p)) (fun p q hpq => by simpa using hpq)
    rw [h1.map_fun_eq_infinitePi_map (fun p => by fun_prop)]
    congr; ext1 p; exact mapP _
  simp_rw [hrow]
  have h2 := iIndepFun_uncurry_infinitePi' (ι := ℕ) (κ := Fin 3) (X := fun _ _ (x : I) => x)
    (fun _ _ => (volume : Measure I)) (fun _ _ => measurable_id)
  have h3 := h2.map_fun_eq_infinitePi_map (fun p => by fun_prop)
  have h4 : ∀ p : ℕ × Fin 3, (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Fin 3 =>
      (volume : Measure I)).map (fun ω => ω p.1 p.2) = volume := by
    intro p
    have e : (fun ω : ℕ → Fin 3 → I => ω p.1 p.2) = (fun x : Fin 3 → I => x p.2) ∘
      (fun ω : ℕ → Fin 3 → I => ω p.1) := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.infinitePi_map_eval,
      Measure.infinitePi_map_eval]
  simp_rw [h4] at h3
  have h5 : P = Measure.map (fun (ω : ℕ → Fin 3 → I) (p : ℕ × Fin 3) => ω p.1 p.2)
    (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Fin 3 => (volume : Measure I)) :=
    h3.symm
  rw [h5, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

lemma var_comb {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {W : Fin 3 → Ω' → ℝ} (hW : iIndepFun W Q) (h2 : ∀ k, MemLp (W k) 2 Q) {s : ℝ}
    (hs : ∀ k, Var[W k; Q] = s) (c : Fin 3 → ℝ) :
    Var[fun ω => ∑ k, c k * W k ω; Q] = s * ∑ k, c k ^ 2 := by
  have e : (fun ω => ∑ k, c k * W k ω) = ∑ k, fun ω => c k * W k ω := by ext; simp
  rw [e, IndepFun.variance_sum (fun k _ => (h2 k).const_mul (c k))]
  · simp_rw [variance_const_mul, hs]
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  · intro i _ j _ hij
    exact (hW.indepFun hij).comp (measurable_const_mul (c i)) (measurable_const_mul (c j))

/-- coefficients after summation by parts -/
def co (t : Fin 3 → ℝ) : Fin 3 → ℝ := fun k => t k - t (k + 2)

lemma co_sum (t w : Fin 3 → ℝ) : ∑ k, t k * (w k - w (k + 1)) = ∑ k, co t k * w k := by
  simp [Fin.sum_univ_three, co]; ring

lemma xi_abs (u : Ω) (a : ℕ × Fin 3) : |xi u a| ≤ 1 := by
  have := (u a).2.1; have := (u a).2.2
  rw [xi, abs_le]; constructor <;> linarith

lemma xi_meas (a : ℕ × Fin 3) : Measurable fun u => xi u a := by unfold xi; fun_prop

lemma xi_memLp (a : ℕ × Fin 3) : MemLp (fun u => xi u a) 2 P :=
  .of_bound (xi_meas a).aestronglyMeasurable 1 (ae_of_all _ fun u => xi_abs u a)

lemma xi_mean (a : ℕ × Fin 3) : ∫ u, xi u a ∂P = 0 := by
  have := integral_map (μ := P) (φ := fun u : Ω => u a) (measurable_pi_apply a).aemeasurable
    (f := fun x : I => 2 * (x:ℝ) - 1) (Measurable.aestronglyMeasurable (by fun_prop))
  rw [mapP, id_integral] at this
  exact this.symm

lemma xi_var (a : ℕ × Fin 3) : Var[fun u => xi u a; P] = 1 / 3 := by
  rw [variance_of_integral_eq_zero (xi_meas a).aemeasurable (xi_mean a)]
  have := integral_map (μ := P) (φ := fun u : Ω => u a) (measurable_pi_apply a).aemeasurable
    (f := fun x : I => (2 * (x:ℝ) - 1) ^ 2) (Measurable.aestronglyMeasurable (by fun_prop))
  rw [mapP, id_sq_integral] at this
  exact this.symm

noncomputable def X (t : Fin 3 → ℝ) (i : ℕ) (u : Ω) : ℝ :=
  ∑ k, t k * (xi u (i, k) - xi u (i, k + 1))

lemma X_eq (t : Fin 3 → ℝ) (i : ℕ) : X t i = fun u => ∑ k, co t k * xi u (i, k) := by
  ext u; exact co_sum t fun k => xi u (i, k)

lemma X_memLp (t : Fin 3 → ℝ) (i : ℕ) : MemLp (X t i) 2 P := by
  rw [X_eq]
  exact memLp_finsetSum _ fun k _ => (xi_memLp _).const_mul _

lemma X_mean (t : Fin 3 → ℝ) (i : ℕ) : ∫ u, X t i u ∂P = 0 := by
  rw [X_eq, integral_finsetSum _ fun k _ => ((xi_memLp _).integrable (by simp)).const_mul _]
  simp [integral_const_mul, xi_mean]

lemma X_var (t : Fin 3 → ℝ) (i : ℕ) : Var[X t i; P] = 1 / 3 * ∑ k, co t k ^ 2 := by
  rw [X_eq]
  refine var_comb ?_ (fun k => xi_memLp _) (fun k => xi_var _) _
  exact (indepP.precomp (g := fun p : Fin 3 => (i, p)) (fun p q hpq => by simpa using hpq)).comp
    (fun _ (x : I) => 2 * (x:ℝ) - 1) (fun _ => by fun_prop)

lemma X_indep (t : Fin 3 → ℝ) : iIndepFun (X t) P :=
  indepRow.comp (fun _ (v : Fin 3 → I) => ∑ k, t k * ((2 * (v k : ℝ) - 1) - (2 * (v (k + 1) : ℝ) - 1)))
    (fun _ => by fun_prop)

lemma X_ident (t : Fin 3 → ℝ) (i : ℕ) : IdentDistrib (X t i) (X t 0) P P := by
  have hrow : ∀ k : ℕ, P.map (fun u : Ω => fun p : Fin 3 => u (k, p)) =
      Measure.infinitePi fun _ : Fin 3 => (volume : Measure I) := by
    intro k
    have h1 : iIndepFun (fun (p : Fin 3) (u : Ω) => u (k, p)) P :=
      indepP.precomp (g := fun p : Fin 3 => (k, p)) (fun p q hpq => by simpa using hpq)
    rw [h1.map_fun_eq_infinitePi_map (fun p => by fun_prop)]
    congr; ext1 p; exact mapP _
  have : IdentDistrib (fun u : Ω => fun p : Fin 3 => u (i, p))
      (fun u : Ω => fun p : Fin 3 => u (0, p)) P P :=
    ⟨Measurable.aemeasurable (by fun_prop), Measurable.aemeasurable (by fun_prop),
      by rw [hrow, hrow]⟩
  exact this.comp (u := fun v : Fin 3 → I =>
    ∑ k, t k * ((2 * (v k : ℝ) - 1) - (2 * (v (k + 1) : ℝ) - 1))) (by fun_prop)

/-! ### The limit -/

noncomputable abbrev Pz : Measure (Fin 3 → ℝ) := Measure.pi fun _ => gaussianReal 0 1

noncomputable def G (t : Fin 3 → ℝ) (z : Fin 3 → ℝ) : ℝ := ∑ k, t k * (z k - z (k + 1)) / √3

lemma Pz_indep : iIndepFun (fun (k : Fin 3) (z : Fin 3 → ℝ) => z k) Pz :=
  iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id

lemma Pz_law (k : Fin 3) : HasLaw (fun z : Fin 3 → ℝ => z k) (gaussianReal 0 1) Pz :=
  ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 1) k).map_eq⟩

lemma Pz_gauss : IsGaussian Pz := by
  have h1 := Pz_indep.hasGaussianLaw fun k =>
    ⟨(Pz_law k).aemeasurable, by rw [(Pz_law k).map_eq]; infer_instance⟩
  have := h1.isGaussian_map
  simpa using this

lemma G_law (t : Fin 3 → ℝ) :
    HasLaw (G t) (gaussianReal 0 (Var[X t 0; P]).toNNReal) Pz := by
  have hG : G t = fun z => ∑ k, (co t k / √3) * z k := by
    ext z
    have := co_sum t z
    simp only [G, Fin.sum_univ_three] at this ⊢
    rw [← add_div, ← add_div, this]; ring
  have hmem : ∀ k, MemLp (fun z : Fin 3 → ℝ => z k) 2 Pz := fun k =>
    (memLp_map_measure_iff (by fun_prop) (Pz_law k).aemeasurable (g := id)).1
      (by rw [(Pz_law k).map_eq]; exact memLp_id_gaussianReal 2)
  have hvar : Var[G t; Pz] = Var[X t 0; P] := by
    rw [hG, X_var, var_comb Pz_indep hmem (s := 1) (fun k => by
      rw [(Pz_law k).variance_eq, variance_id_gaussianReal]; simp)]
    simp only [div_pow, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), one_mul]
    rw [← sum_div]; ring
  have hmean : ∫ z, G t z ∂Pz = 0 := by
    rw [hG, integral_finsetSum _ fun k _ => ((hmem k).integrable (by simp)).const_mul _]
    refine sum_eq_zero fun k _ => ?_
    rw [integral_const_mul, (Pz_law k).integral_eq]; simp
  haveI := Pz_gauss
  let L : StrongDual ℝ (Fin 3 → ℝ) :=
    ∑ k, (co t k / √3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k
  have hL : ⇑L = G t := by rw [hG]; ext z; simp [L]
  refine ⟨by rw [← hL]; fun_prop, ?_⟩
  have := IsGaussian.map_eq_gaussianReal (μ := Pz) L
  rwa [hL, hmean, hvar] at this

/-! ### Convergence -/

noncomputable def sig (n : ℕ) : ℝ := √((n:ℝ) ^ 2 * (2 * n + 1) / 3)

noncomputable def eps (t : Fin 3 → ℝ) (n : ℕ) (u : Ω) : ℝ :=
  (∑ k, t k * R n u k (k + 1)) / (n * √n)

lemma eps_meas (t : Fin 3 → ℝ) (n : ℕ) : Measurable (eps t n) :=
  (Finset.measurable_fun_sum _ fun k _ => (R_meas n k (k + 1)).const_mul _).div_const _

lemma eps_tendsto (t : Fin 3 → ℝ) :
    TendstoInMeasure P (eps t) atTop (fun _ => (0:ℝ)) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro δ hδ
  set S := ∑ k, t k ^ 2 with hS
  have hbound : ∀ n : ℕ, 1 ≤ n → P.real {u | δ ≤ dist (eps t n u) 0} ≤ 27 * S / δ ^ 2 * (1 / (n:ℝ)) := by
    intro n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hsq : ∀ u, eps t n u ^ 2 ≤ S / (n:ℝ) ^ 3 * ∑ k, R n u k (k + 1) ^ 2 := by
      intro u
      have := sum_mul_sq_le_sq_mul_sq univ t fun k => R n u k (k + 1)
      have e : ((n:ℝ) * √n) ^ 2 = (n:ℝ) ^ 3 := by rw [mul_pow, Real.sq_sqrt hn'.le]; ring
      rw [eps, div_pow, e, div_mul_eq_mul_div]
      gcongr
    have hint : Integrable (fun u => S / (n:ℝ) ^ 3 * ∑ k, R n u k (k + 1) ^ 2) P :=
      (integrable_finsetSum _ fun k _ => R_sq_int n k (k + 1)).const_mul _
    have hS0 : 0 ≤ S := sum_nonneg fun k _ => sq_nonneg _
    have hE : ∫ u, S / (n:ℝ) ^ 3 * ∑ k, R n u k (k + 1) ^ 2 ∂P ≤ 27 * S * (1 / (n:ℝ)) := by
      rw [integral_const_mul, integral_finsetSum _ fun k _ => R_sq_int n k (k + 1)]
      calc _ ≤ S / (n:ℝ) ^ 3 * ∑ _k : Fin 3, 9 * (n:ℝ) ^ 2 := by
            gcongr with k
            exact R_sq n (by fin_cases k <;> decide)
        _ = 27 * S * (1 / (n:ℝ)) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp; push_cast; ring
    have hM := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (ae_of_all _ fun u => (sq_nonneg (eps t n u)).trans (hsq u)) hint (δ ^ 2)
    have hsub : {u | δ ≤ dist (eps t n u) 0} ⊆
        {u | δ ^ 2 ≤ S / (n:ℝ) ^ 3 * ∑ k, R n u k (k + 1) ^ 2} := by
      intro u hu
      simp only [Set.mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs] at hu ⊢
      refine le_trans ?_ (hsq u)
      rw [← sq_abs (eps t n u)]; gcongr
    have h1 := measureReal_mono (μ := P) hsub
    have h2 := (mul_le_mul_of_nonneg_left h1 (sq_nonneg δ)).trans (hM.trans hE)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg)
    (eventually_atTop.2 ⟨1, hbound⟩) ?_
  simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (27 * S / δ ^ 2)

noncomputable def ratio (n : ℕ) : ℝ := n * √n / sig n

lemma ratio_tendsto : Tendsto ratio atTop (𝓝 √(3 / 2)) := by
  have h1 : Tendsto (fun n : ℕ => (3:ℝ) / (2 + 1 / n)) atTop (𝓝 (3 / 2)) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 2
    rw [add_zero] at this
    exact (tendsto_const_nhds (x := (3:ℝ))).div this (by norm_num)
  refine ((Real.continuous_sqrt.tendsto _).comp h1).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : (n:ℝ) * √n = √((n:ℝ) ^ 3) := by
    rw [show (n:ℝ) ^ 3 = (n:ℝ) ^ 2 * n by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hn'.le]
  rw [Function.comp, ratio, sig, e, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

/-- one-dimensional projections converge -/
lemma proj_tendsto (t : Fin 3 → ℝ) :
    TendstoInDistribution
      (fun (n : ℕ) (u : Ω) => ∑ k, t k * (T n (fun a => (u a : ℝ)) k (k + 1) / sig n)) atTop
      (fun z => ∑ k, t k * ((z k - z (k + 1)) / √2)) (fun _ => P) Pz := by
  have hCLT := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := P) (P' := Pz) (X := X t)
    (G_law t) (X_memLp t 0) (X_indep t) (X_ident t)
  have h1 := hCLT.add_of_tendstoInMeasure_const (eps_tendsto t)
    fun n => (eps_meas t n).aemeasurable
  have hr : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => ratio n) atTop (fun _ => √(3 / 2)) :=
    tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => ratio_tendsto)
  have h2 := h1.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : ℝ × ℝ => x.2 * x.1) (by fun_prop) hr (fun n => aemeasurable_const)
  convert h2 using 1
  · ext n u
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [T, ratio]
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hs : 0 < √(n:ℝ) := Real.sqrt_pos.2 hn'
    have hss : √(n:ℝ) * √(n:ℝ) = n := Real.mul_self_sqrt hn'.le
    have hsum : ∑ i ∈ range n, X t i u =
        ∑ k, t k * ∑ i ∈ range n, (xi u (i, k) - xi u (i, k + 1)) := by
      simp only [X]; rw [sum_comm]; simp_rw [mul_sum]
    simp only [Pi.add_apply, X_mean, mul_zero, sub_zero, eps, ratio, hsum, T_decomp]
    have : (√(n:ℝ))⁻¹ = n / (n * √(n:ℝ)) := by field_simp
    rw [this]
    simp only [Fin.sum_univ_three]
    field_simp
    ring
  · ext z
    simp only [add_zero, G]
    have : √(3 / 2 : ℝ) = √3 / √2 := Real.sqrt_div (by norm_num) _
    rw [this, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have : √(3:ℝ) ≠ 0 := by positivity
    field_simp

lemma T_meas (n : ℕ) (p q : Fin 3) : Measurable fun u : Ω => T n (fun a => (u a : ℝ)) p q :=
  Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
    sg_meas.comp (by fun_prop : Measurable fun u : Ω => ((u _ : ℝ), (u _ : ℝ)))

lemma vec_tendsto :
    TendstoInDistribution
      (fun (n : ℕ) (u : Ω) => (WithLp.toLp 2 fun k => T n (fun a => (u a : ℝ)) k (k + 1) / sig n :
        EuclideanSpace ℝ (Fin 3))) atTop
      (fun z => WithLp.toLp 2 fun k => (z k - z (k + 1)) / √2) (fun _ => P) Pz := by
  have m1 : ∀ n, Measurable (fun (u : Ω) =>
      (WithLp.toLp 2 fun k => T n (fun a => (u a : ℝ)) k (k + 1) / sig n :
        EuclideanSpace ℝ (Fin 3))) := fun n =>
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.2 fun k => (T_meas n k (k + 1)).div_const _)
  refine (tendstoInDistribution_iff_tendstoInDistribution_inner
    (Measurable.aemeasurable (by fun_prop)) fun n => (m1 n).aemeasurable).2 fun t => ?_
  convert proj_tendsto (fun k => t k) using 1

/-! ### Transfer from uniform labels to words -/

lemma map_sub {n : ℕ} (i : Fin n × Fin 3 → ℕ × Fin 3) (hi : Function.Injective i) :
    P.map (fun (u : Ω) x => u (i x)) = Measure.pi fun _ => (volume : Measure I) := by
  have h1 := (indepP.precomp hi).map_fun_eq_pi_map (fun x => (measurable_pi_apply _).aemeasurable)
  rw [h1]
  congr; ext1 x; exact mapP _

lemma vol_singleton (x : I) : (volume : Measure I) {x} = 0 := by
  rw [Measure.Subtype.volume_def, comap_subtype_coe_apply measurableSet_Icc]
  simp

lemma ae_ne {a b : ℕ × Fin 3} (hab : a ≠ b) : ∀ᵐ u ∂P, u a ≠ u b := by
  have hind := indepP.indepFun hab
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply a).aemeasurable (measurable_pi_apply b).aemeasurable).1 hind
  rw [mapP, mapP] at hmap
  have hs : MeasurableSet {z : I × I | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have h0 : ((volume : Measure I).prod volume) {z : I × I | z.1 = z.2} = 0 := by
    rw [Measure.measure_prod_null hs]
    refine ae_of_all _ fun x => ?_
    have : Prod.mk x ⁻¹' {z : I × I | z.1 = z.2} = {x} := by ext y; simp [eq_comm]
    show volume (Prod.mk x ⁻¹' {z : I × I | z.1 = z.2}) = 0
    rw [this]; exact vol_singleton x
  rw [← hmap, Measure.map_apply (by fun_prop) hs] at h0
  exact measure_eq_zero_iff_ae_notMem.1 h0

lemma transfer (n : ℕ) (g : (Fin 3 → Fin 3 → ℝ) → ℝ) (hg : Measurable g) {C : ℝ}
    (hC : ∀ M, |g M| ≤ C) :
    ∫ u, g (T n fun a => (u a : ℝ)) ∂P =
    (∑ e : Fin n × Fin 3 ≃ Fin (3 * n), g (TF n fun x => ((e x : ℕ) : ℝ))) /
      Fintype.card (Fin n × Fin 3 ≃ Fin (3 * n)) := by
  classical
  let i : Fin n × Fin 3 → ℕ × Fin 3 := fun x => (x.1, x.2)
  have hi : Function.Injective i := fun x y h => by
    simp only [i, Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) h.2
  let F : (Fin n × Fin 3 → I) → ℝ := fun v => g (TF n fun x => (v x : ℝ))
  have hF : Measurable F := by
    refine hg.comp (measurable_pi_iff.2 fun p => measurable_pi_iff.2 fun q => ?_)
    exact Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
      sg_meas.comp (by fun_prop : Measurable fun v : Fin n × Fin 3 → I => ((v _ : ℝ), (v _ : ℝ)))
  have hm : ∀ j : Fin n × Fin 3 → ℕ × Fin 3, Measurable fun (u : Ω) x => u (j x) :=
    fun j => by fun_prop
  have hJ : ∀ j : Fin n × Fin 3 → ℕ × Fin 3, Function.Injective j →
      ∫ u, F (fun x => u (j x)) ∂P = ∫ v, F v ∂(Measure.pi fun _ => (volume : Measure I)) := by
    intro j hj
    rw [← map_sub j hj, integral_map (hm j).aemeasurable hF.aestronglyMeasurable]
  have hT : ∀ u : Ω, g (T n fun a => (u a : ℝ)) = F fun x => u (i x) := by
    intro u; simp only [F]; congr 1; ext p q
    simp only [T, TF, Finset.sum_range, i]
  simp_rw [hT]
  have hFi : ∀ j : Fin n × Fin 3 → ℕ × Fin 3, Integrable (fun u => F fun x => u (j x)) P :=
    fun j => .of_bound (hF.comp (hm j)).aestronglyMeasurable C (ae_of_all _ fun u => hC _)
  have hinj : ∀ᵐ u ∂P, Function.Injective fun x => ((u (i x) : I) : ℝ) := by
    have : ∀ᵐ u ∂P, ∀ x y, x ≠ y → u (i x) ≠ u (i y) := by
      rw [ae_all_iff]; intro x; rw [ae_all_iff]; intro y
      by_cases hxy : x = y
      · simp [hxy]
      · filter_upwards [ae_ne (hi.ne hxy)] with u hu _ using hu
    filter_upwards [this] with u hu x y hxy
    by_contra h; exact hu x y h (Subtype.ext hxy)
  have key : ∑ τ : Equiv.Perm (Fin n × Fin 3), ∫ u, F (fun x => u (i (τ x))) ∂P =
      ∑ e : Fin n × Fin 3 ≃ Fin (3 * n), g (TF n fun x => ((e x : ℕ) : ℝ)) := by
    rw [← integral_finsetSum _ fun τ _ => hFi (fun x => i (τ x))]
    have : ∫ u, ∑ τ : Equiv.Perm (Fin n × Fin 3), F (fun x => u (i (τ x))) ∂P =
        ∫ _ : Ω, ∑ e : Fin n × Fin 3 ≃ Fin (3 * n), g (TF n fun x => ((e x : ℕ) : ℝ)) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hinj] with u hu
      exact avg_perm _ hu g
    rw [this]; simp
  simp_rw [fun τ : Equiv.Perm (Fin n × Fin 3) => hJ (fun x => i (τ x)) (hi.comp τ.injective),
    sum_const, card_univ, nsmul_eq_mul] at key
  have e0 : Fin n × Fin 3 ≃ Fin (3 * n) := Fintype.equivOfCardEq (by simp [mul_comm])
  have hc : Fintype.card (Equiv.Perm (Fin n × Fin 3)) =
      Fintype.card (Fin n × Fin 3 ≃ Fin (3 * n)) :=
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e0)
  rw [hc] at key
  have hpos : (0:ℝ) < Fintype.card (Fin n × Fin 3 ≃ Fin (3 * n)) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨e0⟩
  rw [hJ i hi, ← key, mul_div_cancel_left₀ _ hpos.ne']

/-- **Ekhad-Zeilberger sucker's bets conjecture.** For a uniformly random word with `n` copies of
each of three letters, the triple `(s₁, s₂, s₃)`, divided by the common standard deviation
`√(n²(2n+1)/3)`, converges in distribution to
`((Z₀-Z₁)/√2, (Z₁-Z₂)/√2, (Z₂-Z₀)/√2)` with `Z` standard normal in `ℝ³`: the centred normal law
with unit variances and all pairwise correlations `-1/2`. -/
theorem suckers_bets (f : (Fin 3 → ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ =>
      (∑ w ∈ words n, f fun k => (stat w k (k + 1) : ℝ) / √((n:ℝ) ^ 2 * (2 * n + 1) / 3)) /
        #(words n)) atTop
      (𝓝 (∫ z, f (fun k => (z k - z (k + 1)) / √2) ∂Measure.pi fun _ : Fin 3 => gaussianReal 0 1)) := by
  let f' : EuclideanSpace ℝ (Fin 3) →ᵇ ℝ :=
    f.compContinuous ⟨WithLp.ofLp, PiLp.continuous_ofLp 2 _⟩
  have h := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    vec_tendsto.forall_aemeasurable vec_tendsto.aemeasurable_limit).1 vec_tendsto f'
  refine h.congr fun n => ?_
  rw [avg_words n fun w => f fun k => (stat w k (k + 1) : ℝ) / √((n:ℝ) ^ 2 * (2 * n + 1) / 3)]
  simp_rw [stat_equiv]
  refine transfer n (fun M => f fun k => M k (k + 1) / sig n) ?_ (C := ‖f‖) fun M =>
    f.norm_coe_le_norm _
  exact f.continuous.measurable.comp (by fun_prop)

end SuckerBets

#print axioms SuckerBets.suckers_bets
