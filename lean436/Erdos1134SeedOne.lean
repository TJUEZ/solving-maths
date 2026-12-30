/-
Adapted from KitaKen1/erdos-1134-lean (lean/Erdos1134KlarnerFC.lean, commit 57042c7e),
Copyright Kenta Kitamura, Apache License 2.0. Changes (2026-12-30, TJUEZ/solving-maths):
seed 0 replaced by seed 1 for `Erdos1134.erdos_1134.variants.klarner_seed_one`; the closure K is
now self-similar only up to the seed point, so the measure identities go through
`productHaar_singleton` / `K_ae_eq`; small ports to Lean 4.36 / current Mathlib.
-/
import FormalConjectures.ErdosProblems.«1134»

/-!
# Erdős Problem 1134: the seed-1 Klarner variant

This file imports the Formal Conjectures statement and proves that the orbit of 1 under
x ↦ 2x, 3x+2, 6x+3 has natural density zero. The proof never uses the imported open theorems.

Target: Erdos1134.erdos_1134.variants.klarner_seed_one
Seed: 1. Operations: 2*x, 3*x+2, 6*x+3.
-/

/- ## Definitions -/
section
/- The seed-1 Klarner variant. The construction uses only the generating operations. -/
namespace Klarner1134

inductive Reach : ℕ → Prop
  | one : Reach 1
  | double {n : ℕ} : Reach n → Reach (2 * n)
  | triple {n : ℕ} : Reach n → Reach (3 * n + 2)
  | sextuple {n : ℕ} : Reach n → Reach (6 * n + 3)

def A : Set ℕ := {n | Reach n}

/-- The set expression in `Erdos1134.erdos_1134.variants.klarner`, copied exactly. -/
def fcSet : Set ℕ :=
  ⋂₀ {S : Set ℕ | 1 ∈ S ∧
    ∀ x ∈ S, 2 * x ∈ S ∧ 3 * x + 2 ∈ S ∧ 6 * x + 3 ∈ S}

theorem reach_mem {n : ℕ} (hn : Reach n) (S : Set ℕ) (hzero : 1 ∈ S)
    (hclosed : ∀ x ∈ S, 2 * x ∈ S ∧ 3 * x + 2 ∈ S ∧ 6 * x + 3 ∈ S) : n ∈ S := by
  induction hn with
  | one => exact hzero
  | double _ ih => exact (hclosed _ ih).1
  | triple _ ih => exact (hclosed _ ih).2.1
  | sextuple _ ih => exact (hclosed _ ih).2.2

theorem A_eq_fcSet : A = fcSet := by
  ext n
  constructor
  · intro hn
    exact Set.mem_sInter.mpr fun S hS => reach_mem hn S hS.1 hS.2
  · intro hn
    exact Set.mem_sInter.mp hn A
      ⟨Reach.one, fun _ hx => ⟨Reach.double hx, Reach.triple hx, Reach.sextuple hx⟩⟩

/-- The seed `1` is the only extra term. -/
theorem self_similar :
    A = {1} ∪ (fun n => 2 * n) '' A ∪ (fun n => 3 * n + 2) '' A ∪
      (fun n => 6 * n + 3) '' A := by
  ext n
  constructor
  · intro hn
    cases hn with
    | one => exact Or.inl (Or.inl (Or.inl rfl))
    | double hn => exact Or.inl (Or.inl (Or.inr ⟨_, hn, rfl⟩))
    | triple hn => exact Or.inl (Or.inr ⟨_, hn, rfl⟩)
    | sextuple hn => exact Or.inr ⟨_, hn, rfl⟩
  · rintro (((h | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩)
    · rw [Set.mem_singleton_iff.mp h]; exact Reach.one
    · exact Reach.double hn
    · exact Reach.triple hn
    · exact Reach.sextuple hn


end Klarner1134
end

/- ## PadicMeasure -/
section
/- Normalized additive Haar measure and exact residue-cylinder masses.
These are actual p-adic statements, with no assumptions about the desired density theorem.
-/
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace Klarner1134

variable (p : ℕ) [Fact p.Prime]

instance padicMeasurableSpace : MeasurableSpace ℤ_[p] := borel _
instance padicBorelSpace : BorelSpace ℤ_[p] := ⟨rfl⟩

def padicHaar : Measure ℤ_[p] := Measure.addHaarMeasure ⊤

instance padicHaar_probability : IsProbabilityMeasure (padicHaar p) := by
  constructor
  exact Measure.addHaarMeasure_self (K₀ := ⊤)

instance padicHaar_invariant : (padicHaar p).IsAddLeftInvariant := by
  unfold padicHaar
  infer_instance

def residueKernel (m : ℕ) : AddSubgroup ℤ_[p] :=
  (PadicInt.toZModPow m).toAddMonoidHom.ker

theorem residue_surjective (m : ℕ) : Function.Surjective (PadicInt.toZModPow (p := p) m) := by
  intro x
  refine ⟨(x.val : ℤ_[p]), ?_⟩
  simp

theorem residueKernel_closed (m : ℕ) : IsClosed (residueKernel p m : Set ℤ_[p]) := by
  have heq : (residueKernel p m : Set ℤ_[p]) = {x | ‖x‖ ≤ (p : ℝ) ^ (-(m : ℤ))} := by
    ext x
    change PadicInt.toZModPow m x = 0 ↔ _
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow x m).symm
  rw [heq]
  exact isClosed_le continuous_norm continuous_const

theorem residueKernel_index (m : ℕ) : (residueKernel p m).index = p ^ m := by
  rw [residueKernel, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr (residue_surjective p m)]
  simp

theorem residueKernel_measure (m : ℕ) :
    padicHaar p (residueKernel p m : Set ℤ_[p]) = ((p ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
  have : (residueKernel p m).FiniteIndex := by
    unfold residueKernel
    infer_instance
  have h := MeasureTheory.AddSubgroup.index_mul_measure (residueKernel p m)
    (residueKernel_closed p m).measurableSet (padicHaar p)
  rw [residueKernel_index, measure_univ] at h
  have hp0 : ((p ^ m : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast pow_ne_zero m (Fact.out : p.Prime).ne_zero
  have h' := congrArg (fun x : ℝ≥0∞ => ((p ^ m : ℕ) : ℝ≥0∞)⁻¹ * x) h
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hp0 (by simp), one_mul, mul_one] using h'

def residueCylinder (m : ℕ) (r : ZMod (p ^ m)) : Set ℤ_[p] :=
  {x | PadicInt.toZModPow m x = r}

theorem residueCylinder_measure (m : ℕ) (r : ZMod (p ^ m)) :
    padicHaar p (residueCylinder p m r) = ((p ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
  have heq : residueCylinder p m r =
      (fun x : ℤ_[p] => -(r.val : ℤ_[p]) + x) ⁻¹' (residueKernel p m : Set ℤ_[p]) := by
    ext x
    change PadicInt.toZModPow m x = r ↔
      PadicInt.toZModPow m (-(r.val : ℤ_[p]) + x) = 0
    simp only [map_add, map_neg, map_natCast, ZMod.natCast_zmod_val]
    rw [add_comm (-r), ← sub_eq_add_neg, sub_eq_zero]
  rw [heq, measure_preimage_add, residueKernel_measure]

instance primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance primeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

abbrev G := ℤ_[2] × ℤ_[3]

def productHaar : Measure G := (padicHaar 2).prod (padicHaar 3)

instance productHaar_probability : IsProbabilityMeasure productHaar := by
  unfold productHaar
  infer_instance

/-- The actual cylinders in the product used by the paper proof. -/
theorem binaryCylinder_measure (m : ℕ) (r : ZMod (2 ^ m)) :
    productHaar {x : G | PadicInt.toZModPow m x.1 = r} =
      ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
  have heq : {x : G | PadicInt.toZModPow m x.1 = r} =
      residueCylinder 2 m r ×ˢ (univ : Set ℤ_[3]) := by
    ext x
    simp [residueCylinder]
  rw [heq, productHaar, Measure.prod_prod, measure_univ, mul_one, residueCylinder_measure]


end Klarner1134
end
end

/- ## Scaling -/
section
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace Klarner1134
variable (p : ℕ) [Fact p.Prime]

def mulPrime : ℤ_[p] →+ ℤ_[p] := AddMonoidHom.mulLeft (p : ℤ_[p])

theorem range_mulPrime : Set.range (mulPrime p) = (residueKernel p 1 : Set ℤ_[p]) := by
  ext x
  change (∃ y, (p : ℤ_[p]) * y = x) ↔ PadicInt.toZModPow 1 x = 0
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

theorem residueKernel_one_open : IsOpen (residueKernel p 1 : Set ℤ_[p]) := by
  have heq : (residueKernel p 1 : Set ℤ_[p]) = {x | ‖x‖ < 1} := by
    ext x
    change PadicInt.toZModPow 1 x = 0 ↔ _
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow,
      ← PadicInt.norm_le_pow_iff_mem_span_pow,
      PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
    norm_num
  rw [heq]
  exact isOpen_lt continuous_norm continuous_const

theorem mulPrime_openEmbedding : Topology.IsOpenEmbedding (mulPrime p) := by
  have hc : Continuous (mulPrime p) := continuous_const.mul continuous_id
  have hp0 : (p : ℤ_[p]) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hi : Function.Injective (mulPrime p) := mul_right_injective₀ hp0
  exact ⟨(hc.isClosedEmbedding hi).isEmbedding, by rw [range_mulPrime]; exact residueKernel_one_open p⟩

instance padicHaar_haar : (padicHaar p).IsAddHaarMeasure := by
  unfold padicHaar
  infer_instance

/-- Multiplication by p divides Haar mass by p, for every measurable subset of ℤ_p. -/
theorem mulPrime_image_measure (S : Set ℤ_[p]) (hS : MeasurableSet S) :
    padicHaar p ((mulPrime p) '' S) = (p : ℝ≥0∞)⁻¹ * padicHaar p S := by
  have hf := mulPrime_openEmbedding p
  let ν := (padicHaar p).comap (mulPrime p)
  have : ν.IsAddHaarMeasure := Measure.IsAddHaarMeasure.comap
    (mH := inferInstance) (padicHaar p) hf
  have hν := Measure.addHaarMeasure_unique ν (⊤ : PositiveCompacts ℤ_[p])
  have hmass : ν Set.univ = (p : ℝ≥0∞)⁻¹ := by
    change ((padicHaar p).comap (mulPrime p)) Set.univ = _
    rw [Measure.comap_apply _ hf.injective
      (fun _ hs => hf.measurableEmbedding.measurableSet_image.mpr hs) _ MeasurableSet.univ,
      Set.image_univ, range_mulPrime, residueKernel_measure, pow_one]
  change ν = ν Set.univ • padicHaar p at hν
  rw [hmass] at hν
  have happly := congrArg (fun μ : Measure ℤ_[p] => μ S) hν
  simpa only [ν, Measure.comap_apply _ hf.injective
    (fun _ hs => hf.measurableEmbedding.measurableSet_image.mpr hs) _ hS,
    Measure.smul_apply, smul_eq_mul] using happly

end Klarner1134
end
end

/- ## Potential -/
section
/- Finite-sum identities used after the measure-theoretic recurrence is constructed.
The recurrence hypotheses are explicit: this file does not construct the stationary measure.
-/
namespace Klarner1134
open Finset

def potential (h : ℕ → ℝ) (M : ℕ) : ℝ := ∑ m ∈ range (M + 1), h m

@[simp] theorem potential_zero (h : ℕ → ℝ) : potential h 0 = h 0 := by
  simp [potential]

theorem potential_succ (h : ℕ → ℝ) (M : ℕ) :
    potential h (M + 1) = potential h M + h (M + 1) := by
  exact sum_range_succ h (M + 1)

theorem one_le_potential (h : ℕ → ℝ) (hzero : h 0 = 1)
    (hnonneg : ∀ m, 0 ≤ h m) (M : ℕ) : 1 ≤ potential h M := by
  induction M with
  | zero => simp [hzero]
  | succ M ih =>
    rw [potential_succ]
    exact le_add_of_le_of_nonneg ih (hnonneg _)

/-- The finite-sum recurrence, with c=1 for even q and c=1/3 for odd q. -/
theorem potential_recurrence (x y z : ℕ → ℝ) (c : ℝ)
    (hx : x 0 = 1) (hz : z 0 = 1)
    (hrec : ∀ m, x (m + 1) = c * y m + z (m + 1) / 3) (M : ℕ) :
    potential x (M + 1) = 2 / 3 + c * potential y M + potential z (M + 1) / 3 := by
  induction M with
  | zero =>
    simp only [potential_succ, potential_zero, hx, hz]
    rw [hrec 0]
    ring
  | succ M ih =>
    rw [potential_succ x (M + 1), ih, hrec (M + 1),
      potential_succ y M, potential_succ z (M + 1)]
    ring

/-- U_M(-2/3)=3 H_M-2, once the zero-cylinder recurrence is known. -/
theorem potential_telescope (H r : ℕ → ℝ) (hH : H 0 = 1) (hr : r 0 = 1)
    (hrec : ∀ m, H (m + 1) - H m = r (m + 1) / 3) (M : ℕ) :
    potential r M = 3 * H M - 2 := by
  induction M with
  | zero => norm_num [hH, hr]
  | succ M ih =>
    rw [potential_succ, ih]
    linarith [hrec M]

end Klarner1134
end

/- ## ProductScaling -/
section
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal
namespace Klarner1134

instance productHaar_haar : productHaar.IsAddHaarMeasure := by
  unfold productHaar
  infer_instance

def doubleProduct : G →+ G where
  toFun x := (2 * x.1, 2 * x.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp [mul_add]

theorem doubleProduct_range : Set.range doubleProduct =
    (residueKernel 2 1 : Set ℤ_[2]) ×ˢ (univ : Set ℤ_[3]) := by
  have hu : IsUnit (2 : ℤ_[3]) := by
    change IsUnit ((2 : ℕ) : ℤ_[3])
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    norm_num
  obtain ⟨u, hu⟩ := hu
  have hs : Function.Surjective (fun y : ℤ_[3] => 2 * y) := by
    intro y
    refine ⟨↑u⁻¹ * y, ?_⟩
    change (2 : ℤ_[3]) * (↑u⁻¹ * y) = y
    rw [← hu, ← mul_assoc]
    simp
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨?_, mem_univ _⟩
    rw [← range_mulPrime 2]
    exact ⟨y.1, rfl⟩
  · rintro ⟨hx, _⟩
    rw [← range_mulPrime 2] at hx
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hs x.2
    exact ⟨(a, b), Prod.ext ha hb⟩

theorem doubleProduct_openEmbedding : Topology.IsOpenEmbedding doubleProduct := by
  have hc : Continuous doubleProduct :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  have hi : Function.Injective doubleProduct := by
    intro x y h
    apply Prod.ext
    · exact mul_right_injective₀ (by norm_num : (2 : ℤ_[2]) ≠ 0) (congrArg Prod.fst h)
    · exact mul_right_injective₀ (by norm_num : (2 : ℤ_[3]) ≠ 0) (congrArg Prod.snd h)
  refine ⟨(hc.isClosedEmbedding hi).isEmbedding, ?_⟩
  rw [doubleProduct_range]
  exact (residueKernel_one_open 2).prod isOpen_univ

/-- The exact factor 1/2 for x ↦ 2x on the paper's product space. -/
theorem doubleProduct_image_measure (S : Set G) (hS : MeasurableSet S) :
    productHaar (doubleProduct '' S) = (2 : ℝ≥0∞)⁻¹ * productHaar S := by
  have hf := doubleProduct_openEmbedding
  let ν := productHaar.comap doubleProduct
  have : ν.IsAddHaarMeasure := Measure.IsAddHaarMeasure.comap
    (mH := inferInstance) productHaar hf
  have hbase : productHaar = Measure.addHaarMeasure (⊤ : PositiveCompacts G) := by
    simpa using Measure.addHaarMeasure_unique productHaar (⊤ : PositiveCompacts G)
  have hν := Measure.addHaarMeasure_unique ν (⊤ : PositiveCompacts G)
  have hmass : ν Set.univ = (2 : ℝ≥0∞)⁻¹ := by
    change (productHaar.comap doubleProduct) Set.univ = _
    rw [Measure.comap_apply _ hf.injective
      (fun _ hs => hf.measurableEmbedding.measurableSet_image.mpr hs) _ MeasurableSet.univ,
      Set.image_univ, doubleProduct_range, productHaar, Measure.prod_prod,
      residueKernel_measure, measure_univ, mul_one, pow_one]
    norm_num
  change ν = ν Set.univ • Measure.addHaarMeasure (⊤ : PositiveCompacts G) at hν
  rw [hmass, ← hbase] at hν
  have happly := congrArg (fun μ : Measure G => μ S) hν
  simpa only [ν, Measure.comap_apply _ hf.injective
    (fun _ hs => hf.measurableEmbedding.measurableSet_image.mpr hs) _ hS,
    Measure.smul_apply, smul_eq_mul] using happly

end Klarner1134
end
end

/- ## AffineScaling -/
section
/- The two remaining forward maps on G, with their exact Haar scaling factors. -/
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal
namespace Klarner1134

def tripleProduct : G →+ G where
  toFun x := (3 * x.1, 3 * x.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp [mul_add]

theorem tripleProduct_range : Set.range tripleProduct =
    (univ : Set ℤ_[2]) ×ˢ (residueKernel 3 1 : Set ℤ_[3]) := by
  have hu : IsUnit (3 : ℤ_[2]) := by
    change IsUnit ((3 : ℕ) : ℤ_[2])
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    norm_num
  obtain ⟨u, hu⟩ := hu
  have hs : Function.Surjective (fun y : ℤ_[2] => 3 * y) := by
    intro y
    refine ⟨↑u⁻¹ * y, ?_⟩
    change (3 : ℤ_[2]) * (↑u⁻¹ * y) = y
    rw [← hu, ← mul_assoc]
    simp
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    rw [← range_mulPrime 3]
    exact ⟨y.2, rfl⟩
  · rintro ⟨_, hx⟩
    rw [← range_mulPrime 3] at hx
    obtain ⟨b, hb⟩ := hx
    obtain ⟨a, ha⟩ := hs x.1
    exact ⟨(a, b), Prod.ext ha hb⟩

theorem tripleProduct_openEmbedding : Topology.IsOpenEmbedding tripleProduct := by
  have hc : Continuous tripleProduct :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  have hi : Function.Injective tripleProduct := by
    intro x y h
    apply Prod.ext
    · exact mul_right_injective₀ (by norm_num : (3 : ℤ_[2]) ≠ 0) (congrArg Prod.fst h)
    · exact mul_right_injective₀ (by norm_num : (3 : ℤ_[3]) ≠ 0) (congrArg Prod.snd h)
  refine ⟨(hc.isClosedEmbedding hi).isEmbedding, ?_⟩
  rw [tripleProduct_range]
  exact isOpen_univ.prod (residueKernel_one_open 3)

theorem tripleProduct_image_measure (S : Set G) (hS : MeasurableSet S) :
    productHaar (tripleProduct '' S) = (3 : ℝ≥0∞)⁻¹ * productHaar S := by
  have hf := tripleProduct_openEmbedding
  let ν := productHaar.comap tripleProduct
  have : ν.IsAddHaarMeasure := Measure.IsAddHaarMeasure.comap
    (mH := inferInstance) productHaar hf
  have hbase : productHaar = Measure.addHaarMeasure (⊤ : PositiveCompacts G) := by
    simpa using Measure.addHaarMeasure_unique productHaar (⊤ : PositiveCompacts G)
  have hν := Measure.addHaarMeasure_unique ν (⊤ : PositiveCompacts G)
  have hmass : ν Set.univ = (3 : ℝ≥0∞)⁻¹ := by
    change (productHaar.comap tripleProduct) Set.univ = _
    rw [Measure.comap_apply _ hf.injective
      (fun _ hs => hf.measurableEmbedding.measurableSet_image.mpr hs) _ MeasurableSet.univ,
      Set.image_univ, tripleProduct_range, productHaar, Measure.prod_prod,
      residueKernel_measure, measure_univ, one_mul, pow_one]
    norm_num
  change ν = ν Set.univ • Measure.addHaarMeasure (⊤ : PositiveCompacts G) at hν
  rw [hmass, ← hbase] at hν
  have happly := congrArg (fun μ : Measure G => μ S) hν
  simpa only [ν, Measure.comap_apply _ hf.injective
    (fun _ hs => hf.measurableEmbedding.measurableSet_image.mpr hs) _ hS,
    Measure.smul_apply, smul_eq_mul] using happly

def sixProduct : G →+ G := doubleProduct.comp tripleProduct

theorem sixProduct_openEmbedding : Topology.IsOpenEmbedding sixProduct :=
  doubleProduct_openEmbedding.comp tripleProduct_openEmbedding

theorem sixProduct_image_measure (S : Set G) (hS : MeasurableSet S) :
    productHaar (sixProduct '' S) = (6 : ℝ≥0∞)⁻¹ * productHaar S := by
  have heq : sixProduct '' S = doubleProduct '' (tripleProduct '' S) := by
    rw [Set.image_image]
    rfl
  rw [heq, doubleProduct_image_measure _
    (tripleProduct_openEmbedding.measurableEmbedding.measurableSet_image.mpr hS),
    tripleProduct_image_measure _ hS, ← mul_assoc]
  rw [← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

def affineB (x : G) : G := tripleProduct x + 2
def affineC (x : G) : G := sixProduct x + 3

theorem affineB_continuous : Continuous affineB := tripleProduct_openEmbedding.continuous.add continuous_const
theorem affineC_continuous : Continuous affineC := sixProduct_openEmbedding.continuous.add continuous_const

theorem translate_image_measure (S : Set G) (c : G) :
    productHaar ((fun x => x + c) '' S) = productHaar S := by
  have heq : (fun x => x + c) '' S = (fun x => -c + x) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [add_comm, add_left_comm, add_assoc] using hy
    · intro hx
      exact ⟨-c + x, hx, by simp [add_comm]⟩
  rw [heq, measure_preimage_add]

theorem affineB_image_measure (S : Set G) (hS : MeasurableSet S) :
    productHaar (affineB '' S) = (3 : ℝ≥0∞)⁻¹ * productHaar S := by
  have heq : affineB '' S = (fun x : G => x + 2) '' (tripleProduct '' S) := by
    rw [Set.image_image]
    rfl
  rw [heq, translate_image_measure, tripleProduct_image_measure _ hS]

theorem affineC_image_measure (S : Set G) (hS : MeasurableSet S) :
    productHaar (affineC '' S) = (6 : ℝ≥0∞)⁻¹ * productHaar S := by
  have heq : affineC '' S = (fun x : G => x + 3) '' (sixProduct '' S) := by
    rw [Set.image_image]
    rfl
  rw [heq, translate_image_measure, sixProduct_image_measure _ hS]


end Klarner1134
end
end

/- ## CompactModel -/
section
/- The actual compact closure of the seed-1 generated set in Z₂ × Z₃. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Klarner1134

def diagonal (n : ℕ) : G := ((n : ℤ_[2]), (n : ℤ_[3]))
def embeddedA : Set G := diagonal '' A
def K : Set G := closure embeddedA

theorem K_closed : IsClosed K := isClosed_closure
theorem K_compact : IsCompact K := K_closed.isCompact
theorem K_measurable : MeasurableSet K := K_closed.measurableSet

@[simp] theorem diagonal_double (n : ℕ) : diagonal (2 * n) = doubleProduct (diagonal n) := by
  ext <;> simp [diagonal, doubleProduct]

@[simp] theorem diagonal_triple (n : ℕ) : diagonal (3 * n + 2) = affineB (diagonal n) := by
  ext <;> simp [diagonal, affineB, tripleProduct]

@[simp] theorem diagonal_sextuple (n : ℕ) : diagonal (6 * n + 3) = affineC (diagonal n) := by
  refine Prod.ext ?_ ?_ <;> simp [diagonal, affineC, sixProduct, doubleProduct, tripleProduct] <;> ring

theorem embeddedA_self_similar :
    embeddedA = {diagonal 1} ∪ doubleProduct '' embeddedA ∪ affineB '' embeddedA ∪ affineC '' embeddedA := by
  have h := congrArg (fun S : Set ℕ => diagonal '' S) self_similar
  simp only [Set.image_union, Set.image_image, Set.image_singleton,
    diagonal_double, diagonal_triple, diagonal_sextuple] at h
  simpa only [embeddedA, Set.image_image, Function.comp_def] using h

theorem continuous_image_K (f : G → G) (hf : Continuous f) :
    f '' K = closure (f '' embeddedA) :=
  image_closure_of_isCompact K_compact hf.continuousOn

/-- Self-similarity of the actual closure, up to the seed point. -/
theorem K_self_similar : K = {diagonal 1} ∪ doubleProduct '' K ∪ affineB '' K ∪ affineC '' K := by
  have h := congrArg closure embeddedA_self_similar
  change closure embeddedA = _
  simpa only [closure_union, closure_singleton,
    ← continuous_image_K doubleProduct doubleProduct_openEmbedding.continuous,
    ← continuous_image_K affineB affineB_continuous,
    ← continuous_image_K affineC affineC_continuous] using h

theorem productHaar_singleton (x : G) : productHaar {x} = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ℝ≥0∞)) (by simpa using hε.ne')
  have hsub : ({x} : Set G) ⊆ {y : G | PadicInt.toZModPow m y.1 = PadicInt.toZModPow m x.1} := by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    rfl
  have hle : ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ ≤ (m : ℝ≥0∞)⁻¹ := by
    apply ENNReal.inv_le_inv.mpr
    exact_mod_cast (Nat.lt_two_pow_self).le
  calc productHaar {x} ≤ _ := measure_mono hsub
    _ = ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := binaryCylinder_measure m _
    _ ≤ (m : ℝ≥0∞)⁻¹ := hle
    _ ≤ (ε : ℝ≥0∞) := hm.le
    _ ≤ 0 + ε := by rw [zero_add]

theorem K_ae_eq : (doubleProduct '' K ∪ affineB '' K ∪ affineC '' K : Set G) =ᵐ[productHaar] K := by
  have hnull : ∀ᵐ y ∂productHaar, y ≠ diagonal 1 := by
    rw [ae_iff]
    simpa using productHaar_singleton (diagonal 1)
  filter_upwards [hnull] with y hy
  conv_rhs => rw [K_self_similar]
  simp only [Set.mem_union, Set.mem_singleton_iff, hy, false_or]

theorem K_images_measure : productHaar (doubleProduct '' K ∪ affineB '' K ∪ affineC '' K) =
    productHaar K := measure_congr K_ae_eq

theorem double_K_measurable : MeasurableSet (doubleProduct '' K) :=
  (K_compact.image doubleProduct_openEmbedding.continuous).isClosed.measurableSet

theorem affineB_K_measurable : MeasurableSet (affineB '' K) :=
  (K_compact.image affineB_continuous).isClosed.measurableSet

theorem affineC_K_measurable : MeasurableSet (affineC '' K) :=
  (K_compact.image affineC_continuous).isClosed.measurableSet

theorem K_image_mass_sum : productHaar (doubleProduct '' K) +
    productHaar (affineB '' K) + productHaar (affineC '' K) = productHaar K := by
  rw [doubleProduct_image_measure _ K_measurable, affineB_image_measure _ K_measurable,
    affineC_image_measure _ K_measurable, ← add_mul, ← add_mul]
  have h : (2 : ℝ≥0∞)⁻¹ + 3⁻¹ + 6⁻¹ = 1 := by
    have hr : (2 : NNReal)⁻¹ + 3⁻¹ + 6⁻¹ = 1 := by norm_num
    have hc := congrArg (fun x : NNReal => (x : ℝ≥0∞)) hr
    simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (2 : NNReal) ≠ 0),
      ENNReal.coe_inv (by norm_num : (3 : NNReal) ≠ 0),
      ENNReal.coe_inv (by norm_num : (6 : NNReal) ≠ 0), ENNReal.coe_ofNat, ENNReal.coe_one] using hc
  rw [h, one_mul]

/-- Both successive overlaps vanish because the image masses exhaust μ(K). -/
theorem K_successive_overlaps_zero :
    productHaar ((doubleProduct '' K ∪ affineB '' K) ∩ affineC '' K) = 0 ∧
      productHaar ((doubleProduct '' K) ∩ (affineB '' K)) = 0 := by
  have h₁ := measure_union_add_inter (μ := productHaar)
    (doubleProduct '' K ∪ affineB '' K) affineC_K_measurable
  have h₂ := measure_union_add_inter (μ := productHaar) (doubleProduct '' K) affineB_K_measurable
  rw [K_images_measure] at h₁
  have h : productHaar K +
      (productHaar ((doubleProduct '' K ∪ affineB '' K) ∩ affineC '' K) +
        productHaar ((doubleProduct '' K) ∩ (affineB '' K))) = productHaar K + 0 := by
    rw [← add_assoc, h₁]
    calc
      _ = (productHaar (doubleProduct '' K ∪ affineB '' K) +
          productHaar ((doubleProduct '' K) ∩ (affineB '' K))) +
          productHaar (affineC '' K) := by ac_rfl
      _ = _ := by rw [h₂, K_image_mass_sum, add_zero]
  exact add_eq_zero.mp ((ENNReal.add_right_inj (measure_ne_top productHaar K)).mp h)

/-- All three pairs of pieces have null intersection. -/
theorem K_pairwise_overlaps_zero :
    productHaar ((doubleProduct '' K) ∩ (affineB '' K)) = 0 ∧
    productHaar ((doubleProduct '' K) ∩ (affineC '' K)) = 0 ∧
    productHaar ((affineB '' K) ∩ (affineC '' K)) = 0 := by
  refine ⟨K_successive_overlaps_zero.2, ?_, ?_⟩
  · exact measure_mono_null (inter_subset_inter_left _ subset_union_left) K_successive_overlaps_zero.1
  · exact measure_mono_null (inter_subset_inter_left _ subset_union_right) K_successive_overlaps_zero.1


end Klarner1134
end
end

/- ## Stationary -/
section
/- Restricting Haar measure to the actual K gives the stationary equation.
When μ(K)>0, normalization yields a probability measure and cylinder upper bounds.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Klarner1134

def restrictedHaar : Measure G := productHaar.restrict K

theorem restrictedHaar_decomposition : restrictedHaar =
    productHaar.restrict (doubleProduct '' K) + productHaar.restrict (affineB '' K) +
      productHaar.restrict (affineC '' K) := by
  rw [restrictedHaar, ← Measure.restrict_congr_set K_ae_eq]
  rw [Measure.restrict_union₀ K_successive_overlaps_zero.1 affineC_K_measurable.nullMeasurableSet,
    Measure.restrict_union₀ K_successive_overlaps_zero.2 affineB_K_measurable.nullMeasurableSet]

/-- Convert image scaling into an identity between restricted and pushforward measures. -/
theorem restrict_image_eq_smul_map (f : G → G) (hf : Measurable f) (c : ℝ≥0∞)
    (hscale : ∀ S : Set G, MeasurableSet S → productHaar (f '' S) = c * productHaar S) :
    productHaar.restrict (f '' K) = c • restrictedHaar.map f := by
  ext E hE
  rw [Measure.restrict_apply hE, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hf hE, restrictedHaar, Measure.restrict_apply (hf hE)]
  have h := hscale (f ⁻¹' E ∩ K) ((hf hE).inter K_measurable)
  simpa only [image_preimage_inter] using h

/-- The stationary equation already holds before normalization, including μ(K)=0. -/
theorem restrictedHaar_stationary : restrictedHaar =
    (2 : ℝ≥0∞)⁻¹ • restrictedHaar.map doubleProduct +
    (3 : ℝ≥0∞)⁻¹ • restrictedHaar.map affineB +
    (6 : ℝ≥0∞)⁻¹ • restrictedHaar.map affineC := by
  calc
    restrictedHaar = _ := restrictedHaar_decomposition
    _ = _ := congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (restrict_image_eq_smul_map doubleProduct doubleProduct_openEmbedding.continuous.measurable
          _ doubleProduct_image_measure)
        (restrict_image_eq_smul_map affineB affineB_continuous.measurable _ affineB_image_measure))
      (restrict_image_eq_smul_map affineC affineC_continuous.measurable _ affineC_image_measure)

def conditionedHaar : Measure G := (productHaar K)⁻¹ • restrictedHaar

theorem conditionedHaar_probability (hK : productHaar K ≠ 0) : IsProbabilityMeasure conditionedHaar := by
  constructor
  rw [conditionedHaar, Measure.smul_apply, smul_eq_mul, restrictedHaar,
    Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hK (measure_ne_top productHaar K)]

/-- ν = 1/2 a_*ν + 1/3 b_*ν + 1/6 c_*ν for the actual normalized restriction. -/
theorem conditionedHaar_stationary : conditionedHaar =
    (2 : ℝ≥0∞)⁻¹ • conditionedHaar.map doubleProduct +
    (3 : ℝ≥0∞)⁻¹ • conditionedHaar.map affineB +
    (6 : ℝ≥0∞)⁻¹ • conditionedHaar.map affineC := by
  unfold conditionedHaar
  have h := congrArg (fun μ : Measure G => (productHaar K)⁻¹ • μ) restrictedHaar_stationary
  simpa only [Measure.map_smul _ doubleProduct_openEmbedding.continuous.measurable.aemeasurable,
    Measure.map_smul _ affineB_continuous.measurable.aemeasurable,
    Measure.map_smul _ affineC_continuous.measurable.aemeasurable, smul_add, smul_comm ((productHaar K)⁻¹)] using h

theorem conditionedHaar_le (E : Set G) :
    conditionedHaar E ≤ (productHaar K)⁻¹ * productHaar E := by
  rw [conditionedHaar, Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul le_rfl (Measure.restrict_apply_le K E) zero_le zero_le

theorem conditioned_binaryCylinder_le (m : ℕ) (r : ZMod (2 ^ m)) :
    conditionedHaar {x : G | PadicInt.toZModPow m x.1 = r} ≤
      (productHaar K)⁻¹ * ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
  simpa only [binaryCylinder_measure] using
    conditionedHaar_le {x : G | PadicInt.toZModPow m x.1 = r}


end Klarner1134
end
end

/- ## BinaryDensity -/
section
/- Actual binary cylinder densities, with initial value and uniform upper bound.
The inverse recurrences and integer-coordinate bridge are proved in the later sections.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Klarner1134

def binaryDensity (m : ℕ) (r : ZMod (2 ^ m)) : ℝ :=
  (2 : ℝ) ^ m * (conditionedHaar {x : G | PadicInt.toZModPow m x.1 = r}).toReal

def zeroDensity (m : ℕ) : ℝ := binaryDensity m 0

theorem binaryDensity_nonneg (m : ℕ) (r : ZMod (2 ^ m)) : 0 ≤ binaryDensity m r := by
  exact mul_nonneg (pow_nonneg (by norm_num) _) ENNReal.toReal_nonneg

theorem binaryDensity_zero (hK : productHaar K ≠ 0) (r : ZMod (2 ^ 0)) :
    binaryDensity 0 r = 1 := by
  let inst := conditionedHaar_probability hK
  have hs : Subsingleton (ZMod (2 ^ 0)) := by norm_num; infer_instance
  have heq : {x : G | PadicInt.toZModPow 0 x.1 = r} = univ := by
    ext x
    exact iff_of_true (Subsingleton.elim _ _) (mem_univ _)
  simp [binaryDensity, heq]

theorem binaryDensity_le (hK : productHaar K ≠ 0) (m : ℕ) (r : ZMod (2 ^ m)) :
    binaryDensity m r ≤ (productHaar K).toReal⁻¹ := by
  have ht : (productHaar K)⁻¹ * ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top (by simpa using hK) (by simp)
  have h := ENNReal.toReal_mono ht (conditioned_binaryCylinder_le m r)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv,
    Nat.cast_pow, Nat.cast_ofNat] at h
  have hp : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) _
  calc
    binaryDensity m r ≤ (2 : ℝ) ^ m * ((productHaar K).toReal⁻¹ * ((2 : ℝ) ^ m)⁻¹) :=
      mul_le_mul_of_nonneg_left h hp.le
    _ = (productHaar K).toReal⁻¹ := by
      rw [mul_left_comm, mul_inv_cancel₀ hp.ne', mul_one]

theorem zeroDensity_zero (hK : productHaar K ≠ 0) : zeroDensity 0 = 1 :=
  binaryDensity_zero hK 0

theorem zeroDensity_le (hK : productHaar K ≠ 0) (m : ℕ) :
    zeroDensity m ≤ (productHaar K).toReal⁻¹ := binaryDensity_le hK m 0


end Klarner1134
end
end

/- ## InverseTree -/
section
/- Integer coordinates for a layer of the inverse tree.
At denominator D, the numerator u represents -u/D.  A pair (t,j)
represents j alpha steps from u=t*2^j, followed by a beta or gamma exit.
-/
namespace Klarner1134
namespace InverseTree

def Shell (D u : ℕ) : Prop := D < 2 * u ∧ u < D ∧ ¬ 3 ∣ u

def Small (D t : ℕ) : Prop := 0 < t ∧ t < D ∧ ¬ 3 ∣ t

theorem shell_small {D u : ℕ} (h : Shell D u) : Small D u := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact ⟨by omega, h₂, h₃⟩

theorem small_of_scaled_shell {D t j : ℕ} (h : Shell D (t * 2 ^ j)) :
    Small D t := by
  have hp : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  intro ht
  exact h₃ (dvd_mul_of_dvd_left ht _)

/-- Every non-multiple of 3 below D has a unique dyadic rescaling into (D/2,D).
The divisibility assumption on D excludes equality at either endpoint. -/
theorem exists_scaled_shell {D t : ℕ} (hD : 3 ∣ D) (ht : Small D t) :
    ∃ j : ℕ, Shell D (t * 2 ^ j) := by
  generalize hn : D - t = n
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    obtain ⟨ht₀, htD, ht₃⟩ := ht
    by_cases h : D < 2 * t
    · exact ⟨0, by simpa [Shell] using And.intro h (And.intro htD ht₃)⟩
    · have hdouble : Small D (2 * t) := by
        dsimp [Small]
        omega
      obtain ⟨j, hj⟩ := ih (D - 2 * t) (by omega) hdouble rfl
      refine ⟨j + 1, ?_⟩
      convert hj using 1
      ring

theorem scaled_shell_unique {D t j k : ℕ}
    (hj : Shell D (t * 2 ^ j)) (hk : Shell D (t * 2 ^ k)) : j = k := by
  have order : ∀ a b : ℕ, Shell D (t * 2 ^ a) → Shell D (t * 2 ^ b) → a ≤ b := by
    intro a b ha hb
    by_contra hab
    have hp : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    have hm := Nat.mul_le_mul_left t hp
    rw [pow_succ] at hm
    obtain ⟨hb₁, _, _⟩ := hb
    obtain ⟨_, ha₂, _⟩ := ha
    nlinarith
  exact Nat.le_antisymm (order j k hj hk) (order k j hk hj)

theorem existsUnique_scaled_shell {D t : ℕ} (hD : 3 ∣ D) (ht : Small D t) :
    ∃! j : ℕ, Shell D (t * 2 ^ j) := by
  obtain ⟨j, hj⟩ := exists_scaled_shell hD ht
  exact ⟨j, hj, fun k hk => scaled_shell_unique hk hj⟩

/-- A chain of j alpha steps, starting at numerator t*2^j and ending at t. -/
structure Segment (D : ℕ) where
  t : ℕ
  j : ℕ
  mem : Shell D (t * 2 ^ j)

/-- Integer version of legal alpha steps: each step divides an even numerator by 2. -/
inductive AlphaChain : ℕ → ℕ → ℕ → Prop
  | nil (t : ℕ) : AlphaChain 0 t t
  | step {j u t : ℕ} : AlphaChain j u t → AlphaChain (j + 1) (2 * u) t

theorem alphaChain_iff (j u t : ℕ) : AlphaChain j u t ↔ u = t * 2 ^ j := by
  induction j generalizing u with
  | zero =>
    constructor
    · intro h; cases h; simp
    · intro h
      simp only [pow_zero, mul_one] at h
      subst u
      exact AlphaChain.nil t
  | succ j ih =>
    constructor
    · intro h
      cases h with
      | step h =>
        rw [ih] at h
        rw [h, pow_succ]
        ring
    · intro h
      have he : u = 2 * (t * 2 ^ j) := by rw [h, pow_succ]; ring
      rw [he]
      exact AlphaChain.step ((ih _).mpr rfl)

theorem Segment.legal {D : ℕ} (s : Segment D) :
    AlphaChain s.j (s.t * 2 ^ s.j) s.t := (alphaChain_iff _ _ _).mpr rfl

theorem Segment.eq_of_t_eq {D : ℕ} {s r : Segment D} (h : s.t = r.t) : s = r := by
  cases s with
  | mk t j hj =>
    cases r with
    | mk t' k hk =>
      dsimp at h
      subst t'
      have h := scaled_shell_unique hj hk
      subst k
      rfl

/-- The two possible exits: beta after any alpha chain, or gamma at its odd end. -/
abbrev Exit (D : ℕ) := Segment D ⊕ {s : Segment D // s.t % 2 = 1}

def child {D : ℕ} : Exit D → ℕ
  | .inl s => s.t + 2 * D
  | .inr s => (s.val.t + 3 * D) / 2

def parent {D : ℕ} : Exit D → ℕ
  | .inl s => s.t * 2 ^ s.j
  | .inr s => s.val.t * 2 ^ s.val.j

theorem parent_mem {D : ℕ} (e : Exit D) : Shell D (parent e) := by
  cases e with
  | inl s => exact s.mem
  | inr s => exact s.val.mem

theorem child_mem {D : ℕ} (hD : 3 ∣ D) (hodd : D % 2 = 1) (e : Exit D) :
    Shell (3 * D) (child e) := by
  cases e with
  | inl s =>
    obtain ⟨ht₀, htD, ht₃⟩ := small_of_scaled_shell s.mem
    dsimp [child, Shell]
    omega
  | inr s =>
    obtain ⟨ht₀, htD, ht₃⟩ := small_of_scaled_shell s.val.mem
    have ho := s.property
    dsimp [child, Shell]
    omega

theorem child_injective {D : ℕ} : Function.Injective (@child D) := by
  intro e f h
  cases e with
  | inl s =>
    cases f with
    | inl r =>
      have htr : s.t = r.t := by simpa [child] using h
      exact congrArg Sum.inl (Segment.eq_of_t_eq htr)
    | inr r =>
      obtain ⟨hs₀, _, _⟩ := small_of_scaled_shell s.mem
      obtain ⟨_, hrD, _⟩ := small_of_scaled_shell r.val.mem
      dsimp [child] at h
      omega
  | inr s =>
    cases f with
    | inl r =>
      obtain ⟨_, hsD, _⟩ := small_of_scaled_shell s.val.mem
      obtain ⟨hr₀, _, _⟩ := small_of_scaled_shell r.mem
      dsimp [child] at h
      omega
    | inr r =>
      have hs := s.property
      have hr := r.property
      have htr : s.val.t = r.val.t := by
        dsimp [child] at h
        omega
      exact congrArg Sum.inr (Subtype.ext (Segment.eq_of_t_eq htr))

/-- Every numerator in the next shell has exactly one beta/gamma exit leading to it. -/
theorem child_surjective {D : ℕ} (hD : 3 ∣ D) (hodd : D % 2 = 1)
    {z : ℕ} (hz : Shell (3 * D) z) : ∃ e : Exit D, child e = z := by
  obtain ⟨hz₁, hz₂, hz₃⟩ := hz
  by_cases h : 2 * D < z
  · have ht : Small D (z - 2 * D) := by
      dsimp [Small]
      omega
    obtain ⟨j, hj⟩ := exists_scaled_shell hD ht
    exact ⟨.inl ⟨z - 2 * D, j, hj⟩, by dsimp [child]; omega⟩
  · have ht : Small D (2 * z - 3 * D) := by
      dsimp [Small]
      omega
    obtain ⟨j, hj⟩ := exists_scaled_shell hD ht
    have ho : (2 * z - 3 * D) % 2 = 1 := by omega
    exact ⟨.inr ⟨⟨2 * z - 3 * D, j, hj⟩, ho⟩, by dsimp [child]; omega⟩

/-- The one-layer bijection, valid for every odd multiple D of 3. -/
noncomputable def layerEquiv {D : ℕ} (hD : 3 ∣ D) (hodd : D % 2 = 1) :
    Exit D ≃ {z : ℕ // Shell (3 * D) z} :=
  Equiv.ofBijective (fun e => ⟨child e, child_mem hD hodd e⟩)
    ⟨fun _ _ h => child_injective (congrArg Subtype.val h), fun z => by
      obtain ⟨e, he⟩ := child_surjective hD hodd z.property
      exact ⟨e, Subtype.ext he⟩⟩

/-- An explicit enumeration of the shell at any odd multiple 6q+3 of 3. -/
def shellFinEquiv (q : ℕ) : Fin (2 * q + 1) ≃ {u : ℕ // Shell (6 * q + 3) u} where
  toFun i := ⟨3 * q + 2 + (3 * i.val + 1) / 2, by
    have hi := i.isLt
    dsimp [Shell]
    omega⟩
  invFun u := ⟨(2 * (u.val - (3 * q + 2))) / 3, by
    obtain ⟨h₁, h₂, h₃⟩ := u.property
    omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp
    omega
  right_inv u := by
    apply Subtype.ext
    obtain ⟨h₁, h₂, h₃⟩ := u.property
    dsimp
    have hmod : u.val % 3 = 1 ∨ u.val % 3 = 2 := by omega
    rcases hmod with hmod | hmod <;> omega

def denominator (v : ℕ) : ℕ := 3 ^ (v + 1)

theorem denominator_succ (v : ℕ) : denominator (v + 1) = 3 * denominator v := by
  simp [denominator, pow_succ, Nat.mul_comm]

theorem denominator_dvd (v : ℕ) : 3 ∣ denominator v := by
  simp [denominator, pow_succ]

theorem denominator_odd (v : ℕ) : denominator v % 2 = 1 := by
  simp [denominator, Nat.pow_mod]

/-- Complete histories, retaining every previous parent and exit. There is no quotient
by endpoints: injectivity of the endpoint map is a theorem below. -/
def historyLayer : ℕ → Σ T : Type, T → ℕ
  | 0 => ⟨PUnit, fun _ => 2⟩
  | v + 1 =>
    ⟨Σ p : (historyLayer v).1,
        {e : Exit (denominator v) // parent e = (historyLayer v).2 p},
      fun p => child p.2.val⟩

abbrev History (v : ℕ) := (historyLayer v).1

def endpoint (v : ℕ) : History v → ℕ := (historyLayer v).2

theorem endpoint_mem (v : ℕ) (p : History v) : Shell (denominator v) (endpoint v p) := by
  cases v with
  | zero => change Shell 3 2; dsimp [Shell]; decide
  | succ v =>
    change Shell (denominator (v + 1)) (child p.2.val)
    rw [denominator_succ]
    exact child_mem (denominator_dvd v) (denominator_odd v) p.2.val

def endpointMap (v : ℕ) (p : History v) : {u : ℕ // Shell (denominator v) u} :=
  ⟨endpoint v p, endpoint_mem v p⟩

/-- The endpoint bijection at every depth, rather than a finite enumeration check. -/
theorem endpoint_bijective (v : ℕ) : Function.Bijective (endpointMap v) := by
  induction v with
  | zero =>
    constructor
    · intro p q _
      exact @Subsingleton.elim PUnit inferInstance p q
    · intro u
      refine ⟨PUnit.unit, Subtype.ext ?_⟩
      obtain ⟨h₁, h₂, h₃⟩ := u.property
      change 3 < 2 * u.val at h₁
      change u.val < 3 at h₂
      change 2 = u.val
      omega
  | succ v ih =>
    constructor
    · intro p q h
      have he : p.2.val = q.2.val := child_injective (congrArg Subtype.val h)
      have hp : p.1 = q.1 := ih.1 (Subtype.ext
        (p.2.property.symm.trans ((congrArg parent he).trans q.2.property)))
      cases p with
      | mk p ep =>
        cases q with
        | mk q eq =>
          dsimp at hp
          subst q
          have he' : ep = eq := Subtype.ext he
          subst eq
          rfl
    · intro u
      have hu : Shell (3 * denominator v) u.val := by
        simpa [denominator_succ] using u.property
      obtain ⟨e, he⟩ := child_surjective (denominator_dvd v) (denominator_odd v) hu
      obtain ⟨p, hp⟩ := ih.2 ⟨parent e, parent_mem e⟩
      refine ⟨⟨p, e, (congrArg Subtype.val hp).symm⟩, Subtype.ext he⟩

noncomputable def historyEquiv (v : ℕ) :
    History v ≃ {u : ℕ // Shell (denominator v) u} :=
  Equiv.ofBijective (endpointMap v) (endpoint_bijective v)

theorem shell_card (v : ℕ) : Nat.card {u : ℕ // Shell (denominator v) u} = 3 ^ v := by
  have ho : 3 ^ v % 2 = 1 := by simp [Nat.pow_mod]
  have hD : denominator v = 6 * (3 ^ v / 2) + 3 := by
    rw [denominator, pow_succ]
    omega
  rw [hD, ← Nat.card_congr (shellFinEquiv (3 ^ v / 2)), Nat.card_fin]
  omega

theorem history_card (v : ℕ) : Nat.card (History v) = 3 ^ v := by
  rw [Nat.card_congr (historyEquiv v), shell_card]

/-- Internal vertices in a layer correspond exactly to all small numerators t. -/
noncomputable def segmentEquiv {D : ℕ} (hD : 3 ∣ D) :
    Segment D ≃ {t : ℕ // Small D t} :=
  Equiv.ofBijective (fun s => ⟨s.t, small_of_scaled_shell s.mem⟩)
    ⟨fun _ _ h => Segment.eq_of_t_eq (congrArg Subtype.val h), fun t => by
      obtain ⟨j, hj⟩ := exists_scaled_shell hD t.property
      exact ⟨⟨t.val, j, hj⟩, rfl⟩⟩

def smallFinEquiv (n : ℕ) : Fin (2 * n) ≃ {t : ℕ // Small (3 * n) t} where
  toFun i := ⟨(3 * i.val) / 2 + 1, by
    have hi := i.isLt
    dsimp [Small]
    omega⟩
  invFun t := ⟨(2 * t.val) / 3, by
    obtain ⟨h₁, h₂, h₃⟩ := t.property
    omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp
    omega
  right_inv t := by
    apply Subtype.ext
    obtain ⟨h₁, h₂, h₃⟩ := t.property
    dsimp
    have hmod : t.val % 3 = 1 ∨ t.val % 3 = 2 := by omega
    rcases hmod with hmod | hmod <;> omega

/-- There are exactly twice as many internal vertices as layer endpoints. -/
theorem segment_card (v : ℕ) : Nat.card (Segment (denominator v)) = 2 * 3 ^ v := by
  rw [Nat.card_congr (segmentEquiv (denominator_dvd v))]
  have hD : denominator v = 3 * 3 ^ v := by simp [denominator, pow_succ, Nat.mul_comm]
  rw [hD, ← Nat.card_congr (smallFinEquiv (3 ^ v)), Nat.card_fin]


end InverseTree
end Klarner1134
end

/- ## TreeEstimates -/
section
/- Weights and index costs of the actual inverse histories.
These are combinatorial estimates. FiniteExpansion applies the potential recurrence
throughout the layers. Constructing that recurrence from the stationary measure remains separate.
-/
namespace Klarner1134
namespace InverseTree

theorem segment_length_bound (v : ℕ) (s : Segment (denominator v)) :
    s.j + 1 ≤ 2 * (v + 1) := by
  have ht := (small_of_scaled_shell s.mem).1
  have hp : 2 ^ s.j ≤ s.t * 2 ^ s.j := by
    simpa using Nat.mul_le_mul_right (2 ^ s.j) (by omega : 1 ≤ s.t)
  have h3 : 3 ^ (v + 1) < 2 ^ (2 * (v + 1)) := by
    calc
      3 ^ (v + 1) < 4 ^ (v + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
      _ = 2 ^ (2 * (v + 1)) := by rw [pow_mul]; norm_num
  have hlt := hp.trans_lt (s.mem.2.1.trans h3)
  have hj := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

/-- Alpha consumes one index per step, beta none, and gamma one. -/
def exitCost {D : ℕ} : Exit D → ℕ
  | .inl s => s.j
  | .inr s => s.val.j + 1

theorem exitCost_bound (v : ℕ) (e : Exit (denominator v)) :
    exitCost e ≤ 2 * (v + 1) := by
  cases e with
  | inl s => exact (Nat.le_succ _).trans (segment_length_bound v s)
  | inr s => exact segment_length_bound v s.val

def historyCost : (v : ℕ) → History v → ℕ
  | 0, _ => 0
  | v + 1, p => historyCost v p.1 + exitCost p.2.val

theorem historyCost_bound (v : ℕ) (p : History v) : historyCost v p ≤ v * (v + 1) := by
  induction v with
  | zero => exact Nat.le_refl 0
  | succ v ih =>
    change historyCost v p.1 + exitCost p.2.val ≤ (v + 1) * (v + 1 + 1)
    have hp := ih p.1
    have he := exitCost_bound v p.2.val
    nlinarith

/-- Every endpoint retains at least one index when M=V(V+1)+1. -/
theorem remaining_index_pos (V : ℕ) (p : History V) :
    1 ≤ V * (V + 1) + 1 - historyCost V p := by
  have h := historyCost_bound V p
  omega

/-- Each internal vertex before the last layer has a positive remaining index. -/
theorem internal_index_pos {v V : ℕ} (hv : v < V)
    (p : History v) (s : Segment (denominator v)) :
    1 ≤ V * (V + 1) + 1 - (historyCost v p + s.j) := by
  have hp := historyCost_bound v p
  have hs := segment_length_bound v s
  have hmono := Nat.mul_le_mul (by omega : v + 1 ≤ V) (by omega : v + 2 ≤ V + 1)
  have hcost : historyCost v p + s.j ≤ V * (V + 1) := by nlinarith
  omega

noncomputable instance historyFintype (v : ℕ) : Fintype (History v) :=
  @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by
    rw [history_card]
    exact pow_ne_zero _ (by decide)))

noncomputable instance segmentFintype (v : ℕ) : Fintype (Segment (denominator v)) :=
  @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by
    rw [segment_card]
    exact Nat.mul_ne_zero (by decide) (pow_ne_zero _ (by decide))))

/-- Each alpha step has weight 1; the final beta or gamma has weight 1/3. -/
noncomputable def historyWeight : (v : ℕ) → History v → ℝ
  | 0, _ => 1
  | v + 1, p => historyWeight v p.1 / 3

theorem historyWeight_eq (v : ℕ) (p : History v) :
    historyWeight v p = ((3 : ℝ) ^ v)⁻¹ := by
  induction v with
  | zero => simp [historyWeight]
  | succ v ih =>
    change historyWeight v p.1 / 3 = ((3 : ℝ) ^ (v + 1))⁻¹
    rw [ih p.1, pow_succ, mul_inv_rev, div_eq_mul_inv]
    ring

theorem leaf_weight_sum (v : ℕ) : ∑ p : History v, historyWeight v p = 1 := by
  simp only [historyWeight_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, history_card, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))

theorem internal_weight_sum (v : ℕ) :
    ∑ _s : Segment (denominator v), ((3 : ℝ) ^ v)⁻¹ = 2 := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, segment_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one]

/-- The constant 2/3 contributed at each internal vertex sums to exactly 4/3 per layer. -/
theorem layer_constant_contribution (v : ℕ) :
    ∑ _s : Segment (denominator v), ((3 : ℝ) ^ v)⁻¹ * (2 / 3) = 4 / 3 := by
  rw [← Finset.sum_mul, internal_weight_sum]
  norm_num


end InverseTree
end Klarner1134
end

/- ## TreePartition -/
section
/- A finite partition used to telescope alpha edges inside one layer.
Every internal vertex is either a root, or the alpha child of an even vertex.
-/
namespace Klarner1134.InverseTree

abbrev Roots (v : ℕ) := {u : ℕ // Shell (denominator v) u}
abbrev EvenSegments (v : ℕ) := {s : Segment (denominator v) // s.t % 2 = 0}
abbrev OddSegments (v : ℕ) := {s : Segment (denominator v) // s.t % 2 = 1}

noncomputable instance rootsFintype (v : ℕ) : Fintype (Roots v) :=
  @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by
    rw [shell_card]
    exact pow_ne_zero _ (by decide)))

def rootSegment {v : ℕ} (u : Roots v) : Segment (denominator v) :=
  ⟨u.val, 0, by simpa using u.property⟩

def alphaNext {v : ℕ} (s : EvenSegments v) : Segment (denominator v) :=
  ⟨s.val.t / 2, s.val.j + 1, by
    have he : s.val.t / 2 * 2 = s.val.t := by have := s.property; omega
    convert s.val.mem using 1
    rw [pow_succ]
    calc
      _ = (s.val.t / 2 * 2) * 2 ^ s.val.j := by ring
      _ = _ := by rw [he]⟩

def rootOrAlpha {v : ℕ} : Roots v ⊕ EvenSegments v → Segment (denominator v)
  | .inl u => rootSegment u
  | .inr s => alphaNext s

theorem rootOrAlpha_bijective (v : ℕ) : Function.Bijective (@rootOrAlpha v) := by
  constructor
  · intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext (congrArg Segment.t h))
      | inr b => have hj := congrArg Segment.j h; simp [rootOrAlpha, rootSegment, alphaNext] at hj
    | inr a =>
      cases b with
      | inl b => have hj := congrArg Segment.j h; simp [rootOrAlpha, rootSegment, alphaNext] at hj
      | inr b =>
        have ht := congrArg Segment.t h
        change a.val.t / 2 = b.val.t / 2 at ht
        have ha := a.property
        have hb := b.property
        exact congrArg Sum.inr (Subtype.ext (Segment.eq_of_t_eq (by omega)))
  · intro s
    cases hj : s.j with
    | zero =>
      have hs : Shell (denominator v) s.t := by simpa [hj] using s.mem
      exact ⟨.inl ⟨s.t, hs⟩, Segment.eq_of_t_eq rfl⟩
    | succ j =>
      have hs : Shell (denominator v) ((2 * s.t) * 2 ^ j) := by
        convert s.mem using 1
        rw [hj, pow_succ]
        ring
      refine ⟨.inr ⟨⟨2 * s.t, j, hs⟩, by dsimp; omega⟩, Segment.eq_of_t_eq ?_⟩
      simp [rootOrAlpha, alphaNext]

noncomputable def rootOrAlphaEquiv (v : ℕ) :
    Roots v ⊕ EvenSegments v ≃ Segment (denominator v) :=
  Equiv.ofBijective rootOrAlpha (rootOrAlpha_bijective v)

noncomputable def exitsEquiv (v : ℕ) : Exit (denominator v) ≃ Roots (v + 1) :=
  Equiv.ofBijective (fun e => ⟨child e, by
    rw [denominator_succ]
    exact child_mem (denominator_dvd v) (denominator_odd v) e⟩)
    ⟨fun _ _ h => child_injective (congrArg Subtype.val h), fun u => by
      obtain ⟨e, he⟩ := child_surjective (denominator_dvd v) (denominator_odd v)
        (by simpa [denominator_succ] using u.property)
      exact ⟨e, Subtype.ext he⟩⟩

theorem sum_roots_add_sum_alpha (v : ℕ) (f : Segment (denominator v) → ℝ) :
    (∑ u : Roots v, f (rootSegment u)) + (∑ s : EvenSegments v, f (alphaNext s)) =
      ∑ s : Segment (denominator v), f s := by
  have h := (rootOrAlphaEquiv v).sum_comp f
  change (∑ x : Roots v ⊕ EvenSegments v, f (rootOrAlpha x)) = _ at h
  simpa only [Fintype.sum_sum_type, rootOrAlpha] using h

theorem sum_exits (v : ℕ) (f : ℕ → ℝ) :
    (∑ s : Segment (denominator v), f (s.t + 2 * denominator v)) +
      (∑ s : OddSegments v, f ((s.val.t + 3 * denominator v) / 2)) =
        ∑ u : Roots (v + 1), f u.val := by
  have h := (exitsEquiv v).sum_comp (fun u => f u.val)
  change (∑ e : Exit (denominator v), f (child e)) = _ at h
  simpa only [Fintype.sum_sum_type, child] using h

theorem sum_even_indicator (v : ℕ) (f : Segment (denominator v) → ℝ) :
    (∑ s : EvenSegments v, f s.val) =
      ∑ s : Segment (denominator v), if s.t % 2 = 0 then f s else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

theorem sum_odd_indicator (v : ℕ) (f : Segment (denominator v) → ℝ) :
    (∑ s : OddSegments v, f s.val) =
      ∑ s : Segment (denominator v), if s.t % 2 = 1 then f s else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm


end Klarner1134.InverseTree
end

/- ## FiniteExpansion -/
section
/- The finite expansion from local potential recurrences to the all-depth lower bound.
The recurrence assumptions are explicit. They are not yet derived from Haar measure.
-/
namespace Klarner1134.InverseTree

/-- U(v,u,M) represents U_M(-u / 3^(v+1)). Only the inverse recurrences are assumed. -/
structure PotentialSystem (U : ℕ → ℕ → ℕ → ℝ) : Prop where
  lower : ∀ v u M, 1 ≤ U v u M
  mono : ∀ v u, Monotone (U v u)
  even : ∀ v u, Small (denominator v) u → u % 2 = 0 → ∀ M,
    U v u (M + 1) = 2 / 3 + U v (u / 2) M +
      U (v + 1) (u + 2 * denominator v) (M + 1) / 3
  odd : ∀ v u, Small (denominator v) u → u % 2 = 1 → ∀ M,
    U v u (M + 1) = 2 / 3 + U (v + 1) ((u + 3 * denominator v) / 2) M / 3 +
      U (v + 1) (u + 2 * denominator v) (M + 1) / 3

variable {U : ℕ → ℕ → ℕ → ℝ}

/-- One local recurrence, lowering all exits to the same index M by monotonicity. -/
theorem vertex_inequality (hU : PotentialSystem U) (v M : ℕ)
    (s : Segment (denominator v)) :
    2 / 3 +
      (if s.t % 2 = 0 then U v (s.t / 2) (M + 2 * (v + 1) - (s.j + 1)) else 0) +
      (U (v + 1) (s.t + 2 * denominator v) M +
        (if s.t % 2 = 1 then U (v + 1) ((s.t + 3 * denominator v) / 2) M else 0)) / 3
      ≤ U v s.t (M + 2 * (v + 1) - s.j) := by
  have hj := segment_length_bound v s
  have hi : (M + 2 * (v + 1) - s.j - 1) + 1 = M + 2 * (v + 1) - s.j := by omega
  have hα : M + 2 * (v + 1) - s.j - 1 = M + 2 * (v + 1) - (s.j + 1) := by omega
  have hβ := hU.mono (v + 1) (s.t + 2 * denominator v)
    (show M ≤ M + 2 * (v + 1) - s.j by omega)
  by_cases he : s.t % 2 = 0
  · have ho : s.t % 2 ≠ 1 := by omega
    rw [if_pos he, if_neg ho, add_zero]
    have hr := hU.even v s.t (small_of_scaled_shell s.mem) he
      (M + 2 * (v + 1) - s.j - 1)
    rw [hi, hα] at hr
    linarith
  · have ho : s.t % 2 = 1 := by omega
    rw [if_neg he, if_pos ho, add_zero]
    have hr := hU.odd v s.t (small_of_scaled_shell s.mem) ho
      (M + 2 * (v + 1) - s.j - 1)
    rw [hi] at hr
    have hγ := hU.mono (v + 1) ((s.t + 3 * denominator v) / 2)
      (show M ≤ M + 2 * (v + 1) - s.j - 1 by omega)
    linarith

/-- Alpha terms cancel, and the beta/gamma exits cover the next layer exactly once. -/
theorem layer_sum_step (hU : PotentialSystem U) (v M : ℕ) :
    (4 / 3) * (3 : ℝ) ^ v + (∑ u : Roots (v + 1), U (v + 1) u.val M) / 3 ≤
      ∑ u : Roots v, U v u.val (M + 2 * (v + 1)) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun s _ => vertex_inequality hU v M s)
  simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, segment_card,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
  rw [← sum_even_indicator, ← sum_odd_indicator] at hs
  have hα := sum_roots_add_sum_alpha v (fun s => U v s.t (M + 2 * (v + 1) - s.j))
  simp only [rootSegment, alphaNext, Nat.sub_zero] at hα
  have he := sum_exits v (fun u => U (v + 1) u M)
  linarith

noncomputable def layerMean (U : ℕ → ℕ → ℕ → ℝ) (v M : ℕ) : ℝ :=
  (∑ u : Roots v, U v u.val M) / (3 : ℝ) ^ v

theorem layerMean_step (hU : PotentialSystem U) (v M : ℕ) :
    4 / 3 + layerMean U (v + 1) M ≤ layerMean U v (M + 2 * (v + 1)) := by
  have hs := layer_sum_step hU v M
  have hp : 0 < (3 : ℝ) ^ v := pow_pos (by norm_num) _
  apply (le_div_iff₀ hp).mpr
  change (4 / 3 + (∑ u : Roots (v + 1), U (v + 1) u.val M) / 3 ^ (v + 1)) * 3 ^ v ≤ _
  convert hs using 1
  rw [pow_succ]
  field_simp

theorem layerMean_lower (hU : PotentialSystem U) (v M : ℕ) : 1 ≤ layerMean U v M := by
  have hp : 0 < (3 : ℝ) ^ v := pow_pos (by norm_num) _
  apply (le_div_iff₀ hp).mpr
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (u : Roots v) _ => hU.lower v u.val M)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul,
    ← Nat.card_eq_fintype_card, shell_card, Nat.cast_pow, Nat.cast_ofNat] using hs

theorem layerMean_zero (U : ℕ → ℕ → ℕ → ℝ) (M : ℕ) : layerMean U 0 M = U 0 2 M := by
  have hu : ∀ u : Roots 0, u.val = 2 := by
    intro u
    obtain ⟨h₁, h₂, _⟩ := u.property
    change 3 < 2 * u.val at h₁
    change u.val < 3 at h₂
    omega
  unfold layerMean
  simp only [pow_zero, div_one]
  calc
    _ = ∑ _u : Roots 0, U 0 2 M := Finset.sum_congr rfl (fun u _ => by rw [hu u])
    _ = _ := by simp [← Nat.card_eq_fintype_card, shell_card]

def remaining (V v : ℕ) : ℕ := V * (V + 1) + 1 - v * (v + 1)

theorem remaining_step {V v : ℕ} (hv : v < V) :
    remaining V v = remaining V (v + 1) + 2 * (v + 1) := by
  have hle := Nat.mul_le_mul (by omega : v + 1 ≤ V) (by omega : v + 1 + 1 ≤ V + 1)
  have hid : (v + 1) * (v + 1 + 1) = v * (v + 1) + 2 * (v + 1) := by ring
  dsimp [remaining]
  omega

/-- Iterating the finite-layer estimate proves the lower bound for every V. -/
theorem potential_linear_growth (hU : PotentialSystem U) (V : ℕ) :
    1 + 4 * (V : ℝ) / 3 ≤ U 0 2 (V * (V + 1) + 1) := by
  have hiter : ∀ v ≤ V, 4 * (v : ℝ) / 3 + layerMean U v (remaining V v) ≤
      layerMean U 0 (V * (V + 1) + 1) := by
    intro v
    induction v with
    | zero => intro _; simp [remaining]
    | succ v ih =>
      intro hv
      have hi := ih (by omega)
      have hs := layerMean_step hU v (remaining V (v + 1))
      rw [← remaining_step (by omega : v < V)] at hs
      simp only [Nat.cast_add, Nat.cast_one]
      linarith
  have hi := hiter V le_rfl
  rw [layerMean_zero] at hi
  have hl := layerMean_lower hU V (remaining V V)
  linarith

/-- The telescope converts U-growth to the claimed H-bound. -/
theorem height_linear_growth (hU : PotentialSystem U) (H : ℕ → ℝ)
    (hH : ∀ M, U 0 2 M = 3 * H M - 2) (V : ℕ) :
    1 + 4 * (V : ℝ) / 9 ≤ H (V * (V + 1) + 1) := by
  have h := potential_linear_growth hU V
  rw [hH] at h
  linarith


end Klarner1134.InverseTree
end

/- ## Growth -/
section
/- Conditional growth theorem stated at the h-level used by the paper.
All base values, positivity and inverse recurrences are explicit hypotheses.
No stationary measure or natural-density assertion is assumed or constructed here.
-/
namespace Klarner1134
open InverseTree

theorem potential_monotone (h : ℕ → ℝ) (hnonneg : ∀ m, 0 ≤ h m) :
    Monotone (potential h) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [potential_succ]
  exact le_add_of_nonneg_right (hnonneg _)

/-- h(v,u,m) is intended to be h_m(-u / 3^(v+1)). -/
structure CylinderRecurrence (h : ℕ → ℕ → ℕ → ℝ) : Prop where
  base : ∀ v u, h v u 0 = 1
  nonneg : ∀ v u m, 0 ≤ h v u m
  even : ∀ v u, Small (denominator v) u → u % 2 = 0 → ∀ m,
    h v u (m + 1) = h v (u / 2) m + h (v + 1) (u + 2 * denominator v) (m + 1) / 3
  odd : ∀ v u, Small (denominator v) u → u % 2 = 1 → ∀ m,
    h v u (m + 1) = h (v + 1) ((u + 3 * denominator v) / 2) m / 3 +
      h (v + 1) (u + 2 * denominator v) (m + 1) / 3

theorem CylinderRecurrence.potentialSystem {h : ℕ → ℕ → ℕ → ℝ} (hh : CylinderRecurrence h) :
    PotentialSystem (fun v u M => potential (h v u) M) := by
  constructor
  · intro v u M
    exact one_le_potential (h v u) (hh.base v u) (hh.nonneg v u) M
  · intro v u
    exact potential_monotone (h v u) (hh.nonneg v u)
  · intro v u hu he M
    simpa using potential_recurrence (h v u) (h v (u / 2))
      (h (v + 1) (u + 2 * denominator v)) 1 (hh.base v u)
      (hh.base _ _) (fun m => by simpa using hh.even v u hu he m) M
  · intro v u hu ho M
    have hr : ∀ m, h v u (m + 1) =
        (1 / 3) * h (v + 1) ((u + 3 * denominator v) / 2) m +
        h (v + 1) (u + 2 * denominator v) (m + 1) / 3 := by
      intro m
      rw [hh.odd v u hu ho m]
      ring
    have hp := potential_recurrence (h v u) (h (v + 1) ((u + 3 * denominator v) / 2))
      (h (v + 1) (u + 2 * denominator v)) (1 / 3) (hh.base v u) (hh.base _ _) hr M
    change potential (h v u) (M + 1) = _
    linarith

/-- All-depth lower bound, from the h-recurrences and the zero-cylinder recurrence. -/
theorem cylinder_height_lower_bound {h : ℕ → ℕ → ℕ → ℝ} (hh : CylinderRecurrence h)
    (H : ℕ → ℝ) (hH₀ : H 0 = 1)
    (hHrec : ∀ m, H (m + 1) - H m = h 0 2 (m + 1) / 3) (V : ℕ) :
    1 + 4 * (V : ℝ) / 9 ≤ H (V * (V + 1) + 1) := by
  exact height_linear_growth hh.potentialSystem H
    (fun M => potential_telescope H (h 0 2) hH₀ (hh.base 0 2) hHrec M) V

theorem cylinder_height_unbounded {h : ℕ → ℕ → ℕ → ℝ} (hh : CylinderRecurrence h)
    (H : ℕ → ℝ) (hH₀ : H 0 = 1)
    (hHrec : ∀ m, H (m + 1) - H m = h 0 2 (m + 1) / 3) (C : ℝ) :
    ∃ m, C < H m := by
  obtain ⟨V, hV⟩ := exists_nat_gt (9 * (C - 1) / 4)
  refine ⟨V * (V + 1) + 1, ?_⟩
  have hb := cylinder_height_lower_bound hh H hH₀ hHrec V
  linarith

theorem cylinder_no_uniform_bound {h : ℕ → ℕ → ℕ → ℝ} (hh : CylinderRecurrence h)
    (H : ℕ → ℝ) (hH₀ : H 0 = 1)
    (hHrec : ∀ m, H (m + 1) - H m = h 0 2 (m + 1) / 3)
    (C : ℝ) (hupper : ∀ m, H m ≤ C) : False := by
  obtain ⟨m, hm⟩ := cylinder_height_unbounded hh H hH₀ hHrec C
  exact (hupper m).not_gt hm


end Klarner1134
end

/- ## CylinderPreimages -/
section
/- Binary congruences and the exact preimages of cylinders under the three affine maps. -/
noncomputable section
open MeasureTheory Set
namespace Klarner1134

def Cong2 (m : ℕ) (x y : ℤ_[2]) : Prop := PadicInt.toZModPow m x = PadicInt.toZModPow m y

theorem cong2_iff_dvd (m : ℕ) (x y : ℤ_[2]) : Cong2 m x y ↔ (2 : ℤ_[2]) ^ m ∣ x - y := by
  rw [Cong2, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  norm_num

theorem cong2_mono {m n : ℕ} (hmn : m ≤ n) {x y : ℤ_[2]} (h : Cong2 n x y) : Cong2 m x y := by
  rw [cong2_iff_dvd] at h ⊢
  exact dvd_trans (pow_dvd_pow _ hmn) h

theorem cong2_double (m : ℕ) (x y : ℤ_[2]) :
    Cong2 (m + 1) (2 * x) (2 * y) ↔ Cong2 m x y := by
  rw [cong2_iff_dvd, cong2_iff_dvd, pow_succ', ← mul_sub]
  exact mul_dvd_mul_iff_left (by norm_num : (2 : ℤ_[2]) ≠ 0)

theorem three_isUnit_two : IsUnit (3 : ℤ_[2]) := by
  change IsUnit ((3 : ℕ) : ℤ_[2])
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  norm_num

def third : ℤ_[2] := ↑(three_isUnit_two.unit⁻¹)

theorem three_mul_third : (3 : ℤ_[2]) * third = 1 := by
  exact three_isUnit_two.mul_val_inv

theorem cong2_triple (m : ℕ) (x y : ℤ_[2]) : Cong2 m (3 * x) (3 * y) ↔ Cong2 m x y := by
  have hu := three_isUnit_two.map (PadicInt.toZModPow m)
  change _ ↔ PadicInt.toZModPow m x = PadicInt.toZModPow m y
  simp only [Cong2, map_mul]
  exact hu.mul_right_inj

theorem cong2_add (m : ℕ) (x y c : ℤ_[2]) : Cong2 m (x + c) (y + c) ↔ Cong2 m x y := by
  simp only [Cong2, map_add, add_left_inj]

theorem cong2_six (m : ℕ) (x y : ℤ_[2]) :
    Cong2 (m + 1) (6 * x + 3) (6 * y + 3) ↔ Cong2 m x y := by
  rw [cong2_add]
  have hx : (6 : ℤ_[2]) * x = 2 * (3 * x) := by ring
  have hy : (6 : ℤ_[2]) * y = 2 * (3 * y) := by ring
  rw [hx, hy, cong2_double, cong2_triple]

theorem not_cong2_even_odd (m : ℕ) (x y : ℤ_[2]) : ¬Cong2 (m + 1) (2 * x) (6 * y + 3) := by
  intro h
  have h₁ := cong2_mono (by omega : 1 ≤ m + 1) h
  change (PadicInt.toZModPow 1) (2 * x) = (PadicInt.toZModPow 1) (6 * y + 3) at h₁
  norm_num [map_mul, map_add, map_ofNat] at h₁
  have h₂ : (2 : ZMod 2) = 0 := rfl
  have h₆ : (6 : ZMod 2) = 0 := rfl
  have h₃ : (3 : ZMod 2) = 1 := rfl
  change (2 : ZMod 2) * _ = 6 * _ + 3 at h₁
  simp only [h₂, h₆, h₃, zero_mul, zero_add, zero_ne_one] at h₁

def centeredCylinder (m : ℕ) (q : ℤ_[2]) : Set G := {x | Cong2 m x.1 q}

theorem centeredCylinder_measurable (m : ℕ) (q : ℤ_[2]) : MeasurableSet (centeredCylinder m q) := by
  have heq : centeredCylinder m q = (fun x : G => x.1 - q) ⁻¹' (residueKernel 2 m : Set ℤ_[2]) := by
    ext x
    change PadicInt.toZModPow m x.1 = PadicInt.toZModPow m q ↔
      PadicInt.toZModPow m (x.1 - q) = 0
    rw [map_sub, sub_eq_zero]
  rw [heq]
  exact ((residueKernel_closed 2 m).preimage (continuous_fst.sub continuous_const)).measurableSet

theorem preimage_double_even (m : ℕ) (q : ℤ_[2]) :
    doubleProduct ⁻¹' centeredCylinder (m + 1) (2 * q) = centeredCylinder m q := by
  ext x
  exact cong2_double m x.1 q

theorem preimage_double_odd (m : ℕ) (q : ℤ_[2]) :
    doubleProduct ⁻¹' centeredCylinder (m + 1) (6 * q + 3) = ∅ := by
  ext x
  exact iff_false_intro (not_cong2_even_odd m x.1 q)

theorem preimage_triple (m : ℕ) (q : ℤ_[2]) :
    affineB ⁻¹' centeredCylinder m (3 * q + 2) = centeredCylinder m q := by
  ext x
  change Cong2 m (3 * x.1 + 2) (3 * q + 2) ↔ _
  rw [cong2_add, cong2_triple]
  rfl

theorem affineC_fst (x : G) : (affineC x).1 = 6 * x.1 + 3 := by
  simp [affineC, sixProduct, doubleProduct, tripleProduct]
  ring

theorem preimage_six_odd (m : ℕ) (q : ℤ_[2]) :
    affineC ⁻¹' centeredCylinder (m + 1) (6 * q + 3) = centeredCylinder m q := by
  ext x
  change Cong2 (m + 1) (affineC x).1 (6 * q + 3) ↔ _
  rw [affineC_fst]
  exact cong2_six m x.1 q

theorem preimage_six_even (m : ℕ) (q : ℤ_[2]) :
    affineC ⁻¹' centeredCylinder (m + 1) (2 * q) = ∅ := by
  ext x
  change Cong2 (m + 1) (affineC x).1 (2 * q) ↔ False
  rw [affineC_fst]
  exact iff_false_intro (fun h => not_cong2_even_odd m q x.1 h.symm)


end Klarner1134
end
end

/- ## MeasuredRecurrence -/
section
/- The actual stationary probability measure satisfies the binary-cylinder recurrences. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Klarner1134

theorem conditionedHaar_real_stationary (hK : productHaar K ≠ 0)
    (E : Set G) (hE : MeasurableSet E) :
    (conditionedHaar E).toReal =
      (conditionedHaar (doubleProduct ⁻¹' E)).toReal / 2 +
      (conditionedHaar (affineB ⁻¹' E)).toReal / 3 +
      (conditionedHaar (affineC ⁻¹' E)).toReal / 6 := by
  let inst := conditionedHaar_probability hK
  have he := congrArg (fun μ : Measure G => μ E) conditionedHaar_stationary
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply doubleProduct_openEmbedding.continuous.measurable hE,
    Measure.map_apply affineB_continuous.measurable hE,
    Measure.map_apply affineC_continuous.measurable hE] at he
  have ha : (2 : ℝ≥0∞)⁻¹ * conditionedHaar (doubleProduct ⁻¹' E) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have hb : (3 : ℝ≥0∞)⁻¹ * conditionedHaar (affineB ⁻¹' E) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have hc : (6 : ℝ≥0∞)⁻¹ * conditionedHaar (affineC ⁻¹' E) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ha, hb⟩) hc,
    ENNReal.toReal_add ha hb] at hr
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv] at hr
  linarith

def centeredDensity (m : ℕ) (q : ℤ_[2]) : ℝ :=
  binaryDensity m (PadicInt.toZModPow m q)

theorem centeredDensity_eq (m : ℕ) (q : ℤ_[2]) : centeredDensity m q =
    (2 : ℝ) ^ m * (conditionedHaar (centeredCylinder m q)).toReal := rfl

theorem centeredDensity_zero (hK : productHaar K ≠ 0) (q : ℤ_[2]) :
    centeredDensity 0 q = 1 := binaryDensity_zero hK _

theorem centeredDensity_nonneg (m : ℕ) (q : ℤ_[2]) : 0 ≤ centeredDensity m q :=
  binaryDensity_nonneg _ _

theorem centeredDensity_at_zero (m : ℕ) : centeredDensity m 0 = zeroDensity m := by
  simp only [centeredDensity, zeroDensity, map_zero]

theorem centeredDensity_even (hK : productHaar K ≠ 0) (m : ℕ)
    (q r : ℤ_[2]) (hrq : 3 * r + 2 = 2 * q) :
    centeredDensity (m + 1) (2 * q) =
      centeredDensity m q + centeredDensity (m + 1) r / 3 := by
  have hb : affineB ⁻¹' centeredCylinder (m + 1) (2 * q) =
      centeredCylinder (m + 1) r := by rw [← hrq, preimage_triple]
  have hr := conditionedHaar_real_stationary hK _ (centeredCylinder_measurable (m + 1) (2 * q))
  rw [preimage_double_even, hb, preimage_six_even, measure_empty, ENNReal.toReal_zero] at hr
  simp only [centeredDensity_eq, pow_succ]
  rw [hr]
  ring

theorem centeredDensity_odd (hK : productHaar K ≠ 0) (m : ℕ)
    (q r : ℤ_[2]) (hrq : 3 * r + 2 = 6 * q + 3) :
    centeredDensity (m + 1) (6 * q + 3) =
      centeredDensity m q / 3 + centeredDensity (m + 1) r / 3 := by
  have hb : affineB ⁻¹' centeredCylinder (m + 1) (6 * q + 3) =
      centeredCylinder (m + 1) r := by rw [← hrq, preimage_triple]
  have hr := conditionedHaar_real_stationary hK _ (centeredCylinder_measurable (m + 1) (6 * q + 3))
  rw [preimage_double_odd, hb, preimage_six_odd, measure_empty, ENNReal.toReal_zero] at hr
  simp only [centeredDensity_eq, pow_succ]
  rw [hr]
  ring


end Klarner1134
end
end

/- ## NullCompact -/
section
/- Integer inverse-tree coordinates are genuine 2-adic cylinder centers.
Their measured densities satisfy all hypotheses of the growth theorem,
so the closure of the generated set has Haar measure zero.
-/
noncomputable section
open MeasureTheory Set
namespace Klarner1134
open InverseTree

def rationalCenter (v u : ℕ) : ℤ_[2] := -(u : ℤ_[2]) * third ^ (v + 1)

theorem denominator_mul_third_pow (v : ℕ) :
    (denominator v : ℤ_[2]) * third ^ (v + 1) = 1 := by
  simp only [denominator, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, three_mul_third, one_pow]

theorem three_third_pow_succ (v : ℕ) :
    (3 : ℤ_[2]) * third ^ (v + 1 + 1) = third ^ (v + 1) := by
  rw [pow_succ', ← mul_assoc, three_mul_third, one_mul]

theorem rationalCenter_beta (v u : ℕ) :
    3 * rationalCenter (v + 1) (u + 2 * denominator v) + 2 = rationalCenter v u := by
  simp only [rationalCenter, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ = -((u : ℤ_[2]) + 2 * denominator v) * (3 * third ^ (v + 1 + 1)) + 2 := by ring
    _ = -((u : ℤ_[2]) + 2 * denominator v) * third ^ (v + 1) + 2 := by
      rw [three_third_pow_succ]
    _ = -(u : ℤ_[2]) * third ^ (v + 1) + 2 * (1 - denominator v * third ^ (v + 1)) := by ring
    _ = _ := by rw [denominator_mul_third_pow]; ring

theorem rationalCenter_alpha (v u : ℕ) (he : u % 2 = 0) :
    2 * rationalCenter v (u / 2) = rationalCenter v u := by
  have hn : 2 * (u / 2) = u := by omega
  have hc : (2 : ℤ_[2]) * (u / 2 : ℕ) = (u : ℤ_[2]) := by exact_mod_cast hn
  unfold rationalCenter
  calc
    _ = -((2 : ℤ_[2]) * (u / 2 : ℕ)) * third ^ (v + 1) := by ring
    _ = _ := by rw [hc]

theorem rationalCenter_gamma (v u : ℕ) (ho : u % 2 = 1) :
    6 * rationalCenter (v + 1) ((u + 3 * denominator v) / 2) + 3 = rationalCenter v u := by
  have hD := denominator_odd v
  have hn : 2 * ((u + 3 * denominator v) / 2) = u + 3 * denominator v := by omega
  have hc : (2 : ℤ_[2]) * ((u + 3 * denominator v) / 2 : ℕ) =
      (u : ℤ_[2]) + 3 * denominator v := by exact_mod_cast hn
  unfold rationalCenter
  calc
    _ = -((2 : ℤ_[2]) * ((u + 3 * denominator v) / 2 : ℕ)) *
      (3 * third ^ (v + 1 + 1)) + 3 := by ring
    _ = -((u : ℤ_[2]) + 3 * denominator v) * third ^ (v + 1) + 3 := by
      rw [hc, three_third_pow_succ]
    _ = -(u : ℤ_[2]) * third ^ (v + 1) + 3 * (1 - denominator v * third ^ (v + 1)) := by ring
    _ = _ := by rw [denominator_mul_third_pow]; ring

def measuredTreeDensity (v u m : ℕ) : ℝ := centeredDensity m (rationalCenter v u)

theorem measuredTreeDensity_recurrence (hK : productHaar K ≠ 0) :
    CylinderRecurrence measuredTreeDensity := by
  constructor
  · intro v u
    exact centeredDensity_zero hK _
  · intro v u m
    exact centeredDensity_nonneg _ _
  · intro v u _hu he m
    have ha := rationalCenter_alpha v u he
    have hb := rationalCenter_beta v u
    have hr := centeredDensity_even hK m (rationalCenter v (u / 2))
      (rationalCenter (v + 1) (u + 2 * denominator v)) (hb.trans ha.symm)
    simpa only [ha, measuredTreeDensity] using hr
  · intro v u _hu ho m
    have hc := rationalCenter_gamma v u ho
    have hb := rationalCenter_beta v u
    have hr := centeredDensity_odd hK m (rationalCenter (v + 1) ((u + 3 * denominator v) / 2))
      (rationalCenter (v + 1) (u + 2 * denominator v)) (hb.trans hc.symm)
    simpa only [hc, measuredTreeDensity] using hr

theorem measured_zero_recurrence (hK : productHaar K ≠ 0) (m : ℕ) :
    zeroDensity (m + 1) - zeroDensity m = measuredTreeDensity 0 2 (m + 1) / 3 := by
  have hc : 3 * rationalCenter 0 2 + 2 = 2 * (0 : ℤ_[2]) := by
    simp only [rationalCenter, Nat.cast_ofNat, zero_add, pow_one, mul_zero]
    calc
      _ = -2 * (3 * third) + 2 := by ring
      _ = 0 := by rw [three_mul_third]; ring
  have hr := centeredDensity_even hK m 0 (rationalCenter 0 2) hc
  simp only [mul_zero, centeredDensity_at_zero] at hr
  change _ = centeredDensity (m + 1) (rationalCenter 0 2) / 3
  linarith

/-- The actual closure in Z₂ × Z₃ of the seed-1 Klarner set is Haar-null. -/
theorem K_measure_zero : productHaar K = 0 := by
  by_contra hK
  exact cylinder_no_uniform_bound (measuredTreeDensity_recurrence hK) zeroDensity
    (zeroDensity_zero hK) (measured_zero_recurrence hK)
    (productHaar K).toReal⁻¹ (zeroDensity_le hK)


end Klarner1134
end
end

/- ## CylinderApproximation -/
section
/- Finite residue covers decrease to K, and their measures tend to zero. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Klarner1134

theorem residueCylinder_closed (p m : ℕ) [Fact p.Prime] (r : ZMod (p ^ m)) :
    IsClosed (residueCylinder p m r) := by
  have heq : residueCylinder p m r =
      (fun x : ℤ_[p] => x - (r.val : ℤ_[p])) ⁻¹' (residueKernel p m : Set ℤ_[p]) := by
    ext x
    change PadicInt.toZModPow m x = r ↔ PadicInt.toZModPow m (x - (r.val : ℤ_[p])) = 0
    simp only [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
  rw [heq]
  exact (residueKernel_closed p m).preimage (continuous_id.sub continuous_const)

theorem residue_equal_mono (p : ℕ) [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n)
    {x y : ℤ_[p]} (h : PadicInt.toZModPow n x = PadicInt.toZModPow n y) :
    PadicInt.toZModPow m x = PadicInt.toZModPow m y := by
  have he : ∀ k, PadicInt.toZModPow k x = PadicInt.toZModPow k y ↔ (p : ℤ_[p]) ^ k ∣ x - y := by
    intro k
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rw [he] at h ⊢
  exact dvd_trans (pow_dvd_pow _ hmn) h

theorem residue_equal_dist_le (p m : ℕ) [Fact p.Prime] {x y : ℤ_[p]}
    (h : PadicInt.toZModPow m x = PadicInt.toZModPow m y) :
    dist x y ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, h, sub_self]

abbrev ResiduePair (m : ℕ) := ZMod (2 ^ m) × ZMod (3 ^ m)

def residuePair (m : ℕ) (x : G) : ResiduePair m :=
  (PadicInt.toZModPow m x.1, PadicInt.toZModPow m x.2)

def jointCylinder (m : ℕ) (r : ResiduePair m) : Set G := {x | residuePair m x = r}

theorem jointCylinder_eq_prod (m : ℕ) (r : ResiduePair m) :
    jointCylinder m r = residueCylinder 2 m r.1 ×ˢ residueCylinder 3 m r.2 := by
  ext x
  exact Prod.ext_iff

theorem jointCylinder_measurable (m : ℕ) (r : ResiduePair m) :
    MeasurableSet (jointCylinder m r) := by
  rw [jointCylinder_eq_prod]
  exact ((residueCylinder_closed 2 m r.1).prod (residueCylinder_closed 3 m r.2)).measurableSet

theorem jointCylinder_measure (m : ℕ) (r : ResiduePair m) :
    productHaar (jointCylinder m r) = ((2 ^ m * 3 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [jointCylinder_eq_prod, productHaar, Measure.prod_prod, residueCylinder_measure,
    residueCylinder_measure, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]

def occupiedResidues (m : ℕ) : Finset (ResiduePair m) := by
  classical
  exact Finset.univ.filter (fun r => r ∈ residuePair m '' K)

@[simp] theorem mem_occupiedResidues (m : ℕ) (r : ResiduePair m) :
    r ∈ occupiedResidues m ↔ r ∈ residuePair m '' K := by
  classical
  simp [occupiedResidues]

def cylinderCover (m : ℕ) : Set G := residuePair m ⁻¹' (residuePair m '' K)

theorem cylinderCover_union (m : ℕ) :
    cylinderCover m = ⋃ r ∈ occupiedResidues m, jointCylinder m r := by
  ext x
  simp only [cylinderCover, mem_preimage, mem_iUnion, mem_occupiedResidues, jointCylinder, mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨residuePair m x, h, rfl⟩
  · rintro ⟨r, hr, hx⟩
    exact hx ▸ hr

theorem cylinderCover_measurable (m : ℕ) : MeasurableSet (cylinderCover m) := by
  rw [cylinderCover_union]
  exact MeasurableSet.biUnion (occupiedResidues m).countable_toSet
    (fun r _ => jointCylinder_measurable m r)

theorem cylinderCover_measure (m : ℕ) :
    productHaar (cylinderCover m) =
      (occupiedResidues m).card * ((2 ^ m * 3 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hd : PairwiseDisjoint (↑(occupiedResidues m)) (jointCylinder m) := by
    intro r _ s _ hrs
    apply Set.disjoint_left.mpr
    intro x hxr hxs
    exact hrs (hxr.symm.trans hxs)
  rw [cylinderCover_union, measure_biUnion_finset hd (fun r _ => jointCylinder_measurable m r)]
  simp only [jointCylinder_measure, Finset.sum_const, nsmul_eq_mul]

theorem K_subset_cylinderCover (m : ℕ) : K ⊆ cylinderCover m := by
  intro x hx
  exact ⟨x, hx, rfl⟩

theorem cylinderCover_antitone : Antitone cylinderCover := by
  intro m n hmn x hx
  obtain ⟨y, hy, heq⟩ := hx
  refine ⟨y, hy, ?_⟩
  exact Prod.ext (residue_equal_mono 2 hmn (congrArg Prod.fst heq))
    (residue_equal_mono 3 hmn (congrArg Prod.snd heq))

theorem cylinderCover_iInter : (⋂ m, cylinderCover m) = K := by
  apply le_antisymm
  · intro x hx
    rw [← K_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨m₂, hm₂⟩ := PadicInt.exists_pow_neg_lt 2 hε
    obtain ⟨m₃, hm₃⟩ := PadicInt.exists_pow_neg_lt 3 hε
    obtain ⟨y, hy, heq⟩ := mem_iInter.mp hx (max m₂ m₃)
    refine ⟨y, hy, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · exact (residue_equal_dist_le 2 m₂
        (residue_equal_mono 2 (le_max_left _ _) (congrArg Prod.fst heq).symm)).trans_lt hm₂
    · exact (residue_equal_dist_le 3 m₃
        (residue_equal_mono 3 (le_max_right _ _) (congrArg Prod.snd heq).symm)).trans_lt hm₃
  · exact subset_iInter K_subset_cylinderCover

theorem cylinderCover_measure_tendsto_zero :
    Tendsto (fun m => productHaar (cylinderCover m)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop
    (fun m => (cylinderCover_measurable m).nullMeasurableSet)
    cylinderCover_antitone ⟨0, measure_ne_top productHaar _⟩
  simpa only [Function.comp_def, cylinderCover_iInter, K_measure_zero] using h


end Klarner1134
end
end

/- ## NaturalDensity -/
section
/- Counting residue classes transfers Haar-nullity of K to natural density zero. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Klarner1134

def residueCRT (m : ℕ) : ZMod (2 ^ m * 3 ^ m) ≃+* ResiduePair m :=
  ZMod.chineseRemainder ((show Nat.Coprime 2 3 by decide).pow m m)

theorem residuePair_diagonal (m n : ℕ) :
    residuePair m (diagonal n) = residueCRT m (n : ZMod (2 ^ m * 3 ^ m)) := by
  simp only [residuePair, diagonal, map_natCast]
  rfl

theorem residue_fiber_count_le (q N : ℕ) (hq : 0 < q) (r : ZMod q) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod q) = r)).card ≤ N / q + 1 := by
  let inst : NeZero q := ⟨hq.ne'⟩
  have he : ∀ n : ℕ, (n : ZMod q) = r ↔ n ≡ r.val [MOD q] := by
    intro n
    calc
      _ ↔ (n : ZMod q) = (r.val : ZMod q) := by rw [ZMod.natCast_zmod_val]
      _ ↔ _ := ZMod.natCast_eq_natCast_iff n r.val q
  simp_rw [he]
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hq r.val]
  split_ifs <;> omega

theorem pair_fiber_count_le (m N : ℕ) (r : ResiduePair m) :
    ((Finset.range N).filter (fun n => residuePair m (diagonal n) = r)).card ≤
      N / (2 ^ m * 3 ^ m) + 1 := by
  have he : ∀ n, residuePair m (diagonal n) = r ↔
      (n : ZMod (2 ^ m * 3 ^ m)) = (residueCRT m).symm r := by
    intro n
    rw [residuePair_diagonal]
    exact (residueCRT m).toEquiv.eq_symm_apply.symm
  simp_rw [he]
  exact residue_fiber_count_le _ N (by positivity) _

def countBelow (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun n => n ∈ A)).card

def densityRatio (N : ℕ) : ℝ := (countBelow N : ℝ) / (N : ℝ)

theorem countBelow_le_residue_bound (m N : ℕ) :
    countBelow N ≤ (occupiedResidues m).card * (N / (2 ^ m * 3 ^ m) + 1) := by
  classical
  have hs : (Finset.range N).filter (fun n => n ∈ A) ⊆
      (occupiedResidues m).biUnion (fun r =>
        (Finset.range N).filter (fun n => residuePair m (diagonal n) = r)) := by
    intro n hn
    obtain ⟨hnN, hnA⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_biUnion.mpr
    refine ⟨residuePair m (diagonal n), ?_, Finset.mem_filter.mpr ⟨hnN, rfl⟩⟩
    apply (mem_occupiedResidues m _).mpr
    exact ⟨diagonal n, subset_closure ⟨n, hnA, rfl⟩, rfl⟩
  exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le_card_mul _ _ _
    (fun r _ => pair_fiber_count_le m N r))

theorem cylinderCover_real_measure (m : ℕ) :
    (productHaar (cylinderCover m)).toReal =
      (occupiedResidues m).card / ((2 ^ m * 3 ^ m : ℕ) : ℝ) := by
  rw [cylinderCover_measure]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

theorem densityRatio_nonneg (N : ℕ) : 0 ≤ densityRatio N := by
  unfold densityRatio
  positivity

theorem densityRatio_le_cover (m N : ℕ) (hN : 0 < N) :
    densityRatio N ≤ (productHaar (cylinderCover m)).toReal +
      (occupiedResidues m).card / (N : ℝ) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hQr : 0 < ((2 ^ m * 3 ^ m : ℕ) : ℝ) := by positivity
  have hc : (countBelow N : ℝ) ≤ (occupiedResidues m).card *
      ((N : ℝ) / ((2 ^ m * 3 ^ m : ℕ) : ℝ) + 1) := by
    calc
      _ ≤ (((occupiedResidues m).card * (N / (2 ^ m * 3 ^ m) + 1) : ℕ) : ℝ) := by
        exact_mod_cast countBelow_le_residue_bound m N
      _ = ((occupiedResidues m).card : ℝ) * ((N / (2 ^ m * 3 ^ m) : ℕ) + 1) := by
        push_cast
        rfl
      _ ≤ _ := by
        have hd : ((N / (2 ^ m * 3 ^ m) : ℕ) : ℝ) ≤
            (N : ℝ) / ((2 ^ m * 3 ^ m : ℕ) : ℝ) := Nat.cast_div_le
        exact mul_le_mul_of_nonneg_left (add_le_add hd le_rfl) (by positivity)
  rw [cylinderCover_real_measure]
  calc
    densityRatio N ≤ ((occupiedResidues m).card *
        ((N : ℝ) / ((2 ^ m * 3 ^ m : ℕ) : ℝ) + 1)) / N :=
      div_le_div_of_nonneg_right hc hNr.le
    _ = _ := by field_simp

theorem cylinderCover_real_measure_tendsto_zero :
    Tendsto (fun m => (productHaar (cylinderCover m)).toReal) atTop (𝓝 0) := by
  simpa only [ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp cylinderCover_measure_tendsto_zero

/-- The seed-1 Klarner set has natural density zero, using the cutoff [0,N). -/
theorem naturalDensity_zero : Tendsto densityRatio atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact .of_forall (fun N => hc.trans_le (densityRatio_nonneg N))
  · intro ε hε
    have hhalf : 0 < ε / 2 := by linarith
    obtain ⟨m, hm⟩ := (cylinderCover_real_measure_tendsto_zero.eventually (gt_mem_nhds hhalf)).exists
    have ht := (tendsto_const_div_atTop_nhds_zero_nat ((occupiedResidues m).card : ℝ)).eventually
      (gt_mem_nhds hhalf)
    filter_upwards [ht, eventually_ge_atTop 1] with N htail hN
    have hb := densityRatio_le_cover m N (by omega)
    linarith

open scoped Classical in
theorem fcSet_naturalDensity_zero :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun n => n ∈ fcSet)).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  classical
  rw [← A_eq_fcSet]
  exact naturalDensity_zero


end Klarner1134
end
end

/- ## FCStatement -/
section
/-
The FC density expressions, expanded to their definitions.

Source: formal-conjectures commit b86fdb9a8f2f83d2bb2b4281586705896c0c8208,
FormalConjecturesForMathlib/Data/Set/Density.lean:
  partialDensity S univ N = ((S ∩ univ) ∩ Iio N).ncard / (univ ∩ Iio N).ncard;
  lowerDensity S = atTop.liminf (partialDensity S univ).

We state the expanded formula instead of redeclaring FC's Set.lowerDensity.
The expanded statement does not use any FC open theorem as a proof dependency.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace Klarner1134

theorem ncard_inter_Iio_eq_countBelow (N : ℕ) : (A ∩ Iio N).ncard = countBelow N := by
  classical
  have he : A ∩ Iio N = ↑((Finset.range N).filter (fun n => n ∈ A)) := by
    ext n
    simp only [mem_inter_iff, mem_Iio, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact and_comm
  rw [he, ncard_coe_finset]
  rfl

/-- Natural density zero with exactly the counting expression used by FC's partialDensity. -/
theorem fc_partialDensity_tendsto_zero :
    Tendsto (fun N : ℕ => (((fcSet ∩ univ) ∩ Iio N).ncard : ℝ) /
      ((univ ∩ Iio N).ncard : ℝ)) atTop (𝓝 0) := by
  simp only [← A_eq_fcSet, inter_univ, univ_inter, ncard_Iio_nat, ncard_inter_Iio_eq_countBelow]
  exact naturalDensity_zero

/-- This is `fcSet.lowerDensity = 0` after unfolding the pinned FC definitions. -/
theorem fc_lowerDensity_zero :
    atTop.liminf (fun N : ℕ => (((fcSet ∩ univ) ∩ Iio N).ncard : ℝ) /
      ((univ ∩ Iio N).ncard : ℝ)) = 0 :=
  fc_partialDensity_tendsto_zero.liminf_eq

/-- This is `fcSet.upperDensity = 0` after unfolding the pinned FC definitions. -/
theorem fc_upperDensity_zero :
    atTop.limsup (fun N : ℕ => (((fcSet ∩ univ) ∩ Iio N).ncard : ℝ) /
      ((univ ∩ Iio N).ncard : ℝ)) = 0 :=
  fc_partialDensity_tendsto_zero.limsup_eq

/-- The negative answer to the seed-1 FC Klarner question, with density expanded. -/
theorem fc_klarner_answer : False ↔
    0 < atTop.liminf (fun N : ℕ =>
      ((((⋂₀ {S : Set ℕ | 1 ∈ S ∧
        ∀ x ∈ S, 2 * x ∈ S ∧ 3 * x + 2 ∈ S ∧ 6 * x + 3 ∈ S}) ∩ univ) ∩ Iio N).ncard : ℝ) /
        ((univ ∩ Iio N).ncard : ℝ)) := by
  change False ↔ 0 < atTop.liminf (fun N : ℕ =>
    (((fcSet ∩ univ) ∩ Iio N).ncard : ℝ) / ((univ ∩ Iio N).ncard : ℝ))
  rw [fc_lowerDensity_zero]
  simp


end Klarner1134
end
end

namespace Erdos1134KlarnerSeedOne

open Erdos1134

theorem fcSet_eq_klarnerOrbit : Klarner1134.fcSet = klarnerOrbit 1 := rfl

/-- The seed-1 Klarner orbit has natural density zero. -/
theorem klarner_seed_one_hasDensity_zero : (klarnerOrbit 1).HasDensity 0 :=
  Klarner1134.fc_partialDensity_tendsto_zero

theorem klarner_seed_one_lowerDensity_zero : (klarnerOrbit 1).lowerDensity = 0 :=
  Klarner1134.fc_lowerDensity_zero

/-- Formal Conjectures' `Erdos1134.erdos_1134.variants.klarner_seed_one`. -/
theorem klarner_seed_one : ¬ 0 < (klarnerOrbit 1).lowerDensity := by
  rw [klarner_seed_one_lowerDensity_zero]
  exact lt_irrefl 0

example : type_of% @Erdos1134.erdos_1134.variants.klarner_seed_one := klarner_seed_one

#print axioms klarner_seed_one_hasDensity_zero
#print axioms klarner_seed_one

end Erdos1134KlarnerSeedOne
