import Mathlib
import FormalConjectures.Kourovka.«18_1»

/-!
# Frobenius' theorem on the number of solutions of `x ^ n = 1`

Frobenius (1895): if `G` is a finite group and `n` divides `|G|`, then `n` divides the number
of `x ∈ G` with `x ^ n = 1`.

Main statements (end of file):
* `frobenius_dvd_ncard_pow_eq_one` : `n ∣ Nat.card G → n ∣ Set.ncard {x : G | x ^ n = 1}`
* `frobenius_dvd_card_pow_eq_one`  : the same with `Fintype.card` and `Finset.univ.filter`
* `frobenius_gcd_dvd_ncard_pow_eq_one` : `gcd n |G|` divides `Set.ncard {x : G | x ^ n = 1}`
  for every `n`.

## Credit and license

The proof in this file is adapted from the Lean file
`reductions/opg-subgroup-formed-by-elements-of-order-dividing-n.R1.H2.R3.lean`
of the repository https://github.com/lefttosolve2/open-math-agents
(Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0):
namespace `SemiprimeRoots` (`generators_card`, `totient_count`) and namespace `FrobeniusCount`
(`root_count`, ..., `frobenius`, `frobenius_gcd`). The theorem `FrobeniusCount.frobenius` was
added there in commit 97f13ffa4f (2026-12-02) by GitHub user Oceanswave; the code here was copied
from branch `main` on 2026-12-31 (last commit touching that file: 4ded916212).

Changes made here (2026-12-31): the two namespaces are merged into `FrobeniusRootCount`;
`G : Type` is generalized to `G : Type*`; the `private` modifiers are removed; one proof step in
`central_conj` is adapted to the current Mathlib (`Subgroup.mem_centralizer_singleton_iff` now
returns `Commute`); this header and the three final statements are added.

## Proof outline

Write `X_n(H) = {x ∈ H | x ^ n = 1}` and `count H n = |X_n(H)|`.
1. `totient_count`: `|X_n(G)|` is the sum of `φ(|H|)` over the cyclic subgroups `H` with
   `|H| ∣ n` (group the elements by the cyclic subgroup they generate).
2. `root_count`: for coprime `m`, `k`, `|X_{mk}(G)| = ∑_{y ∈ X_m(G)} |X_k(C_G(y))|`
   (split `x = x^i * x^j` with `i ≡ 1 mod m`, `i ≡ 0 mod k`, `j = 1 - i` mod `mk`).
3. `weight_mod` (class equation): `|X_{mk}(G)| = |X_m(Z(G))| * |X_k(G)| + A`, where `P ∣ A`
   as soon as `P ∣ |G : C_G(x)| * |X_k(C_G(x))|` for every noncentral `x`.
4. `saturated`: if `P` is the `p`-part of `|G|`, then `P ∣ |X_P(G)|` (strong induction on `|G|`,
   step 3 with `m` the `p'`-part of `|G|`; `p ∤ |X_m(Z(G))|` because `Z(G)` is abelian and `p ∤ m`).
5. `saturated_product`: `P ∣ |X_{mP}(G)|` whenever `p ∤ m`.
6. `pure_compare`: `|X_{p^a}(H)| ≡ |X_{p^b}(H)| [MOD p^a]` for `a ≤ b` (by step 1: a cyclic
   subgroup of order `p^j` with `j > a` contributes `φ(p^j)`, a multiple of `p^a`).
7. `frobenius`: for `n = m * p^a` with `p ∤ m` and `p^b` the `p`-part of `|G|`,
   `|X_n(G)| = ∑_{y ∈ X_m} |X_{p^a}(C(y))| ≡ ∑_{y ∈ X_m} |X_{p^b}(C(y))| = |X_{m p^b}(G)| ≡ 0`
   modulo `p^a`, by steps 2, 6, 2, 5. Hence every prime power dividing `n` divides `|X_n(G)|`.
-/

open scoped Pointwise

namespace FrobeniusRootCount

section CyclicCount

/-! Count the roots by generators of their cyclic subgroups. -/

variable {G : Type*} [Group G] [Fintype G]

theorem generators_card (H : Subgroup G) [IsCyclic H] :
    ({x : G | Subgroup.zpowers x = H} : Set G).ncard = (Nat.card H).totient := by
  classical
  let e : {x : G | Subgroup.zpowers x = H} ≃ {x : H | orderOf x = Nat.card H} :=
    { toFun := fun x => ⟨⟨x.val, (congrArg (fun U : Subgroup G => x.val ∈ U) x.2).mp (Subgroup.mem_zpowers _)⟩, by
        change orderOf (⟨x.val, _⟩ : H) = Nat.card H
        rw [← Subgroup.orderOf_coe]; change orderOf x.val = Nat.card H
        rw [← Nat.card_zpowers, show Subgroup.zpowers x.val = H from x.2]⟩
      invFun := fun y => ⟨y.val.val, by
        apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem y.val.2)
        rw [Nat.card_zpowers, Subgroup.orderOf_coe, show orderOf y.val = Nat.card H from y.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e]
  let := Fintype.ofFinite H
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]
  exact IsCyclic.card_orderOf_eq_totient (dvd_refl _)

theorem totient_count (n : ℕ) :
    {g : G | g^n=1}.ncard =
      ∑ᶠ H : {H : Subgroup G // IsCyclic H ∧ Nat.card H ∣ n}, (Nat.card H.val).totient := by
  classical
  let good : Finset (Subgroup G) := {H : Subgroup G | IsCyclic H ∧ Nat.card H ∣ n}.toFinite.toFinset
  have mem (H : Subgroup G) : H ∈ good ↔ IsCyclic H ∧ Nat.card H ∣ n := by simp [good]
  have he (x : G) : Subgroup.zpowers x ∈ good ↔ x^n=1 := by
    rw [mem,Nat.card_zpowers,and_iff_right (inferInstance : IsCyclic (Subgroup.zpowers x)),
      orderOf_dvd_iff_pow_eq_one]
  have eqn := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset G) good Subgroup.zpowers
  simp_rw [he] at eqn
  rw [Set.ncard_eq_toFinset_card']
  have sets : ({g : G | g^n=1} : Set G).toFinset = Finset.univ.filter (fun x : G => x^n=1) := by ext; simp
  rw [sets]
  rw [← eqn, finsum_eq_sum_of_fintype]
  let e : good ≃ {H : Subgroup G // IsCyclic H ∧ Nat.card H ∣ n} :=
    Equiv.subtypeEquivRight (fun H => mem H)
  rw [← Equiv.sum_comp e]
  change _ = ∑ H ∈ good.attach, (Nat.card (H.val : Subgroup G)).totient
  rw [Finset.sum_attach good (fun H : Subgroup G => (Nat.card H).totient)]
  apply Finset.sum_congr rfl
  intro H hH
  let := ((mem H).mp hH).1
  have hh := generators_card H (G := G)
  simpa [Set.ncard_eq_toFinset_card'] using hh


end CyclicCount

/-! Roots in centralizers, the class equation, and Frobenius' theorem. -/
abbrev R (G : Type*) [Group G] (n : ℕ) := {x : G // x^n=1}
abbrev C {G : Type*} [Group G] (x : G) := Subgroup.centralizer ({x}:Set G)
theorem congr_pow {G : Type*} [Group G] {x : G} {m i j : ℕ} (h : x^m=1)
    (e : i ≡ j [MOD m]) : x^i=x^j :=
  pow_eq_pow_iff_modEq.mpr (Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one h) e)
theorem kills {G : Type*} [Group G] {x : G} {m i : ℕ} (h : x^m=1) (e : m∣i) :
    x^i=1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one h).trans e)

/-- The coprime components of a root via the Chinese remainder theorem. -/
noncomputable def split {G : Type*} [Group G] {m n : ℕ} (cop : m.Coprime n) :
    R G (m*n) ≃ (Σ y : R G m, R (C y.val) n) := by
  let i := (Nat.chineseRemainder cop 1 0).val
  let j := (Nat.chineseRemainder cop 0 1).val
  have im : i ≡ 1 [MOD m] := (Nat.chineseRemainder cop 1 0).2.1
  have inn : i ≡ 0 [MOD n] := (Nat.chineseRemainder cop 1 0).2.2
  have jm : j ≡ 0 [MOD m] := (Nat.chineseRemainder cop 0 1).2.1
  have jn : j ≡ 1 [MOD n] := (Nat.chineseRemainder cop 0 1).2.2
  have one : i+j ≡ 1 [MOD m*n] := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    ⟨by simpa using im.add jm,by simpa using inn.add jn⟩
  let forward (x : R G (m*n)) : Σ y : R G m, R (C y.val) n :=
    ⟨⟨x.val^i,by rw [←pow_mul,mul_comm i];exact kills x.2 (Nat.mul_dvd_mul_left _ (Nat.modEq_zero_iff_dvd.mp inn))⟩,
      ⟨⟨x.val^j,Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl x.val).pow_left j |>.pow_right i).eq⟩,
        Subtype.ext (by change (x.val^j)^n=1;rw [←pow_mul];exact kills x.2 (Nat.mul_dvd_mul_right (Nat.modEq_zero_iff_dvd.mp jm) _))⟩⟩
  let backward (q : Σ y : R G m, R (C y.val) n) : R G (m*n) :=
    ⟨q.1.val*q.2.val.val,by
      have co : Commute q.1.val q.2.val.val := (Subgroup.mem_centralizer_singleton_iff.mp q.2.val.2).symm
      have nz : q.2.val.val^n=1 := congrArg Subtype.val q.2.2
      rw [co.mul_pow,kills q.1.2 (dvd_mul_right ..),kills nz (dvd_mul_left ..),one_mul]⟩
  refine ⟨forward,backward,?_,?_⟩
  · intro x
    apply Subtype.ext
    change x.val^i*x.val^j=x.val
    rw [←pow_add,congr_pow x.2 one,pow_one]
  · rintro ⟨⟨a,ha⟩,⟨⟨b,hba⟩,hb⟩⟩
    have co : Commute a b := (Subgroup.mem_centralizer_singleton_iff.mp hba).symm
    have bn : b^n=1 := congrArg Subtype.val hb
    have first : (a*b)^i=a := by rw [co.mul_pow,congr_pow ha im,congr_pow bn inn,pow_one,pow_zero,mul_one]
    have second : (a*b)^j=b := by rw [co.mul_pow,congr_pow ha jm,congr_pow bn jn,pow_zero,pow_one,one_mul]
    have ext {v w : Σ y : R G m, R (C y.val) n}
        (h : v.1.val=w.1.val) (k : v.2.val.val=w.2.val.val) : v=w := by
      obtain ⟨⟨c,hc⟩,⟨⟨d,hd⟩,hdn⟩⟩ := v
      obtain ⟨⟨c',hc'⟩,⟨⟨d',hd'⟩,hdn'⟩⟩ := w
      change c=c' at h
      change d=d' at k
      subst c';subst d';rfl
    exact ext first second

/-- Count roots of a product of coprime exponents by roots in centralizers. -/
theorem root_count {G : Type*} [Group G] [Finite G] (m n : ℕ) (cop : m.Coprime n) :
    {g : G | g^(m*n)=1}.ncard = ∑ᶠ y : {g : G // g^m=1},
      {z : Subgroup.centralizer ({y.val}:Set G) | z^n=1}.ncard := by
  classical
  letI := Fintype.ofFinite (R G m)
  rw [finsum_eq_sum_of_fintype]
  exact (Nat.card_congr (split (G:=G) cop)).trans Nat.card_sigma

noncomputable abbrev count (G : Type*) [Group G] (n : ℕ) : ℕ := Nat.card (R G n)

theorem count_iso {G H : Type*} [Group G] [Group H] (e : G ≃* H) (n : ℕ) :
    count G n=count H n := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e.toEquiv
  intro x
  change x^n=1 ↔ (e x)^n=1
  rw [←map_pow,←map_one e,e.injective.eq_iff]

noncomputable def central_conj {G : Type*} [Group G] (e : G ≃* G) (x : G) :
    C x ≃* C (e x) := by
  refine (e.subgroupMap _).trans (MulEquiv.subgroupCongr ?_)
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    change e w*e x=e x*e w
    simpa only [map_mul] using congrArg e (Subgroup.mem_centralizer_singleton_iff.mp hw)
  · intro hz
    refine ⟨e.symm z,Subgroup.mem_centralizer_singleton_iff.mpr ?_,e.apply_symm_apply _⟩
    apply e.injective
    simpa only [map_mul,e.apply_symm_apply] using (Subgroup.mem_centralizer_singleton_iff.mp hz).eq

theorem class_index {G : Type*} [Group G] [Finite G] (x : G) :
    (ConjClasses.mk x).carrier.ncard=(C x).index := by
  have h := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) x)
  rw [ConjAct.orbit_eq_carrier_conjClasses,ConjAct.stabilizer_eq_centralizer] at h
  exact h

theorem proper {G : Type*} [Group G] {x : G} :
    C x=⊤ ↔ x∈Subgroup.center G := by
  rw [Subgroup.eq_top_iff',Subgroup.mem_center_iff]
  exact forall_congr' fun _ => Subgroup.mem_centralizer_singleton_iff

theorem class_sum {G : Type*} [Group G] [Fintype G] (f : G → ℕ)
    (invar : ∀ a b, IsConj a b → f a=f b) (N : ℕ)
    (div : ∀ a, N ∣ (C a).index*f a) : N ∣ ∑ a, f a := by
  classical
  letI := Fintype.ofFinite (ConjClasses G)
  rw [←Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=Finset.univ) (g:=ConjClasses.mk)
    (by simp) f]
  apply Finset.dvd_sum
  intro c _
  obtain ⟨a,rfl⟩ := c.exists_rep
  let S := Finset.univ.filter (fun g : G => ConjClasses.mk g = ConjClasses.mk a)
  have hcard : S.card=(C a).index := by
    rw [←class_index]
    change S.card=Nat.card (ConjClasses.mk a).carrier
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    exact Finset.filter_congr (fun _ _ => ConjClasses.mem_carrier_iff_mk_eq.symm)
  change N ∣ ∑ g ∈ S,f g
  have eq : (∑ g ∈ S,f g)=∑ _g ∈ S,f a := by
    apply Finset.sum_congr rfl
    intro g hg
    exact invar _ _ (ConjClasses.mk_eq_mk_iff_isConj.mp (Finset.mem_filter.mp hg).2)
  rw [eq,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hcard]
  exact div a

theorem conjugate_properties {G : Type*} [Group G] {x y : G} (h : IsConj x y) (m n : ℕ) :
    (x^m=1 ↔ y^m=1) ∧ (x∈Subgroup.center G ↔ y∈Subgroup.center G) ∧
    count (C x) n=count (C y) n := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  let e := MulAut.conj g
  change e x=y at hg
  subst y
  constructor
  · rw [←map_pow,map_eq_one_iff _ e.injective]
  constructor
  · constructor
    · intro hx;exact (inferInstance : (Subgroup.center G).Normal).conj_mem _ hx g
    · intro hx
      have h := (inferInstance : (Subgroup.center G).Normal).conj_mem _ hx g⁻¹
      simpa [e,MulAut.conj_apply,mul_assoc] using h
  · exact count_iso (central_conj e x) n

/-- Split central roots from noncentral conjugacy classes, whose contributions
are multiples of the indicated prime power. -/
theorem weight_mod {G : Type*} [Group G] [Fintype G] (m n P : ℕ) (co : m.Coprime n)
    (properDiv : ∀ x : G, x∉Subgroup.center G → P ∣ (C x).index * count (C x) n) :
    ∃ A : ℕ, P ∣ A ∧ count G (m*n) = count (Subgroup.center G) m * count G n + A := by
  classical
  let U := Finset.univ.filter (fun x : G => x^m=1)
  let Z := Finset.univ.filter (fun x : G => x^m=1 ∧ x∈Subgroup.center G)
  let f (x : G) := if x^m=1 ∧ x∉Subgroup.center G then count (C x) n else 0
  refine ⟨∑ x,f x,class_sum f ?_ P ?_,?_⟩
  · intro a b h
    obtain ⟨t,u,v⟩ := conjugate_properties h m n
    dsimp only [f];simp only [t,u,v]
  · intro a
    dsimp only [f]
    split_ifs with h
    · exact properDiv a h.2
    · simp
  have ze : Nat.card {x : G // x^m=1 ∧ x∈Subgroup.center G} = count (Subgroup.center G) m := by
    apply Nat.card_congr
    exact ⟨fun x => ⟨⟨x.val,x.2.2⟩,Subtype.ext x.2.1⟩,
      fun x => ⟨x.val.val,congrArg Subtype.val x.2,x.val.2⟩,fun _ => rfl,fun _ => rfl⟩
  have cz : Z.card=count (Subgroup.center G) m := by
    rwa [Nat.card_eq_fintype_card,Fintype.card_subtype] at ze
  have eq := root_count (G:=G) m n co
  rw [finsum_eq_sum_of_fintype] at eq
  change count G (m*n)=∑ y : R G m,count (C y.val) n at eq
  rw [←Finset.sum_subtype U (by simp [U]) (fun x => count (C x) n)] at eq
  change count G (m*n)=_ at eq
  rw [eq,←cz]
  have sumz : Z.card*count G n=∑ x, if x^m=1 ∧ x∈Subgroup.center G then count G n else 0 := by
    rw [←Finset.sum_filter];simp [Z]
  dsimp only [U]
  rw [sumz,←Finset.sum_add_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x∈Subgroup.center G
  · have c : count (C x) n=count G n := (count_iso ((MulEquiv.subgroupCongr (proper.mpr h)).trans Subgroup.topEquiv) n)
    by_cases hx : x^m=1 <;> simp [f,h,hx] <;> simpa only [count,Nat.card_eq_fintype_card] using c
  · by_cases hx : x^m=1 <;> simp [f,h,hx]

theorem abelian_coprime (A : Type*) [CommGroup A] [Finite A] {p m : ℕ}
    (prime : p.Prime) (co : p.Coprime m) : p.Coprime (count A m) := by
  let K := (powMonoidHom (α:=A) m).ker
  have eq : Nat.card K=count A m := rfl
  rw [←eq]
  apply prime.coprime_iff_not_dvd.mpr
  intro dv
  letI : Fact p.Prime := ⟨prime⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G:=K) p dv
  have hxm : x^m=1 := Subtype.ext x.2
  exact prime.coprime_iff_not_dvd.mp co (hx ▸ orderOf_dvd_of_pow_eq_one hxm)

theorem saturate (G : Type*) [Group G] [Finite G] (p k : ℕ) (prime : p.Prime)
    (dv : (ordProj[p] (Nat.card G)) ∣ p^k) : count G (p^k)=count G (ordProj[p] (Nat.card G)) := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  constructor
  · intro hx
    obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow prime).1 (orderOf_dvd_of_pow_eq_one hx)
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [ha]
    exact (prime.pow_dvd_iff_dvd_ordProj Nat.card_pos.ne').1 (ha ▸ orderOf_dvd_natCard x)
  · exact fun hx => kills hx dv

theorem saturated (G : Type*) [Group G] [Finite G] (p : ℕ) (prime : p.Prime) :
    (ordProj[p] (Nat.card G)) ∣ count G (ordProj[p] (Nat.card G)) := by
  classical
  letI := Fintype.ofFinite G
  let P := ordProj[p] (Nat.card G)
  let m := ordCompl[p] (Nat.card G)
  have localDiv (x : G) (nc : x∉Subgroup.center G) : P ∣ (C x).index*count (C x) P := by
    have small : Nat.card (C x)<Nat.card G := lt_of_not_ge (fun h => nc (proper.mp ((C x).eq_top_of_le_card h)))
    have prev := saturated (C x) p prime
    have norm := saturate (C x) p ((Nat.card G).factorization p) prime
      (Nat.ordProj_dvd_ordProj_of_dvd Nat.card_pos.ne' (C x).card_subgroup_dvd_card p)
    change count (C x) P=_ at norm
    rw [norm]
    change ordProj[p] (Nat.card G) ∣ _
    rw [←(C x).index_mul_card,Nat.ordProj_mul p (Subgroup.index_ne_zero_of_finite (H:=C x)) Nat.card_pos.ne']
    exact Nat.mul_dvd_mul (Nat.ordProj_dvd ..) prev
  have cop : p.Coprime m := Nat.coprime_ordCompl prime Nat.card_pos.ne'
  obtain ⟨A,hA,eq⟩ := weight_mod (G:=G) m P P (cop.symm.pow_right _) localDiv
  have full : m*P=Nat.card G := (mul_comm ..).trans (Nat.ordProj_mul_ordCompl_eq_self _ _)
  have all : count G (m*P)=Nat.card G := by
    rw [full]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv (fun x : G => (pow_card_eq_one' : x^(Nat.card G)=1)))
  have divides : P ∣ count (Subgroup.center G) m * count G P := by
    have dv : P ∣ count (Subgroup.center G) m * count G P + A :=
      eq ▸ (all.symm ▸ Nat.ordProj_dvd (Nat.card G) p)
    exact (Nat.dvd_add_iff_left hA).mpr dv
  letI : CommGroup (Subgroup.center G) := { (inferInstance : Group (Subgroup.center G)) with mul_comm := mul_comm' }
  exact ((abelian_coprime (Subgroup.center G) prime cop).pow_left _).dvd_of_dvd_mul_left divides
termination_by Nat.card G

theorem saturated_product (G : Type*) [Group G] [Finite G] (p m : ℕ) (prime : p.Prime)
    (co : p.Coprime m) : (ordProj[p] (Nat.card G)) ∣ count G (m*(ordProj[p] (Nat.card G))) := by
  classical
  letI := Fintype.ofFinite G
  let P := ordProj[p] (Nat.card G)
  have localDiv (x : G) (_nc : x∉Subgroup.center G) : P ∣ (C x).index*count (C x) P := by
    have norm := saturate (C x) p ((Nat.card G).factorization p) prime
      (Nat.ordProj_dvd_ordProj_of_dvd Nat.card_pos.ne' (C x).card_subgroup_dvd_card p)
    change count (C x) P=_ at norm
    rw [norm]
    change ordProj[p] (Nat.card G) ∣ _
    rw [←(C x).index_mul_card,Nat.ordProj_mul p (Subgroup.index_ne_zero_of_finite (H:=C x)) Nat.card_pos.ne']
    exact Nat.mul_dvd_mul (Nat.ordProj_dvd ..) (saturated (C x) p prime)
  obtain ⟨A,hA,eq⟩ := weight_mod (G:=G) m P P (co.symm.pow_right _) localDiv
  rw [eq]
  exact dvd_add (dvd_mul_of_dvd_right (saturated G p prime) _) hA

theorem pure_compare (G : Type*) [Group G] [Finite G] (p a b : ℕ) (prime : p.Prime)
    (ab : a≤b) : count G (p^a) ≡ count G (p^b) [MOD p^a] := by
  classical
  letI := Fintype.ofFinite G
  let val (j : ℕ) (H : Subgroup G) := if IsCyclic H ∧ Nat.card H ∣ p^j then (Nat.card H).totient else 0
  have sum (j : ℕ) : count G (p^j)=∑ H,val j H := by
    let good := Finset.univ.filter (fun H : Subgroup G => IsCyclic H ∧ Nat.card H∣p^j)
    have e := totient_count (G:=G) (p^j)
    rw [finsum_eq_sum_of_fintype] at e
    change count G (p^j)=_ at e
    rw [←Finset.sum_subtype good (by simp [good]) (fun H : Subgroup G => (Nat.card H).totient)] at e
    simpa only [good,Finset.sum_filter,val] using e
  rw [sum,sum]
  apply Nat.ModEq.sum
  intro H _
  by_cases small : IsCyclic H ∧ Nat.card H ∣ p^a
  · have big : IsCyclic H ∧ Nat.card H ∣ p^b := ⟨small.1,small.2.trans (pow_dvd_pow _ ab)⟩
    simp only [val,if_pos small,if_pos big,Nat.ModEq.refl]
  by_cases big : IsCyclic H ∧ Nat.card H ∣ p^b
  · obtain ⟨j,_,order⟩ := (Nat.dvd_prime_pow prime).1 big.2
    have high : a<j := by
      by_contra! low
      exact small ⟨big.1,order ▸ pow_dvd_pow p low⟩
    have dv : p^a ∣ (Nat.card H).totient := by
      rw [order,Nat.totient_prime_pow prime (by omega)]
      exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
    simpa only [val,if_pos big,if_neg small] using (Nat.modEq_zero_iff_dvd.mpr dv).symm
  · simp only [val,if_neg big,if_neg small,Nat.ModEq.refl]

/-- Frobenius's divisibility theorem for the roots of unity of a finite
group. Every divisor of its order divides the number of roots. -/
theorem frobenius (G : Type*) [Group G] [Finite G] (n : ℕ) (div : n ∣ Nat.card G) :
    n ∣ {x : G | x^n=1}.ncard := by
  classical
  letI := Fintype.ofFinite G
  change n ∣ count G n
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k prime pk
  let m := ordCompl[p] n
  let a := n.factorization p
  let b := (Nat.card G).factorization p
  have nz : n≠0 := (Nat.pos_of_dvd_of_pos div Nat.card_pos).ne'
  have cop : p.Coprime m := Nat.coprime_ordCompl prime nz
  have ab : a≤b := (Nat.factorization_le_iff_dvd nz Nat.card_pos.ne').mpr div p
  have eq : m*p^a=n := (mul_comm ..).trans (Nat.ordProj_mul_ordCompl_eq_self ..)
  have both (j : ℕ) :
      count G (m*p^j) = ∑ y : R G m, count (C y.val) (p^j) := by
    have lim := root_count (G:=G) m (p^j) (cop.symm.pow_right _)
    rwa [finsum_eq_sum_of_fintype] at lim
  have congr : count G (m*p^a) ≡ count G (m*p^b) [MOD p^a] := by
    rw [both,both]
    exact Nat.ModEq.sum (fun y _ => pure_compare (C y.val) p a b prime ab)
  have large := saturated_product G p m prime cop
  have low : p^a ∣ count G n := by
    rw [←eq,←Nat.modEq_zero_iff_dvd]
    exact congr.trans (Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow p ab).trans large))
  exact ((prime.pow_dvd_iff_dvd_ordProj nz).1 pk).trans low

/-- The gcd formulation also handles exponents which do not divide the order. -/
theorem frobenius_gcd (G : Type*) [Group G] [Finite G] (n : ℕ) :
    n.gcd (Nat.card G) ∣ {x : G | x^n=1}.ncard := by
  have eq : {x : G | x^n=1}={x : G | x^(n.gcd (Nat.card G))=1} := by
    ext x
    simp only [Set.mem_setOf_eq,←orderOf_dvd_iff_pow_eq_one]
    exact ⟨fun h => Nat.dvd_gcd h (orderOf_dvd_natCard x),fun h => h.trans (Nat.gcd_dvd_left ..)⟩
  rw [eq]
  exact frobenius _ _ (Nat.gcd_dvd_right ..)

end FrobeniusRootCount

/-- **Frobenius' theorem** (1895), `Set.ncard` form: if `n` divides the order of a finite group
`G`, then `n` divides the number of solutions of `x ^ n = 1` in `G`. -/
theorem frobenius_dvd_ncard_pow_eq_one {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hn : n ∣ Nat.card G) : n ∣ Set.ncard {x : G | x ^ n = 1} :=
  FrobeniusRootCount.frobenius G n hn

/-- **Frobenius' theorem** (1895), `Finset` form. -/
theorem frobenius_dvd_card_pow_eq_one {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : ℕ}
    (hn : n ∣ Fintype.card G) : n ∣ (Finset.univ.filter (fun x : G => x ^ n = 1)).card := by
  have h := frobenius_dvd_ncard_pow_eq_one (G := G) (n := n) (by rwa [Nat.card_eq_fintype_card])
  have e : {x : G | x ^ n = 1} = ↑(Finset.univ.filter (fun x : G => x ^ n = 1)) := by
    ext x
    simp
  rwa [e, Set.ncard_coe_finset] at h

/-- Frobenius' theorem for an arbitrary exponent: `gcd n |G|` divides the number of solutions of
`x ^ n = 1` in `G`. -/
theorem frobenius_gcd_dvd_ncard_pow_eq_one {G : Type*} [Group G] [Finite G] (n : ℕ) :
    n.gcd (Nat.card G) ∣ Set.ncard {x : G | x ^ n = 1} :=
  FrobeniusRootCount.frobenius_gcd G n



/-!
# Kourovka 18.1: reduction to a counting inequality (Hall's marriage theorem)

`sol G ds` is the set of `x : G` with `x ^ d = 1` for some `d ∈ ds`.
If every such union of solution sets is at least as large in `G` as in the cyclic group
`Multiplicative (ZMod |G|)`, then Hall's marriage theorem gives a bijection
`f : G → Multiplicative (ZMod |G|)` with `orderOf x ∣ orderOf (f x)`.
The counting inequality itself (Amiri's theorem in Hall form) is *not* proved here.
-/

open Finset

namespace K181

/-- Solutions of `x ^ d = 1` for some `d ∈ ds`. -/
def sol (G : Type*) [Group G] [Fintype G] [DecidableEq G] (ds : Finset ℕ) : Finset G :=
  univ.filter (fun x : G => ∃ d ∈ ds, x ^ d = 1)

theorem hall_reduction {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (hcard : Fintype.card G = Fintype.card H)
    (hsol : ∀ ds : Finset ℕ, (sol H ds).card ≤ (sol G ds).card) :
    ∃ f : G → H, Function.Bijective f ∧ ∀ x, orderOf x ∣ orderOf (f x) := by
  classical
  let t : G → Finset H := fun x => univ.filter (fun y => orderOf x ∣ orderOf y)
  have hall : ∀ s : Finset G, s.card ≤ (s.biUnion t).card := by
    intro s
    let ds : Finset ℕ :=
      (Nat.divisors (Fintype.card H)).filter (fun d => ∀ x ∈ s, ¬ orderOf x ∣ d)
    have h1 : (s.biUnion t)ᶜ = sol H ds := by
      ext y
      simp only [mem_compl, mem_biUnion, mem_filter, mem_univ, true_and, sol, t, ds,
        Nat.mem_divisors, not_exists, not_and]
      constructor
      · intro hy
        exact ⟨orderOf y, ⟨⟨orderOf_dvd_card, Fintype.card_ne_zero⟩, fun x hx => hy x hx⟩,
          pow_orderOf_eq_one y⟩
      · rintro ⟨d, ⟨_, hd⟩, hyd⟩ x hx hxy
        exact hd x hx (hxy.trans (orderOf_dvd_of_pow_eq_one hyd))
    have h2 : s ⊆ (sol G ds)ᶜ := by
      intro x hx
      simp only [mem_compl, sol, mem_filter, mem_univ, true_and, not_exists, not_and, ds,
        Nat.mem_divisors]
      rintro d ⟨_, hd⟩ hxd
      exact hd x hx (orderOf_dvd_of_pow_eq_one hxd)
    have h3 := card_le_card h2
    rw [card_compl] at h3
    have h4 : (s.biUnion t)ᶜ.card = (sol H ds).card := by rw [h1]
    rw [card_compl] at h4
    have h5 := hsol ds
    have h6 : (s.biUnion t).card ≤ Fintype.card H := card_le_univ _
    have h7 : (sol H ds).card ≤ Fintype.card H := card_le_univ _
    have h8 : (sol G ds).card ≤ Fintype.card G := card_le_univ _
    omega
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨f, (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩, fun x => ?_⟩
  simpa [t] using hft x

/-- The counting inequality that remains to be proved (Amiri's theorem in Hall form). -/
def CountingInequality : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (ds : Finset ℕ),
    (sol (Multiplicative (ZMod (Fintype.card G))) ds).card ≤ (sol G ds).card

/-- The counting inequality implies the upstream statement of Kourovka 18.1. -/
theorem kourovka_18_1_of_counting (hc : CountingInequality) :
    ∀ (G : Type) (_ : Group G), Finite G → ∃ (H : Type) (_ : Group H), IsCyclic H ∧
      ∃ f : G → H, Function.Bijective f ∧ ∀ x : G, orderOf x ∣ orderOf (f x) := by
  intro G _ hG
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  refine ⟨Multiplicative (ZMod (Fintype.card G)), inferInstance, inferInstance, ?_⟩
  exact hall_reduction (by simp [ZMod.card]) (hc G)

/-- Sanity check that the conclusion is literally the upstream statement. -/
example (hc : CountingInequality) : type_of% @Kourovka.«18.1».kourovka_18_1 :=
  kourovka_18_1_of_counting hc

end K181



/-! ## Groups in which every element has prime-power order

If every non-identity element of `G` has prime-power order, the counting inequality holds for `G`,
hence `G` satisfies Kourovka 18.1. Proof: for a finite set `ds` of exponents let `D` be the set of
divisors `e` of `|G|` such that every solution of `x ^ e = 1` already lies in `sol G ds`, and let
`m = lcm D`. Prime-power orders make `m ∈ D`, so `sol G ds = sol G {m}`; and every solution in the
cyclic group lies in `sol C {m}` because `gcd d |G| ∈ D` for `d ∈ ds`. Then
`|sol C ds| ≤ |sol C {m}| ≤ m ≤ |sol G {m}| = |sol G ds|` by Frobenius' theorem. -/

namespace K181

open Finset

/-- Every non-identity element has prime-power order. -/
def IsCP (G : Type*) [Group G] : Prop := ∀ x : G, x ≠ 1 → IsPrimePow (orderOf x)

theorem exists_dvd_of_primePow_dvd_lcm {s : Finset ℕ} (hs0 : ∀ e ∈ s, e ≠ 0) {q : ℕ}
    (hq : IsPrimePow q) (h : q ∣ s.lcm id) : ∃ e ∈ s, q ∣ e := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).1 hq
  have hl : s.lcm id ≠ 0 := by
    intro h0
    obtain ⟨e, he, he0⟩ := Finset.lcm_eq_zero_iff.1 h0
    exact hs0 e he he0
  rw [hp.pow_dvd_iff_le_factorization hl, Finset.factorization_lcm (f := id) (fun e he => hs0 e he)] at h
  obtain ⟨e, he, hke⟩ := (Finset.le_sup_iff (by simpa using hk)).1 h
  exact ⟨e, he, (hp.pow_dvd_iff_le_factorization (hs0 e he)).2 hke⟩

theorem sol_singleton_card (G : Type*) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :
    (sol G {m}).card = (univ.filter (fun x : G => x ^ m = 1)).card := by
  congr 1
  ext x
  simp [sol]

theorem orderOf_dvd_zmod {n : ℕ} [NeZero n] (y : Multiplicative (ZMod n)) : orderOf y ∣ n := by
  have h := orderOf_dvd_card (x := y)
  simpa [ZMod.card] using h

theorem card_pow_eq_one_zmod_le {n m : ℕ} [NeZero n] (hm : 0 < m) :
    (univ.filter (fun y : Multiplicative (ZMod n) => y ^ m = 1)).card ≤ m := by
  classical
  convert IsCyclic.card_pow_eq_one_le (α := Multiplicative (ZMod n)) hm using 2

/-- The divisors `e` of `n` such that every solution of `x ^ e = 1` lies in `sol G ds`. -/
def goodDivs (G : Type*) [Group G] [Fintype G] [DecidableEq G] (ds : Finset ℕ) : Finset ℕ :=
  (Nat.divisors (Fintype.card G)).filter (fun e => ∀ x : G, x ^ e = 1 → ∃ d ∈ ds, x ^ d = 1)

theorem goodDivs_ne_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ds : Finset ℕ} :
    ∀ e ∈ goodDivs G ds, e ≠ 0 :=
  fun e he => (Nat.pos_of_mem_divisors (mem_filter.1 he).1).ne'

theorem orderOf_mem_goodDivs {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ds : Finset ℕ}
    {x : G} {d : ℕ} (hd : d ∈ ds) (hxd : x ^ d = 1) : orderOf x ∈ goodDivs G ds := by
  simp only [goodDivs, mem_filter, Nat.mem_divisors]
  refine ⟨⟨orderOf_dvd_card, Fintype.card_ne_zero⟩, fun y hy => ⟨d, hd, ?_⟩⟩
  rw [← orderOf_dvd_iff_pow_eq_one] at hy ⊢
  exact hy.trans (orderOf_dvd_of_pow_eq_one hxd)

theorem gcd_mem_goodDivs {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ds : Finset ℕ}
    {d : ℕ} (hd : d ∈ ds) : Nat.gcd d (Fintype.card G) ∈ goodDivs G ds := by
  simp only [goodDivs, mem_filter, Nat.mem_divisors]
  refine ⟨⟨Nat.gcd_dvd_right _ _, Fintype.card_ne_zero⟩, fun x hx => ⟨d, hd, ?_⟩⟩
  rw [← orderOf_dvd_iff_pow_eq_one] at hx ⊢
  exact hx.trans (Nat.gcd_dvd_left _ _)

theorem counting_of_isCP (G : Type) [Group G] [Fintype G] [DecidableEq G] (hcp : IsCP G)
    (ds : Finset ℕ) :
    (sol (Multiplicative (ZMod (Fintype.card G))) ds).card ≤ (sol G ds).card := by
  classical
  haveI : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  rcases ds.eq_empty_or_nonempty with hds | ⟨d0, hd0⟩
  · subst hds
    simp [sol]
  have hD0 := goodDivs_ne_zero (G := G) (ds := ds)
  have hmn : (goodDivs G ds).lcm id ∣ Fintype.card G := Finset.lcm_dvd (fun e he => by
    simp only [goodDivs, mem_filter, Nat.mem_divisors] at he
    exact he.1.1)
  have hm0 : 0 < (goodDivs G ds).lcm id := by
    rcases Nat.eq_zero_or_pos ((goodDivs G ds).lcm id) with h | h
    · obtain ⟨e, he, he0⟩ := Finset.lcm_eq_zero_iff.1 h
      exact absurd he0 (hD0 e he)
    · exact h
  -- (1) `sol G ds = sol G {m}` with `m = lcm (goodDivs G ds)`
  have hsubG : sol G ds ⊆ sol G {(goodDivs G ds).lcm id} := by
    intro x hx
    simp only [sol, mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨d, hd, hxd⟩ := hx
    exact ⟨_, mem_singleton_self _, orderOf_dvd_iff_pow_eq_one.1
      (Finset.dvd_lcm (f := id) (orderOf_mem_goodDivs hd hxd))⟩
  have hsupG : sol G {(goodDivs G ds).lcm id} ⊆ sol G ds := by
    intro x hx
    simp only [sol, mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left] at hx
    simp only [sol, mem_filter, mem_univ, true_and]
    by_cases h1 : x = 1
    · exact ⟨d0, hd0, by simp [h1]⟩
    · obtain ⟨e, he, hoe⟩ :=
        exists_dvd_of_primePow_dvd_lcm hD0 (hcp x h1) (orderOf_dvd_of_pow_eq_one hx)
      simp only [goodDivs, mem_filter] at he
      exact he.2 x (orderOf_dvd_iff_pow_eq_one.1 hoe)
  -- (2) the cyclic side
  have hsubC : sol (Multiplicative (ZMod (Fintype.card G))) ds ⊆
      sol (Multiplicative (ZMod (Fintype.card G))) {(goodDivs G ds).lcm id} := by
    intro y hy
    simp only [sol, mem_filter, mem_univ, true_and] at hy
    simp only [sol, mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left]
    obtain ⟨d, hd, hyd⟩ := hy
    have hyg : orderOf y ∣ Nat.gcd d (Fintype.card G) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hyd) (orderOf_dvd_zmod y)
    exact orderOf_dvd_iff_pow_eq_one.1 (hyg.trans (Finset.dvd_lcm (f := id) (gcd_mem_goodDivs hd)))
  -- (3) the cyclic bound and Frobenius
  have hC : (sol (Multiplicative (ZMod (Fintype.card G))) {(goodDivs G ds).lcm id}).card ≤
      (goodDivs G ds).lcm id := by
    rw [sol_singleton_card]
    exact card_pow_eq_one_zmod_le hm0
  have hF : (goodDivs G ds).lcm id ≤ (sol G {(goodDivs G ds).lcm id}).card := by
    rw [sol_singleton_card]
    have hdvd := frobenius_dvd_card_pow_eq_one (G := G) (n := (goodDivs G ds).lcm id) hmn
    have hpos : 0 < (univ.filter (fun x : G => x ^ ((goodDivs G ds).lcm id) = 1)).card :=
      Finset.card_pos.2 ⟨1, by simp⟩
    exact Nat.le_of_dvd hpos hdvd
  calc (sol (Multiplicative (ZMod (Fintype.card G))) ds).card
      ≤ (sol (Multiplicative (ZMod (Fintype.card G))) {(goodDivs G ds).lcm id}).card :=
        card_le_card hsubC
    _ ≤ (goodDivs G ds).lcm id := hC
    _ ≤ (sol G {(goodDivs G ds).lcm id}).card := hF
    _ = (sol G ds).card := by rw [Finset.Subset.antisymm hsupG hsubG]

/-- **Kourovka 18.1 for groups whose elements all have prime-power order** (e.g. `A₅`, `A₆`,
`PSL(2,7)`, `PSL(2,8)`): there is a bijection onto a cyclic group with `orderOf x ∣ orderOf (f x)`. -/
theorem kourovka_18_1_of_isCP (G : Type) [Group G] [Finite G] (hcp : IsCP G) :
    ∃ (H : Type) (_ : Group H), IsCyclic H ∧
      ∃ f : G → H, Function.Bijective f ∧ ∀ x : G, orderOf x ∣ orderOf (f x) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  refine ⟨Multiplicative (ZMod (Fintype.card G)), inferInstance, inferInstance, ?_⟩
  exact hall_reduction (by simp [ZMod.card]) (counting_of_isCP G hcp)

end K181

#print axioms frobenius_dvd_card_pow_eq_one
#print axioms K181.kourovka_18_1_of_counting
#print axioms K181.kourovka_18_1_of_isCP
