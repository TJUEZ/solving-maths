import FormalConjecturesUtil

/-!
# Existence of the connective constant of `ℤ^d`

Upstream statement: `SelfAvoidingWalk.tendsto_connectiveConstant_integerLattice` in
`FormalConjectures/Wikipedia/SelfAvoidingWalk.lean` (google-deepmind/formal-conjectures, `main`,
Dec 2026). The definitions and the theorem statement are copied verbatim.

Proof (Hammersley–Morton 1954): cutting a walk of length `m + n` after `m` steps, and translation
invariance of the lattice, give `c (m + n) ≤ c m * c n`. If some `c n` is zero, so are all later
terms and the limit is `0` (this is the case `d = 0`); otherwise `log c` is subadditive and
nonnegative, and Fekete's lemma applies.
-/

open Filter

open scoped Topology

namespace SelfAvoidingWalk

/--
The integer lattice graph $\mathbb{Z}^d$, whose vertices are points of $\mathbb{Z}^d$ and
whose edges connect points that differ by $\pm 1$ in exactly one coordinate.
-/
def integerLattice (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj a b := ∃ i : Fin d, (∀ j, j ≠ i → a j = b j) ∧ |a i - b i| = 1
  symm := by
    constructor
    rintro a b ⟨i, hj, hi⟩
    refine ⟨i, fun j hji => (hj j hji).symm, ?_⟩
    rw [abs_sub_comm]; exact hi
  loopless := by
    constructor
    rintro a ⟨i, _, hi⟩
    simp at hi

/--
The number of self-avoiding walks of length $n$ on a simple graph $G$, starting at vertex
$v$.  A self-avoiding walk is a walk whose vertex sequence has no repetition, modelled as a
`SimpleGraph.Walk` whose support list is `Nodup` (i.e. `IsPath`).  The count is taken over
all possible endpoint vertices.
-/
noncomputable def numSAWFrom {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) : ℕ :=
  Set.ncard {p : Σ u, G.Walk v u | p.2.IsPath ∧ p.2.length = n}

/--
The number of self-avoiding walks of length $n$ on the integer lattice $\mathbb{Z}^d$,
starting at the origin.
-/
noncomputable def cN (d n : ℕ) : ℕ :=
  numSAWFrom (integerLattice d) (0 : Fin d → ℤ) n

/--
The *connective constant* $\mu(G) = \lim_{n \to \infty} c_n^{1/n}$ of a graph `G` based at a vertex
`v`, where $c_n$ is the number of self-avoiding walks of length $n$ from `v`.  For every
vertex-transitive graph this limit exists, by the submultiplicativity $c_{m+n} \le c_m c_n$
(Hammersley and Morton, 1954, via Fekete's subadditive lemma), and is independent of the base
vertex `v`; on graphs where the normalised counts do not converge, the value is the junk default
of `limUnder`.
-/
noncomputable def connectiveConstant {V : Type*} (G : SimpleGraph V) (v : V) : ℝ :=
  limUnder atTop (fun n => (numSAWFrom G v n : ℝ) ^ (1 / (n : ℝ)))

namespace Proof

variable {V : Type*} {G : SimpleGraph V}

/-- With finite neighbourhoods there are finitely many walks of a given length. -/
lemma finite_walks (hfin : ∀ v, (G.neighborSet v).Finite) (n : ℕ) :
    ∀ v, {p : Σ u, G.Walk v u | p.2.length = n}.Finite := by
  induction n with
  | zero =>
    intro v
    refine (Set.finite_singleton (⟨v, .nil⟩ : Σ u, G.Walk v u)).subset ?_
    rintro ⟨u, p⟩ hp
    cases p with
    | nil => exact rfl
    | cons h q => simp at hp
  | succ n ih =>
    intro v
    have hU : (⋃ w ∈ G.neighborSet v, ⋃ h : G.Adj v w,
        (fun q : Σ u, G.Walk w u => (⟨q.1, .cons h q.2⟩ : Σ u, G.Walk v u)) ''
          {q | q.2.length = n}).Finite :=
      (hfin v).biUnion fun w _ => Set.finite_iUnion fun h => (ih w).image _
    refine hU.subset ?_
    rintro ⟨u, p⟩ hp
    cases p with
    | nil => simp at hp
    | @cons _ w _ h q =>
      simp only [Set.mem_iUnion]
      exact ⟨w, h, h, ⟨u, q⟩, by simpa using hp, rfl⟩

lemma finite_saws (hfin : ∀ v, (G.neighborSet v).Finite) (v : V) (n : ℕ) :
    {p : Σ u, G.Walk v u | p.2.IsPath ∧ p.2.length = n}.Finite :=
  (finite_walks hfin n v).subset fun _ hp => hp.2

/-- A graph automorphism does not decrease the number of self-avoiding walks. -/
lemma numSAWFrom_le_map (hfin : ∀ v, (G.neighborSet v).Finite) (φ : G →g G)
    (hφ : Function.Injective φ) (v : V) (n : ℕ) :
    numSAWFrom G v n ≤ numSAWFrom G (φ v) n := by
  unfold numSAWFrom
  refine Set.ncard_le_ncard_of_injOn (fun p => ⟨φ p.1, p.2.map φ⟩) ?_ ?_ (finite_saws hfin _ _)
  · rintro ⟨u, p⟩ ⟨hp, hl⟩
    exact ⟨hp.map hφ, by simpa using hl⟩
  · rintro ⟨u, p⟩ - ⟨u', q⟩ - h
    have hu : u = u' := hφ (congrArg Sigma.fst h)
    subst hu
    have h2 : p.map φ = q.map φ := eq_of_heq (Sigma.mk.inj h).2
    exact congrArg _ (SimpleGraph.Walk.map_injective_of_injective hφ v u h2)

/-- Cutting a walk after `m` steps. -/
lemma numSAWFrom_add_le (hfin : ∀ v, (G.neighborSet v).Finite) (v : V)
    (hv : ∀ w k, numSAWFrom G w k ≤ numSAWFrom G v k) (m n : ℕ) :
    numSAWFrom G v (m + n) ≤ numSAWFrom G v m * numSAWFrom G v n := by
  classical
  set A := (finite_saws hfin v m).toFinset with hA
  have hsub : {p : Σ u, G.Walk v u | p.2.IsPath ∧ p.2.length = m + n} ⊆
      ((A.biUnion fun q => (finite_saws hfin q.1 n).toFinset.image
        fun r => (⟨r.1, q.2.append r.2⟩ : Σ u, G.Walk v u) : Finset _) : Set _) := by
    rintro ⟨u, p⟩ ⟨hp, hl⟩
    simp only at hp hl
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_image]
    refine ⟨⟨p.getVert m, p.take m⟩, ?_, ⟨u, p.drop m⟩, ?_, ?_⟩
    · rw [hA, Set.Finite.mem_toFinset]
      exact ⟨hp.take m, by simp [hl]⟩
    · rw [Set.Finite.mem_toFinset]
      exact ⟨hp.drop m, by simp [hl]⟩
    · simp
  have hcardA : A.card = numSAWFrom G v m := by
    rw [numSAWFrom, Set.ncard_eq_toFinset_card _ (finite_saws hfin v m)]
  calc numSAWFrom G v (m + n) ≤ _ := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = _ := Set.ncard_coe_finset _
    _ ≤ ∑ q ∈ A, numSAWFrom G v n := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ => ?_)
      refine Finset.card_image_le.trans (le_trans (le_of_eq ?_) (hv q.1 n))
      rw [numSAWFrom, Set.ncard_eq_toFinset_card _ (finite_saws hfin q.1 n)]
    _ = numSAWFrom G v m * numSAWFrom G v n := by
      rw [Finset.sum_const, smul_eq_mul, hcardA]

/-- Fekete's lemma for submultiplicative sequences of natural numbers. -/
lemma exists_tendsto_of_submultiplicative (c : ℕ → ℕ) (hc : ∀ m n, c (m + n) ≤ c m * c n) :
    ∃ L : ℝ, Tendsto (fun n => (c n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) := by
  by_cases hz : ∃ N, c N = 0
  · obtain ⟨N, hN⟩ := hz
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    have h0 : c n = 0 := by
      have := hc N (n - N)
      rw [hN, zero_mul, show N + (n - N) = n by omega] at this
      omega
    have hn0 : (n : ℝ) ≠ 0 := by
      have : n ≠ 0 := by omega
      exact_mod_cast this
    rw [h0, Nat.cast_zero, Real.zero_rpow (one_div_ne_zero hn0)]
  · push Not at hz
    have hpos : ∀ n, (0 : ℝ) < c n := fun n => by exact_mod_cast Nat.pos_of_ne_zero (hz n)
    have hsub : Subadditive fun n => Real.log (c n) := by
      intro m n
      rw [← Real.log_mul (hpos m).ne' (hpos n).ne']
      exact Real.log_le_log (hpos _) (by exact_mod_cast hc m n)
    have hbdd : BddBelow (Set.range fun n : ℕ => Real.log (c n) / n) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      have h1 : (1 : ℝ) ≤ c n := by exact_mod_cast Nat.pos_of_ne_zero (hz n)
      exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n)
    refine ⟨Real.exp hsub.lim, ?_⟩
    refine ((Real.continuous_exp.tendsto _).comp (hsub.tendsto_lim hbdd)).congr fun n => ?_
    rw [Real.rpow_def_of_pos (hpos n)]
    simp [div_eq_mul_inv]

/-- Translation of the lattice. -/
def shift (d : ℕ) (a : Fin d → ℤ) : integerLattice d →g integerLattice d where
  toFun x := x + a
  map_rel' := by
    rintro x y ⟨i, hj, hi⟩
    exact ⟨i, fun j hji => by simp [hj j hji], by simpa using hi⟩

lemma neighborSet_finite (d : ℕ) (v : Fin d → ℤ) :
    ((integerLattice d).neighborSet v).Finite := by
  refine (Set.finite_Icc (v - 1) (v + 1)).subset ?_
  rintro w ⟨i, hj, hi⟩
  have hi' := abs_le.1 hi.le
  rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
  constructor <;> intro j <;> by_cases h : j = i
  · subst h; simp only [Pi.sub_apply, Pi.one_apply]; omega
  · have := hj j h; simp only [Pi.sub_apply, Pi.one_apply]; omega
  · subst h; simp only [Pi.add_apply, Pi.one_apply]; omega
  · have := hj j h; simp only [Pi.add_apply, Pi.one_apply]; omega

lemma cN_add_le (d m n : ℕ) : cN d (m + n) ≤ cN d m * cN d n := by
  refine numSAWFrom_add_le (neighborSet_finite d) 0 (fun w k => ?_) m n
  have h := numSAWFrom_le_map (neighborSet_finite d) (shift d (-w))
    (add_left_injective (-w)) w k
  rwa [show shift d (-w) w = 0 from add_neg_cancel w] at h

end Proof

theorem tendsto_connectiveConstant_integerLattice (d : ℕ) :
    Tendsto (fun n => (cN d n : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (connectiveConstant (integerLattice d) (0 : Fin d → ℤ))) :=
  tendsto_nhds_limUnder (Proof.exists_tendsto_of_submultiplicative (cN d) (Proof.cN_add_le d))

#print axioms tendsto_connectiveConstant_integerLattice

end SelfAvoidingWalk
