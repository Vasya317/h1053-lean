module

public import PublicationFormalization.H1053.F06MonomialMatrices
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Nat.Find
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

open scoped BigOperators

variable {n : Nat} {K : Type*} [Field K]

public abbrev F06LayerIndex (cap : F06Exponent n) (T : Nat) :=
  {e : F06Exponent n // e ∈ f06Support cap T}

/-- Extract exactly the allowed coefficients in one total degree. -/
public noncomputable def f06LayerProjection (cap : F06Exponent n) (T : Nat) :
    MvPolynomial (Fin n) K →ₗ[K] (F06LayerIndex cap T → K) :=
  LinearMap.pi (fun e => MvPolynomial.lcoeff K e.val)

public theorem f06LayerProjection_apply (cap : F06Exponent n) (T : Nat)
    (p : MvPolynomial (Fin n) K) (e : F06LayerIndex cap T) :
    f06LayerProjection cap T p e = p.coeff e.val := by
  simp [f06LayerProjection, MvPolynomial.lcoeff]

private theorem weight_eq_degree (e : F06Exponent n) : f06Weight e = e.degree := by
  classical
  unfold f06Weight
  exact (Finsupp.degree_eq_sum e).symm

private theorem weight_add (a b : F06Exponent n) :
    f06Weight (a + b) = f06Weight a + f06Weight b := by
  simp_rw [weight_eq_degree, map_add]

public noncomputable def f06MultiplierSlice (cap : F06Exponent n) (d : Nat)
    (p : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  ∑ a ∈ f06Support cap d, MvPolynomial.monomial a (p.coeff a)

private theorem multiplierSlice_coeff (cap a : F06Exponent n) (d : Nat)
    (p : MvPolynomial (Fin n) K) :
    (f06MultiplierSlice cap d p).coeff a = if a ∈ f06Support cap d then p.coeff a else 0 := by
  classical
  rw [f06MultiplierSlice, MvPolynomial.coeff_sum]
  by_cases ha : a ∈ f06Support cap d
  · rw [ite_eq_left ha, Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [MvPolynomial.coeff_monomial, hba]
    · exact fun h => (h ha).elim
  · rw [ite_eq_right ha]
    exact Finset.sum_eq_zero (fun b hb => by
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      simp [MvPolynomial.coeff_monomial, hba])

/-- If a homogeneous form has degree `d`, only monomial multipliers of
degree `T-d` surviving the cap can affect the retained coefficients of degree
`T`. This is an exact coefficient equality, including the case `d > T`. -/
public theorem f06LayerProjection_mul_slice (cap : F06Exponent n) (T d : Nat)
    (p g : MvPolynomial (Fin n) K) (hg : g.IsHomogeneous d) :
    f06LayerProjection cap T (p * g) =
      f06LayerProjection cap T (f06MultiplierSlice cap (T - d) p * g) := by
  classical
  funext e
  obtain ⟨he, heT⟩ := (f06MemSupport cap e.val T).mp e.property
  simp only [f06LayerProjection_apply, MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨a, b⟩ := x
  have hab : a + b = e.val := Finset.mem_antidiagonal.mp hx
  by_cases hz : g.coeff b = 0
  · simp [hz]
  · have hb : f06Weight b = d := by
      rw [weight_eq_degree, Finsupp.degree_eq_weight_one]
      exact hg hz
    have haT : f06Weight a = T - d := by
      rw [← hab, weight_add, hb] at heT
      omega
    have ha : a ≤ cap := by
      intro i
      have hi := congrArg (fun c : F06Exponent n => c i) hab
      change a i + b i = e.val i at hi
      have hcap := he i
      omega
    rw [multiplierSlice_coeff, ite_eq_left ((f06MemSupport cap a (T - d)).mpr ⟨ha, haT⟩)]

/-- The candidate relation space, spanned by the permitted monomial
multiple of each generator, after retaining only the allowed coefficients. -/
@[expose] public noncomputable def f06LayerRelations {ι : Type*} (cap : F06Exponent n) (T : Nat)
    (g : ι → MvPolynomial (Fin n) K) (degree : ι → Nat) :
    Submodule K (F06LayerIndex cap T → K) :=
  Submodule.span K {v | ∃ j a, a ∈ f06Support cap (T - degree j) ∧
    v = f06LayerProjection cap T (MvPolynomial.monomial a 1 * g j)}

/-- A monomial multiple of a generator with degree greater than the target
layer has no retained coefficient, even when natural subtraction gives 0. -/
public theorem f06ProjectedNewGeneratorZero (cap : F06Exponent n) {T d : Nat}
    (hd : T < d) (a : F06Exponent n) (g : MvPolynomial (Fin n) K) (hg : g.IsHomogeneous d) :
    f06LayerProjection cap T (MvPolynomial.monomial a 1 * g) = 0 := by
  have hm : (MvPolynomial.monomial a (1 : K) * g).IsHomogeneous (f06Weight a + d) :=
    (MvPolynomial.isHomogeneous_monomial 1 (weight_eq_degree a).symm).mul hg
  funext e
  rw [f06LayerProjection_apply]
  apply hm.coeff_eq_zero
  have he := (f06MemSupport cap e.val T).mp e.property
  rw [← weight_eq_degree, he.2]
  omega

/-- If no generator is yet active, the relation space is zero, including
when the truncated source-degree expression is zero. -/
public theorem f06LayerRelations_inactive {ι : Type*} (cap : F06Exponent n) (T : Nat)
    (g : ι → MvPolynomial (Fin n) K) (degree : ι → Nat)
    (hg : ∀ i, (g i).IsHomogeneous (degree i)) (hd : ∀ i, T < degree i) :
    f06LayerRelations cap T g degree = ⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  rintro v ⟨i, a, _, rfl⟩
  rw [f06ProjectedNewGeneratorZero cap (hd i) a (g i) (hg i)]
  exact Submodule.zero_mem _

/-- If no generator degree is below T, the only nonzero columns can be
the generators of degree exactly T. The multiplier there is a scalar. -/
public theorem f06LayerRelations_directOnly {ι : Type*} (cap : F06Exponent n) (T : Nat)
    (g : ι → MvPolynomial (Fin n) K) (degree : ι → Nat)
    (hg : ∀ i, (g i).IsHomogeneous (degree i)) (hd : ∀ i, T ≤ degree i) :
    f06LayerRelations cap T g degree = Submodule.span K
      (Set.range (fun i : {i // degree i = T} => f06LayerProjection cap T (g i.val))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨i, a, ha, rfl⟩
    rcases lt_or_eq_of_le (hd i) with hlt | heq
    · rw [f06ProjectedNewGeneratorZero cap hlt a (g i) (hg i)]
      exact Submodule.zero_mem _
    · have hw := ((f06MemSupport cap a (T - degree i)).mp ha).2
      rw [← heq, Nat.sub_self, weight_eq_degree] at hw
      have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).mp hw
      rw [ha0, ← MvPolynomial.one_def, one_mul]
      exact Submodule.subset_span ⟨⟨i, heq.symm⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨i, 0, ?_, by simp⟩
    rw [f06MemSupport, hi, Nat.sub_self]
    exact ⟨by intro k; exact Nat.zero_le _, by simp [f06Weight]⟩

private theorem projectedMultiple_mem_relations {ι : Type*} (cap : F06Exponent n) (T : Nat)
    (g : ι → MvPolynomial (Fin n) K) (degree : ι → Nat)
    (j : ι) (hg : (g j).IsHomogeneous (degree j)) (p : MvPolynomial (Fin n) K) :
    f06LayerProjection cap T (p * g j) ∈ f06LayerRelations cap T g degree := by
  classical
  rw [f06LayerProjection_mul_slice cap T (degree j) p (g j) hg, f06MultiplierSlice,
    Finset.sum_mul, map_sum]
  apply Submodule.sum_mem
  intro a ha
  have hs : p.coeff a • (MvPolynomial.monomial a (1 : K) * g j) =
      MvPolynomial.monomial a (p.coeff a) * g j := by
    rw [← Algebra.smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [← hs, map_smul]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨j, a, ha, rfl⟩

/-- After coordinate projection, the entire generated ideal is exactly
the finite relation space. The forward direction permits arbitrary
polynomial multipliers and then proves that the retained monomials suffice. -/
public theorem f06MapIdeal_eq_layerRelations {ι : Type*} (cap : F06Exponent n) (T : Nat)
    (g : ι → MvPolynomial (Fin n) K) (degree : ι → Nat)
    (hg : ∀ j, (g j).IsHomogeneous (degree j)) :
    ((Ideal.span (Set.range g)).restrictScalars K).map (f06LayerProjection cap T) =
      f06LayerRelations cap T g degree := by
  apply le_antisymm
  · rintro v ⟨p, hp, rfl⟩
    have close (p : MvPolynomial (Fin n) K) (hp : p ∈ Ideal.span (Set.range g)) :
        ∀ q : MvPolynomial (Fin n) K,
          f06LayerProjection cap T (q * p) ∈ f06LayerRelations cap T g degree := by
      induction hp using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨j, rfl⟩ := hp
        exact projectedMultiple_mem_relations cap T g degree j (hg j)
      | zero => simp
      | add p r hp hr ihp ihr =>
        intro q
        rw [mul_add, map_add]
        exact Submodule.add_mem _ (ihp q) (ihr q)
      | smul a p hp ih =>
        intro q
        change f06LayerProjection cap T (q * (a * p)) ∈ _
        rw [← mul_assoc]
        exact ih (q * a)
    simpa using close p hp 1
  · apply Submodule.span_le.mpr
    rintro v ⟨j, a, _, rfl⟩
    exact ⟨_, Ideal.mul_mem_left _ _ (Ideal.mem_span_range_self), rfl⟩

/-- The baseline power ideal disappears under degree coordinates. -/
public theorem f06MapPowerIdeal_eq_bot (cap : F06Exponent n) (T : Nat) :
    ((f06CapIdeal cap : Ideal (MvPolynomial (Fin n) K)).restrictScalars K).map
      (f06LayerProjection cap T) = ⊥ := by
  apply le_antisymm _ bot_le
  rintro v ⟨p, hp, rfl⟩
  change f06LayerProjection cap T p = 0
  funext e
  rw [f06LayerProjection_apply]
  exact f06CoeffZeroOfCapIdeal cap e.val p hp ((f06MemSupport cap e.val T).mp e.property).1

public noncomputable def f06LayerQuotientIdeal {ι : Type*} (cap : F06Exponent n)
    (g : ι → MvPolynomial (Fin n) K) : Ideal (MvPolynomial (Fin n) K) :=
  f06CapIdeal cap ⊔ Ideal.span (Set.range g)

public theorem f06MapLayerQuotientIdeal {ι : Type*} (cap : F06Exponent n) (T : Nat)
    (g : ι → MvPolynomial (Fin n) K) (degree : ι → Nat)
    (hg : ∀ j, (g j).IsHomogeneous (degree j)) :
    ((f06LayerQuotientIdeal cap g).restrictScalars K).map (f06LayerProjection cap T) =
      f06LayerRelations cap T g degree := by
  change (((f06CapIdeal cap : Ideal (MvPolynomial (Fin n) K)) ⊔
    Ideal.span (Set.range g)).restrictScalars K).map _ = _
  rw [Submodule.restrictScalars_sup, Submodule.map_sup, f06MapPowerIdeal_eq_bot,
    bot_sup_eq, f06MapIdeal_eq_layerRelations cap T g degree hg]

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem quotientIdeal_homogeneous {ι : Type*} (cap : F06Exponent n)
    (g : ι → MvPolynomial (Fin n) K) (degree : ι → Nat)
    (hg : ∀ j, (g j).IsHomogeneous (degree j)) :
    (f06LayerQuotientIdeal cap g).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K) := by
  apply Ideal.IsHomogeneous.sup
  · rw [f06CapIdeal_eq]
    apply Ideal.homogeneous_span
    rintro _ ⟨e, _, rfl⟩
    exact ⟨e.degree, MvPolynomial.isHomogeneous_monomial 1 rfl⟩
  · apply Ideal.homogeneous_span
    rintro _ ⟨j, rfl⟩
    exact ⟨degree j, hg j⟩

private theorem projection_homogeneousComponent (cap : F06Exponent n) (T : Nat)
    (p : MvPolynomial (Fin n) K) :
    f06LayerProjection cap T (MvPolynomial.homogeneousComponent T p) =
      f06LayerProjection cap T p := by
  funext i
  have h := ((f06MemSupport cap i.val T).mp i.property).2
  rw [weight_eq_degree] at h
  simp [f06LayerProjection_apply, MvPolynomial.coeff_homogeneousComponent, h]

public theorem f06LayerProjection_surjectiveOnLayer (cap : F06Exponent n) (T : Nat) :
    Function.Surjective ((f06LayerProjection (K := K) cap T).comp
      (MvPolynomial.homogeneousSubmodule (Fin n) K T).subtype) := by
  classical
  intro v
  let x : MvPolynomial (Fin n) K := ∑ i : F06LayerIndex cap T, MvPolynomial.monomial i.val (v i)
  have hx : x ∈ MvPolynomial.homogeneousSubmodule (Fin n) K T := by
    apply Submodule.sum_mem
    intro i _
    apply MvPolynomial.isHomogeneous_monomial
    exact (weight_eq_degree i.val).symm.trans ((f06MemSupport cap i.val T).mp i.property).2
  refine ⟨⟨x, hx⟩, ?_⟩
  funext i
  change f06LayerProjection cap T x i = v i
  rw [f06LayerProjection_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [MvPolynomial.coeff_monomial, show j.val ≠ i.val from fun h => hji (Subtype.ext h)]
  · simp

/-- The component of degree `T` of the combined quotient, expressed by
homogeneous polynomials modulo their intersection with the actual ideal. -/
public noncomputable def f06IdealDegreeRelations {ι : Type*} (cap : F06Exponent n) (T : Nat)
    (g : ι → MvPolynomial (Fin n) K) :
    Submodule K (MvPolynomial.homogeneousSubmodule (Fin n) K T) :=
  ((f06LayerQuotientIdeal cap g).restrictScalars K).comap
    (MvPolynomial.homogeneousSubmodule (Fin n) K T).subtype

/-- The degree component of the actual combined quotient is linearly
equivalent to the allowed coordinates modulo exactly the monomial columns. -/
public noncomputable def f06IdealDegreeEquiv {ι : Type*} (cap : F06Exponent n) (T : Nat)
    (g : ι → MvPolynomial (Fin n) K) (degree : ι → Nat)
    (hg : ∀ j, (g j).IsHomogeneous (degree j)) :
    ((MvPolynomial.homogeneousSubmodule (Fin n) K T : Submodule K _) ⧸
      f06IdealDegreeRelations cap T g) ≃ₗ[K]
      ((F06LayerIndex cap T → K) ⧸ f06LayerRelations cap T g degree) := by
  classical
  let H := MvPolynomial.homogeneousSubmodule (Fin n) K T
  let Q := f06LayerRelations cap T g degree
  let f := Q.mkQ.comp ((f06LayerProjection cap T).comp H.subtype)
  have hsurj : Function.Surjective f :=
    Q.mkQ_surjective.comp (f06LayerProjection_surjectiveOnLayer cap T)
  have hker : f06IdealDegreeRelations cap T g = f.ker := by
    ext p
    change (p : MvPolynomial (Fin n) K) ∈ f06LayerQuotientIdeal cap g ↔ f p = 0
    change _ ↔ Q.mkQ (f06LayerProjection cap T p.val) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change _ ↔ f06LayerProjection cap T p.val ∈ f06LayerRelations cap T g degree
    rw [← f06MapLayerQuotientIdeal cap T g degree hg]
    constructor
    · intro hp
      exact ⟨p.val, hp, rfl⟩
    · rintro ⟨q, hq, heq⟩
      have hqT := MvPolynomial.homogeneousComponent_mem_of_mem
        (quotientIdeal_homogeneous cap g degree hg) hq T
      have hzero : MvPolynomial.homogeneousComponent T q - p.val ∈ f06CapIdeal cap := by
        apply (f06MemCapIdealIff cap _).mpr
        intro e he
        by_cases hdeg : f06Weight e = T
        · let i : F06LayerIndex cap T := ⟨e, (f06MemSupport cap e T).mpr ⟨he, hdeg⟩⟩
          have hh := congrFun ((projection_homogeneousComponent cap T q).trans heq) i
          simp only [f06LayerProjection_apply, i] at hh
          rw [MvPolynomial.coeff_sub, hh, sub_self]
        · have hn : e.degree ≠ T := fun h => hdeg ((weight_eq_degree e).trans h)
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_homogeneousComponent, ite_eq_right hn,
            MvPolynomial.IsHomogeneous.coeff_eq_zero p.property hn, sub_zero]
      have hin : MvPolynomial.homogeneousComponent T q - p.val ∈ f06LayerQuotientIdeal cap g :=
        (show f06CapIdeal cap ≤ f06LayerQuotientIdeal cap g from le_sup_left) hzero
      have hdiff := (f06LayerQuotientIdeal cap g).sub_mem hqT hin
      simpa using hdiff
  exact (Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hsurj)

/-- Section 736: once a homogeneous layer lies in the ideal, all higher
layers lie in it as well. Polynomial degree one generates the grading. -/
private theorem homogeneousLeIdealAbove {σ : Type*} (I : Ideal (MvPolynomial σ K))
    {T U : Nat} (hTU : T ≤ U)
    (hT : MvPolynomial.homogeneousSubmodule σ K T ≤ I.restrictScalars K) :
    MvPolynomial.homogeneousSubmodule σ K U ≤ I.restrictScalars K := by
  let V := MvPolynomial.homogeneousSubmodule σ K 1
  rw [← MvPolynomial.homogeneousSubmodule_one_pow] at hT ⊢
  change V ^ T ≤ _ at hT
  change V ^ U ≤ _
  have hs : U = (U - T) + T := (Nat.sub_add_cancel hTU).symm
  rw [hs, pow_add]
  exact Submodule.mul_le.mpr (fun p hp q hq => I.mul_mem_left p (hT hq))

/-- The first zero of an actual polynomial quotient propagates to all
higher degrees. This does not require a monomial presentation of the ideal. -/
public theorem f06PolynomialQuotientZeroAbove
    (I : Ideal (MvPolynomial (Fin n) K)) {T U : Nat} (hTU : T ≤ U)
    (hzero : Module.finrank K
      (MvPolynomial.homogeneousSubmodule (Fin n) K T ⧸
        (I.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule (Fin n) K T).subtype) = 0) :
    Module.finrank K
      (MvPolynomial.homogeneousSubmodule (Fin n) K U ⧸
        (I.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule (Fin n) K U).subtype) = 0 := by
  let _ : Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin n) K T) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg _ _ T)
  let _ : Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin n) K U) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg _ _ U)
  let R (t : Nat) := (I.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule (Fin n) K t).subtype
  have hsub := Module.finrank_zero_iff.mp hzero
  have hT : MvPolynomial.homogeneousSubmodule (Fin n) K T ≤ I.restrictScalars K := by
    intro p hp
    have hmk : (R T).mkQ ⟨p, hp⟩ = 0 := hsub.elim _ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
    exact hmk
  have hU := homogeneousLeIdealAbove I hTU hT
  apply Module.finrank_zero_iff.mpr
  refine ⟨fun x y => ?_⟩
  have allzero : ∀ q : (MvPolynomial.homogeneousSubmodule (Fin n) K U ⧸
      R U), q = 0 := by
    rintro ⟨p⟩
    change Submodule.Quotient.mk p = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact hU p.property
  exact (allzero x).trans (allzero y).symm

/-- Exact cutoff for the quotient by the power relations and added forms. -/
public theorem f06HilbertZeroAbove {ι : Type*} (cap : F06Exponent n)
    (g : ι → MvPolynomial (Fin n) K) {T U : Nat} (hTU : T ≤ U)
    (hzero : Module.finrank K
      (MvPolynomial.homogeneousSubmodule (Fin n) K T ⧸ f06IdealDegreeRelations cap T g) = 0) :
    Module.finrank K
      (MvPolynomial.homogeneousSubmodule (Fin n) K U ⧸ f06IdealDegreeRelations cap U g) = 0 :=
  f06PolynomialQuotientZeroAbove (f06LayerQuotientIdeal cap g) hTU hzero

/-- The cap ideal already kills every component above its socle degree,
regardless of the additional homogeneous generators. -/
public theorem f06HilbertZeroPastSocle {ι : Type*} (cap : F06Exponent n)
    (g : ι → MvPolynomial (Fin n) K) (degree : ι → Nat)
    (hg : ∀ i, (g i).IsHomogeneous (degree i)) {T : Nat} (hT : f06Weight cap < T) :
    Module.finrank K
      (MvPolynomial.homogeneousSubmodule (Fin n) K T ⧸ f06IdealDegreeRelations cap T g) = 0 := by
  rw [(f06IdealDegreeEquiv cap T g degree hg).finrank_eq]
  let _ : IsEmpty (F06LayerIndex cap T) := ⟨fun e => by
    obtain ⟨hle, hw⟩ := (f06MemSupport cap e.val T).mp e.property
    have hle' : f06Weight e.val ≤ f06Weight cap :=
      Finset.sum_le_sum fun i _ => hle i
    omega⟩
  exact Module.finrank_zero_of_subsingleton

/-- Section 736: coefficientwise positive truncation of the signed sequence
`H - D`. It suffices to prove the expected Hilbert values up to and including
the first nonpositive expected coefficient. After that point the signed
sequence can rise again, but the actual quotient still vanishes. -/
public theorem f06HilbertPositiveTruncation {ι : Type*} (cap : F06Exponent n)
    (g : ι → MvPolynomial (Fin n) K) (H D : Nat → Nat) (T : Nat)
    (hlayers : ∀ j ≤ T, (∀ i < j, D i < H i) →
      Module.finrank K
        (MvPolynomial.homogeneousSubmodule (Fin n) K j ⧸ f06IdealDegreeRelations cap j g) =
      H j - D j) :
    Module.finrank K
      (MvPolynomial.homogeneousSubmodule (Fin n) K T ⧸ f06IdealDegreeRelations cap T g) =
      if ∀ i : Fin (T + 1), D i < H i then H T - D T else 0 := by
  by_cases h : ∀ i : Fin (T + 1), D i < H i
  · rw [ite_eq_left h]
    exact hlayers T le_rfl (fun i hi => h ⟨i, by omega⟩)
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin (T + 1), H i ≤ D i := by
      simpa only [not_forall, not_lt] using h
    obtain ⟨i, hi⟩ := hex
    have hbad : ∃ j, H j ≤ D j := ⟨i, hi⟩
    have hfind : Nat.find hbad ≤ (i : Nat) := Nat.find_min' hbad hi
    have hbound : Nat.find hbad ≤ T := hfind.trans (Nat.le_of_lt_succ i.isLt)
    apply f06HilbertZeroAbove cap g hbound
    rw [hlayers _ hbound (fun j hj => Nat.lt_of_not_ge (Nat.find_min hbad hj))]
    exact Nat.sub_eq_zero_of_le (Nat.find_spec hbad)

end PublicationFormalization.H1053
