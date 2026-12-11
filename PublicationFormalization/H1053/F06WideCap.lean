module

public import PublicationFormalization.H1053.F06CommonCoefficients
public import PublicationFormalization.H1053.F06GenericRankLower

namespace PublicationFormalization.H1053

variable {n : Nat} {K ι : Type*} [Field K]

/-- An ambient coordinate cutoff that discards no monomial in any of the
finitely many degrees at or below `bound`. This is not the CI cap. -/
@[expose] public noncomputable def f06WideCap (n bound : Nat) : F06Exponent n :=
  Finsupp.equivFunOnFinite.symm (fun _ => bound)

public theorem f06LeWideCap_of_degree (e : F06Exponent n) {bound : Nat}
    (h : e.degree ≤ bound) : e ≤ f06WideCap n bound := by
  intro i
  have hi : e i ≤ f06Weight e := Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
  have he : f06Weight e = e.degree := by
    rw [f06Weight,Finsupp.degree_eq_sum]
  simpa [f06WideCap,he] using hi.trans (he.symm ▸ h)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Relations for the ordinary ambient ideal of the variable generators,
with no fixed monomial CI imposed. -/
@[expose] public noncomputable def f06UncappedDegreeRelations (T : Nat)
    (g : ι → MvPolynomial (Fin n) K) :
    Submodule K (MvPolynomial.homogeneousSubmodule (Fin n) K T) :=
  ((Ideal.span (Set.range g)).restrictScalars K).comap
    (MvPolynomial.homogeneousSubmodule (Fin n) K T).subtype

/-- Reusing the wide-cap matrix is exact, not a projection approximation.
Every monomial of this degree is retained, and the homogeneous component of
an ideal representative lifts a retained vector back into the ordinary ideal. -/
public noncomputable def f06UncappedDegreeEquiv (bound T : Nat) (hT : T ≤ bound)
    (g : ι → MvPolynomial (Fin n) K) (d : ι → Nat) (hg : ∀ j, (g j).IsHomogeneous (d j)) :
    ((MvPolynomial.homogeneousSubmodule (Fin n) K T : Submodule K _) ⧸
      f06UncappedDegreeRelations T g) ≃ₗ[K]
      ((F06LayerIndex (f06WideCap n bound) T → K) ⧸ f06LayerRelations (f06WideCap n bound) T g d) := by
  classical
  let cap := f06WideCap n bound
  let J := Ideal.span (Set.range g)
  let H := MvPolynomial.homogeneousSubmodule (Fin n) K T
  let Q := f06LayerRelations cap T g d
  let f := Q.mkQ.comp ((f06LayerProjection cap T).comp H.subtype)
  have hsurj : Function.Surjective f :=
    Q.mkQ_surjective.comp (f06LayerProjection_surjectiveOnLayer cap T)
  have hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    exact ⟨d i,hg i⟩
  have hker : f06UncappedDegreeRelations T g = f.ker := by
    ext p
    change p.val ∈ J ↔ Q.mkQ (f06LayerProjection cap T p.val) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    change _ ↔ f06LayerProjection cap T p.val ∈ f06LayerRelations cap T g d
    rw [← f06MapIdeal_eq_layerRelations cap T g d hg]
    constructor
    · intro hp
      exact ⟨p.val,hp,rfl⟩
    · rintro ⟨q,hq,hproj⟩
      have hmem := MvPolynomial.homogeneousComponent_mem_of_mem hJ hq T
      have hcmp : MvPolynomial.homogeneousComponent T q = p.val := by
        ext e
        rw [MvPolynomial.coeff_homogeneousComponent]
        by_cases he : e.degree = T
        · rw [ite_eq_left he]
          have hw : f06Weight e = T := by rw [f06Weight,← Finsupp.degree_eq_sum,he]
          let i : F06LayerIndex cap T := ⟨e,(f06MemSupport cap e T).mpr
            ⟨f06LeWideCap_of_degree e (he ▸ hT),hw⟩⟩
          simpa only [f06LayerProjection_apply] using congrFun hproj i
        · rw [ite_eq_right he,MvPolynomial.IsHomogeneous.coeff_eq_zero p.property he]
      exact hcmp ▸ hmem
  exact (Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hsurj)

/-- Matrix rank computes the exact degree dimension of the ordinary ideal
quotient for an arbitrary specialized homogeneous family. -/
public theorem f06UncappedDimension_eq_matrixRank [Fintype ι]
    (bound T : Nat) (hT : T ≤ bound)
    (g : ι → MvPolynomial (Fin n) K) (d : ι → Nat) (hg : ∀ j, (g j).IsHomogeneous (d j)) :
    let cap := f06WideCap n bound
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K T ⧸ f06UncappedDegreeRelations T g) =
      Fintype.card (F06LayerIndex cap T) -
      ((f06SharedCoefficientMatrix cap d T).map (MvPolynomial.eval (f06PointOfFamily cap d g))).rank := by
  classical
  dsimp only
  rw [(f06UncappedDegreeEquiv bound T hT g d hg).finrank_eq,Submodule.finrank_quotient,
    ← f06EvaluatedMatrixRank_eq_relations _ d T g hg,Module.finrank_fintype_fun_eq_card]

/-- Exact specialization statement with the original shared coefficients. -/
public theorem f06UncappedDimension_of_point [Fintype ι]
    (bound T : Nat) (hT : T ≤ bound) (d : ι → Nat)
    (x : F06CoefficientIndex (f06WideCap n bound) d → K) :
    let cap := f06WideCap n bound
    let g := f06FamilyFromCoefficients cap d x
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K T ⧸ f06UncappedDegreeRelations T g) =
      Fintype.card (F06LayerIndex cap T) - ((f06SharedCoefficientMatrix cap d T).map (MvPolynomial.eval x)).rank := by
  let cap := f06WideCap n bound
  let g := f06FamilyFromCoefficients cap d x
  have hr := f06UncappedDimension_eq_matrixRank bound T hT g d (f06FamilyFromCoefficients_homogeneous cap d x)
  have he : ((f06SharedCoefficientMatrix cap d T).map (MvPolynomial.eval (f06PointOfFamily cap d g))) =
      (f06SharedCoefficientMatrix cap d T).map (MvPolynomial.eval x) := by
    ext e j
    exact (f06SharedCoefficientMatrix_eval_witness cap d T g e j).trans
      (f06SharedCoefficientMatrix_eval cap d T x e j).symm
  dsimp only at hr
  rw [he] at hr
  exact hr

/-- Vary all generators, including the initial CI forms, in one shared
coefficient space. The degree dimensions cannot exceed those at the
specified point on a single open set containing it. The matching lower
bound, and identification of CI regularity, are separate statements. -/
public theorem f06AmbientDimensionUpper_open [Fintype ι] (bound : Nat) (d : ι → Nat)
    (x : F06CoefficientIndex (f06WideCap n bound) d → K) :
    let cap := f06WideCap n bound
    ∃ p : MvPolynomial (F06CoefficientIndex cap d) K, MvPolynomial.eval x p ≠ 0 ∧
      ∀ y, MvPolynomial.eval y p ≠ 0 → ∀ T ≤ bound,
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K T ⧸
          f06UncappedDegreeRelations T (f06FamilyFromCoefficients cap d y)) ≤
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K T ⧸
          f06UncappedDegreeRelations T (f06FamilyFromCoefficients cap d x)) := by
  classical
  let cap := f06WideCap n bound
  obtain ⟨p,hp,h⟩ := commonQuotientDimensionUpper (Finset.range (bound+1))
    (fun T => f06SharedCoefficientMatrix cap d T) x
  refine ⟨p,hp,fun y hy T hT => ?_⟩
  rw [f06UncappedDimension_of_point bound T hT d y,f06UncappedDimension_of_point bound T hT d x]
  exact h y hy T (Finset.mem_range.mpr (Nat.lt_succ_of_le hT))

end PublicationFormalization.H1053
