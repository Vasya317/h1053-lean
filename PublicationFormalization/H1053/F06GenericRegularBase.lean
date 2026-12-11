module

public import PublicationFormalization.H1053.F06GenericBaseGradedRegular
public import Mathlib.RingTheory.Regular.RegularSequence

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Graded injectivity implies absence of zero divisors on the entire
ordinary quotient, by taking each homogeneous component of a product. -/
public theorem f06IsSMulRegular_of_graded (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K))
    (g : MvPolynomial (Fin n) K) (d : Nat) (hg : g.IsHomogeneous d)
    (h : ∀ T (hd : d ≤ T), Function.Injective (f06QuotientLayerMul I hd g hg)) :
    IsSMulRegular (MvPolynomial (Fin n) K ⧸
      (I : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))) g := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro x hx
  obtain ⟨p,rfl⟩ := (I : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)).mkQ_surjective x
  rw [Submodule.mkQ_apply,← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero,
    smul_eq_mul,mul_comm] at hx
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  apply (MvPolynomial.mem_iff_homogeneousComponent_mem hI _).mpr
  intro t
  let T := t+d
  have ht : d ≤ T := by dsimp only [T]; omega
  let H := MvPolynomial.homogeneousSubmodule (Fin n) K (T-d)
  let q : H := ⟨MvPolynomial.homogeneousComponent (T-d) p,MvPolynomial.homogeneousComponent_mem _ _⟩
  have hp : q.val*g ∈ I := by
    have hz := MvPolynomial.homogeneousComponent_mem_of_mem hI hx T
    have he : MvPolynomial.homogeneousComponent T (p*g) = q.val*g :=
      MvPolynomial.weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
        (w := (1 : Fin n → Nat)) hg ht
    rw [he] at hz
    exact hz
  let M := f06QuotientLayerMul I ht g hg
  have hz : M ((F06IdealLayer I (T-d)).mkQ q) = 0 := by
    change ((F06IdealLayer I _).mapQ (F06IdealLayer I T) (f06LayerMul ht g hg) _)
      (Submodule.Quotient.mk q) = 0
    rw [Submodule.mapQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hp
  have hq : (F06IdealLayer I (T-d)).mkQ q = 0 := (h T ht) (hz.trans (map_zero M).symm)
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hq
  change MvPolynomial.homogeneousComponent (T-d) p ∈ I at hq
  simpa only [T,Nat.add_sub_cancel] using hq

private theorem prefix_ofList (G : Fin n → MvPolynomial (Fin n) K) (k : Nat) :
    f06FamilyPrefixIdeal G k = Ideal.ofList ((List.ofFn G).take k) := by
  rw [f06FamilyPrefixIdeal]
  change Ideal.span (Set.range (fun i : f06PrefixSublist n k => G i.val)) =
    Ideal.span {p | p ∈ (List.ofFn G).take k}
  congr 1
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    have hik : i.val.val < k := (Finset.mem_filter.mp i.property).2
    apply List.mem_iff_getElem.mpr
    have hi : i.val.val < ((List.ofFn G).take k).length := by
      rw [List.length_take,List.length_ofFn]
      exact lt_min hik i.val.isLt
    exact ⟨i.val.val,hi,by rw [List.getElem_take,List.getElem_ofFn]⟩
  · intro hp
    obtain ⟨i,hi,hp⟩ := List.mem_iff_getElem.mp hp
    have himin : i < min k n := by simpa only [List.length_take,List.length_ofFn] using hi
    have hik : i < k := himin.trans_le (min_le_left _ _)
    have hin : i < n := himin.trans_le (min_le_right _ _)
    let j : Fin n := ⟨i,hin⟩
    have hm : j ∈ f06PrefixSublist n k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hik⟩
    refine ⟨⟨j,hm⟩,?_⟩
    rw [List.getElem_take,List.getElem_ofFn] at hp
    exact hp

private theorem self_smul_top (I : Ideal (MvPolynomial (Fin n) K)) :
    I • (⊤ : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) = I := by
  change (I • (⊤ : Ideal (MvPolynomial (Fin n) K))) = I
  rw [Ideal.smul_eq_mul,Ideal.mul_top]

/-- The actual ordered list of initial forms is a Mathlib regular
sequence on the coefficient open: non-zero-divisors on the ungraded
quotients and a proper final ideal. -/
public theorem f06GenericBaseRegular (cs : List Nat) :
    let d (i : Fin cs.length) := cs[i.val]+1
    let cap := f06WideCap cs.length (cs.sum+1)
    let x := f06PowerPoint (K := K) (cs.sum+1) d
    ∃ p : MvPolynomial (F06CoefficientIndex cap d) K, MvPolynomial.eval x p ≠ 0 ∧
      ∀ y, MvPolynomial.eval y p ≠ 0 →
        let G := f06FamilyFromCoefficients cap d y
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin cs.length) K) (List.ofFn G) ∧
        (∀ T, Module.finrank K (F06IdealLayerQuotient (Ideal.span (Set.range G)) T) = f06PowerCount cs T) := by
  let n := cs.length
  let d (i : Fin n) := cs[i.val]+1
  let cap := f06WideCap n (cs.sum+1)
  obtain ⟨p,hp,h⟩ := f06GenericBaseGradedRegular (K := K) cs
  refine ⟨p,hp,fun y hy => ?_⟩
  obtain ⟨hrank, hinj⟩ := h y hy
  let G := f06FamilyFromCoefficients cap d y
  let R := MvPolynomial (Fin n) K
  have hg (i : Fin n) : (G i).IsHomogeneous (d i) :=
    f06FamilyFromCoefficients_homogeneous cap d y i
  refine ⟨⟨?_,?_⟩,hrank⟩
  · rw [RingTheory.Sequence.isWeaklyRegular_iff_Fin]
    intro j
    let i : Fin n := ⟨j.val,by simpa only [List.length_ofFn] using j.isLt⟩
    have hi : (List.ofFn G)[j.val] = G i := by rw [List.getElem_ofFn]
    change IsSMulRegular
      (R ⧸ (Ideal.ofList ((List.ofFn G).take j.val) • ⊤ : Submodule R R)) ((List.ofFn G)[j])
    simp only [Fin.getElem_fin]
    rw [hi,self_smul_top,← prefix_ofList]
    apply f06IsSMulRegular_of_graded (f06FamilyPrefixIdeal G i.val) _ (G i) (d i) (hg i) (hinj i)
    change (Ideal.span (Set.range fun j : f06PrefixSublist n i.val => G j.val)).IsHomogeneous _
    apply Ideal.homogeneous_span
    rintro _ ⟨j,rfl⟩
    exact ⟨d j.val,hg j.val⟩
  · rw [self_smul_top]
    intro htop
    let ev : R →+* K := MvPolynomial.constantCoeff
    have hker : Ideal.ofList (List.ofFn G) ≤ RingHom.ker ev := by
      apply Ideal.span_le.mpr
      intro z hz
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
      let i : Fin n := ⟨j,by simpa only [List.length_ofFn] using hj⟩
      rw [List.getElem_ofFn]
      change (G i).constantCoeff = 0
      rw [MvPolynomial.constantCoeff_eq]
      exact (hg i).coeff_eq_zero (by simp [d])
    have h₁ : (1 : R) ∈ Ideal.ofList (List.ofFn G) := by
      rw [← htop]
      exact Submodule.mem_top
    have hz : ev 1 = 0 := hker h₁
    exact one_ne_zero (by simpa only [map_one] using hz)

end PublicationFormalization.H1053
