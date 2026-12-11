module

public import PublicationFormalization.H1053.F05MixedSocleConstraints

namespace PublicationFormalization.H1053

/-- Any actual homogeneous polynomial family yields a mixed-matrix
point with the same relation rank. This permits combining direct
integral witnesses and incidence witnesses in one padding theorem. -/
public theorem f05MixedPoint_rank_of_family {n : Nat} {K ι : Type*} [Field K] [Fintype ι]
    (cap : F06Exponent n) (a d : ι → Nat) (u T : Nat)
    (hT : u + T = f06Weight cap) (hd : ∀ i, u + a i + d i = f06Weight cap)
    (g : ι → MvPolynomial (Fin n) K) (hg : ∀ i, (g i).IsHomogeneous (d i)) :
    ∃ z : F05SocleCoefficientIndex cap u a → K,
      (f05MixedRelationMatrix cap a d u T hT hd z).rank =
        Module.finrank K (f06LayerRelations cap T g d) := by
  let z : F05SocleCoefficientIndex cap u a → K := fun t =>
    (g t.1).coeff ((f06SocleComplement cap (u + a t.1) (d t.1) (hd t.1) t.2).val)
  let G := f05MixedFamily cap a d u hd z
  have hG : ∀ i, (G i).IsHomogeneous (d i) := f05MixedFamily_homogeneous cap a d u hd z
  let A := f06SharedCoefficientMatrix (K := K) cap d T
  have he : A.map (MvPolynomial.eval (f06PointOfFamily cap d G)) =
      A.map (MvPolynomial.eval (f06PointOfFamily cap d g)) := by
    funext e j
    change MvPolynomial.eval (f06PointOfFamily cap d G) (A e j) =
      MvPolynomial.eval (f06PointOfFamily cap d g) (A e j)
    dsimp only [A]
    rw [f06SharedCoefficientMatrix_eval_witness, f06SharedCoefficientMatrix_eval_witness,
      f06LayerProjection_apply, f06LayerProjection_apply, MvPolynomial.coeff_monomial_mul',
      MvPolynomial.coeff_monomial_mul']
    by_cases h : j.2.val ≤ e.val
    · rw [ite_eq_left h, ite_eq_left h, one_mul, one_mul]
      have hC := (f06MemSupport cap e.val T).mp e.property
      have hJ := (f06MemSupport cap j.2.val (T - d j.1.val)).mp j.2.property
      have hm : e.val - j.2.val ∈ f06Support cap (d j.1.val) := by
        refine (f06MemSupport _ _ _).mpr ⟨tsub_le_self.trans hC.1, ?_⟩
        rw [f06WeightSub _ _ h, hC.2, hJ.2]
        exact Nat.sub_sub_self j.1.property
      let f : F06LayerIndex cap (d j.1.val) := ⟨e.val - j.2.val, hm⟩
      change (G j.1.val).coeff f.val = (g j.1.val).coeff f.val
      simp only [G, f05MixedFamily, f06LayerRepresentative_coeff, z, Equiv.apply_symm_apply]
    · rw [ite_eq_right h, ite_eq_right h]
  refine ⟨z, ?_⟩
  rw [f05MixedRelationMatrix_rank_eq_relations, ← f06EvaluatedMatrixRank_eq_relations cap d T G hG,
    show (f06SharedCoefficientMatrix cap d T).map (MvPolynomial.eval (f06PointOfFamily cap d G)) = _ from he,
    f06EvaluatedMatrixRank_eq_relations cap d T g hg]

end PublicationFormalization.H1053
