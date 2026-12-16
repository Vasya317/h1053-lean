module

public import PublicationFormalization.H1053.F06SocleConstraintMatrix

open scoped Matrix

namespace PublicationFormalization.H1053

variable {K : Type*} [Field K] {n : Nat}

/-- A finite family of numerator charts suffices for actual layered
surjectivity. Every nonzero test vector must be covered with nonzero
scale and a parameter count strictly below the rank of its conditions.
Different strata may have different chart families and parameter types. -/
public theorem f06TopLinearSurjective_of_projectiveCover [Infinite K]
    (cap : F06Exponent n) (u b d m p : Nat)
    (hb : u+b = f06Weight cap) (hd : u+1+d = f06Weight cap)
    {I : Type*} [Finite I] {σ : I → Type*} [∀ i, Fintype (σ i)]
    (P : ∀ i, F06LayerIndex cap u → MvPolynomial (σ i) K)
    (hcover : ∀ w : F06LayerIndex cap u → K, w ≠ 0 →
      ∃ (i : I) (x : σ i → K) (c : K),
        c ≠ 0 ∧
        Fintype.card (σ i) < (f06SocleConstraintMatrix cap u m p w).rank ∧
        (∀ t, MvPolynomial.eval x (P i t) = c*w t)) :
    ∃ (g : Fin m → F06LayerIndex cap d → K) (a : Fin p → F06LayerIndex cap b → K),
      Function.Surjective (f06TopLinearRelationMatrix cap u b d m p hb g a).mulVec := by
  classical
  let L := F06SocleCoefficientIndex cap u m p
  let f : Fin (Fintype.card L) ≃ L := (Fintype.equivFin _).symm
  let A (i : I) := (f06SocleConstraintMatrix cap u m p (P i)).submatrix id f
  obtain ⟨Q,_,⟨v,hv⟩,havoid⟩ := f06FinitePolynomialKernelsAvoided A
  let z : L → K := v ∘ f.symm
  let ec := f06SocleComplement cap (u+1) d hd
  let ed := f06SocleComplement cap u b hb
  let g : Fin m → F06LayerIndex cap d → K := fun i t => z (Sum.inl (i,ec.symm t))
  let a : Fin p → F06LayerIndex cap b → K := fun i t => z (Sum.inr (i,ed.symm t))
  refine ⟨g,a,(f06TopLinearRelationMatrix_surjective_iff cap u b d m p hb hd g a).mpr ?_⟩
  intro w hw hzero
  obtain ⟨i,x,c,hc,hcount,hP⟩ := hcover w hw
  let R := f06SocleConstraintMatrix cap u m p w
  have hA : (A i).map (MvPolynomial.eval x) = c • R.submatrix id f := by
    have hmap : (A i).map (MvPolynomial.eval x) =
        ((f06SocleConstraintMatrix cap u m p (P i)).map (MvPolynomial.eval x)).submatrix id f := rfl
    rw [hmap,f06SocleConstraintMatrix_map]
    simp_rw [hP]
    rw [show (fun t => c*w t) = c • w from rfl,f06SocleConstraintMatrix_smul]
    rfl
  have hr : Fintype.card (σ i) < ((A i).map (MvPolynomial.eval x)).rank := by
    rw [hA,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hc),
      show R.submatrix id f = R.submatrix (Equiv.refl _) f from rfl,Matrix.rank_submatrix]
    exact hcount
  apply havoid v hv i x hr
  have hz : R.mulVec z = 0 := by
    apply (f06SocleConstraintMatrix_zero cap u m p w z).mpr
    change f06SocleConstraints cap u m p w (fun i t => g i (ec t),fun i t => a i (ed t)) = 0 at hzero
    simpa only [g,a,ec.symm_apply_apply,ed.symm_apply_apply] using hzero
  rw [hA,Matrix.smul_mulVec,
    show R.submatrix id f = R.submatrix (Equiv.refl _) f from rfl,Matrix.submatrix_mulVec_equiv]
  change c • (R.mulVec z) ∘ id = 0
  rw [hz]
  simp

end PublicationFormalization.H1053
