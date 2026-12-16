module

public import PublicationFormalization.H1053.StablePointsHilbertQuotient

namespace PublicationFormalization.H1053

open scoped BigOperators

/-- In sixteen variables, no choice of basis or lift is an additional
hypothesis of the stable-points series theorem. Choose genuine quotient
coordinates and homogeneous lifts for every member of the finite list. -/
public theorem h1053StablePointsManuscriptR2 {K β : Type} {ι : Type*}
    [Field K] [Infinite K] [Fintype ι] [Fintype β]
    (P : ι → Fin 16 → K) (hP : ∀ i, P i ≠ 0)
    (α : ι → K) (hα : ∀ i, α i ≠ 0) {N : Nat} (hN : 14 < N)
    (b : β → Nat) (hb : ∀ j, b j ≤ 7)
    (hs : Function.Surjective (stablePointsDegreeEvaluation P (N-7)))
    (hprof : ∀ d, 1 ≤ d → d ≤ 6 →
      Module.finrank K (F06IdealLayerQuotient (stablePointsApolarIdeal P α N) d) =
        stablePointsProfile d) :
    let J := stablePointsApolarIdeal P α N
    let C (j : β) := Fin (Module.finrank K (F06IdealLayerQuotient J (N-b j)))
    let Q := stablePointsBaseHilbert P α N * ∏ j, (1-Polynomial.X^(N-b j))
    ∃ (L : ∀ j, C j → MvPolynomial.homogeneousSubmodule (Fin 16) K (N-b j))
      (A : MvPolynomial (Σ j, C j) K), A ≠ 0 ∧ (∃ z, MvPolynomial.eval z A ≠ 0) ∧
      ∀ z, MvPolynomial.eval z A ≠ 0 → ∀ t,
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range (fun j =>
            ((∑ s, z ⟨j,s⟩ • L j s : MvPolynomial.homogeneousSubmodule (Fin 16) K (N-b j)) :
              MvPolynomial (Fin 16) K)))) t) =
          if ∀ k : Fin (t+1), 0 < Q.coeff k then (Q.coeff t).toNat else 0 := by
  classical
  dsimp only
  let J := stablePointsApolarIdeal P α N
  let C (j : β) := Fin (Module.finrank K (F06IdealLayerQuotient J (N-b j)))
  let B (j : β) : Module.Basis (C j) K (F06IdealLayerQuotient J (N-b j)) :=
    by
      let _ : Module.Finite K ↥(MvPolynomial.homogeneousSubmodule (Fin 16) K (N-b j)) :=
        Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg _ _ _)
      let _ : Module.Finite K (F06IdealLayerQuotient J (N-b j)) :=
        Module.Finite.of_surjective (F06IdealLayer J (N-b j)).mkQ (F06IdealLayer J (N-b j)).mkQ_surjective
      exact Module.finBasis K (F06IdealLayerQuotient J (N-b j))
  let L (j : β) (s : C j) : MvPolynomial.homogeneousSubmodule (Fin 16) K (N-b j) :=
    ((F06IdealLayer J (N-b j)).mkQ_surjective (B j s)).choose
  have hL (j : β) (s : C j) : (F06IdealLayer J (N-b j)).mkQ (L j s) = B j s :=
    ((F06IdealLayer J (N-b j)).mkQ_surjective (B j s)).choose_spec
  obtain ⟨A, hA, hn, h⟩ := stablePointsHilbertSeries_quotient P hP α hα hN b hb hs hprof B L hL
  exact ⟨L, A, hA, hn, h⟩

#print axioms h1053StablePointsManuscriptR2

end PublicationFormalization.H1053
