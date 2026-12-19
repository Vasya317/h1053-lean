module

public import PublicationFormalization.H1053.StablePointsManuscriptScopeR2


namespace PublicationFormalization.H1053

open scoped BigOperators

public theorem h1053CompanionTheorem910 {K β : Type} {ι : Type*}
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
          if ∀ k : Fin (t+1), 0 < Q.coeff k then (Q.coeff t).toNat else 0 :=
  h1053StablePointsManuscriptR2 P hP α hα hN b hb hs hprof

#print axioms h1053CompanionTheorem910

end PublicationFormalization.H1053
