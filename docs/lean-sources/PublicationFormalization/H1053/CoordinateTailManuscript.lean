module

public import PublicationFormalization.H1053.F05LargeDimensionLateRank
public import PublicationFormalization.H1053.F05ExactRatioThresholds

open scoped BigOperators

namespace PublicationFormalization.H1053

/-- Coordinate estimate for the large profiles. Each active source degree
is a separate coefficient slot. The conclusion is maximal rank on one
nonempty coefficient open, not only rank at a selected specialization. -/
public theorem h1053CoordinateTailManuscript
    {K ι : Type*} [Field K] [Infinite K] [Fintype ι]
    (cs : List Nat) (u a : Nat) (sourceDegree : ι → Nat)
    (hcap : ∀ c ∈ cs, 1 ≤ c) (_ha : 1 ≤ a) (hau : a < u) (hun : u ≤ cs.length)
    (hratio : f05CoordinateRatioValue cs.length u a < 1)
    (hhalf : 2*(u+a) < cs.sum) (hsource : ∀ i, sourceDegree i ≤ a) :
    let cap := exponentOfList cs.length cs
    let b (i : ι) := u+sourceDegree i
    let degree (i : ι) := cs.sum-b i
    let T := cs.sum-u
    ∃ Q : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x Q ≠ 0) ∧
      ∀ x, MvPolynomial.eval x Q ≠ 0 →
        Module.finrank K (f06LayerRelations cap T (f06FamilyFromCoefficients cap degree x) degree) =
          min (f06PowerCount cs T) (lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b T) := by
  classical
  let T := cs.sum-u
  let b (i : ι) := u+sourceDegree i
  have hw : F06LateRankWitness K cs b T :=
    f05LateRank_of_coordinateRatios cs u a sourceDegree hcap (by omega) hau hun
      (by omega) hratio hsource
  obtain ⟨Q,hQ,hopen⟩ := f06CommonMaximalRankOpen (K := K) cs b {T} (by
    intro s hs
    rw [Finset.mem_singleton.mp hs]
    exact hw)
  exact ⟨Q,hQ,fun x hx => hopen x hx T (Finset.mem_singleton_self T)⟩

#print axioms h1053CoordinateTailManuscript

end PublicationFormalization.H1053
