module

public import PublicationFormalization.H1053.FreeWindowPurePower
public import PublicationFormalization.H1053.F06GenericBaseGradedRegular

namespace PublicationFormalization.H1053

open scoped BigOperators

/-- The joint free-window positive truncation applies to the whole fixed
finite list, including the empty list. The latter is the base complete
intersection on its own generic regular-coefficient open. -/
public theorem h1053JointFreeWindowManuscriptR3 {K ι : Type*} [Field K]
    [Infinite K] [CharZero K] [Fintype ι]
    (cs : List Nat) (hn : 3 ≤ cs.length) (hc : ∀ c ∈ cs, 1 ≤ c)
    (b : ι → Nat) (B : Nat) (hB : ∀ c ∈ cs, B ≤ c) (hb : ∀ i, b i ≤ B) :
    F06JointHilbertProductFormula K cs b := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · let _ : IsEmpty ι := h
    let M := cs.sum+1
    let d0 (i : Fin cs.length) := cs[i.val]+1
    let d := f06JointDegrees cs b
    let cap := f06WideCap cs.length M
    let inc : F06CoefficientIndex cap d0 → F06CoefficientIndex cap d :=
      f06CoefficientReindex cap d (Sum.inl : Fin cs.length → Fin cs.length ⊕ ι)
    let x0 := f06PowerPoint (K := K) M d0
    let x : F06CoefficientIndex cap d → K := fun e => match e with
      | ⟨Sum.inl i,a⟩ => x0 ⟨i,a⟩
      | ⟨Sum.inr i,_⟩ => isEmptyElim i
    have hx : x ∘ inc = x0 := by
      funext a
      cases a
      rfl
    have hd : ∀ i, d i ≤ M := by
      rintro (i|i)
      · exact f06BaseDegree_le_socleSucc cs (List.getElem_mem i.isLt)
      · exact isEmptyElim i
    obtain ⟨p,hp,hbase⟩ := f06GenericBaseGradedRegular (K := K) cs
    let q := MvPolynomial.rename inc p
    refine ⟨q,⟨x,?_⟩,?_⟩
    · dsimp only [q]
      rw [MvPolynomial.eval_rename,hx]
      exact hp
    · intro y hy
      dsimp only
      intro T
      have hpy : MvPolynomial.eval (y ∘ inc) p ≠ 0 := by
        simpa only [q,MvPolynomial.eval_rename] using hy
      have hg := (hbase (y ∘ inc) hpy).1 T
      have he : f06FamilyFromCoefficients cap d0 (y ∘ inc) =
          f06FamilyFromCoefficients cap d y ∘ Sum.inl :=
        funext (f06SharedFamily_reindex M d hd y Sum.inl)
      have hr : Set.range (f06FamilyFromCoefficients cap d y ∘ Sum.inl) =
          Set.range (f06FamilyFromCoefficients cap d y) := by
        ext z
        constructor
        · rintro ⟨i,rfl⟩
          exact ⟨Sum.inl i,rfl⟩
        · rintro ⟨i,rfl⟩
          cases i with
          | inl i => exact ⟨i,rfl⟩
          | inr i => exact isEmptyElim i
      rw [he,hr] at hg
      change Module.finrank K (F06IdealLayerQuotient
        (Ideal.span (Set.range (f06FamilyFromCoefficients cap d y))) T) = _
      rw [hg]
      have hprod : (∏ i : ι, (1-Polynomial.X^(cs.sum-b i) : Polynomial ℤ)) = 1 := by simp
      simp only [hprod,mul_one]
      by_cases hT : T ≤ cs.sum
      · have ht : ∀ j : Fin (T+1), 0 < (f06BaselinePolynomial cs).coeff j := by
          intro j
          rw [f06BaselinePolynomial_coeff]
          exact_mod_cast f06BaselineCount_positive cs j (by have := j.isLt; omega)
        rw [ite_eq_left ht,f06BaselinePolynomial_coeff]
        simp
      · have hz := f06BaselineCount_zero_above cs T (by omega)
        rw [f06BaselinePolynomial_coeff,hz]
        simp
  · let _ : Nonempty ι := h
    exact h1053JointFreeWindow_truncatedHilbertSeries cs hn hc b B hB hb

#print axioms h1053JointFreeWindowManuscriptR3

end PublicationFormalization.H1053
