module

public import PublicationFormalization.H1053.F06B9Assembly
import all PublicationFormalization.H1053.F06BaseHilbert
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PublicationFormalization.H1053

private noncomputable def exampleBase : Polynomial ℤ := f06BaselinePolynomial [1,1,2]

private noncomputable def exampleProduct : Polynomial ℤ :=
  exampleBase * (1 - Polynomial.X^3)^2

private theorem base_eq : exampleBase =
    1+3*Polynomial.X+4*Polynomial.X^2+3*Polynomial.X^3+Polynomial.X^4 := by
  simp [exampleBase, f06BaselinePolynomial, Finset.sum_range_succ]
  ring

private theorem product_eq : exampleProduct =
    1+3*Polynomial.X+4*Polynomial.X^2+Polynomial.X^3
      -5*Polynomial.X^4-8*Polynomial.X^5-5*Polynomial.X^6
      +Polynomial.X^7+4*Polynomial.X^8+3*Polynomial.X^9+Polynomial.X^10 := by
  rw [exampleProduct,base_eq]
  ring

@[expose] public def h1053SmallExpectedHilbertR3 (t : Nat) : Nat :=
  if t=0 then 1 else if t=1 then 3 else if t=2 then 4 else if t=3 then 1 else 0

private theorem exampleTruncation (t : Nat) :
    (if ∀ j : Fin (t+1), 0 < exampleProduct.coeff j then
       (exampleProduct.coeff t).toNat else 0) = h1053SmallExpectedHilbertR3 t := by
  have h4 : exampleProduct.coeff 4 = -5 := by
    rw [product_eq]
    norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  by_cases ht : t≤3
  · have positive (j : Fin (t+1)) : 0 < exampleProduct.coeff j.val := by
      have hj : j.val≤3 := by have := j.isLt; omega
      rw [product_eq]
      interval_cases j.val <;>
        norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    rw [ite_eq_left positive,product_eq]
    interval_cases t <;>
      norm_num [h1053SmallExpectedHilbertR3, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  · let j : Fin (t+1) := ⟨4,by omega⟩
    have hpos : ¬ ∀ i : Fin (t+1), 0 < exampleProduct.coeff i.val := by
      intro h
      have hz := h j
      change 0 < exampleProduct.coeff 4 at hz
      rw [h4] at hz
      omega
    rw [ite_eq_right hpos]
    simp [h1053SmallExpectedHilbertR3, show t≠0 by omega, show t≠1 by omega, show t≠2 by omega, show t≠3 by omega]

/-- Two general cubics on k[x,y,z]/(x²,y²,z³). The ordinary base series is
1+3t+4t²+3t³+t⁴, and the quotient by the two cubics has function 1,3,4,1,0,...
on one nonempty coefficient open. -/
public theorem h1053SmallMixedExampleR3 {K : Type*} [Field K] [CharZero K] [Infinite K] :
    let cs : List Nat := [1,1,2]
    let cap := exponentOfList cs.length cs
    let degree (_ : Fin 2) := 3
    f06BaselinePolynomial cs = 1+3*Polynomial.X+4*Polynomial.X^2+3*Polynomial.X^3+Polynomial.X^4 ∧
    ∃ Q : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x Q ≠ 0) ∧
      ∀ x, MvPolynomial.eval x Q ≠ 0 →
        ∀ T, Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) = h1053SmallExpectedHilbertR3 T := by
  refine ⟨base_eq, ?_⟩
  let b (_ : Fin 2) := 1
  obtain ⟨P,hP,hF⟩ := f06GenericHilbertSeries_maxAtMostTwo (K:=K) [1,1,2] b 1
    (by decide) (fun _ => le_rfl) ⟨0,rfl⟩ (by decide)
  refine ⟨P,hP,?_⟩
  intro x hx t
  have hproduct : (f06BaselinePolynomial [1,1,2] *
      ∏ i : Fin 2, (1 - Polynomial.X ^ (([1,1,2] : List Nat).sum-b i))) = exampleProduct := by
    simp [exampleProduct,exampleBase,b,pow_two]
  have h := hF x hx t
  dsimp only at h
  rw [hproduct] at h
  exact h.trans (exampleTruncation t)

#print axioms h1053SmallMixedExampleR3

end PublicationFormalization.H1053
