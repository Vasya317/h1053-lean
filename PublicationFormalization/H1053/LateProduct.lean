module

public import PublicationFormalization.H1053.DegreeWindow
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PublicationFormalization.H1053

/-- Section 736: modulo the power N+1, the product of any fixed finite list
of late factors reduces to its constant and linear terms. The input z can
be taken to be the image of the polynomial variable in that quotient. -/
public theorem lateProductAtSocle {ι R : Type*} [CommRing R] (s : Finset ι)
    (b : ι → ℕ) (z : R) {N B : ℕ} (hsocle : 2 * B < N)
    (hdegrees : ∀ i ∈ s, b i ≤ B) (hzero : z ^ (N + 1) = 0) :
    (∏ i ∈ s, (1 - z ^ (N - b i))) = 1 - ∑ i ∈ s, z ^ (N - b i) := by
  classical
  have annihilate (i j : ι) (hi : b i ≤ B) (hj : b j ≤ B) :
      z ^ (N - b i) * z ^ (N - b j) = 0 := by
    rw [← pow_add]
    have habove := latePairDegreeAboveSocle hsocle hi hj
    let e := (N - b i) + (N - b j)
    change z ^ e = 0
    have hsplit : e = (N + 1) + (e - (N + 1)) := by
      dsimp [e]
      omega
    rw [hsplit, pow_add, hzero, zero_mul]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsi : b i ≤ B := hdegrees i (Finset.mem_insert_self i s)
    have hss : ∀ j ∈ s, b j ≤ B := fun j hj =>
      hdegrees j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih hss]
    have hcross : z ^ (N - b i) * (∑ j ∈ s, z ^ (N - b j)) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => annihilate i j hsi (hss j hj)
    calc
      _ = (1 - (z ^ (N - b i) + ∑ j ∈ s, z ^ (N - b j))) +
          z ^ (N - b i) * (∑ j ∈ s, z ^ (N - b j)) := by ring
      _ = _ := by rw [hcross, add_zero]

/-- Section 736 in polynomial coefficients: below and at the socle, the
terms using two or more generators cannot contribute. This is coefficient
equality, not just an equality after a substitution into a nilpotent ring. -/
public theorem lateProductCoefficient {ι R : Type*} [CommRing R] (s : Finset ι)
    (b : ι → Nat) (P : Polynomial R) {N B T : Nat} (hsocle : 2 * B < N)
    (hdegrees : ∀ i ∈ s, b i ≤ B) (hT : T ≤ N) :
    (P * ∏ i ∈ s, (1 - Polynomial.X ^ (N - b i))).coeff T =
      P.coeff T - ∑ i ∈ s, if N - b i ≤ T then P.coeff (T - (N - b i)) else 0 := by
  let I : Ideal (Polynomial R) := Ideal.span {Polynomial.X ^ (N + 1)}
  let q := Ideal.Quotient.mk I
  let x : Polynomial R := Polynomial.X
  have hnil : (q x) ^ (N + 1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have heq : q (P * ∏ i ∈ s, (1 - x ^ (N - b i))) =
      q (P * (1 - ∑ i ∈ s, x ^ (N - b i))) := by
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, map_sum]
    rw [lateProductAtSocle s b (q x) hsocle hdegrees hnil]
  have hdiff : P * ∏ i ∈ s, (1 - x ^ (N - b i)) - P * (1 - ∑ i ∈ s, x ^ (N - b i)) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q _ = 0
    rwa [map_sub, sub_eq_zero]
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hdiff
  have hco := congrArg (fun p : Polynomial R => p.coeff T) hr.symm
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow', ite_eq_right (by omega), sub_eq_zero] at hco
  rw [hco, mul_sub, mul_one, Finset.mul_sum, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
  simp only [x, Polynomial.coeff_mul_X_pow']

end PublicationFormalization.H1053
