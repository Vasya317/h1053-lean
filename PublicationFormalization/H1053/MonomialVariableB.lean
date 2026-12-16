module

public import PublicationFormalization.H1053.F06JointFiniteVerifiedRanges
import Mathlib.Tactic.Linarith

namespace PublicationFormalization.H1053

private theorem length_le_socle (cs : List Nat) (hc : ∀ a ∈ cs, 1 ≤ a) :
    cs.length ≤ cs.sum := by
  induction cs with
  | nil => decide
  | cons a tail ih =>
    have ha := hc a (by simp)
    have ht := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Manuscript lines 1898-1904. The fixed-base conclusion uses the sum
truncation of (T); the joint conclusion includes regularity on the same
open as the Hilbert formula. The list of caps is not required to be sorted. -/
public theorem h1053MonomialVariableB_T1 {K ι : Type*} [Field K] [Infinite K]
    [CharZero K] [Fintype ι] (cs : List Nat) (b : ι → Nat) (B : Nat)
    (hc : ∀ a ∈ cs, 1 ≤ a) (hB : 3 ≤ B) (hb : ∀ i, b i ≤ B)
    (hn : B^2 + 3*B < 2*cs.length + 1) :
    F06MixedHilbertSumFormula K cs b ∧ F06JointRegularHilbertFormula K cs b := by
  have hsq : 3*B ≤ B^2 := by simpa only [pow_two] using Nat.mul_le_mul_right B hB
  have hN : 2*B < cs.sum := by have := length_le_socle cs hc; omega
  have hProd : F06MonomialHilbertProductFormula K cs b :=
    f06GenericHilbertSeries_largeDimension cs b B hc hB hb hn
  obtain ⟨p, hp, hHilb⟩ := hProd
  have hSum : F06MixedHilbertSumFormula K cs b :=
    ⟨p, hp, fun x hx T =>
      (hHilb x hx T).trans (f06Baseline_positiveTruncation_product_eq_sum cs b hN hb T)⟩
  exact ⟨hSum, f06MonomialHilbertSum_to_jointRegular cs b B hN hb hSum⟩

/-- Manuscript lines 1824-1836. The older sufficient bound is a corollary
of T1 for every B ≥ 3, with precisely the same two mathematical outputs. -/
public theorem h1053MonomialVariableB_quadratic {K ι : Type*} [Field K] [Infinite K]
    [CharZero K] [Fintype ι] (cs : List Nat) (b : ι → Nat) (B : Nat)
    (hc : ∀ a ∈ cs, 1 ≤ a) (hB : 3 ≤ B) (hb : ∀ i, b i ≤ B)
    (hn : B^2 ≤ cs.length) :
    F06MixedHilbertSumFormula K cs b ∧ F06JointRegularHilbertFormula K cs b := by
  have hsq : 3*B ≤ B^2 := by simpa only [pow_two] using Nat.mul_le_mul_right B hB
  exact h1053MonomialVariableB_T1 cs b B hc hB hb (by omega)

#print axioms h1053MonomialVariableB_T1
#print axioms h1053MonomialVariableB_quadratic

end PublicationFormalization.H1053
