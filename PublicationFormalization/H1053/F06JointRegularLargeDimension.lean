module

public import PublicationFormalization.H1053.F06JointAtLargeDimension
public import PublicationFormalization.H1053.F06GenericRegularBase
import Mathlib.Algebra.MvPolynomial.Rename

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {K ι : Type*} [Field K]

/-- One common coefficient open for regularity and the Hilbert formula. -/
@[expose] public def F06JointRegularHilbertFormula (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    (cs : List Nat) (b : ι → Nat) : Prop :=
    let d := f06JointDegrees cs b
    let cap := f06WideCap cs.length (cs.sum+1)
    let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum-b i))
    ∃ p : MvPolynomial (F06CoefficientIndex cap d) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧ ∀ y, MvPolynomial.eval y p ≠ 0 →
        let G := f06FamilyFromCoefficients cap d y
        let J := Ideal.span (Set.range G)
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin cs.length) K) (List.ofFn (G ∘ Sum.inl)) ∧
        (∀ T, Module.finrank K (F06IdealLayerQuotient J T) =
          if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0)

/-- Intersect a proved joint Hilbert open with the actual regularity
open, without any size or case-analysis prerequisites. -/
public theorem f06JointHilbertProduct_with_regular [Infinite K] [Fintype ι]
    (cs : List Nat) (b : ι → Nat) (hFormula : F06JointHilbertProductFormula K cs b) :
    F06JointRegularHilbertFormula K cs b := by
  classical
  let d0 (i : Fin cs.length) := cs[i.val]+1
  let cap := f06WideCap cs.length (cs.sum+1)
  let d := f06JointDegrees cs b
  let inc : F06CoefficientIndex cap d0 → F06CoefficientIndex cap d :=
    f06CoefficientReindex cap d (Sum.inl : Fin cs.length → Fin cs.length ⊕ ι)
  let x0 := f06PowerPoint (K := K) (cs.sum+1) d0
  let x : F06CoefficientIndex cap d → K := fun e => match e with
    | ⟨Sum.inl i,a⟩ => x0 ⟨i,a⟩
    | ⟨Sum.inr _,_⟩ => 0
  have hx0 : x ∘ inc = x0 := by funext e; cases e; rfl
  have hd : ∀ i, d i ≤ cs.sum+1 := by
    rintro (i|i)
    · exact f06BaseDegree_le_socleSucc cs (List.getElem_mem i.isLt)
    · exact (Nat.sub_le cs.sum (b i)).trans (Nat.le_succ _)
  obtain ⟨p0,hp0,hRegular⟩ := f06GenericBaseRegular (K := K) cs
  obtain ⟨p1,⟨z,hz⟩,hHilb⟩ := hFormula
  let q : MvPolynomial (F06CoefficientIndex cap d) K := MvPolynomial.rename inc p0
  have hq : MvPolynomial.eval x q ≠ 0 := by
    dsimp only [q]
    rw [MvPolynomial.eval_rename,hx0]
    exact hp0
  let p := q*p1
  have hnz : p ≠ 0 := by
    have hq' : q ≠ 0 := fun he => hq (by rw [he,map_zero])
    have hp1' : p1 ≠ 0 := fun he => hz (by rw [he,map_zero])
    exact mul_ne_zero hq' hp1'
  have he : ∃ a, MvPolynomial.eval a p ≠ 0 := by
    by_contra hfalse
    apply hnz
    apply MvPolynomial.funext
    intro a
    rw [map_zero]
    by_contra hne
    exact hfalse ⟨a,hne⟩
  refine ⟨p,he,fun y hy => ?_⟩
  have hy01 : MvPolynomial.eval (y ∘ inc) p0 ≠ 0 ∧ MvPolynomial.eval y p1 ≠ 0 := by
    dsimp only [p,q] at hy
    rw [map_mul,MvPolynomial.eval_rename] at hy
    exact mul_ne_zero_iff.mp hy
  have hreg := (hRegular (y ∘ inc) hy01.1).1
  have left : f06FamilyFromCoefficients cap d0 (y ∘ inc) =
      f06FamilyFromCoefficients cap d y ∘ Sum.inl :=
    funext (f06SharedFamily_reindex (cs.sum+1) d hd y Sum.inl)
  rw [left] at hreg
  exact ⟨hreg,hHilb y hy01.2⟩

/-- At T1, the theorem holds with both actual base regularity and all
Hilbert coefficients on the same nonempty joint open. -/
public theorem f06JointRegularHilbert_largeDimension [Infinite K] [CharZero K] [Fintype ι]
    (cs : List Nat) (b : ι → Nat) (B : Nat) (hc : ∀ c ∈ cs, 1 ≤ c)
    (hB : 3 ≤ B) (hb : ∀ i, b i ≤ B) (hn : B^2+3*B < 2*cs.length+1) :
    F06JointRegularHilbertFormula K cs b :=
  f06JointHilbertProduct_with_regular cs b (f06JointHilbert_largeDimension cs b B hc hB hb hn)

end PublicationFormalization.H1053
