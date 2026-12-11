module

public import PublicationFormalization.H1053.F06GenericBaseProfile
import Mathlib.Algebra.MvPolynomial.Rename

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {K ι : Type*} [Field K]

noncomputable section

@[expose] public def f06JointDegrees (cs : List Nat) (b : ι → Nat) : Fin cs.length ⊕ ι → Nat :=
  Sum.elim (fun i => cs[i.val]+1) (fun i => cs.sum-b i)

private theorem span_sum {σ κ : Type*} {n : Nat} (f : σ ⊕ κ → MvPolynomial (Fin n) K) :
    Ideal.span (Set.range f) = Ideal.span (Set.range (f ∘ Sum.inl)) ⊔
      Ideal.span (Set.range (f ∘ Sum.inr)) := by
  rw [← Ideal.span_union]
  congr 1
  ext p
  constructor
  · rintro ⟨(i|i),rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨i,rfl⟩
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨Sum.inl i,rfl⟩
    · exact ⟨Sum.inr i,rfl⟩

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A proved monomial specialization transfers the exact late Hilbert
profile through the socle to jointly varying initial and late forms.
The ordinary ambient ideal is used throughout. A zero in the next
degree is also preserved on the same nonempty open set. -/
public theorem f06JointLateTransfer_throughSocle [Fintype ι]
    (cs : List Nat) (b : ι → Nat) (B : Nat) (hN : 2*B < cs.sum) (hb : ∀ i, b i ≤ B)
    (hbound : ∀ c ∈ cs, c+1 ≤ cs.sum+1)
    (w : ι → MvPolynomial (Fin cs.length) K) (hw : ∀ i, (w i).IsHomogeneous (cs.sum-b i)) :
    let d0 (i : Fin cs.length) := cs[i.val]+1
    let d := f06JointDegrees cs b
    let cap := f06WideCap cs.length (cs.sum+1)
    let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum-b i))
    let Iw := Ideal.span (Set.range (f06PurePower d0)) ⊔ Ideal.span (Set.range w)
    (∀ T ≤ cs.sum, Module.finrank K (F06IdealLayerQuotient Iw T) =
      if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0) →
    Module.finrank K (F06IdealLayerQuotient Iw (cs.sum+1)) = 0 →
    ∃ p : MvPolynomial (F06CoefficientIndex cap d) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧ ∀ y, MvPolynomial.eval y p ≠ 0 →
        let J := Ideal.span (Set.range (f06FamilyFromCoefficients cap d y))
        (∀ T ≤ cs.sum, Module.finrank K (F06IdealLayerQuotient J T) =
          if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0) ∧
        Module.finrank K (F06IdealLayerQuotient J (cs.sum+1)) = 0 := by
  classical
  let N := cs.sum
  let bound := N+1
  let cap := f06WideCap cs.length bound
  let d0 (i : Fin cs.length) := cs[i.val]+1
  let d1 (i : ι) := N-b i
  let d := f06JointDegrees cs b
  let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (N-b i))
  let x0 := f06PowerPoint (K := K) bound d0
  let x1 : F06CoefficientIndex cap d1 → K := fun e => (w e.1).coeff e.2.val
  let x : F06CoefficientIndex cap d → K := fun e => match e with
    | ⟨Sum.inl i,a⟩ => x0 ⟨i,a⟩
    | ⟨Sum.inr i,a⟩ => x1 ⟨i,a⟩
  let inc0 : F06CoefficientIndex cap d0 → F06CoefficientIndex cap d :=
    f06CoefficientReindex cap d (Sum.inl : Fin cs.length → Fin cs.length ⊕ ι)
  let inc1 : F06CoefficientIndex cap d1 → F06CoefficientIndex cap d :=
    f06CoefficientReindex cap d (Sum.inr : ι → Fin cs.length ⊕ ι)
  have hd0 : ∀ i, d0 i ≤ bound := fun i => hbound _ (List.getElem_mem i.isLt)
  have hd1 : ∀ i, d1 i ≤ bound := fun i => (Nat.sub_le N (b i)).trans (Nat.le_succ N)
  have hd : ∀ i, d i ≤ bound := by
    rintro (i|i)
    · exact hd0 i
    · exact hd1 i
  have rx0 : x ∘ inc0 = x0 := by funext e; cases e; rfl
  have rx1 : x ∘ inc1 = x1 := by funext e; cases e; rfl
  have left (z : F06CoefficientIndex cap d → K) :
      f06FamilyFromCoefficients cap d0 (z ∘ inc0) =
        f06FamilyFromCoefficients cap d z ∘ Sum.inl :=
    funext (f06SharedFamily_reindex bound d hd z Sum.inl)
  have right (z : F06CoefficientIndex cap d → K) :
      f06FamilyFromCoefficients cap d1 (z ∘ inc1) =
        f06FamilyFromCoefficients cap d z ∘ Sum.inr :=
    funext (f06SharedFamily_reindex bound d hd z Sum.inr)
  have xs : Ideal.span (Set.range (f06FamilyFromCoefficients cap d x)) =
      Ideal.span (Set.range (f06PurePower d0)) ⊔ Ideal.span (Set.range w) := by
    rw [span_sum,← left x,← right x,rx0,rx1]
    rw [show f06FamilyFromCoefficients cap d0 x0 = f06PurePower d0 from
      funext (f06PowerPoint_specializes bound d0 hd0)]
    rw [show f06FamilyFromCoefficients cap d1 x1 = w from
      funext (f06SharedFamily_of_fullCoeffs bound d1 hd1 w hw)]
  dsimp only
  intro hMon hZero
  obtain ⟨p0,hp0,hbase⟩ := f06GenericBaseProfile (K := K) cs bound hbound
  obtain ⟨p1,hp1,hupper⟩ := f06AmbientDimensionUpper_open bound d x
  let P := MvPolynomial.rename inc0 p0 * p1
  have hPx : MvPolynomial.eval x P ≠ 0 := by
    dsimp only [P]
    rw [map_mul,MvPolynomial.eval_rename,rx0]
    exact mul_ne_zero hp0 hp1
  refine ⟨P,⟨x,hPx⟩,fun y hy => ?_⟩
  have hy0y1 : MvPolynomial.eval (y ∘ inc0) p0 ≠ 0 ∧ MvPolynomial.eval y p1 ≠ 0 := by
    dsimp only [P] at hy
    rw [map_mul,MvPolynomial.eval_rename] at hy
    exact mul_ne_zero_iff.mp hy
  let G0 := f06FamilyFromCoefficients cap d0 (y ∘ inc0)
  let G1 := f06FamilyFromCoefficients cap d1 (y ∘ inc1)
  let I := Ideal.span (Set.range G0)
  let J := Ideal.span (Set.range (f06FamilyFromCoefficients cap d y))
  have join : J = I ⊔ Ideal.span (Set.range G1) := by
    dsimp only [J,I,G0,G1]
    rw [span_sum,← left y,← right y]
  have hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin cs.length) K) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    exact ⟨d0 i,f06FamilyFromCoefficients_homogeneous cap d0 (y ∘ inc0) i⟩
  have upper (T : Nat) (hT : T ≤ bound) :
      Module.finrank K (F06IdealLayerQuotient J T) ≤
        Module.finrank K (F06IdealLayerQuotient
          (Ideal.span (Set.range (f06PurePower d0)) ⊔ Ideal.span (Set.range w)) T) := by
    have H := hupper y hy0y1.2 T hT
    change Module.finrank K (F06IdealLayerQuotient J T) ≤
      Module.finrank K (F06IdealLayerQuotient (Ideal.span (Set.range (f06FamilyFromCoefficients cap d x))) T) at H
    rwa [xs] at H
  constructor
  · intro T hT
    have hUpper := upper T (hT.trans (Nat.le_succ N))
    rw [hMon T hT] at hUpper
    apply le_antisymm hUpper
    rw [join]
    exact f06AmbientAdjunction_truncatedLower cs I hI b G1
      (f06FamilyFromCoefficients_homogeneous cap d1 (y ∘ inc1)) T hN hb hT
      (fun j hj => hbase (y ∘ inc0) hy0y1.1 j (hj.trans (hT.trans (Nat.le_succ N))))
  · have hlast := upper bound le_rfl
    rw [hZero] at hlast
    exact Nat.eq_zero_of_le_zero hlast

/-- Reuse the verified degree-one cutoff in the ordinary homogeneous
ideal. A wide finite coordinate presentation preserves both degrees. -/
public theorem f06AmbientZeroAbove {n : Nat} (g : ι → MvPolynomial (Fin n) K)
    (d : ι → Nat) (hg : ∀ i, (g i).IsHomogeneous (d i)) {T U : Nat} (hTU : T ≤ U)
    (hzero : Module.finrank K (F06IdealLayerQuotient (Ideal.span (Set.range g)) T) = 0) :
    Module.finrank K (F06IdealLayerQuotient (Ideal.span (Set.range g)) U) = 0 := by
  let cap := f06WideCap n U
  have eqdim (t : Nat) (ht : t ≤ U) :
      Module.finrank K (F06IdealLayerQuotient (Ideal.span (Set.range g)) t) =
      Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K t ⧸ f06IdealDegreeRelations cap t g) :=
    ((f06UncappedDegreeEquiv U t ht g d hg).trans (f06IdealDegreeEquiv cap t g d hg).symm).finrank_eq
  rw [eqdim U le_rfl]
  exact f06HilbertZeroAbove cap g hTU ((eqdim T hTU).symm.trans hzero)

/-- Exact transfer in every degree, including all degrees beyond the
finite range used to construct the nonempty open. -/
public theorem f06JointLateTransfer_all [Fintype ι]
    (cs : List Nat) (b : ι → Nat) (B : Nat) (hN : 2*B < cs.sum) (hb : ∀ i, b i ≤ B)
    (hbound : ∀ c ∈ cs, c+1 ≤ cs.sum+1)
    (w : ι → MvPolynomial (Fin cs.length) K) (hw : ∀ i, (w i).IsHomogeneous (cs.sum-b i)) :
    let d0 (i : Fin cs.length) := cs[i.val]+1
    let d := f06JointDegrees cs b
    let cap := f06WideCap cs.length (cs.sum+1)
    let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum-b i))
    let Iw := Ideal.span (Set.range (f06PurePower d0)) ⊔ Ideal.span (Set.range w)
    (∀ T, Module.finrank K (F06IdealLayerQuotient Iw T) =
      if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0) →
    Module.finrank K (F06IdealLayerQuotient Iw (cs.sum+1)) = 0 →
    ∃ p : MvPolynomial (F06CoefficientIndex cap d) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧ ∀ y, MvPolynomial.eval y p ≠ 0 →
        let J := Ideal.span (Set.range (f06FamilyFromCoefficients cap d y))
        ∀ T, Module.finrank K (F06IdealLayerQuotient J T) =
          if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  classical
  dsimp only
  intro hMon hZero
  obtain ⟨p,hp,h⟩ := f06JointLateTransfer_throughSocle cs b B hN hb hbound w hw
    (fun T _ => hMon T) hZero
  let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum-b i))
  let U := cs.sum+1
  have hstop : ¬ ∀ j : Fin (U+1), 0 < Q.coeff j := by
    intro hh
    have he := hMon U
    change _ = if ∀ j : Fin (U+1), 0 < Q.coeff j then (Q.coeff U).toNat else 0 at he
    rw [ite_eq_left hh,hZero] at he
    have hpos : 0 < Q.coeff U := hh ⟨U,Nat.lt_succ_self _⟩
    omega
  refine ⟨p,hp,fun y hy T => ?_⟩
  obtain ⟨hLow,hZ⟩ := h y hy
  by_cases hT : T ≤ cs.sum
  · exact hLow T hT
  · have ht : U ≤ T := by omega
    have he : ¬ ∀ j : Fin (T+1), 0 < Q.coeff j := by
      intro hh
      apply hstop
      intro j
      exact hh ⟨j.val,j.isLt.trans_le (Nat.succ_le_succ ht)⟩
    change _ = if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0
    rw [ite_eq_right he]
    exact f06AmbientZeroAbove _ _ (f06FamilyFromCoefficients_homogeneous _ _ y) ht hZ

end

end PublicationFormalization.H1053
