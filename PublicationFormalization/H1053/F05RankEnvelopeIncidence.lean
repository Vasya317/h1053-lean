module

public import PublicationFormalization.H1053.F03SoclePairing
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

namespace PublicationFormalization.H1053

open scoped BigOperators Matrix
open scoped IntermediateField.algebraAdjoinAdjoin

universe u v w

/-- Finite transcendence degrees in a tower add as natural numbers.
Finiteness of the top degree rules out silently truncating an infinite
cardinal during a dimension comparison. -/
public theorem f05FiniteTrdeg_tower (K : Type u) (E : Type v) (L : Type w)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    (hfin : Algebra.trdeg K L < Cardinal.aleph0) :
    (Algebra.trdeg K L).toNat = (Algebra.trdeg K E).toNat + (Algebra.trdeg E L).toNat := by
  have h := lift_trdeg_add_eq K E L
  let a := Cardinal.lift.{w} (Algebra.trdeg K E)
  let b := Cardinal.lift.{v} (Algebra.trdeg E L)
  have hadd : a + b < Cardinal.aleph0 := by
    change Cardinal.lift.{w} (Algebra.trdeg K E) + Cardinal.lift.{v} (Algebra.trdeg E L) < _
    rw [h]
    exact Cardinal.lift_lt_aleph0.mpr hfin
  have hE := (self_le_add_right a b).trans_lt hadd
  have hL := (self_le_add_left b a).trans_lt hadd
  have ht : (a+b).toNat = (Cardinal.lift.{v} (Algebra.trdeg K L)).toNat := congrArg Cardinal.toNat h
  rw [Cardinal.toNat_add hE hL] at ht
  simpa only [a,b,Cardinal.toNat_lift] using ht.symm

private theorem polynomialFraction_trdeg (F σ : Type*) [Field F] [Fintype σ] :
    Algebra.trdeg F (FractionRing (MvPolynomial σ F)) = (Fintype.card σ : Cardinal) := by
  let P := MvPolynomial σ F
  let L := FractionRing P
  let _ : Algebra.IsAlgebraic P L := IsLocalization.isAlgebraic L (nonZeroDivisors P)
  rw [← trdeg_add_eq F P (A := L), trdeg_eq_zero (R := P) (A := L), add_zero]
  simp [P, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype]

/-- Any intermediate field of a rational-function field containing
the coefficient field and every variable is the whole field. -/
private theorem polynomialFraction_top_of_generators {K E σ : Type*} [Field K] [Field E]
    [Algebra K E] (J : IntermediateField K (FractionRing (MvPolynomial σ E)))
    (hc : ∀ e : E, algebraMap E (FractionRing (MvPolynomial σ E)) e ∈ J)
    (hx : ∀ i : σ, algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
      (MvPolynomial.X i) ∈ J) : J = ⊤ := by
  let P := MvPolynomial σ E
  let L := FractionRing P
  have hP (p : P) : algebraMap P L p ∈ J := by
    induction p using MvPolynomial.induction_on with
    | C r =>
        have he : algebraMap P L (MvPolynomial.C r) = algebraMap E L r := by
          rw [IsScalarTower.algebraMap_apply E P L]
          rfl
        rw [he]
        exact hc r
    | add p q hp hq => rw [map_add]; exact J.add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact J.mul_mem hp (hx i)
  apply top_le_iff.mp
  intro l _
  obtain ⟨u,v,_,rfl⟩ := IsFractionRing.div_surjective P l
  exact J.div_mem (hP u) (hP v)

private theorem generatedField_trdeg_lt_aleph0 {K E τ : Type*} [Field K] [Field E]
    [Algebra K E] [Fintype τ] (w : τ → E)
    (hw : IntermediateField.adjoin K (Set.range w) = ⊤) :
    Algebra.trdeg K E < Cardinal.aleph0 := by
  let F := IntermediateField.adjoin K (Set.range w)
  let R := Algebra.adjoin K (Set.range w)
  let _ : Algebra.FiniteType K R := Algebra.FiniteType.adjoin_of_finite (Set.finite_range w)
  have hR : Algebra.trdeg K R < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have ht : Algebra.trdeg K F = Algebra.trdeg K R := by
    rw [← trdeg_add_eq K R (A := F), trdeg_eq_zero (R := R) (A := F), add_zero]
  rw [show Algebra.trdeg K E = Algebra.trdeg K F from by
    exact (IntermediateField.topEquiv (F := K) (E := E)).trdeg_eq.symm.trans
      (congrArg (fun A : IntermediateField K E => Algebra.trdeg K A) hw).symm, ht]
  exact hR

/-- The coefficient matrix obtained by fixing the first factor of a
bilinear system, over any extension of its ground field. -/
@[expose] public def f05EnvelopeMatrix {K E ρ ι τ : Type*}
    [Field K] [Field E] [Algebra K E] [Fintype ι]
    (a : ρ → ι → τ → K) (x : ι → E) : Matrix ρ τ E :=
  fun r j => ∑ i, algebraMap K E (a r i j) * x i

public theorem f05EnvelopeMatrix_algebraMap {K E L ρ ι τ : Type*}
    [Field K] [Field E] [Field L] [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L] [Fintype ι]
    (a : ρ → ι → τ → K) (x : ι → E) :
    (f05EnvelopeMatrix a x).map (algebraMap E L) =
      f05EnvelopeMatrix a (algebraMap E L ∘ x) := by
  ext r j
  simp only [Matrix.map_apply, f05EnvelopeMatrix, map_sum, map_mul, Function.comp_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← IsScalarTower.algebraMap_apply K E L]

private theorem envelopeMatrix_switch {K L ρ ι τ : Type*}
    [Field K] [Field L] [Algebra K L] [Fintype ι] [Fintype τ]
    (a : ρ → ι → τ → K) (x : ι → L) (y : τ → L) :
    (f05EnvelopeMatrix (fun r j i => a r i j) y).mulVec x =
      (f05EnvelopeMatrix a x).mulVec y := by
  funext i
  simp only [Matrix.mulVec,dotProduct,f05EnvelopeMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ac_rfl

/-- The bilinear system in the refinement specializes to the actual
retained matrix of capped monomial multiplication. -/
public theorem f05EnvelopeMatrix_capped {K E : Type*} [Field K] [Field E] [Algebra K E]
    {n : Nat} (cap : F06Exponent n) (a b c : Nat) (x : F06LayerIndex cap a → E) :
    f05EnvelopeMatrix
      (fun (t : F06LayerIndex cap c) (i : F06LayerIndex cap a) (j : F06LayerIndex cap b) =>
        if i.val+j.val = t.val then (1 : K) else 0) x =
      f06LayerProductMatrix cap b c (f06LayerRepresentative cap a x) := by
  classical
  ext t j
  symm
  change ((∑ i : F06LayerIndex cap a, MvPolynomial.monomial i.val (x i)) *
      MvPolynomial.monomial j.val 1).coeff t.val =
    ∑ i : F06LayerIndex cap a, algebraMap K E (if i.val+j.val = t.val then 1 else 0) * x i
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val+j.val = t.val <;>
    simp [h, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]

/-- Passing to the field of a generic fiber or restricting back to its
coefficient field preserves the actual rank of a matrix. -/
public theorem f05Rank_algebraMap {F L ρ τ : Type*}
    [Field F] [Field L] [Algebra F L] [Fintype ρ] [Fintype τ] (A : Matrix ρ τ F) :
    (A.map (algebraMap F L)).rank = A.rank := by
  classical
  let φ : (ρ → F) →ₗ[F] (ρ → L) :=
    LinearMap.pi fun i => (Algebra.linearMap F L).comp (LinearMap.proj i)
  let C := Set.range A.col
  obtain ⟨b, hbsub, hspan, hbind⟩ := exists_linearIndependent F C
  let _ : Fintype b := ((Set.finite_range A.col).subset hbsub).fintype
  have hC : Set.range (A.map (algebraMap F L)).col = φ '' C := by
    rw [← Set.range_comp]
    rfl
  have hspan' : Submodule.span L (φ '' C) = Submodule.span L (φ '' b) := by
    apply le_antisymm _ (Submodule.span_mono (Set.image_mono hbsub))
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    let B := Submodule.span L (φ '' b)
    have hm : Submodule.span F b ≤ (B.restrictScalars F).comap φ :=
      Submodule.span_le.mpr fun x hx => Submodule.subset_span (Set.mem_image_of_mem φ hx)
    have hu' : u ∈ Submodule.span F b := hspan ▸ Submodule.subset_span hu
    exact hm hu'
  have hli : LinearIndependent L (fun v : b => φ v.val) :=
    linearIndependent_algebraMap_comp_iff.mpr hbind
  have hrange : (φ '' b) = Set.range (fun v : b => φ v.val) := by
    ext z
    constructor
    · rintro ⟨v,hv,h⟩
      exact ⟨⟨v,hv⟩,h⟩
    · rintro ⟨v,h⟩
      exact ⟨v.val,v.property,h⟩
  have hbval : Set.range (fun v : b => v.val) = b := by simp
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, hC, hspan', hrange,
    finrank_span_eq_card hli, ← hspan]
  have h := finrank_span_eq_card hbind
  change Module.finrank F (Submodule.span F (Set.range (fun v : b => v.val))) = _ at h
  rw [hbval] at h
  exact h.symm

/-- The field generated by a solution of a fixed linear system has
transcendence degree bounded by the nullity. This bounds the whole
affine fiber, without selecting a lower-dimensional family of solutions. -/
public theorem f05LinearKernel_trdeg_add_rank_le {F L ρ τ : Type*}
    [Field F] [Field L] [Algebra F L] [CharZero F] [Fintype ρ] [Fintype τ]
    (A : Matrix ρ τ F) (z : τ → L)
    [Algebra.IsAlgebraic (Algebra.adjoin F (Set.range z)) L]
    (hz : (A.map (algebraMap F L)).mulVec z = 0) :
    (Algebra.trdeg F L).toNat + A.rank ≤ Fintype.card τ := by
  let B := A.map (algebraMap F L)
  let T := LinearMap.range (f03CoordinateDerivations (K := F) z)
  have hT : T ≤ LinearMap.ker B.mulVecLin := by
    rintro _ ⟨D,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    have he := congrArg D (congrFun hz i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, map_sum,
      D.leibniz, D.map_algebraMap, smul_eq_mul, mul_zero, add_zero, map_zero] at he
    exact he
  have htr := f03CoordinateDerivations_finrank_ge (K := F) z
  have hn := Submodule.finrank_mono hT
  have hd := B.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hd
  calc
    _ ≤ Module.finrank L (LinearMap.ker B.mulVecLin) + B.rank := by
      rw [show B.rank = A.rank from f05Rank_algebraMap A]
      exact Nat.add_le_add_right (htr.trans hn) _
    _ = _ := by rw [add_comm, hd]

/-- A generic solution on the entire kernel. Its values at the pivot
coordinates are independent indeterminates, not a smaller chosen
family. The number of those coordinates is exactly the nullity. -/
public theorem f05LinearKernel_genericFiber {F ρ τ : Type*}
    [Field F] [Fintype τ] [LinearOrder τ] (A : Matrix ρ τ F) :
    let S := f06LinearPivotSet (LinearMap.ker A.mulVecLin)
    let P := MvPolynomial S F
    let L := FractionRing P
    ∃ z : τ → L, (A.map (algebraMap F L)).mulVec z = 0 ∧
      (∀ i : S, z i.val = algebraMap P L (MvPolynomial.X i)) ∧
      AlgebraicIndependent F (fun i : S => z i.val) ∧
      S.card + A.rank = Fintype.card τ := by
  classical
  let V := LinearMap.ker A.mulVecLin
  let S := f06LinearPivotSet V
  let P := MvPolynomial S F
  let L := FractionRing P
  let E := f06LinearPivotRestriction V
  have hn : Module.finrank F V = Module.finrank F (S → F) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, f06LinearPivotSet_card]
  have hi : Function.Injective E := f06LinearPivotRestriction_injective V
  let B := LinearEquiv.ofBijective E
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hn).mp hi⟩
  let v (i : S) : V := B.symm (Pi.basisFun F S i)
  let x (i : S) : L := algebraMap P L (MvPolynomial.X i)
  let z (j : τ) : L := ∑ i : S, x i * algebraMap F L ((v i).val j)
  have hV (i : S) : A.mulVec (v i).val = 0 := LinearMap.mem_ker.mp (v i).property
  have hrestr (i j : S) : (v i).val j.val = Pi.basisFun F S i j := by
    exact congrFun (B.apply_symm_apply (Pi.basisFun F S i)) j
  have hcoords (j : S) : z j.val = x j := by
    dsimp only [z]
    simp_rw [hrestr, Pi.basisFun_apply, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl, map_one, mul_one]
    · intro i _ hi'
      rw [ite_eq_right (Ne.symm hi'), map_zero, mul_zero]
    · simp
  refine ⟨z, ?_, hcoords, ?_, ?_⟩
  · funext k
    change (∑ j : τ, algebraMap F L (A k j) * ∑ i : S, x i * algebraMap F L ((v i).val j)) = 0
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    calc
      _ = x i * algebraMap F L (A.mulVec (v i).val k) := by
        rw [Matrix.mulVec, dotProduct, map_sum, Finset.mul_sum]
        simp_rw [map_mul]
        apply Finset.sum_congr rfl
        intro j _
        ac_rfl
      _ = 0 := by rw [hV i, Pi.zero_apply, map_zero, mul_zero]
  · have hx : AlgebraicIndependent F x :=
      (MvPolynomial.algebraicIndependent_X S F).map'
        (f := IsScalarTower.toAlgHom F P L) (IsFractionRing.injective P L)
    have he : (fun i : S => z i.val) = x := funext hcoords
    rwa [he]
  · have hd := A.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hd
    change S.card + A.rank = _
    rw [f06LinearPivotSet_card, add_comm]
    exact hd

/-- Independent free fiber coordinates remain independent over the
smaller ground field and bound the degree of the opposite coefficient
field from below. This gives the eligibility condition in §359. -/
public theorem f05CoordinateField_trdeg_ge {K F L τ ι : Type*}
    [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L]
    [IsScalarTower K F L] [Fintype τ] [Fintype ι] (z : τ → L) (e : ι → τ)
    (hi : AlgebraicIndependent F (z ∘ e)) :
    Fintype.card ι ≤ (Algebra.trdeg K (IntermediateField.adjoin K (Set.range z))).toNat := by
  let R := Algebra.adjoin K (Set.range z)
  let Q := IntermediateField.adjoin K (Set.range z)
  let y (i : ι) : R := ⟨z (e i), Algebra.subset_adjoin ⟨e i,rfl⟩⟩
  have hy : AlgebraicIndependent K y :=
    (R.val.algebraicIndependent_iff Subtype.val_injective).mp
      (hi.restrictScalars (algebraMap K F).injective)
  let _ : Algebra.FiniteType K R := Algebra.FiniteType.adjoin_of_finite (Set.finite_range z)
  have hfin : Algebra.trdeg K R < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hc := Cardinal.toNat_le_toNat hy.lift_cardinalMk_le_trdeg (Cardinal.lift_lt_aleph0.mpr hfin)
  change Fintype.card ι ≤ (Algebra.trdeg K Q).toNat
  have hQ : Algebra.trdeg K Q = Algebra.trdeg K R := by
    rw [← trdeg_add_eq K R (A := Q), trdeg_eq_zero (R := R) (A := Q), add_zero]
  rw [hQ]
  simpa only [Cardinal.toNat_lift, Cardinal.mk_fintype, Cardinal.toNat_natCast] using hc

/-- A point, considered in its own intermediate field of coefficients. -/
@[expose] public def f05AdjoinedPoint {L τ : Type*} (K : Type*) [Field K] [Field L]
    [Algebra K L] (z : τ → L) (i : τ) : IntermediateField.adjoin K (Set.range z) :=
  ⟨z i, IntermediateField.subset_adjoin K _ ⟨i,rfl⟩⟩

public theorem f05AdjoinedPoint_generates {K L τ : Type*} [Field K] [Field L] [Algebra K L]
    (z : τ → L) :
    IntermediateField.adjoin K (Set.range (f05AdjoinedPoint K z)) = ⊤ := by
  let Q := IntermediateField.adjoin K (Set.range z)
  apply IntermediateField.map_injective Q.val
  rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  rfl

/-- The full-fiber step of §359. Over the given point take the generic
solution of the entire opposite kernel. Its rank is measured in its own
coefficient field, and the two projections are measured in the same
joint field. In particular at least one opposite rank is eligible. -/
public theorem f05Envelope_fullFiber_incidence {K E ρ ι τ : Type*}
    [Field K] [Field E] [Algebra K E] [CharZero K]
    [Fintype ρ] [Fintype ι] [Fintype τ] [LinearOrder τ]
    (a : ρ → ι → τ → K) (x : ι → E)
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hsmall : (f05EnvelopeMatrix a x).rank < Fintype.card τ) :
    let A := f05EnvelopeMatrix a x
    let d := Fintype.card τ - A.rank
    let S := f06LinearPivotSet (LinearMap.ker A.mulVecLin)
    let L := FractionRing (MvPolynomial S E)
    ∃ z : τ → L, z ≠ 0 ∧
      let Q := IntermediateField.adjoin K (Set.range z)
      let r := (f05EnvelopeMatrix (fun i j k => a i k j) (f05AdjoinedPoint K z)).rank
      IntermediateField.adjoin K (Set.range (f05AdjoinedPoint K z)) = ⊤ ∧
      d ≤ (Algebra.trdeg K Q).toNat ∧
      (Algebra.trdeg K E).toNat + d + r ≤ (Algebra.trdeg K Q).toNat + Fintype.card ι := by
  classical
  dsimp only
  let A := f05EnvelopeMatrix a x
  let d := Fintype.card τ - A.rank
  let S := f06LinearPivotSet (LinearMap.ker A.mulVecLin)
  let P := MvPolynomial S E
  let L := FractionRing P
  obtain ⟨z,hz,hX,hind,hd⟩ := f05LinearKernel_genericFiber A
  have hS : S.card = d := by change S.card + A.rank = _ at hd; omega
  have hzne : z ≠ 0 := by
    have hdpos : 0 < S.card := by rw [hS]; exact Nat.sub_pos_of_lt hsmall
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hdpos
    intro hzero
    have h := hX ⟨i,hi⟩
    rw [hzero, Pi.zero_apply] at h
    exact MvPolynomial.X_ne_zero _ (IsFractionRing.injective P L (h.symm.trans (map_zero _).symm))
  let Q := IntermediateField.adjoin K (Set.range z)
  let xL := algebraMap E L ∘ x
  let zQ := f05AdjoinedPoint K z
  have hQlower : d ≤ (Algebra.trdeg K Q).toNat := by
    rw [← hS, ← Fintype.card_coe]
    exact f05CoordinateField_trdeg_ge (K := K) z Subtype.val hind
  refine ⟨z,hzne,f05AdjoinedPoint_generates z,hQlower, ?_⟩
  · let J := IntermediateField.adjoin Q (Set.range xL)
    let J' := J.restrictScalars K
    have hLtop : J' = ⊤ := by
      apply polynomialFraction_top_of_generators
      · intro e
        let U := J'.comap (IsScalarTower.toAlgHom K E L)
        have hU : IntermediateField.adjoin K (Set.range x) ≤ U := by
          apply IntermediateField.adjoin_le_iff.mpr
          rintro _ ⟨i,rfl⟩
          change xL i ∈ J
          exact IntermediateField.subset_adjoin Q _ ⟨i,rfl⟩
        rw [hx] at hU
        exact hU (IntermediateField.mem_top (x := e))
      · intro i
        rw [← hX i]
        exact J.algebraMap_mem (zQ i)
    let _ : Algebra.IsAlgebraic J L := ⟨fun l => by
      have hl : l ∈ J := by change l ∈ J'; rw [hLtop]; exact IntermediateField.mem_top
      exact isAlgebraic_algebraMap (⟨l,hl⟩ : J)⟩
    let _ : Algebra.IsAlgebraic (Algebra.adjoin Q (Set.range xL)) L :=
      Algebra.IsAlgebraic.trans (Algebra.adjoin Q (Set.range xL)) J L
    let Ar := f05EnvelopeMatrix (fun i j k => a i k j) zQ
    have hrev : (Ar.map (algebraMap Q L)).mulVec xL = 0 := by
      unfold Ar
      rw [f05EnvelopeMatrix_algebraMap]
      change (f05EnvelopeMatrix (fun i j k => a i k j) z).mulVec xL = 0
      rw [envelopeMatrix_switch, ← f05EnvelopeMatrix_algebraMap]
      exact hz
    let _ : CharZero Q := Algebra.charZero_of_charZero K Q
    have hupper := f05LinearKernel_trdeg_add_rank_le Ar xL hrev
    have hEL : Algebra.trdeg E L = (S.card : Cardinal) := by
      rw [polynomialFraction_trdeg, Fintype.card_coe]
    have hfinE := generatedField_trdeg_lt_aleph0 x hx
    have hfinL : Algebra.trdeg E L < Cardinal.aleph0 := by rw [hEL]; exact Cardinal.natCast_lt_aleph0
    have hfin : Algebra.trdeg K L < Cardinal.aleph0 := by
      apply Cardinal.lift_lt_aleph0.mp
      rw [← lift_trdeg_add_eq K E L]
      exact Cardinal.add_lt_aleph0
        (Cardinal.lift_lt_aleph0.mpr hfinE) (Cardinal.lift_lt_aleph0.mpr hfinL)
    have hleft := f05FiniteTrdeg_tower K E L hfin
    have hright := f05FiniteTrdeg_tower K Q L hfin
    rw [hEL, Cardinal.toNat_natCast, hS] at hleft
    change (Algebra.trdeg K L).toNat = (Algebra.trdeg K E).toNat + d at hleft
    change (Algebra.trdeg K L).toNat =
      (Algebra.trdeg K Q).toNat + (Algebra.trdeg Q L).toNat at hright
    change (Algebra.trdeg Q L).toNat + Ar.rank ≤ Fintype.card ι at hupper
    change (Algebra.trdeg K E).toNat + d + Ar.rank ≤ (Algebra.trdeg K Q).toNat + Fintype.card ι
    omega

/-- Candidate ranks in the opposite envelope, including the endpoints. -/
@[expose] public def f05EligibleEnvelopeRanks (H d : Nat) (B : Nat → Nat) : Finset Nat :=
  (Finset.range (H+1)).filter (fun r => d ≤ B r)

/-- The one-step affine refinement of §359, with the integer maximum.
A genuine point forces a nonempty set of eligible opposite ranks, so
an empty maximum is an exclusion, not a numerical zero substituted
for missing data. Swapping the bilinear arguments gives equation (2). -/
public theorem f05Envelope_refine_of_opposite {K E ρ ι τ : Type*}
    [Field K] [Field E] [Algebra K E] [CharZero K]
    [Fintype ρ] [Fintype ι] [Fintype τ] [LinearOrder τ]
    (a : ρ → ι → τ → K) (x : ι → E) (B : Nat → Nat)
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hsmall : (f05EnvelopeMatrix a x).rank < Fintype.card τ) :
    let A := f05EnvelopeMatrix a x
    let d := Fintype.card τ - A.rank
    let S := f06LinearPivotSet (LinearMap.ker A.mulVecLin)
    let L := FractionRing (MvPolynomial S E)
    (∀ z : τ → L, z ≠ 0 →
      (Algebra.trdeg K (IntermediateField.adjoin K (Set.range z))).toNat ≤
        B (f05EnvelopeMatrix (fun i j k => a i k j) (f05AdjoinedPoint K z)).rank) →
    ∃ h : (f05EligibleEnvelopeRanks (Fintype.card ι) d B).Nonempty,
      ((Algebra.trdeg K E).toNat : ℤ) ≤ (Fintype.card ι : ℤ) - (d : ℤ) +
        (f05EligibleEnvelopeRanks (Fintype.card ι) d B).sup' h
          (fun r => (B r : ℤ) - (r : ℤ)) := by
  dsimp only
  intro hB
  obtain ⟨z,hz,_,hd,hbudget⟩ := f05Envelope_fullFiber_incidence a x hx hsmall
  let d := Fintype.card τ - (f05EnvelopeMatrix a x).rank
  let Q := IntermediateField.adjoin K (Set.range z)
  let Ar := f05EnvelopeMatrix (fun i j k => a i k j) (f05AdjoinedPoint K z)
  let r := Ar.rank
  have hr : r ≤ Fintype.card ι := Matrix.rank_le_card_width Ar
  have hQr : (Algebra.trdeg K Q).toNat ≤ B r := hB z hz
  have hm : r ∈ f05EligibleEnvelopeRanks (Fintype.card ι) d B :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr), hd.trans hQr⟩
  refine ⟨⟨r,hm⟩, ?_⟩
  have hmax := Finset.le_sup' (fun j => (B j : ℤ) - (j : ℤ)) hm
  change (Algebra.trdeg K E).toNat + d + r ≤ (Algebra.trdeg K Q).toNat + Fintype.card ι at hbudget
  change ((Algebra.trdeg K E).toNat : ℤ) ≤ (Fintype.card ι : ℤ) - (d : ℤ) +
    (f05EligibleEnvelopeRanks (Fintype.card ι) d B).sup' ⟨r,hm⟩
      (fun j => (B j : ℤ) - (j : ℤ))
  omega

/-- One executable update in one orientation. Full rank is unchanged;
an empty opposite maximum rules out the entire nonzero stratum. -/
@[expose] public def f05EnvelopeUpdate (H M : Nat) (C B : Nat → Nat) (t : Nat) : Nat :=
  if t < M then
    let d := M-t
    let eligible := f05EligibleEnvelopeRanks H d B
    if h : eligible.Nonempty then
      min (C t) (((H : ℤ) - (d : ℤ) +
        eligible.sup' h (fun r => (B r : ℤ) - (r : ℤ))).toNat)
    else 0
  else C t

public theorem f05EnvelopeUpdate_le (H M : Nat) (C B : Nat → Nat) (t : Nat) :
    f05EnvelopeUpdate H M C B t ≤ C t := by
  unfold f05EnvelopeUpdate
  split
  · dsimp only
    split
    · exact min_le_left _ _
    · exact Nat.zero_le _
  · exact le_rfl

/-- A rank envelope is a bound on the fields generated by nonzero
points, not on an arbitrary ambient extension containing them. The
coordinate types are finite small types; taking the generic fiber
therefore stays in the same field universe. -/
@[expose] public def F05AffineEnvelopeValid.{k,e} (K : Type k) [Field K]
    {ρ ι τ : Type} [Fintype ι] [Fintype τ] (a : ρ → ι → τ → K) (B : Nat → Nat) : Prop :=
  ∀ (E : Type e) [Field E] [Algebra K E] (x : ι → E),
    x ≠ 0 → IntermediateField.adjoin K (Set.range x) = ⊤ →
      (Algebra.trdeg K E).toNat ≤ B (f05EnvelopeMatrix a x).rank

public theorem f05EnvelopeUpdate_preserves.{k,e} {K : Type k} [Field K] [CharZero K]
    {ρ ι τ : Type} [Fintype ρ] [Fintype ι] [Fintype τ] [LinearOrder τ]
    (a : ρ → ι → τ → K) (C B : Nat → Nat)
    (hC : F05AffineEnvelopeValid.{k,e} K a C)
    (hB : F05AffineEnvelopeValid.{k,e} K (fun i j l => a i l j) B) :
    F05AffineEnvelopeValid.{k,e} K a (f05EnvelopeUpdate (Fintype.card ι) (Fintype.card τ) C B) := by
  intro E _ _ x hx hxgen
  let t := (f05EnvelopeMatrix a x).rank
  have hcur : (Algebra.trdeg K E).toNat ≤ C t := hC E x hx hxgen
  by_cases hsmall : t < Fintype.card τ
  · obtain ⟨helig,hbound⟩ := f05Envelope_refine_of_opposite a x B hxgen hsmall (by
      intro z hz
      have hz' : f05AdjoinedPoint K z ≠ 0 := by
        intro h
        apply hz
        funext i
        exact congrArg (fun y => (y i).val) h
      exact hB _ (f05AdjoinedPoint K z) hz' (f05AdjoinedPoint_generates z))
    change (Algebra.trdeg K E).toNat ≤
      f05EnvelopeUpdate (Fintype.card ι) (Fintype.card τ) C B t
    unfold f05EnvelopeUpdate
    rw [ite_eq_left hsmall, dite_eq_left helig, le_min_iff]
    have hb : ((Algebra.trdeg K E).toNat : ℤ) ≤
        (Fintype.card ι : ℤ) - ((Fintype.card τ - t : ℕ) : ℤ) +
          (f05EligibleEnvelopeRanks (Fintype.card ι) (Fintype.card τ - t) B).sup' helig
            (fun r => (B r : ℤ) - (r : ℤ)) := hbound
    exact ⟨hcur,by omega⟩
  · change (Algebra.trdeg K E).toNat ≤
      f05EnvelopeUpdate (Fintype.card ι) (Fintype.card τ) C B t
    rwa [f05EnvelopeUpdate, ite_eq_right hsmall]

/-- Dual first, then primal with the newly tightened dual table, as in
the deterministic boundary replay. -/
@[expose] public def f05EnvelopeRound (H M : Nat)
    (initial : (Nat → Nat) × (Nat → Nat)) : (Nat → Nat) × (Nat → Nat) :=
  let dual := f05EnvelopeUpdate H M initial.2 initial.1
  (f05EnvelopeUpdate M H initial.1 dual, dual)

@[expose] public def f05EnvelopeRounds (H M : Nat) :
    Nat → ((Nat → Nat) × (Nat → Nat)) → (Nat → Nat) × (Nat → Nat)
  | 0, initial => initial
  | n+1, initial => f05EnvelopeRound H M (f05EnvelopeRounds H M n initial)

/-- A materialized envelope avoids recomputing every earlier round at
each lookup. The default is never used at a mathematically eligible index. -/
@[expose] public def f05EnvelopeRead (table : Array Nat) (t : Nat) : Nat :=
  table[t]?.getD 0

@[expose] public def f05EnvelopeTabulate (last : Nat) (f : Nat → Nat) : Array Nat :=
  Array.ofFn (fun i : Fin (last+1) => f i.val)

public theorem f05EnvelopeTabulate_read {last t : Nat} (f : Nat → Nat) (ht : t ≤ last) :
    f05EnvelopeRead (f05EnvelopeTabulate last f) t = f t := by
  have h : t < (f05EnvelopeTabulate last f).size := by
    simpa only [f05EnvelopeTabulate, Array.size_ofFn, Nat.lt_succ_iff] using ht
  unfold f05EnvelopeRead
  rw [Array.getElem?_eq_getElem h, Option.getD_some]
  simp only [f05EnvelopeTabulate, Array.getElem_ofFn]

private theorem envelopeUpdate_congrOn (H M t : Nat)
    (C C' B B' : Nat → Nat) (hc : C t = C' t) (hb : ∀ r ≤ H, B r = B' r) :
    f05EnvelopeUpdate H M C B t = f05EnvelopeUpdate H M C' B' t := by
  unfold f05EnvelopeUpdate
  by_cases ht : t < M
  · simp only [ite_eq_left ht]
    let d := M-t
    have he : f05EligibleEnvelopeRanks H d B = f05EligibleEnvelopeRanks H d B' := by
      ext r
      simp only [f05EligibleEnvelopeRanks, Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hr,hd⟩ <;> refine ⟨hr,?_⟩
      · rwa [← hb r (Nat.le_of_lt_succ hr)]
      · rwa [hb r (Nat.le_of_lt_succ hr)]
    by_cases h : (f05EligibleEnvelopeRanks H d B).Nonempty
    · have h' : (f05EligibleEnvelopeRanks H d B').Nonempty := he ▸ h
      rw [dite_eq_left h,dite_eq_left h',hc]
      have hs := Finset.sup'_congr (f := fun r => (B r : ℤ)-(r : ℤ))
        (g := fun r => (B' r : ℤ)-(r : ℤ)) h he (fun r hr => by
          rw [hb r (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hr).1))])
      rw [hs]
    · have h' : ¬ (f05EligibleEnvelopeRanks H d B').Nonempty := he ▸ h
      rw [dite_eq_right h,dite_eq_right h']
  · simp only [ite_eq_right ht, hc]

@[expose] public def f05EnvelopeTableRound (H M : Nat) (initial : Array Nat × Array Nat) :
    Array Nat × Array Nat :=
  let dual := f05EnvelopeTabulate M
    (f05EnvelopeUpdate H M (f05EnvelopeRead initial.2) (f05EnvelopeRead initial.1))
  (f05EnvelopeTabulate H
    (f05EnvelopeUpdate M H (f05EnvelopeRead initial.1) (f05EnvelopeRead dual)), dual)

@[expose] public def f05EnvelopeTableRounds (H M : Nat) :
    Nat → ((Nat → Nat) × (Nat → Nat)) → Array Nat × Array Nat
  | 0, init => (f05EnvelopeTabulate H init.1, f05EnvelopeTabulate M init.2)
  | k+1, init => f05EnvelopeTableRound H M (f05EnvelopeTableRounds H M k init)

/-- Every in-range entry of the tabulated replay equals the proven
function iteration, including the dual-first dependency in each round. -/
public theorem f05EnvelopeTableRounds_correct (H M rounds : Nat)
    (init : (Nat → Nat) × (Nat → Nat)) :
    let tab := f05EnvelopeTableRounds H M rounds init
    let exact := f05EnvelopeRounds H M rounds init
    (∀ t ≤ H, f05EnvelopeRead tab.1 t = exact.1 t) ∧
    (∀ t ≤ M, f05EnvelopeRead tab.2 t = exact.2 t) := by
  induction rounds with
  | zero => exact ⟨fun _ h => f05EnvelopeTabulate_read _ h, fun _ h => f05EnvelopeTabulate_read _ h⟩
  | succ k ih =>
    dsimp only [f05EnvelopeTableRounds, f05EnvelopeTableRound, f05EnvelopeRounds, f05EnvelopeRound]
    obtain ⟨hp,hd⟩ := ih
    have hdual (t : Nat) (ht : t ≤ M) :
        f05EnvelopeRead
          (f05EnvelopeTabulate M (f05EnvelopeUpdate H M
            (f05EnvelopeRead (f05EnvelopeTableRounds H M k init).2)
            (f05EnvelopeRead (f05EnvelopeTableRounds H M k init).1))) t =
        f05EnvelopeUpdate H M (f05EnvelopeRounds H M k init).2
          (f05EnvelopeRounds H M k init).1 t := by
      rw [f05EnvelopeTabulate_read _ ht]
      exact envelopeUpdate_congrOn _ _ _ _ _ _ _ (hd t ht) hp
    refine ⟨fun t ht => ?_, hdual⟩
    rw [f05EnvelopeTabulate_read _ ht]
    exact envelopeUpdate_congrOn _ _ _ _ _ _ _ (hp t ht) hdual

/-- Every finite alternation of the executable update is valid in both
orientations. No termination assumption is needed for finite replay. -/
public theorem f05EnvelopeRounds_preserve.{k,e} {K : Type k} [Field K] [CharZero K]
    {ρ ι τ : Type} [Fintype ρ] [Fintype ι] [Fintype τ] [LinearOrder ι] [LinearOrder τ]
    (a : ρ → ι → τ → K) (initial : (Nat → Nat) × (Nat → Nat)) (rounds : Nat)
    (hp : F05AffineEnvelopeValid.{k,e} K (fun i j l => a i l j) initial.1)
    (hd : F05AffineEnvelopeValid.{k,e} K a initial.2) :
    let result := f05EnvelopeRounds (Fintype.card ι) (Fintype.card τ) rounds initial
    F05AffineEnvelopeValid.{k,e} K (fun i j l => a i l j) result.1 ∧
      F05AffineEnvelopeValid.{k,e} K a result.2 := by
  induction rounds with
  | zero => exact ⟨hp,hd⟩
  | succ m ih =>
    dsimp only [f05EnvelopeRounds, f05EnvelopeRound]
    obtain ⟨hpr,hdu⟩ := ih
    have hdu' := f05EnvelopeUpdate_preserves a _ _ hdu hpr
    exact ⟨f05EnvelopeUpdate_preserves (fun i j l => a i l j) _ _ hpr hdu', hdu'⟩

/-- The computed lookup tables also bound every generated-field point:
actual matrix ranks always lie in the stored ranges. -/
public theorem f05EnvelopeTableRounds_preserve.{k,e} {K : Type k} [Field K] [CharZero K]
    {ρ ι τ : Type} [Fintype ρ] [Fintype ι] [Fintype τ] [LinearOrder ι] [LinearOrder τ]
    (a : ρ → ι → τ → K) (init : (Nat → Nat) × (Nat → Nat)) (rounds : Nat)
    (hp : F05AffineEnvelopeValid.{k,e} K (fun i j l => a i l j) init.1)
    (hd : F05AffineEnvelopeValid.{k,e} K a init.2) :
    let tab := f05EnvelopeTableRounds (Fintype.card ι) (Fintype.card τ) rounds init
    F05AffineEnvelopeValid.{k,e} K (fun i j l => a i l j) (f05EnvelopeRead tab.1) ∧
      F05AffineEnvelopeValid.{k,e} K a (f05EnvelopeRead tab.2) := by
  obtain ⟨hp',hd'⟩ := f05EnvelopeRounds_preserve a init rounds hp hd
  obtain ⟨he₁,he₂⟩ := f05EnvelopeTableRounds_correct (Fintype.card ι) (Fintype.card τ) rounds init
  constructor
  · intro E _ _ x hx hg
    rw [he₁ _ (Matrix.rank_le_card_width _)]
    exact hp' E x hx hg
  · intro E _ _ x hx hg
    rw [he₂ _ (Matrix.rank_le_card_width _)]
    exact hd' E x hx hg

/-- Certified compression of the opposite table. For each bound it
suffices to retain its first occurrence: later ranks with that bound
give smaller scores. Monotonicity of the input table is not required. -/
public theorem f05EnvelopeMaximum_compress (H d : Nat) (B : Nat → Nat) (keep : Finset Nat)
    (hkeep : ∀ q ∈ keep, q ≤ H)
    (hcover : ∀ r ≤ H, ∃ q ∈ keep, q ≤ r ∧ B q = B r) :
    let full := f05EligibleEnvelopeRanks H d B
    let small := keep.filter (fun r => d ≤ B r)
    (small.Nonempty ↔ full.Nonempty) ∧
      ∀ (hsmall : small.Nonempty) (hfull : full.Nonempty),
        small.sup' hsmall (fun r => (B r : ℤ) - (r : ℤ)) =
          full.sup' hfull (fun r => (B r : ℤ) - (r : ℤ)) := by
  dsimp only
  let full := f05EligibleEnvelopeRanks H d B
  let small := keep.filter (fun r => d ≤ B r)
  let score (r : Nat) := (B r : ℤ) - (r : ℤ)
  have hsub : small ⊆ full := by
    intro q hq
    obtain ⟨hq,hd⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hkeep q hq)),hd⟩
  have hsmall (r : Nat) (hr : r ∈ full) : ∃ q ∈ small, score r ≤ score q := by
    obtain ⟨hr,hd⟩ := Finset.mem_filter.mp hr
    obtain ⟨q,hq,hqr,hB⟩ := hcover r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
    refine ⟨q,Finset.mem_filter.mpr ⟨hq,hB.symm ▸ hd⟩,?_⟩
    dsimp only [score]
    rw [hB]
    omega
  refine ⟨⟨fun ⟨q,hq⟩ => ⟨q,hsub hq⟩,?_⟩,?_⟩
  · rintro ⟨r,hr⟩
    obtain ⟨q,hq,_⟩ := hsmall r hr
    exact ⟨q,hq⟩
  · intro hs hf
    change small.sup' hs score = full.sup' hf score
    apply le_antisymm
    · exact Finset.sup'_le hs score (fun q hq => Finset.le_sup' score (hsub hq))
    · apply Finset.sup'_le hf score
      intro r hr
      obtain ⟨q,hq,h⟩ := hsmall r hr
      exact h.trans (Finset.le_sup' score hq)

/- Fields of each interval are left endpoint, right endpoint, and
   an upper bound on the opposite envelope throughout that interval. -/
@[expose] public def f05EnvelopeIntervalsFrom : Nat → List (Nat × Nat) → List (Nat × Nat × Nat)
  | _, [] => []
  | lo, (hi,v)::rest => (lo,hi,v) :: f05EnvelopeIntervalsFrom (hi+1) rest

public theorem f05EnvelopeIntervals_cover (ends : List (Nat × Nat)) (lo q : Nat)
    (hlo : lo ≤ q) (hend : ∃ hi v, (hi,v) ∈ ends ∧ q ≤ hi) :
    ∃ l h v, (l,h,v) ∈ f05EnvelopeIntervalsFrom lo ends ∧ l ≤ q ∧ q ≤ h := by
  induction ends generalizing lo with
  | nil => simp at hend
  | cons head rest ih =>
    obtain ⟨hi,v⟩ := head
    by_cases h : q ≤ hi
    · exact ⟨lo,hi,v,by simp [f05EnvelopeIntervalsFrom],hlo,h⟩
    · have he : ∃ j w, (j,w) ∈ rest ∧ q ≤ j := by
        obtain ⟨j,w,hw,hj⟩ := hend
        rcases List.mem_cons.mp hw with he | he
        · cases he
          exact (h hj).elim
        · exact ⟨j,w,he,hj⟩
      obtain ⟨l,j,w,hw,hq,hj⟩ := ih (hi+1) (by omega) he
      exact ⟨l,j,w,by simp [f05EnvelopeIntervalsFrom,hw],hq,hj⟩

public theorem f05EnvelopeIntervals_endpoint (ends : List (Nat × Nat)) (lo l h v : Nat)
    (hm : (l,h,v) ∈ f05EnvelopeIntervalsFrom lo ends) : (h,v) ∈ ends := by
  induction ends generalizing lo with
  | nil => simp [f05EnvelopeIntervalsFrom] at hm
  | cons head rest ih =>
    obtain ⟨hi,w⟩ := head
    rw [f05EnvelopeIntervalsFrom, List.mem_cons] at hm
    rcases hm with he | hb
    · cases he
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ hb)

/-- To bound one refinement it suffices to cover opposite ranks by
intervals and bound the opposite envelope at their right endpoints. -/
public theorem f05EnvelopeUpdate_le_of_intervals (H M t U : Nat) (C B : Nat → Nat)
    (bins : List (Nat × Nat × Nat)) (hB : Monotone B)
    (hcover : ∀ q ≤ H, ∃ l h v, (l,h,v) ∈ bins ∧ l ≤ q ∧ q ≤ h)
    (hentries : ∀ l h v, (l,h,v) ∈ bins → B h ≤ v)
    (ht : t < M)
    (hscores : ∀ l h v, (l,h,v) ∈ bins → M-t ≤ v →
      (H : ℤ) - ((M-t : Nat) : ℤ) + (v : ℤ) - (l : ℤ) ≤ (U : ℤ)) :
    f05EnvelopeUpdate H M C B t ≤ U := by
  unfold f05EnvelopeUpdate
  rw [ite_eq_left ht]
  dsimp only
  by_cases he : (f05EligibleEnvelopeRanks H (M-t) B).Nonempty
  · rw [dite_eq_left he]
    apply (min_le_right _ _).trans
    have hb :
        (f05EligibleEnvelopeRanks H (M-t) B).sup' he (fun q => (B q : ℤ)-(q : ℤ)) ≤
          (U : ℤ)-(H : ℤ)+((M-t : Nat) : ℤ) := by
      apply Finset.sup'_le he
      intro q hq
      obtain ⟨hr, hd⟩ := Finset.mem_filter.mp hq
      have hqH := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      obtain ⟨l,h,v,hmem,hl,hh⟩ := hcover q hqH
      have hv : B q ≤ v := (hB hh).trans (hentries l h v hmem)
      have hlim := hscores l h v hmem (hd.trans hv)
      omega
    omega
  · rw [dite_eq_right he]
    exact Nat.zero_le _

/-- A finite certificate for an entire normalized dual envelope.
The endpoint list can be compact; the verifier does not recompute
the opposite envelope at every rank. -/
@[expose] public def f05EnvelopeIntervalPass (H M : Nat) (C B : Nat → Nat)
    (ends : List (Nat × Nat)) : Bool :=
  let bins := f05EnvelopeIntervalsFrom 0 ends
  (ends.any fun e => H ≤ e.1) &&
  (ends.all fun e => B e.1 ≤ e.2) &&
  ((List.range (M+1)).all fun t =>
    decide (M * C t ≤ H * t) ||
    (decide (t < M) && (bins.all fun (l,_,v) =>
      decide (v < M-t) ||
      decide ((H : ℤ) - ((M-t : Nat) : ℤ) + (v : ℤ) - (l : ℤ) ≤ ((H*t/M : Nat) : ℤ)))))

public theorem f05EnvelopeIntervalPass_sound (H M : Nat) (C B : Nat → Nat)
    (ends : List (Nat × Nat)) (hB : Monotone B)
    (hpass : f05EnvelopeIntervalPass H M C B ends = true) (t : Nat) (ht : t ≤ M) :
    M * f05EnvelopeUpdate H M C B t ≤ H * t := by
  simp only [f05EnvelopeIntervalPass, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_range, Nat.lt_succ_iff, Bool.or_eq_true, decide_eq_true_eq] at hpass
  obtain ⟨⟨⟨e,hem,he⟩,hends⟩,hall⟩ := hpass
  rcases hall t ht with hraw | ⟨hsmall,hs⟩
  · exact (Nat.mul_le_mul_left _ (f05EnvelopeUpdate_le H M C B t)).trans hraw
  · have h := f05EnvelopeUpdate_le_of_intervals H M t (H*t/M) C B
      (f05EnvelopeIntervalsFrom 0 ends) hB
      (fun q hq => f05EnvelopeIntervals_cover ends 0 q (Nat.zero_le _) ⟨e.1,e.2,hem,hq.trans he⟩)
      (fun l hi v hm => hends (hi,v) (f05EnvelopeIntervals_endpoint ends 0 l hi v hm))
      hsmall (fun l hi v hm hp => by
        rcases hs (l,hi,v) hm with hj | hj
        · exact False.elim ((Nat.not_lt_of_ge hp) hj)
        · exact hj)
    exact (Nat.mul_le_mul_left _ h).trans (by
      rw [Nat.mul_comm M]
      exact Nat.div_mul_le_self _ _)

/-- An upper bound stored at the first adequate right endpoint. -/
@[expose] public def f05EnvelopeEndpointUpper (fallback : Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => fallback
  | (hi,v)::rest, q => if q ≤ hi then v else f05EnvelopeEndpointUpper fallback rest q

public theorem f05EnvelopeEndpointUpper_ge (C : Nat → Nat) (fallback : Nat)
    (ends : List (Nat × Nat)) (hC : Monotone C) (hfallback : ∀ q, C q ≤ fallback)
    (hends : ∀ e ∈ ends, C e.1 ≤ e.2) (q : Nat) :
    C q ≤ f05EnvelopeEndpointUpper fallback ends q := by
  induction ends with
  | nil => exact hfallback q
  | cons e rest ih =>
    obtain ⟨hi,v⟩ := e
    unfold f05EnvelopeEndpointUpper
    split
    · rename_i h
      exact (hC h).trans (hends (hi,v) List.mem_cons_self)
    · exact ih (fun e he => hends e (List.mem_cons_of_mem _ he))

public theorem f05EnvelopeUpdate_mono_current (H M t : Nat) (C C' B : Nat → Nat)
    (h : C t ≤ C' t) : f05EnvelopeUpdate H M C B t ≤ f05EnvelopeUpdate H M C' B t := by
  unfold f05EnvelopeUpdate
  split
  · dsimp only
    split
    · exact min_le_min_right _ h
    · exact le_rfl
  · exact h

-- Both edge cases used by the boundary replay, and its dual-first order.
example : f05EnvelopeUpdate 3 2 (fun _ => 3) (fun _ => 0) 0 = 0 := by decide
example : f05EnvelopeUpdate 3 2 (fun _ => 3) (fun _ => 0) 2 = 3 := by decide
example :
    (f05EnvelopeRounds 2 2 1 (fun r => if r = 1 then 1 else 0,
      fun r => if r = 0 then 1 else 0)).1 1 = 0 ∧
    (f05EnvelopeRounds 2 2 1 (fun r => if r = 1 then 1 else 0,
      fun r => if r = 0 then 1 else 0)).2 0 = 0 ∧
    f05EnvelopeUpdate 2 2 (fun r => if r = 1 then 1 else 0)
      (fun r => if r = 0 then 1 else 0) 1 = 1 := by
  decide

#print axioms f05LinearKernel_trdeg_add_rank_le
#print axioms f05LinearKernel_genericFiber
#print axioms f05Rank_algebraMap
#print axioms f05CoordinateField_trdeg_ge
#print axioms f05Envelope_fullFiber_incidence
#print axioms f05Envelope_refine_of_opposite
#print axioms f05EnvelopeMatrix_capped
#print axioms f05EnvelopeUpdate_preserves
#print axioms f05EnvelopeRounds_preserve
#print axioms f05EnvelopeTableRounds_correct
#print axioms f05EnvelopeTableRounds_preserve
#print axioms f05EnvelopeMaximum_compress
#print axioms f05EnvelopeUpdate_le_of_intervals
#print axioms f05EnvelopeIntervalPass_sound

end PublicationFormalization.H1053
