module

public import PublicationFormalization.H1053.TripleRankEnvelope
public import PublicationFormalization.H1053.CappedLayerTensor
public import PublicationFormalization.H1053.HybridFullFiberGlue
public import PublicationFormalization.H1053.ProjectiveAffineScaling
public import PublicationFormalization.H1053.ProjectiveExactBound
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

open scoped BigOperators Matrix

variable {n a b d : Nat} {K : Type} [Field K] [CharZero K]

/-- The hypotheses of the full-fiber proposition, on the actual three
monomial layers. Here the averaging is written from degree b to degree a;
the opposite orientation is the adjoint, not an extra assumption. -/
public structure H1053HybridLaw (cap : F06Exponent n) (a b d : Nat) where
  mass : F06LayerIndex cap b → F06LayerIndex cap a → F06LayerIndex cap d → ℝ
  ν : ℝ
  L : ℝ
  socle : a+b+d=f06Weight cap
  positive : 0 < Fintype.card (F06LayerIndex cap a)
  smaller : Fintype.card (F06LayerIndex cap a) < Fintype.card (F06LayerIndex cap b)
  nonnegative : ∀ y x z, 0 ≤ mass y x z
  top : ∀ y x z, 0 < mass y x z → y.val+x.val+z.val=cap
  first : ∀ y, (∑ x, ∑ z, mass y x z) = 1/(Fintype.card (F06LayerIndex cap b) : ℝ)
  second : ∀ x, (∑ y, ∑ z, mass y x z) = 1/(Fintype.card (F06LayerIndex cap a) : ℝ)
  third : ∀ z, (∑ y, ∑ x, mass y x z) ≤ ν
  zeroLe : 0 ≤ L
  ltOne : L < 1
  contraction : F03UniformAveraging (h1053TripleAverage mass) L
  coverage :
    let M := (Fintype.card (F06LayerIndex cap a) : ℝ)
    let H := (Fintype.card (F06LayerIndex cap b) : ℝ)
    2*ν*M/(1-L) + (2*ν*H/(1-L))/(1-M/H) ≤ 1

public theorem h1053CappedHybrid_affine
    (cap : F06Exponent n) (o : MonomialOrder (Fin n)) (law : H1053HybridLaw cap a b d)
    {E : Type} [Field E] [Algebra K E] (w : F06LayerIndex cap b → E)
    (hw : IntermediateField.adjoin K (Set.range w) = ⊤) (hw0 : w ≠ 0) :
    ((Algebra.trdeg K E).toNat : ℝ) ≤
      (Fintype.card (F06LayerIndex cap b) : ℝ) *
        (f05EnvelopeMatrix (h1053CappedLayerTensor K cap a b (a+b)) w).rank /
        (Fintype.card (F06LayerIndex cap a) : ℝ) := by
  let M := Fintype.card (F06LayerIndex cap a)
  let H := Fintype.card (F06LayerIndex cap b)
  have hH : 0 < H := law.positive.trans law.smaller
  let T := h1053CappedLayerTensor K cap a b (a+b)
  let _ : LinearOrder (F06LayerIndex cap a) :=
    LinearOrder.lift' (fun x => o.toSyn x.val) (o.toSyn.injective.comp Subtype.val_injective)
  refine h1053Hybrid_affine_rank_from_direct T (2*law.ν*(H:ℝ)/(1-law.L))
    (2*law.ν*(M:ℝ)/(1-law.L)) law.positive law.smaller law.coverage ?_ ?_ w hw hw0
  · intro Q _ _ z hz _ s ht
    let _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range z)) Q := by
      rw [← IntermediateField.isAlgebraic_adjoin_iff_top,hz,Algebra.isAlgebraic_iff_isIntegral]
      exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
    dsimp only [s,T] at ht ⊢
    rw [h1053CappedLayerTensor_swap, Nat.add_comm a b] at ht ⊢
    exact h1053TripleRankEnvelope_direct cap o (Nat.add_comm a b ▸ law.socle)
      hH law.positive law.mass law.ν law.L law.zeroLe law.ltOne law.nonnegative law.top
      law.first law.third law.contraction z ht
  · intro Q _ _ z hz _ r ht
    let _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range z)) Q := by
      rw [← IntermediateField.isAlgebraic_adjoin_iff_top,hz,Algebra.isAlgebraic_iff_isIntegral]
      exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
    dsimp only [r,T] at ht ⊢
    rw [h1053CappedLayerTensor_contract] at ht ⊢
    have hAdj := h1053TripleAverage_adjoint law.mass law.L hH law.zeroLe law.first law.second law.contraction
    have hthird (v : F06LayerIndex cap d) :
      (∑ x, ∑ y, law.mass y x v) ≤ law.ν := Finset.sum_comm.trans_le (law.third v)
    exact h1053TripleRankEnvelope_direct cap o law.socle law.positive hH
      (fun x y v => law.mass y x v) law.ν law.L law.zeroLe law.ltOne
      (fun x y v => law.nonnegative y x v)
      (fun x y v hv => by rw [add_comm x.val y.val]; exact law.top y x v hv)
      law.second hthird hAdj z ht

/-- Universal linear pencil in the monomial coefficient coordinates. -/
@[expose] public noncomputable def h1053HybridPencil
    (K : Type) [Field K] (cap : F06Exponent n) (a b : Nat) :
    Matrix (F06LayerIndex cap (a+b)) (F06LayerIndex cap a)
      (MvPolynomial (F06LayerIndex cap b) K) :=
  fun t x => ∑ y, MvPolynomial.C (h1053CappedLayerTensor K cap a b (a+b) t y x) *
    MvPolynomial.X y

omit [CharZero K] in
public theorem h1053HybridPencil_apply
    (cap : F06Exponent n) {F : Type} [Field F] [Algebra K F] (w : F06LayerIndex cap b → F) :
    (h1053HybridPencil K cap a b).map (MvPolynomial.aeval (R := K) w) =
      f05EnvelopeMatrix (h1053CappedLayerTensor K cap a b (a+b)) w := by
  ext t x
  simp [h1053HybridPencil,f05EnvelopeMatrix,Matrix.map_apply,map_sum,map_mul]

/-- Every normalized chart of the exact rank stratum has the manuscript
bound, with the dimension loss of one included. An empty chart has the
bottom value. Otherwise the two conclusions state its integral bound
and that this integer is no greater than the rational manuscript bound. -/
public theorem h1053CappedHybrid_chart_dimension
    (cap : F06Exponent n) (o : MonomialOrder (Fin n)) (law : H1053HybridLaw cap a b d)
    (j : F06LayerIndex cap b) (r : Nat) :
    let M := (Fintype.card (F06LayerIndex cap a) : ℝ)
    let H := (Fintype.card (F06LayerIndex cap b) : ℝ)
    let P := h1053ExactRankPrimeLocus (h1053HybridPencil K cap a b) j r
    IsEmpty P ∨ ∃ e : Nat, Order.krullDim P ≤ (e : WithBot ℕ∞) ∧ (e : ℝ) ≤ H*r/M-1 := by
  classical
  intro M H P
  let B (i : Nat) := ⌊H*i/M⌋₊
  let T := h1053CappedLayerTensor K cap a b (a+b)
  have ha (F : Type) [Field F] [Algebra K F] (w : F06LayerIndex cap b → F)
      (hw0 : w ≠ 0) (hw : IntermediateField.adjoin K (Set.range w)=⊤) :
      (Algebra.trdeg K F).toNat ≤ B (f05EnvelopeMatrix T w).rank :=
    Nat.le_floor (h1053CappedHybrid_affine cap o law w hw hw0)
  have hp (F : Type) [Field F] [Algebra K F] (w : F06LayerIndex cap b → F)
      (hwj : w j=1) (hw : IntermediateField.adjoin K (Set.range w)=⊤)
      (hr : ((h1053HybridPencil K cap a b).map (MvPolynomial.aeval (R := K) w)).rank=r) :
      (Algebra.trdeg K F).toNat+1 ≤ B r := by
    rw [h1053HybridPencil_apply] at hr
    change (f05EnvelopeMatrix T w).rank = r at hr
    simpa only [hr] using h1053ProjectivePoint_bound_of_affine T B ha w j hwj hw
  have hdim := h1053ExactRankLocus_dimension_of_pointBound (h1053HybridPencil K cap a b) j r
    (B r-1) (fun F _ _ w hwj hw hr => by have h := hp F w hwj hw hr; omega)
  by_cases h : 0 < B r
  · right
    refine ⟨B r-1,hdim,?_⟩
    rw [Nat.cast_sub (show 1 ≤ B r from h), Nat.cast_one]
    apply sub_le_sub_right
    exact Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  · left
    refine ⟨fun p => ?_⟩
    -- The normalized point of any prime would have affine degree at least one.
    exact h1053ExactRankLocus_empty_of_zero_affine_bound (h1053HybridPencil K cap a b) j r hp h p

#print axioms h1053CappedHybrid_affine
#print axioms h1053CappedHybrid_chart_dimension

end PublicationFormalization.H1053
