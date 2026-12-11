module

public import PublicationFormalization.H1053.F05RankLocusEquations
public import Mathlib.Algebra.MvPolynomial.Funext
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

universe k r i t

private theorem envelopeMinor_aeval {K L ρ ι τ : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype ι] (a : ρ → ι → τ → K) (x : ι → L)
    {n : Nat} (rows : Fin n → ρ) (cols : Fin n → τ) :
    MvPolynomial.aeval x ((f05PolynomialEnvelopeMatrix a).submatrix rows cols).det =
      ((f05EnvelopeMatrix a x).submatrix rows cols).det := by
  rw [show MvPolynomial.aeval x _ = (MvPolynomial.aeval x).toRingHom _ from rfl,
    RingHom.map_det]
  exact congrArg (fun M : Matrix ρ τ L => (M.submatrix rows cols).det)
    (f05PolynomialEnvelopeMatrix_aeval a x)

private theorem specializeFullColumnRank {K L ρ ι τ : Type*}
    [Field K] [Infinite K] [Field L] [Algebra K L] [Fintype ρ] [Fintype ι] [Fintype τ]
    (a : ρ → ι → τ → K) (x : ι → L) (hfull : (f05EnvelopeMatrix a x).rank = Fintype.card τ) :
    ∃ y : ι → K, (f05EnvelopeMatrix a y).rank = Fintype.card τ := by
  obtain ⟨rows,cols,hminor⟩ := f05Rank_has_maximalMinor (f05EnvelopeMatrix a x)
  let p := ((f05PolynomialEnvelopeMatrix a).submatrix rows cols).det
  have hp : p≠0 := by
    intro he
    apply hminor
    rw [←envelopeMinor_aeval a x rows cols]
    change MvPolynomial.aeval x p = 0
    rw [he,map_zero]
  obtain ⟨y,hy⟩ : ∃ y : ι → K, MvPolynomial.eval y p ≠ 0 := by
    by_contra! he
    apply hp
    apply MvPolynomial.funext
    intro y
    rw [he y,map_zero]
  have hyd : ((f05EnvelopeMatrix a y).submatrix rows cols).det≠0 := by
    rw [←envelopeMinor_aeval a y rows cols]
    exact hy
  have hl := Matrix.rank_submatrix_le (f05EnvelopeMatrix a y) rows cols
  rw [Matrix.rank_of_det_ne_zero hyd,Fintype.card_fin,hfull] at hl
  exact ⟨y,le_antisymm (Matrix.rank_le_card_width _) hl⟩

/-- If the rank of the constraints at every nonzero opposite point
covers the affine dimension of its coefficients, then some ground-field
point gives an injective contraction. A positive kernel would supply a
generic fiber and make the dimension inequality strict in the wrong
direction. Infinitude is used only to specialize a nonzero polynomial
minor back to the ground field. -/
public theorem f05Bilinear_fullColumnRank_of_cost {K : Type k}
    {ρ : Type r} {ι : Type i} {τ : Type t}
    [Field K] [CharZero K] [Infinite K] [Fintype ρ] [Fintype ι] [Fintype τ] [LinearOrder τ]
    (a : ρ → ι → τ → K)
    (bound : ∀ (L : Type (max k i t)) [Field L] [Algebra K L] (z : τ → L), z≠0 →
      IntermediateField.adjoin K (Set.range z) = ⊤ →
      (Algebra.trdeg K L).toNat ≤ (f05EnvelopeMatrix (fun r j k => a r k j) z).rank) :
    ∃ x : ι → K, (f05EnvelopeMatrix a x).rank = Fintype.card τ := by
  classical
  let P := MvPolynomial ι K
  let G := FractionRing P
  let v (i : ι) : G := algebraMap P G (MvPolynomial.X i)
  let E := IntermediateField.adjoin K (Set.range v)
  let x := f05AdjoinedPoint K v
  have hi : AlgebraicIndependent K v :=
    (MvPolynomial.algebraicIndependent_X ι K).map'
      (f := IsScalarTower.toAlgHom K P G) (IsFractionRing.injective P G)
  have hdim : Fintype.card ι ≤ (Algebra.trdeg K E).toNat :=
    f05CoordinateField_trdeg_ge (K := K) (F := K) v id (by simpa only [Function.comp_id] using hi)
  have hx : IntermediateField.adjoin K (Set.range x) = ⊤ := f05AdjoinedPoint_generates v
  have hfull : (f05EnvelopeMatrix a x).rank = Fintype.card τ := by
    apply le_antisymm (Matrix.rank_le_card_width _)
    by_contra! hs
    obtain ⟨z,hz,hgen,_,hf⟩ := f05Envelope_fullFiber_incidence a x hx hs
    have hne : f05AdjoinedPoint K z ≠ 0 := by
      intro he
      apply hz
      funext i
      exact congrArg Subtype.val (congrFun he i)
    have hle := bound _ (f05AdjoinedPoint K z) hne hgen
    change (Algebra.trdeg K E).toNat + (Fintype.card τ-(f05EnvelopeMatrix a x).rank) +
      (f05EnvelopeMatrix (fun r j k => a r k j) (f05AdjoinedPoint K z)).rank ≤
      (Algebra.trdeg K (IntermediateField.adjoin K (Set.range z))).toNat + Fintype.card ι at hf
    omega
  exact specializeFullColumnRank a x hfull

#print axioms f05Bilinear_fullColumnRank_of_cost

end PublicationFormalization.H1053
