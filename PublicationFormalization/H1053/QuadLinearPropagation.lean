module

public import PublicationFormalization.H1053.QuadLinearBoundary
public import PublicationFormalization.H1053.F05RankStratumDimension
import PublicationFormalization.H1053.F05CubicWindows
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]

/-- Embed an arbitrary coefficient field in the computation at the exact
minimal number of variables. Zero-capacity coordinates do not contribute
new monomials, coefficients, or ranks. -/
public theorem quadLinear_boundary_caps {n a u : Nat} (ha : 1≤a) (hau : a<u)
    (A : F06Exponent n) (hA : ∀ i, A i≤1) (hN : f06Weight A=quadLinearN a u)
    (w : F06LayerIndex A u → L) :
    Fintype.card (F06LayerIndex A a)*f05CoefficientTrdeg K w ≤
      Fintype.card (F06LayerIndex A u)*
        (f06LayerProductMatrix A a (a+u) (f06LayerRepresentative A u w)).rank := by
  classical
  obtain ⟨p,s,e,hcap,hzero,hw⟩ := f05MixedCap_realizes A (fun i => (hA i).trans (by decide))
  have hp : p=0 := by
    by_contra he
    let j : Fin p := ⟨0,Nat.pos_of_ne_zero he⟩
    have hc := hA (e (j.castAdd s))
    rw [hcap,f05MixedCap_left] at hc
    omega
  subst p
  have hs : 0+s=quadLinearN a u := by omega
  have heq : ∀ i, A (e i)=f05SquarefreeCap (0+s) i := by
    intro i
    rw [hcap,f05SquarefreeCap_apply]
    refine Fin.addCases (fun j => Fin.elim0 j) (fun j => ?_) i
    exact f05MixedCap_right j
  clear hcap
  generalize hb : 0+s = N at e heq hzero hs
  clear hb
  subst N
  let C := f05SquarefreeCap (quadLinearN a u)
  let E := f05CapBoxLayerEquiv e C A heq hzero
  let v := w ∘ E u
  let P := IntermediateField.adjoin K (Set.range v)
  let vP := f05AdjoinedPoint K v
  let M (i : F06LayerIndex C (a+u)) (j : F06LayerIndex C u) (q : F06LayerIndex C a) : K :=
    if j.val+q.val=i.val then 1 else 0
  have hr : (f05EnvelopeMatrix M vP).rank=(f05EnvelopeMatrix M v).rank := by
    rw [← f05Rank_algebraMap (L:=L) (f05EnvelopeMatrix M vP),f05EnvelopeMatrix_algebraMap]
    rfl
  simp only [M,f05EnvelopeMatrix_capped] at hr
  have ht : (Algebra.trdeg K P).toNat=f05CoefficientTrdeg K w := by
    have hex := trdeg_add_eq K (Algebra.adjoin K (Set.range v)) (A := P)
    rw [trdeg_eq_zero (R := Algebra.adjoin K (Set.range v)) (A := P),add_zero] at hex
    unfold f05CoefficientTrdeg
    rw [← (E u).surjective.range_comp w]
    exact congrArg Cardinal.toNat hex.symm
  have hh := quadLinear_boundary_normalized (K:=K) ha hau vP (f05AdjoinedPoint_generates v)
  change (quadLinearN a u).choose a*(Algebra.trdeg K P).toNat≤(quadLinearN a u).choose u*
    (f06LayerProductMatrix C a (a+u) (f06LayerRepresentative C u vP)).rank at hh
  rw [ht,hr,← f05SquarefreeIndex_card (quadLinearN a u) a,
    ← f05SquarefreeIndex_card (quadLinearN a u) u] at hh
  rw [Fintype.card_congr (E a),Fintype.card_congr (E u)] at hh
  rwa [f05CapBoxProductMatrix_rank e C A heq hzero u a (a+u) w] at hh

/-- A squarefree box loses exactly one active coordinate at each proper
projection. Thus the single minimal boundary suffices for every larger
number of variables, with the true rank and actual coefficient field. -/
public theorem quadLinear_rankSublevel_all {n a u : Nat} (ha : 1≤a) (hau : a<u)
    (A : F06Exponent n) (hA : ∀ i, A i≤1) (hbase : quadLinearN a u≤f06Weight A)
    (m r : Nat) (w : F06LayerIndex A u → L) (hw : w∈F05NormalizedRankSublevel L A a u r m) :
    m*f05CoefficientTrdeg K w≤r*Fintype.card (F06LayerIndex A u) := by
  classical
  generalize hN : f06Weight A = N at hbase
  have hB : quadLinearN a u=2*(u+a)+1 := rfl
  induction N using Nat.strong_induction_on generalizing A with
  | ind N ih =>
    by_cases hzero : N=quadLinearN a u
    · let M := Fintype.card (F06LayerIndex A a)
      let H := Fintype.card (F06LayerIndex A u)
      let R := (f06LayerProductMatrix A a (a+u) (f06LayerRepresentative A u w)).rank
      let T := f05CoefficientTrdeg K w
      have hpos : 0<M := by
        dsimp only [M]
        rw [f05LayerCard_ofFn]
        apply f06BaselineCount_positive
        rw [List.sum_ofFn,← f06Weight]
        omega
      have h := quadLinear_boundary_caps (K:=K) ha hau A hA (hN.trans hzero) w
      have hr : R*m≤r*M := hw
      apply Nat.le_of_mul_le_mul_left _ hpos
      calc
        M*(m*T) = (M*T)*m := by ac_rfl
        _ ≤ (H*R)*m := Nat.mul_le_mul_right _ h
        _ = H*(R*m) := Nat.mul_assoc ..
        _ ≤ H*(r*M) := Nat.mul_le_mul_left _ hr
        _ = M*(r*H) := by ac_rfl
    · apply f05RankPoint_trdeg_projection_step A u r m (by omega) w
      intro q hq
      have ht := (memProperChainProjections (fun i => A i) q).mp hq
      let S := f05ShortenExponent A q.1 q.2
      have hsq : A q.1-q.2=1 := by have hh := hA q.1; omega
      have hS : f06Weight S=N-1 := by
        change (∑ i, S i)=N-1
        rw [f05ShortenExponent_to_counting,shortenedCapacity_sum (fun i => A i) q hq,←f06Weight,hN,hsq]
      let hle := f05ShortenExponent_le A q.1 q.2 ht.le
      let wp := f05LayerRestrictOfLE S A hle u w
      have hwp := f05RankSublevel_mapsToShortening A q.1 q.2 a u r m ht.le hw
      have hs : ∀ i, S i≤1 := fun i => (hle i).trans (hA i)
      exact ih (N-1) (by omega) S hs wp hwp hS (by omega)

/-- Same result for the exact normalized rank of a point. -/
public theorem quadLinear_pointRatio_all {n a u : Nat} (ha : 1≤a) (hau : a<u)
    (A : F06Exponent n) (hA : ∀ i, A i≤1) (hbase : quadLinearN a u≤f06Weight A)
    (w : F06LayerIndex A u → L) :
    Fintype.card (F06LayerIndex A a)*f05CoefficientTrdeg K w≤Fintype.card (F06LayerIndex A u)*
      (f06LayerProductMatrix A a (a+u) (f06LayerRepresentative A u w)).rank := by
  let r := (f06LayerProductMatrix A a (a+u) (f06LayerRepresentative A u w)).rank
  rw [Nat.mul_comm (Fintype.card (F06LayerIndex A u))]
  exact quadLinear_rankSublevel_all ha hau A hA hbase _ r w (by exact Nat.le_refl _)

#print axioms quadLinear_boundary_caps
#print axioms quadLinear_rankSublevel_all
#print axioms quadLinear_pointRatio_all

end PublicationFormalization.H1053
