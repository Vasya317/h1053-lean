module

public import PublicationFormalization.H1053.F05SquarefreeRankPointEnvelope
public import PublicationFormalization.H1053.F05CapBoxReindex
public import PublicationFormalization.H1053.F05LeadingLayerRank
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

public theorem f05SquarefreeIndex_card (n d : Nat) :
    Fintype.card (F06LayerIndex (f05SquarefreeCap n) d)=n.choose d := by
  rw [Fintype.card_congr (f05SquarefreeLayerEquiv n d), Fintype.card_coe]
  simp [f05SquarefreeLayer]

private theorem boolean_layer_card {n : Nat} (A : F06Exponent n) (hA : ∀ i, A i≤1)
    (d : Nat) : Fintype.card (F06LayerIndex A d)=(f06Weight A).choose d := by
  obtain ⟨p,s,e,hcap,hzero,hw⟩ := f05MixedCap_realizes A (fun i => (hA i).trans (by decide))
  have hp : p=0 := by
    by_contra he
    let j : Fin p := ⟨0, Nat.pos_of_ne_zero he⟩
    have h := hA (e (j.castAdd s))
    rw [hcap,f05MixedCap_left] at h
    omega
  subst p
  have heq : ∀ i, A (e i)=f05SquarefreeCap (0+s) i := by
    intro i
    rw [hcap,f05SquarefreeCap_apply]
    refine Fin.addCases (fun j => Fin.elim0 j) (fun j => ?_) i
    exact f05MixedCap_right j
  rw [←Fintype.card_congr (f05CapBoxLayerEquiv e _ A heq hzero d),f05SquarefreeIndex_card,hw]

/-- Every nonzero coefficient point has at least the rank of a leading
squarefree monomial, using the actual multiplication matrix. -/
public theorem f05SquarefreeNonzeroRank {K : Type*} [Field K] {n a b : Nat}
    (o : MonomialOrder (Fin n)) (w : F06LayerIndex (f05SquarefreeCap n) b → K) (hw : w≠0) :
    (n-b).choose a ≤ (f06LayerProductMatrix (f05SquarefreeCap n) a (a+b)
      (f06LayerRepresentative (f05SquarefreeCap n) b w)).rank := by
  let cap := f05SquarefreeCap n
  let P := f06LayerRepresentative cap b w
  have hP : P≠0 := f05Rep_ne_zero cap b w hw
  have hmem := f05RepSupport_mem cap b w (o.degree P) ((o.degree_mem_support_iff P).2 hP)
  obtain ⟨hcap,hwt⟩ := (f06MemSupport _ _ _).mp hmem
  have hb (i : Fin n) : (cap-o.degree P) i≤1 := by
    rw [Finsupp.tsub_apply]
    exact (Nat.sub_le _ _).trans_eq (f05SquarefreeCap_apply n i)
  have ht : f06Weight (cap-o.degree P)=n-b := by
    rw [f06WeightSub _ _ hcap,hwt]
    exact congrArg (fun x : Nat => x-b) (f05SquarefreeCap_weight n)
  have hm := f05LeadingMonomial_residualCap_rankLower cap o a b P hP
    (f06LayerRepresentative_homogeneous cap b w) hcap
  rw [boolean_layer_card _ hb,ht] at hm
  exact hm

#print axioms f05SquarefreeNonzeroRank

end PublicationFormalization.H1053
