module

public import PublicationFormalization.H1053.F03ConormalCount
public import PublicationFormalization.H1053.F06LefschetzRanks
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

/-- Each multiplier whose product with the leading monomial survives gives
one independent column of the **actual** truncated multiplication map. -/
public theorem f05LeadingMonomial_rankLower (cap : F06Exponent n) (o : MonomialOrder (Fin n))
    (a b : Nat) (P : MvPolynomial (Fin n) K) (hP : P ≠ 0) (hh : P.IsHomogeneous b) :
    Nat.card {j : F06LayerIndex cap a // o.degree P + j.val ≤ cap} ≤
      (f06LayerProductMatrix cap a (a + b) P).rank := by
  classical
  let I := {j : F06LayerIndex cap a // o.degree P + j.val ≤ cap}
  let M := f06LayerProductMatrix cap a (a + b) P
  let R := Submodule.span K (Set.range M.col)
  let ord : LinearOrder (F06LayerIndex cap (a + b)) :=
    LinearOrder.lift' (fun t => o.toSyn t.val) (o.toSyn.injective.comp Subtype.val_injective)
  have hlead : P.coeff (o.degree P) ≠ 0 := o.leadingCoeff_ne_zero_iff.mpr hP
  have hb : f06Weight (o.degree P) = b := by
    rw [f06Weight, ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hh hlead
  let pivot (j : I) : F06LayerIndex cap (a + b) := ⟨o.degree P + j.val.val,
    (f06MemSupport cap _ _).mpr ⟨j.property, by
      rw [f06Weight_add, hb, ((f06MemSupport cap _ a).mp j.val.property).2, Nat.add_comm]⟩⟩
  have hpivot : Function.Injective pivot := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    have e := congrArg Subtype.val he
    change o.degree P + x.val.val = o.degree P + y.val.val at e
    exact add_left_cancel e
  let v (j : I) : R := ⟨M.col j.val, Submodule.subset_span ⟨j.val, rfl⟩⟩
  let Q (j : I) := P * MvPolynomial.monomial j.val.val 1
  have hmono (j : I) : (MvPolynomial.monomial j.val.val (1 : K)) ≠ 0 := by simp
  have hdeg (j : I) : o.degree (Q j) = (pivot j).val := by
    change o.degree (P * MvPolynomial.monomial j.val.val 1) = o.degree P + j.val.val
    rw [o.degree_mul hP (hmono j), o.degree_monomial 1]
    simp
  have hnon (j : I) : R.subtype (v j) (pivot j) ≠ 0 := by
    change (Q j).coeff (pivot j).val ≠ 0
    rw [← hdeg j]
    exact o.leadingCoeff_ne_zero_iff.mpr (mul_ne_zero hP (hmono j))
  have hzero (j : I) (t : F06LayerIndex cap (a + b))
      (ht : o.toSyn (pivot j).val < o.toSyn t.val) : R.subtype (v j) t = 0 := by
    change (Q j).coeff t.val = 0
    apply o.coeff_eq_zero_of_lt
    rw [hdeg]
    exact ht
  have hli : LinearIndependent K v :=
    @f03IndependentLeading K R I (F06LayerIndex cap (a + b)) _ _ _ ord R.subtype pivot v hpivot hnon hzero
  rw [Matrix.rank_eq_finrank_span_cols, Nat.card_eq_fintype_card]
  exact hli.fintype_card_le_finrank

/-- The surviving multipliers are exactly the layer for the cap obtained
by subtracting the leading exponent, so their count is a Hilbert coefficient. -/
public theorem f05LeadingMonomial_residualCap_rankLower (cap : F06Exponent n) (o : MonomialOrder (Fin n))
    (a b : Nat) (P : MvPolynomial (Fin n) K) (hP : P ≠ 0) (hh : P.IsHomogeneous b)
    (hcap : o.degree P ≤ cap) :
    Fintype.card (F06LayerIndex (cap - o.degree P) a) ≤ (f06LayerProductMatrix cap a (a + b) P).rank := by
  classical
  let d := o.degree P
  have hsurv (e : F06Exponent n) : d + e ≤ cap ↔ e ≤ cap - d := by
    constructor
    · intro he i
      have hi := he i
      change d i + e i ≤ cap i at hi
      change e i ≤ cap i - d i
      omega
    · intro he i
      have hi := he i
      change e i ≤ cap i - d i at hi
      change d i + e i ≤ cap i
      have hd : d i ≤ cap i := hcap i
      omega
  have hle : cap - d ≤ cap := tsub_le_self
  let E : {j : F06LayerIndex cap a // d + j.val ≤ cap} ≃ F06LayerIndex (cap - d) a := {
    toFun j := ⟨j.val.val, (f06MemSupport _ _ _).mpr
      ⟨(hsurv _).mp j.property, ((f06MemSupport _ _ _).mp j.val.property).2⟩⟩
    invFun j := by
      have hj := (f06MemSupport _ _ _).mp j.property
      exact ⟨⟨j.val, (f06MemSupport _ _ _).mpr ⟨hj.1.trans hle, hj.2⟩⟩, (hsurv _).mpr hj.1⟩
    left_inv j := by apply Subtype.ext; apply Subtype.ext; rfl
    right_inv j := by apply Subtype.ext; rfl }
  rw [← Fintype.card_congr E, ← Nat.card_eq_fintype_card]
  exact f05LeadingMonomial_rankLower cap o a b P hP hh

end PublicationFormalization.H1053
