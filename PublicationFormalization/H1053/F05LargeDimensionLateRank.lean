module

public import PublicationFormalization.H1053.MonomialCoordinateAvoidance
public import PublicationFormalization.H1053.MonomialLargeDimensionMargin
public import PublicationFormalization.H1053.F05UniformPairIncidence
public import PublicationFormalization.H1053.F05CoverLateRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace PublicationFormalization.H1053

private theorem size_bounds (n B u A : Nat) (hB : 3 ≤ B) (hA : A < u)
    (hsum : u+A = B) (hn : B^2+3*B < 2*n+1) : u ≤ n ∧ 2*u ≤ n ∧ A < n := by
  have twice : 3*B ≤ B^2 := by simpa only [pow_two] using Nat.mul_le_mul_right B hB
  omega

private theorem sourceZeroRank {K : Type*} [Field K] (cap : F06Exponent n) (u : Nat)
    (w : F06LayerIndex cap u → K) (hw : w ≠ 0) :
    (f06LayerProductMatrix cap 0 (u+0) (f06LayerRepresentative cap u w)).rank = 1 := by
  have h := f05QuadraticMixedConstraints_rank cap u 0 0 1 w hw
  rw [f05MixedSocleConstraints_rank] at h
  simp only [Fintype.sum_sum_type,Fintype.sum_empty,Fin.sum_univ_one,Nat.zero_add,Nat.zero_mul] at h
  exact h

/-- The arbitrary-cap incidence argument under the exact strict ratio
criterion (7), independently of the sufficient T1 threshold. -/
public theorem f05Cover_of_coordinateRatios {K ι : Type*} [Field K] [Infinite K]
    [Fintype ι] [DecidableEq ι] (cs : List Nat) (u A : Nat) (a : ι → Nat)
    (hcap : ∀ x ∈ cs, 1 ≤ x) (hm : 2*u ≤ cs.sum)
    (hAu : A < u) (hun : u ≤ cs.length) (hAn : A < cs.length)
    (hratio : (u : ℚ)*A/((cs.length : ℚ)-A+1) +
      (A : ℚ)*u/((cs.length : ℚ)-u+1) + ((A : ℚ)+1)/((cs.length : ℚ)-A) < 1)
    (ha : ∀ i, a i ≤ A)
    (hwidth : let cap := exponentOfList cs.length cs
      Fintype.card (F06LayerIndex cap u) ≤ ∑ i, Fintype.card (F06LayerIndex cap (a i))) :
    F05LayerCoverPoint K (exponentOfList cs.length cs) u a := by
  classical
  let n := cs.length
  let cap := exponentOfList cs.length cs
  let H := Fintype.card (F06LayerIndex cap u)
  let D := ∑ i, Fintype.card (F06LayerIndex cap (a i))
  let α : ℚ := (u : ℚ)*A/(n-A+1)
  let β : ℚ := (A : ℚ)*u/(n-u+1)
  let γ : ℚ := (A+1 : ℚ)/(n-A)
  have hc : ∀ i, 1 ≤ cap i := by
    intro i
    simpa [cap,exponentOfList,List.getElem?_eq_getElem i.isLt] using hcap cs[i.val] (List.getElem_mem i.isLt)
  have denA : (0 : ℚ) < (n : ℚ)-A := sub_pos.mpr (by exact_mod_cast hAn)
  have denU : (0 : ℚ) < (n : ℚ)-u+1 := by
    have hr : (u : ℚ) ≤ n := by exact_mod_cast hun
    linarith
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hγ : 0 ≤ γ := by dsimp only [γ]; positivity
  have hsumrat : α+β+γ < 1 := hratio
  let o : MonomialOrder (Fin n) := MonomialOrder.lex
  have hM (d : Nat) (hd : d ≤ A) : (Fintype.card (F06LayerIndex cap d) : ℚ) ≤ γ*H := by
    have hda : f06PowerCount cs d ≤ f06PowerCount cs A :=
      f06PowerCount_monotoneToMirror cs hd (by omega)
    have hInt := f05SmallLayer_relativeToTarget cs A u hcap hAu hm
    have hle : f06PowerCount cs d * (n-A) ≤ f06PowerCount cs u*(A+1) :=
      (Nat.mul_le_mul_right _ hda).trans hInt
    have hrat : (f06PowerCount cs d : ℚ)*((n : ℚ)-A) ≤ (f06PowerCount cs u : ℚ)*(A+1) := by
      have hCast : ((f06PowerCount cs d * (n-A) : Nat) : ℚ) ≤
          ((f06PowerCount cs u * (A+1) : Nat) : ℚ) := by exact_mod_cast hle
      have hAn' : A ≤ n := hAn.le
      rw [Nat.cast_mul,Nat.cast_sub hAn',Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hCast
      exact hCast
    dsimp only [γ,H,cap]
    rw [f06BaselineLayer_card,f06BaselineLayer_card]
    apply (le_div_iff₀ denA).mpr at hrat
    simpa only [div_mul_eq_mul_div,mul_comm] using hrat
  have hq (d : Nat) (hd : d ≤ A) (q : F06LayerIndex cap d → K) (hq : q ≠ 0) :
      (1-β)*(H : ℚ) ≤ ((f06LayerProductMatrix cap u (u+d) (f06LayerRepresentative cap d q)).rank : ℚ) := by
    have hdq : (d : ℚ) ≤ A := by exact_mod_cast hd
    have hloss : (d : ℚ)*u/((n : ℚ)-u+1) ≤ β :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdq (by positivity)) denU.le
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hloss 1) (by positivity)).trans
      (f05LayerRepresentative_coordinateRank cap o u d (by omega) hun q hq hc)
  have hw (w : F06LayerIndex cap u → K) (hw : w ≠ 0) :
      (1-α)*(D : ℚ) ≤ ((f05MixedSocleConstraints cap a u w).rank : ℚ) := by
    rw [f05MixedSocleConstraints_rank]
    dsimp only [D]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    let d := a i
    change (1-α)*(Fintype.card (F06LayerIndex cap d) : ℚ) ≤
      ((f06LayerProductMatrix cap d (u+d) (f06LayerRepresentative cap u w)).rank : ℚ)
    have hd : d ≤ A := ha i
    by_cases hzero : d = 0
    · rw [hzero,sourceZeroRank cap u w hw]
      have cardZero : Fintype.card (F06LayerIndex cap 0) = 1 := by
        dsimp only [cap]
        rw [f06BaselineLayer_card]
        simpa only [Nat.sub_zero,f06BaselineCount_socle] using
          (f06PowerCount_symmetric cs 0 (Nat.zero_le cs.sum)).symm
      rw [cardZero,Nat.cast_one,mul_one]
      linarith
    · have dens : (0 : ℚ) < (n : ℚ)-A+1 := by linarith
      have hda : (d : ℚ) ≤ A := by exact_mod_cast hd
      have hscale := div_le_div_of_nonneg_left (show 0 ≤ (u : ℚ)*d by positivity) dens
        (show (n : ℚ)-A+1 ≤ n-d+1 by linarith)
      have hnum := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hda (show 0 ≤ (u : ℚ) by positivity)) dens.le
      have hloss : (u : ℚ)*d/((n : ℚ)-d+1) ≤ α := hscale.trans hnum
      have h0 : 0 < d := Nat.pos_of_ne_zero hzero
      have hr := f05LayerRepresentative_coordinateRank cap o d u h0 (hd.trans hAn.le) w hw hc
      rw [Nat.add_comm d u] at hr
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hloss 1) (by positivity)).trans hr
  apply f05CoverPoint_of_uniformPairMargins cap u A a ha hwidth
  intro d hd w q hw0 hq0 M _
  have hH : 0 < H := by
    obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra! he
      exact hw0 (funext he)
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  exact f05PairBudget_of_ratioMargin H D _ _ _ α β γ hH hwidth
    (Matrix.rank_le_card_width _) hβ hγ hsumrat (hM d hd) (hq d hd q hq0) (hw w hw0)

/-- The same cover under the explicit sufficient dimension threshold T1. -/
public theorem f05LargeDimensionCover {K ι : Type*} [Field K] [Infinite K]
    [Fintype ι] [DecidableEq ι] (cs : List Nat) (B u A : Nat) (a : ι → Nat)
    (hcap : ∀ x ∈ cs, 1 ≤ x) (hm : 2*u ≤ cs.sum)
    (hB : 3 ≤ B) (hA : 0 < A) (hAu : A < u) (hsum : u+A = B)
    (hn : B^2+3*B < 2*cs.length+1) (ha : ∀ i, a i ≤ A)
    (hwidth : let cap := exponentOfList cs.length cs
      Fintype.card (F06LayerIndex cap u) ≤ ∑ i, Fintype.card (F06LayerIndex cap (a i))) :
    F05LayerCoverPoint K (exponentOfList cs.length cs) u a := by
  obtain ⟨hun,_,hAn⟩ := size_bounds cs.length B u A hB hAu hsum hn
  exact f05Cover_of_coordinateRatios cs u A a hcap hm hAu hun hAn
    (by simpa only [mul_comm,add_comm] using
      h1053_monomialImprovedDimensionMargin cs.length B u A hB hA hAu hsum hn) ha hwidth

/-- The exact rational criterion gives maximal rank at every width,
via the same direct-column padding as the T1 theorem. -/
public theorem f05LateRank_of_coordinateRatios {K ι : Type*} [Field K] [Infinite K]
    [Fintype ι] [DecidableEq ι] (cs : List Nat) (u A : Nat) (a : ι → Nat)
    (hcap : ∀ x ∈ cs, 1 ≤ x) (hm : 2*u ≤ cs.sum)
    (hAu : A < u) (hun : u ≤ cs.length) (hAn : A < cs.length)
    (hratio : (u : ℚ)*A/((cs.length : ℚ)-A+1) +
      (A : ℚ)*u/((cs.length : ℚ)-u+1) + ((A : ℚ)+1)/((cs.length : ℚ)-A) < 1)
    (ha : ∀ i, a i ≤ A) :
    F06LateRankWitness K cs (fun i => u+a i) (cs.sum-u) := by
  apply f05LateRankWitness_of_completedCover cs u a (by omega) (fun i => by have := ha i; omega)
  intro h cap hw
  apply f05Cover_of_coordinateRatios (K := K) cs u A (f05AppendDirectMultipliers a h)
    hcap hm hAu hun hAn hratio
  · rintro (i|i)
    · exact ha i
    · exact Nat.zero_le _
  · dsimp only at ⊢
    rw [← Fintype.card_sigma,f05AppendDirectColumnCard]
    exact hw

/-- At T1 all middle late layers have the exact maximal rank, both
below and above target width, for arbitrary positive monomial caps. -/
public theorem f05LargeDimensionLateRank {K ι : Type*} [Field K] [Infinite K]
    [Fintype ι] [DecidableEq ι] (cs : List Nat) (B u A : Nat) (a : ι → Nat)
    (hcap : ∀ x ∈ cs, 1 ≤ x) (hm : 2*u ≤ cs.sum) (_hN : B ≤ cs.sum)
    (hB : 3 ≤ B) (hA : 0 < A) (hAu : A < u) (hsum : u+A = B)
    (hn : B^2+3*B < 2*cs.length+1) (ha : ∀ i, a i ≤ A) :
    F06LateRankWitness K cs (fun i => u+a i) (cs.sum-u) := by
  obtain ⟨hun,_,hAn⟩ := size_bounds cs.length B u A hB hAu hsum hn
  exact f05LateRank_of_coordinateRatios cs u A a hcap hm hAu hun hAn
    (by simpa only [mul_comm,add_comm] using
      h1053_monomialImprovedDimensionMargin cs.length B u A hB hA hAu hsum hn) ha

/-- Full positive-truncation formula for the fixed monomial complete
intersection at threshold T1. The declared maximum need not be attained;
the finite indexed list may be empty or contain repeated degrees. -/
public theorem f06GenericHilbertSeries_largeDimension {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (cs : List Nat) (b : ι → Nat) (B : Nat)
    (hc : ∀ x ∈ cs, 1 ≤ x) (hB : 3 ≤ B) (hb : ∀ i, b i ≤ B)
    (hn : B^2+3*B < 2*cs.length+1) :
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum-b i
    ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum-b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  classical
  have hLen (xs : List Nat) (hx : ∀ x ∈ xs, 1 ≤ x) : xs.length ≤ xs.sum := by
    induction xs with
    | nil => decide
    | cons a as ih =>
      simpa only [List.length_cons,List.sum_cons,Nat.add_comm] using
        Nat.add_le_add (hx a (List.mem_cons_self ..)) (ih fun x hm => hx x (List.mem_cons_of_mem _ hm))
  have htotal := hLen cs hc
  have hsq : 3*B ≤ B^2 := by simpa only [pow_two] using Nat.mul_le_mul_right B hB
  have hN : 2*B < cs.sum := by omega
  dsimp only
  by_cases hempty : (Finset.univ : Finset ι).Nonempty
  · let C := Finset.univ.sup b
    have hCb (i : ι) : b i ≤ C := Finset.le_sup (f := b) (Finset.mem_univ i)
    have hCB : C ≤ B := Finset.sup_le (fun i _ => hb i)
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ hempty b
    apply f06GenericHilbertSeries_of_middleWitnesses cs b C (by omega) hCb ⟨i,hi.symm⟩
    intro u hlo hup _
    let A := C-u
    have hCn : C^2+3*C < 2*cs.length+1 :=
      lt_of_le_of_lt (Nat.add_le_add (pow_le_pow_left₀ (Nat.zero_le _) hCB 2)
        (Nat.mul_le_mul_left _ hCB)) hn
    apply f06LateRankWitness_add_inactive cs b u (by omega)
    let a (j : {j // u ≤ b j}) := b j.val-u
    have ha (j : {j // u ≤ b j}) : a j ≤ A := Nat.sub_le_sub_right (hCb j.val) u
    have hb' : (fun (j : {j // u ≤ b j}) => u+a j) = (fun j => b j.val) := by
      funext j
      exact Nat.add_sub_of_le j.property
    rw [← hb']
    exact f05LargeDimensionLateRank cs C u A a hc (by omega) (by omega) (by omega)
      (by dsimp only [A]; omega) (by dsimp only [A]; omega) (by dsimp only [A]; omega) hCn ha
  · exact f06GenericHilbertSeries_boundedByTwo cs b 0 (by omega)
      (fun i => False.elim (hempty ⟨i,Finset.mem_univ _⟩)) (by decide)

end PublicationFormalization.H1053
