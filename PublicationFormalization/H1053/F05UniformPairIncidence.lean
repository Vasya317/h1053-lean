module

public import PublicationFormalization.H1053.F05PairedIncidence
public import PublicationFormalization.H1053.F05CoverTransport
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace PublicationFormalization.H1053

/-- Ordinary projective charts suffice when the constraints are as
numerous as the entire dual target. This treats any mixture of source types. -/
public theorem f05MixedSocleConstraints_avoidLargeRank {K ι : Type*} [Field K] [Infinite K]
    [Fintype ι] [DecidableEq ι] (cap : F06Exponent n) (a : ι → Nat) (u : Nat) :
    let L := F05SocleCoefficientIndex cap u a
    let e : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
    ∃ p : MvPolynomial (Fin (Fintype.card L)) K, p ≠ 0 ∧ (∃ z, MvPolynomial.eval z p ≠ 0) ∧
      ∀ z, MvPolynomial.eval z p ≠ 0 → ∀ w, w ≠ 0 →
        Fintype.card (F06LayerIndex cap u) ≤ (f05MixedSocleConstraints cap a u w).rank →
        (f05MixedSocleConstraints cap a u w).mulVec (z ∘ e.symm) ≠ 0 := by
  classical
  let H := F06LayerIndex cap u
  let σ (j : H) := {i : H // i ≠ j}
  let _ (j : H) : Fintype (σ j) := by dsimp [σ]; infer_instance
  let Q (j t : H) : MvPolynomial (σ j) K := if h : t = j then 1 else MvPolynomial.X ⟨t,h⟩
  apply f05MixedSocleConstraints_genericAvoid_of_charts cap a u _ Q
  intro w hw hlarge
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  let x (i : σ j) := (w j)⁻¹ * w i.val
  refine ⟨j,x,(w j)⁻¹,inv_ne_zero hj,?_,?_⟩
  · intro t
    dsimp only [Q]
    by_cases ht : t = j
    · subst t
      rw [dite_eq_left rfl, map_one, inv_mul_cancel₀ hj]
    · rw [dite_eq_right ht, MvPolynomial.eval_X]
  · have hcard : Fintype.card (σ j) = Fintype.card H - 1 := by
      dsimp only [σ]
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hH : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨j⟩
    change Fintype.card H ≤ _ at hlarge
    omega

private theorem kernelPair {K : Type*} [Field K] (cap : F06Exponent n) (u d : Nat)
    (w : F06LayerIndex cap u → K)
    (h : (f06LayerProductMatrix cap d (u+d) (f06LayerRepresentative cap u w)).rank <
      Fintype.card (F06LayerIndex cap d)) :
    ∃ q : F06LayerIndex cap d → K, q ≠ 0 ∧
      (f06LayerProductMatrix cap u (u+d) (f06LayerRepresentative cap d q)).mulVec w = 0 := by
  let M := f06LayerProductMatrix cap d (u+d) (f06LayerRepresentative cap u w)
  have hnot : ¬ Function.Injective M.mulVec := by
    intro hinj
    have hr : M.rank = Fintype.card (F06LayerIndex cap d) := by
      change Function.Injective M.mulVecLin at hinj
      rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
    change M.rank < Fintype.card (F06LayerIndex cap d) at h
    exact Nat.ne_of_lt h hr
  unfold Function.Injective at hnot
  push Not at hnot
  obtain ⟨x,y,heq,hne⟩ := hnot
  refine ⟨x-y,sub_ne_zero.mpr hne,?_⟩
  have hk : M.mulVec (x-y) = 0 := by rw [Matrix.mulVec_sub,heq,sub_self]
  funext i
  rw [f06LayerProductMatrix_mulVec,mul_comm,← f06LayerProductMatrix_mulVec,show M.mulVec (x-y) = 0 from hk]

/-- A finite union of deficient-source strata is controlled by one exact
pair bound for each possible source degree. All nondeficient vectors use
ordinary projective charts, including when no paired stratum occurs. -/
public theorem f05CoverPoint_of_uniformPairMargins {K ι : Type*} [Field K] [Infinite K]
    [Fintype ι] [DecidableEq ι] (cap : F06Exponent n) (u A : Nat) (a : ι → Nat)
    (ha : ∀ i, a i ≤ A)
    (width : Fintype.card (F06LayerIndex cap u) ≤ ∑ i, Fintype.card (F06LayerIndex cap (a i)))
    (pairBound : ∀ d ≤ A, ∀ (w : F06LayerIndex cap u → K) (q : F06LayerIndex cap d → K),
      w ≠ 0 → q ≠ 0 →
      let M := f06LayerProductMatrix cap u (u+d) (f06LayerRepresentative cap d q)
      M.mulVec w = 0 →
      (Fintype.card (F06LayerIndex cap d)-1)+(Fintype.card (F06LayerIndex cap u)-M.rank-1) <
        (f05MixedSocleConstraints cap a u w).rank) : F05LayerCoverPoint K cap u a := by
  classical
  let L := F05SocleCoefficientIndex cap u a
  let e : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  let bad (d : Fin (A+1)) (w : F06LayerIndex cap u → K) :=
    (f06LayerProductMatrix cap d.val (u+d.val) (f06LayerRepresentative cap u w)).rank <
      Fintype.card (F06LayerIndex cap d.val)
  obtain ⟨p,hp,_,hgood⟩ := f05MixedSocleConstraints_avoidLargeRank (K := K) cap a u
  have hn : ∀ d : Fin (A+1), ∃ p : MvPolynomial (Fin (Fintype.card L)) K, p ≠ 0 ∧
      ∀ z, MvPolynomial.eval z p ≠ 0 → ∀ w, w ≠ 0 → bad d w →
        (f05MixedSocleConstraints cap a u w).mulVec (z ∘ e.symm) ≠ 0 := by
    intro d
    obtain ⟨q,hq,_,hav⟩ := f05MixedSocleConstraints_avoidPairedLayer cap a u d.val (bad d) (by
      intro w hw hb
      obtain ⟨v,hv,hzero⟩ := kernelPair cap u d.val w hb
      exact ⟨v,hv,hzero,pairBound _ (Nat.lt_succ_iff.mp d.isLt) w v hw hv hzero⟩)
    exact ⟨q,hq,hav⟩
  choose qs hqs hav using hn
  have hprod : (p * ∏ d, qs d) ≠ 0 := mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr (fun d _ => hqs d))
  have exist : ∃ z, MvPolynomial.eval z (p * ∏ d, qs d) ≠ 0 := by
    by_contra! hz
    apply hprod
    apply MvPolynomial.funext
    intro z
    simpa only [map_zero] using hz z
  obtain ⟨z,hz⟩ := exist
  rw [map_mul,map_prod] at hz
  obtain ⟨hpz,hzall⟩ := mul_ne_zero_iff.mp hz
  have hqz := Finset.prod_ne_zero_iff.mp hzall
  refine ⟨z ∘ e.symm,fun w hw => ?_⟩
  by_cases hb : ∃ d, bad d w
  · obtain ⟨d,hd⟩ := hb
    exact hav d z (hqz d (Finset.mem_univ _)) w hw hd
  · apply hgood z hpz w hw
    rw [f05MixedSocleConstraints_rank]
    apply width.trans (Finset.sum_le_sum fun i _ => ?_)
    exact Nat.le_of_not_gt fun h => hb ⟨⟨a i,Nat.lt_succ_of_le (ha i)⟩,h⟩

/-- The improved large-dimension proof supplies three losses: the source
rank loss, the target rank loss, and the relative size of the kernel
parameter layer. Their sum below one implies the exact paired-chart budget. -/
public theorem f05PairBudget_of_ratioMargin (H D M qRank wRank : Nat) (α β γ : ℚ)
    (hH : 0 < H) (hD : H ≤ D) (hqLE : qRank ≤ H)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hmargin : α+β+γ < 1)
    (hM : (M : ℚ) ≤ γ*H) (hq : (1-β)*(H : ℚ) ≤ qRank) (hw : (1-α)*(D : ℚ) ≤ wRank) :
    (M-1)+(H-qRank-1) < wRank := by
  have Hpos : (0 : ℚ) < H := by exact_mod_cast hH
  have cover : (H : ℚ) ≤ D := by exact_mod_cast hD
  have coeff : 0 ≤ 1-α := by linarith
  have ht := mul_le_mul_of_nonneg_left cover coeff
  have hs : (β+γ)*(H : ℚ) < (1-α)*(H : ℚ) :=
    mul_lt_mul_of_pos_right (by linarith) Hpos
  have hbound : (M : ℚ)+(H-qRank) < wRank := by nlinarith
  have raw : (M-1)+(H-qRank-1) ≤ M+(H-qRank) :=
    Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _)
  have castRaw : (((M-1)+(H-qRank-1) : Nat) : ℚ) ≤ ((M+(H-qRank) : Nat) : ℚ) := by
    exact_mod_cast raw
  have whole : ((M+(H-qRank) : Nat) : ℚ) < wRank := by
    rw [Nat.cast_add,Nat.cast_sub hqLE]
    exact hbound
  exact_mod_cast castRaw.trans_lt whole

end PublicationFormalization.H1053
