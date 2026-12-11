module

public import PublicationFormalization.H1053.QuadBooleanDecomposition
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053.QuadBoolean

open scoped BigOperators

variable {α : Type*} [DecidableEq α] [Fintype α]

@[expose] public def layerOne (t : Nat) : Cube α := fun S => if S.card=t then 1 else 0

omit [Fintype α] [DecidableEq α] in
public theorem layerOne_grade (t : Nat) : (layerOne t : Cube α)∈grade t := by
  intro S hS
  simp [layerOne,hS]

omit [DecidableEq α] in
public theorem dot_layerOne (f : Cube α) (t : Nat) :
    dot f (layerOne t) = ∑ S ∈ (Finset.univ : Finset α).powersetCard t, f S := by
  have hcap : ((Finset.univ : Finset (Finset α)).filter (fun S => S.card=t)) =
      (Finset.univ : Finset α).powersetCard t := by
    ext S
    simp [Finset.subset_univ]
  unfold dot
  simp only [layerOne,mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter,hcap]

omit [DecidableEq α] in
public theorem dot_layerOne_self (t : Nat) : dot (layerOne t : Cube α) (layerOne t) =
    ((Fintype.card α).choose t : ℝ) := by
  rw [dot_layerOne]
  have h : ∀ S ∈ (Finset.univ : Finset α).powersetCard t, (layerOne t : Cube α) S = 1 := by
    intro S hS
    simp [layerOne,(Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl h,Finset.sum_const, nsmul_eq_mul,mul_one,
    Finset.card_powersetCard,Finset.card_univ]

private theorem sum_mem_indicator (S : Finset α) :
    (∑ i : α, if i∈S then (1 : ℝ) else 0) = S.card := by
  rw [Finset.sum_boole]
  rw [show (Finset.univ.filter (fun i : α => i∈S))=S by ext i; simp]

public theorem up_layerOne (t : Nat) : up (layerOne t : Cube α) = ((t : ℝ)+1) • layerOne (t+1) := by
  funext S
  by_cases hS : S.card=t+1
  · rw [up_apply]
    have h : (∑ i : α, (if i∈S then (layerOne t : Cube α) (S.erase i) else 0)) =
        ∑ i : α, if i∈S then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i∈S
      · have he : (S.erase i).card=t := by
          have h := Finset.card_erase_of_mem hi
          omega
        simp [hi,layerOne,he]
      · simp [hi]
    rw [h,sum_mem_indicator,hS]
    simp [layerOne,hS]
  · rw [up_grade (layerOne_grade t) S hS]
    simp [layerOne,hS]

public theorem down_layerOne_succ (t : Nat) :
    down (layerOne (t+1) : Cube α) = ((Fintype.card α : ℝ)-(t : ℝ)) • layerOne t := by
  funext S
  by_cases hS : S.card=t
  · rw [down_apply]
    have h : (∑ i : α, (if i∈S then 0 else (layerOne (t+1) : Cube α) (insert i S))) =
        ∑ i : α, (1-(if i∈S then 1 else 0 : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i∈S
      · simp [hi]
      · have he : (insert i S).card=t+1 := by rw [Finset.card_insert_of_notMem hi,hS]
        simp [hi,layerOne,he]
    rw [h,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
      Finset.card_univ,sum_mem_indicator,hS]
    simp [layerOne,hS]
  · rw [down_grade_succ (layerOne_grade (t+1)) S hS]
    simp [layerOne,hS]

public theorem avgUp_preserves_centered {t : Nat} {f : Cube α} (h : dot f (layerOne t)=0) :
    dot (avgUp t f) (layerOne (t+1))=0 := by
  rw [avgUp,dot_smul_left,up_down_adjoint,down_layerOne_succ,dot_smul_right,h,mul_zero,mul_zero]

public theorem upIter_smul (r : Nat) (a : ℝ) (f : Cube α) : upIter r (a • f)=a • upIter r f := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [upIter,ih,map_smul]

public theorem upIter_layerOne_zero (r : Nat) :
    upIter r (layerOne 0 : Cube α) = (r.factorial : ℝ) • layerOne r := by
  induction r with
  | zero => simp [upIter]
  | succ r ih =>
    simp only [upIter,ih,map_smul,up_layerOne,smul_smul,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one]
    rw [mul_comm (r.factorial : ℝ)]

omit [Fintype α] [DecidableEq α] in
public theorem grade_zero_scalar {f : Cube α} (hf : f∈grade 0) : f=f ∅ • layerOne 0 := by
  funext S
  by_cases hS : S.card=0
  · have h : S=∅ := Finset.card_eq_zero.mp hS
    simp [h,layerOne]
  · simp [hf S hS,layerOne,hS]

#print axioms dot_layerOne_self
#print axioms avgUp_preserves_centered
#print axioms upIter_layerOne_zero

end PublicationFormalization.H1053.QuadBoolean
