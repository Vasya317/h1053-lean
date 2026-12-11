module

public import PublicationFormalization.H1053.QuadLinearSecondMoment
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

open scoped BigOperators

namespace QuadBoolean

variable {α : Type*} [DecidableEq α]

public abbrev Cube (α : Type*) := Finset α → ℝ

@[expose] public def coordUp (i : α) : Cube α →ₗ[ℝ] Cube α where
  toFun f S := if i ∈ S then f (S.erase i) else 0
  map_add' f g := by funext S; by_cases h : i ∈ S <;> simp [h]
  map_smul' a f := by funext S; by_cases h : i ∈ S <;> simp [h]

@[expose] public def coordDown (i : α) : Cube α →ₗ[ℝ] Cube α where
  toFun f S := if i ∈ S then 0 else f (insert i S)
  map_add' f g := by funext S; by_cases h : i ∈ S <;> simp [h]
  map_smul' a f := by funext S; by_cases h : i ∈ S <;> simp [h]

public theorem coordUp_apply (i : α) (f : Cube α) (S : Finset α) :
    coordUp i f S = (if i ∈ S then f (S.erase i) else 0) := rfl

public theorem coordDown_apply (i : α) (f : Cube α) (S : Finset α) :
    coordDown i f S = (if i ∈ S then 0 else f (insert i S)) := rfl

private theorem coord_offDiagonal (i j : α) (hne : i≠j) (f : Cube α) (S : Finset α) :
    coordDown i (coordUp j f) S = coordUp j (coordDown i f) S := by
  rw [coordDown_apply,coordUp_apply]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [hi,hj,hne,Ne.symm hne,coordUp_apply,coordDown_apply,Finset.erase_insert_of_ne]

private theorem coord_diagonal (i : α) (f : Cube α) (S : Finset α) :
    coordDown i (coordUp i f) S - coordUp i (coordDown i f) S =
      (1-2*(if i∈S then 1 else 0 : ℝ))*f S := by
  simp only [coordDown_apply,coordUp_apply]
  by_cases hi : i∈S
  · simp [hi,Finset.insert_erase hi]
    ring
  · simp [hi,Finset.erase_insert hi]

variable [Fintype α]

@[expose] public noncomputable def up : Cube α →ₗ[ℝ] Cube α := ∑ i : α, coordUp i
@[expose] public noncomputable def down : Cube α →ₗ[ℝ] Cube α := ∑ i : α, coordDown i

public theorem up_apply (f : Cube α) (S : Finset α) :
    up f S = ∑ i : α, (if i∈S then f (S.erase i) else 0) := by
  simp only [up,LinearMap.sum_apply,Finset.sum_apply,coordUp_apply]

public theorem down_apply (f : Cube α) (S : Finset α) :
    down f S = ∑ i : α, (if i∈S then 0 else f (insert i S)) := by
  simp only [down,LinearMap.sum_apply,Finset.sum_apply,coordDown_apply]

/-- Direct coordinate proof of the Boolean inclusion-operator commutator.
Terms on different coordinates cancel, leaving the cardinality difference. -/
public theorem commutator (f : Cube α) (S : Finset α) :
    down (up f) S-up (down f) S = ((Fintype.card α : ℝ)-2*(S.card : ℝ))*f S := by
  have hu : up (down f) S = ∑ i : α, ∑ j : α, coordUp j (coordDown i f) S := by
    simp only [up,down,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  have hd : down (up f) S = ∑ i : α, ∑ j : α, coordDown i (coordUp j f) S := by
    simp only [up,down,LinearMap.sum_apply,map_sum,Finset.sum_apply]
    exact Finset.sum_comm
  rw [hu,hd,← Finset.sum_sub_distrib]
  have h (i : α) : (∑ j : α, coordDown i (coordUp j f) S) - (∑ j : α, coordUp j (coordDown i f) S) =
      (1-2*(if i∈S then 1 else 0 : ℝ))*f S := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · exact coord_diagonal i f S
    · intro j _ hj
      rw [coord_offDiagonal i j (Ne.symm hj) f S,sub_self]
    · simp
  simp only [h,← Finset.sum_mul,Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_boole]
  rw [show (Finset.univ.filter (fun i : α => i∈S)) = S by ext i; simp]

@[expose] public def grade (t : Nat) : Submodule ℝ (Cube α) where
  carrier := {f | ∀ S, S.card≠t → f S=0}
  zero_mem' := by simp
  add_mem' hf hg S h := by simp [hf S h,hg S h]
  smul_mem' a f hf S h := by simp [hf S h]

omit [Fintype α] [DecidableEq α] in
public theorem grade_mem {t : Nat} {f : Cube α} : f ∈ grade t ↔ ∀ S, S.card≠t → f S=0 := Iff.rfl

public theorem up_grade {t : Nat} {f : Cube α} (hf : f ∈ grade t) : up f ∈ grade (t+1) := by
  intro S hS
  rw [up_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i∈S
  · rw [ite_eq_left hi]
    apply hf
    intro he
    have hc := Finset.card_erase_of_mem hi
    have hs := Finset.card_pos.mpr ⟨i,hi⟩
    omega
  · simp [hi]

public theorem down_grade_succ {t : Nat} {f : Cube α} (hf : f ∈ grade (t+1)) : down f ∈ grade t := by
  intro S hS
  rw [down_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i∈S
  · simp [hi]
  · rw [ite_eq_right hi]
    apply hf
    simpa [Finset.card_insert_of_notMem hi] using hS

public theorem commutator_on_grade {t : Nat} {f : Cube α} (hf : f ∈ grade t) :
    down (up f) - up (down f) = ((Fintype.card α : ℝ)-2*(t : ℝ)) • f := by
  funext S
  rw [Pi.sub_apply,commutator]
  by_cases h : S.card=t
  · simp [h]
  · simp [hf S h]

#print axioms commutator_on_grade

end QuadBoolean

end PublicationFormalization.H1053
