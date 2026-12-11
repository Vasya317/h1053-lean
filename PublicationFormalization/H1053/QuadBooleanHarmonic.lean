module

public import PublicationFormalization.H1053.QuadBooleanOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace PublicationFormalization.H1053.QuadBoolean

open scoped BigOperators

variable {α : Type*} [DecidableEq α] [Fintype α]

@[expose] public noncomputable def dot (f g : Cube α) : ℝ := ∑ S : Finset α, f S*g S

omit [DecidableEq α] in
public theorem dot_symm (f g : Cube α) : dot f g=dot g f := by
  simp only [dot,mul_comm]

omit [DecidableEq α] in
public theorem dot_smul_right (f g : Cube α) (a : ℝ) : dot f (a • g)=a*dot f g := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

private def toggle (i : α) : Finset α ≃ Finset α := by
  let f (S : Finset α) := if i∈S then S.erase i else insert i S
  have hf : Function.Involutive f := by
    intro S
    by_cases h : i∈S
    · simp [f,h,Finset.insert_erase h]
    · simp [f,h,Finset.erase_insert h]
  exact ⟨f,f,hf,hf⟩

private theorem coord_adjoint (i : α) (f g : Cube α) : dot (coordUp i f) g = dot f (coordDown i g) := by
  unfold dot
  apply Fintype.sum_equiv (toggle i)
  intro S
  by_cases h : i∈S
  · simp [coordUp_apply,coordDown_apply,toggle,h,Finset.insert_erase h]
  · simp [coordUp_apply,coordDown_apply,toggle,h]

/-- Raising and lowering are adjoint for the unnormalised counting form. -/
public theorem up_down_adjoint (f g : Cube α) : dot (up f) g=dot f (down g) := by
  have hu : dot (up f) g = ∑ i : α, dot (coordUp i f) g := by
    simp only [dot,up,LinearMap.sum_apply,Finset.sum_apply,Finset.sum_mul]
    exact Finset.sum_comm
  have hd : dot f (down g) = ∑ i : α, dot f (coordDown i g) := by
    simp only [dot,down,LinearMap.sum_apply,Finset.sum_apply,Finset.mul_sum]
    exact Finset.sum_comm
  rw [hu,hd]
  exact Finset.sum_congr rfl (fun i _ => coord_adjoint i f g)

@[expose] public noncomputable def upIter : Nat → Cube α → Cube α
  | 0,f => f
  | r+1,f => up (upIter r f)

public theorem upIter_grade {j : Nat} {f : Cube α} (hf : f∈grade j) (r : Nat) :
    upIter r f ∈ grade (j+r) := by
  induction r with
  | zero => exact hf
  | succ r ih => exact up_grade ih

/-- Exact lowering coefficient along a harmonic chain. With `r+1` upward
steps from degree `j`, it is `(r+1)(n-2j-r)`, including the top endpoint. -/
public theorem harmonic_lowering {j : Nat} {f : Cube α} (hf : f∈grade j) (hD : down f=0) (r : Nat) :
    down (upIter (r+1) f) =
      (((r : ℝ)+1)*((Fintype.card α : ℝ)-2*(j : ℝ)-(r : ℝ))) • upIter r f := by
  induction r with
  | zero =>
    have h := commutator_on_grade hf
    rw [hD,map_zero,sub_zero] at h
    simpa [upIter] using h
  | succ r ih =>
    have h := commutator_on_grade (upIter_grade hf (r+1))
    change down (upIter ((r+1)+1) f)-up (down (upIter (r+1) f)) = _ at h
    rw [ih,map_smul,sub_eq_iff_eq_add] at h
    rw [h]
    funext S
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
    change (((Fintype.card α : ℝ)-2*((j : ℝ)+((r : ℝ)+1)))*upIter (r+1) f S) +
      (((r : ℝ)+1)*((Fintype.card α : ℝ)-2*(j : ℝ)-(r : ℝ)))*upIter (r+1) f S = _
    ring

/-- The squared counting norm changes by the same coefficient on each
nonzero harmonic chain vector; this is the unnormalised spectral step. -/
public theorem harmonic_sqNorm_step {j : Nat} {f : Cube α} (hf : f∈grade j) (hD : down f=0) (r : Nat) :
    dot (upIter (r+1) f) (upIter (r+1) f) =
      (((r : ℝ)+1)*((Fintype.card α : ℝ)-2*(j : ℝ)-(r : ℝ))) * dot (upIter r f) (upIter r f) := by
  conv_lhs => arg 1; change up (upIter r f)
  rw [up_down_adjoint,harmonic_lowering hf hD r,dot_smul_right]

#print axioms up_down_adjoint
#print axioms harmonic_lowering
#print axioms harmonic_sqNorm_step

end PublicationFormalization.H1053.QuadBoolean
