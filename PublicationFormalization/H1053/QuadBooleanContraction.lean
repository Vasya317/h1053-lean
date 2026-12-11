module

public import PublicationFormalization.H1053.QuadBooleanConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053.QuadBoolean

open scoped BigOperators

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [DecidableEq α] in
private theorem dot_sum_left {J : Type*} [Fintype J] (f : J → Cube α) (g : Cube α) :
    dot (∑ j, f j) g=∑ j, dot (f j) g := by
  simp only [dot,Finset.sum_apply,Finset.sum_mul]
  exact Finset.sum_comm

omit [DecidableEq α] in
private theorem dot_sum_right {J : Type*} [Fintype J] (f : Cube α) (g : J → Cube α) :
    dot f (∑ j, g j)=∑ j, dot f (g j) := by
  simp only [dot,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq α] in
private theorem normalizedSq_sum_orthogonal {J : Type*} [Fintype J] (f : J → Cube α)
    (h : ∀ i j, i≠j → dot (f i) (f j)=0) (t : Nat) :
    normalizedSq t (∑ j, f j) = ∑ j, normalizedSq t (f j) := by
  classical
  unfold normalizedSq
  simp only [div_eq_mul_inv]
  rw [dot_sum_left,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [dot_sum_right,Finset.sum_eq_single j]
  · intro k _ hk
    exact h j k (Ne.symm hk)
  · simp

private theorem orthogonal_raised {t : Nat} (h : Fin (t+1) → Cube α)
    (hh : ∀ j, h j∈grade j.val ∧ down (h j)=0) (l : Nat) (ht : t≤l)
    (i j : Fin (t+1)) (hne : i≠j) :
    dot (upIter (l-i.val) (h i)) (upIter (l-j.val) (h j))=0 := by
  have hne' : i.val≠j.val := fun he => hne (Fin.ext he)
  rcases lt_or_gt_of_ne hne' with hij | hji
  · exact harmonic_chains_orthogonal (h i) (h j) (hh j).1 (hh j).2 _ _ (by omega)
  · rw [dot_symm]
    exact harmonic_chains_orthogonal (h j) (h i) (hh i).1 (hh i).2 _ _ (by omega)

private theorem centered_constant_piece {t : Nat} {f : Cube α} (hcentered : dot f (layerOne t)=0)
    (h : Fin (t+1) → Cube α) (hh : ∀ j, h j∈grade j.val ∧ down (h j)=0)
    (he : f=∑ j,upIter (t-j.val) (h j)) : upIter t (h 0)=0 := by
  classical
  have hf := hcentered
  rw [he,dot_sum_left,Finset.sum_eq_single (0 : Fin (t+1))] at hf
  · change dot (upIter (t-0) (h 0)) (layerOne t)=0 at hf
    rw [Nat.sub_zero] at hf
    have hz : upIter t (h 0)=((h 0) ∅*(t.factorial : ℝ)) • layerOne t := by
      conv_lhs => arg 2; rw [grade_zero_scalar (hh 0).1]
      rw [upIter_smul,upIter_layerOne_zero,smul_smul]
    apply eq_zero_of_dot_self
    conv_lhs => arg 2; rw [hz]
    rw [dot_smul_right,hf,mul_zero]
  · intro j _ hj
    have hjv : 0<j.val := by
      exact Nat.pos_of_ne_zero (fun heq => hj (Fin.ext heq))
    have hz := harmonic_chains_orthogonal (layerOne 0 : Cube α) (h j) (hh j).1 (hh j).2 t
      (t-j.val) (by omega)
    rw [upIter_layerOne_zero,dot_smul_left] at hz
    rw [dot_symm]
    have hfac : (t.factorial : ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero t
    exact (mul_eq_zero.mp hz).resolve_left hfac
  · simp

/-- The operator on centered functions contracts the normalised square
norm by at most the first harmonic multiplier at every step. -/
public theorem avgUp_centered_sq_bound {t : Nat} {f : Cube α} (ht : t<Fintype.card α)
    (hf : f∈grade t) (hcentered : dot f (layerOne t)=0) :
    normalizedSq (t+1) (avgUp t f) ≤ firstHarmonicFactor (Fintype.card α) t * normalizedSq t f := by
  classical
  obtain ⟨h,hh,he⟩ := harmonic_decompose hf
  let g (j : Fin (t+1)) := upIter (t-j.val) (h j)
  have hg0 : g 0=0 := by
    change upIter (t-0) (h 0)=0
    rw [Nat.sub_zero]
    exact centered_constant_piece hcentered h hh he
  have hgin (i j : Fin (t+1)) (hij : i≠j) : dot (g i) (g j)=0 :=
    orthogonal_raised h hh t le_rfl i j hij
  have hgout (i j : Fin (t+1)) (hij : i≠j) : dot (avgUp t (g i)) (avgUp t (g j))=0 := by
    unfold avgUp
    rw [dot_smul_left,dot_smul_right]
    have hi := i.isLt
    have hj := j.isLt
    have hi' : t+1-i.val=(t-i.val)+1 := by omega
    have hj' : t+1-j.val=(t-j.val)+1 := by omega
    have hz := orthogonal_raised h hh (t+1) (Nat.le_succ t) i j hij
    rw [hi',hj'] at hz
    change dot (up (g i)) (up (g j))=0 at hz
    rw [hz,mul_zero,mul_zero]
  change f=∑ j,g j at he
  rw [he]
  have hu : avgUp t (∑ j,g j)=∑ j, avgUp t (g j) := by
    simp only [avgUp,map_sum,Finset.smul_sum]
  rw [hu,normalizedSq_sum_orthogonal _ hgout,normalizedSq_sum_orthogonal _ hgin,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj0 : j=0
  · subst j
    simp [hg0,avgUp,normalizedSq,dot]
  let n := Fintype.card α
  have h₁ : (1 : ℝ)≤j.val := by
    exact_mod_cast (show 1≤j.val by exact Nat.pos_of_ne_zero (fun hv => hj0 (Fin.ext hv)))
  have h₂ : (j.val : ℝ)≤t := by exact_mod_cast (Nat.lt_succ_iff.mp j.isLt)
  have ht' : (t : ℝ)+1≤n := by exact_mod_cast (Nat.succ_le_of_lt ht)
  have ht₀ : (0 : ℝ)≤t := by positivity
  have hd : 0<((t : ℝ)+1)*((n : ℝ)-t) := mul_pos (by positivity) (by linarith)
  have hmult : (((t : ℝ)+1-j.val)*((n : ℝ)-t-j.val))/(((t : ℝ)+1)*((n : ℝ)-t)) ≤
      firstHarmonicFactor n t := by
    rw [firstHarmonicFactor,div_mul_div_comm]
    apply div_le_div_of_nonneg_right _ hd.le
    calc
      _ ≤ ((t : ℝ)+1-j.val)*((n : ℝ)-t-1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have htj : j.val+(t-j.val)=t := Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.isLt)
  have hstep := harmonic_normalized_step (r := t-j.val) (hh j).1 (hh j).2 (by rwa [htj])
  rw [htj] at hstep
  change normalizedSq (t+1) (avgUp t (g j))=
    (((t : ℝ)+1-j.val)*((n : ℝ)-t-j.val))/(((t : ℝ)+1)*((n : ℝ)-t)) * normalizedSq t (g j) at hstep
  exact hstep.trans_le (mul_le_mul_of_nonneg_right hmult
    (div_nonneg (dot_self_nonneg _) (by positivity)))

#print axioms avgUp_centered_sq_bound

end PublicationFormalization.H1053.QuadBoolean
