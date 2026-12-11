module

public import PublicationFormalization.H1053.QuadBooleanNormalization
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053.QuadBoolean

open scoped BigOperators

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [DecidableEq α] in
public theorem dot_self_nonneg (f : Cube α) : 0≤dot f f :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

omit [DecidableEq α] in
public theorem eq_zero_of_dot_self {f : Cube α} (h : dot f f=0) : f=0 := by
  funext S
  have hf := (Finset.sum_eq_zero_iff_of_nonneg (fun (T : Finset α) _ => mul_self_nonneg (f T))).mp h
    S (Finset.mem_univ S)
  exact (mul_self_eq_zero.mp hf)

omit [DecidableEq α] in
public theorem dot_sub_left (f g h : Cube α) : dot (f-g) h=dot f h-dot g h := by
  simp only [dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

omit [DecidableEq α] in
private noncomputable def dotMap : Cube α →ₗ[ℝ] Module.Dual ℝ (Cube α) where
  toFun f :=
    { toFun := dot f
      map_add' := by intro x y; simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := by intro a x; exact dot_smul_right f x a }
  map_add' f g := by
    apply LinearMap.ext
    intro x
    change dot (f+g) x=dot f x+dot g x
    simp only [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a f := by
    apply LinearMap.ext
    intro x
    exact dot_smul_left f x a

omit [DecidableEq α] in
private theorem dot_complement (M : Submodule ℝ (Cube α)) (f : Cube α) :
    ∃ y∈M, ∀ z∈M, dot (f-y) z=0 := by
  let F := M.subtype.dualMap.comp (dotMap.comp M.subtype)
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have he := LinearMap.congr_fun hy y
    change dot y.val y.val = 0 at he
    exact Subtype.ext (eq_zero_of_dot_self he)
  have hs : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hi
  obtain ⟨y,hy⟩ := hs (M.subtype.dualMap (dotMap f))
  refine ⟨y.val,y.property,fun z hz => ?_⟩
  have h := LinearMap.congr_fun hy (⟨z,hz⟩ : M)
  change dot y.val z=dot f z at h
  rw [dot_sub_left, h,sub_self]

public theorem grade_zero_down {f : Cube α} (hf : f∈grade 0) : down f=0 := by
  funext S
  rw [down_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i∈S
  · simp [hi]
  · rw [ite_eq_right hi]
    exact hf _ (by rw [Finset.card_insert_of_notMem hi]; omega)

/-- At each grade, the part orthogonal to the full raising image is exactly
harmonic for the purpose of the decomposition. The projection is finite
dimensional and uses the true counting form. -/
public theorem grade_split_harmonic {t : Nat} {f : Cube α} (hf : f∈grade (t+1)) :
    ∃ g∈grade t, ∃ h∈grade (t+1), down h=0 ∧ f=up g+h := by
  let M := (grade t).map (up : Cube α →ₗ[ℝ] Cube α)
  obtain ⟨y,hy,ho⟩ := dot_complement M f
  obtain ⟨g,hg,rfl⟩ := Submodule.mem_map.mp hy
  let h := f-up g
  have hm : h∈grade (t+1) := (grade (t+1)).sub_mem hf (up_grade hg)
  have hD := down_grade_succ hm
  have hz := ho (up (down h)) (Submodule.mem_map.mpr ⟨down h,hD,rfl⟩)
  change dot h (up (down h))=0 at hz
  rw [dot_symm h _, up_down_adjoint] at hz
  exact ⟨g,hg,h,hm,eq_zero_of_dot_self hz,by dsimp [h]; abel⟩

/-- Every layer is the sum of raised harmonic vectors from its earlier
layers. This is a constructive decomposition of the actual Boolean space. -/
public theorem harmonic_decompose {t : Nat} {f : Cube α} (hf : f∈grade t) :
    ∃ h : Fin (t+1) → Cube α,
      (∀ j, h j∈grade j.val ∧ down (h j)=0) ∧ f=∑ j, upIter (t-j.val) (h j) := by
  induction t generalizing f with
  | zero =>
    exact ⟨fun _ => f,fun j => by fin_cases j; exact ⟨hf,grade_zero_down hf⟩,by simp [upIter]⟩
  | succ t ih =>
    obtain ⟨g,hg,h,hh,hD,hf⟩ := grade_split_harmonic hf
    obtain ⟨G,hG,he⟩ := ih hg
    refine ⟨Fin.lastCases h G, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using And.intro hh hD
      · simpa using hG i
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc,Fin.lastCases_last,Fin.val_castSucc,Fin.val_last,Nat.sub_self,upIter]
      rw [hf,he,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hi := i.isLt
      rw [show t+1-i.val=(t-i.val)+1 by omega,upIter]

public theorem harmonic_chains_orthogonal (f g : Cube α) {k : Nat}
    (hg : g∈grade k) (hD : down g=0) (r s : Nat) (hs : s<r) :
    dot (upIter r f) (upIter s g)=0 := by
  induction s generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ r =>
      change dot (up (upIter r f)) g=0
      rw [up_down_adjoint,hD]
      simp [dot]
  | succ s ih =>
    cases r with
    | zero => omega
    | succ r =>
      change dot (up (upIter r f)) (upIter (s+1) g)=0
      rw [up_down_adjoint,harmonic_lowering hg hD,dot_smul_right,ih r (by omega),mul_zero]

#print axioms grade_split_harmonic
#print axioms harmonic_decompose
#print axioms harmonic_chains_orthogonal

end PublicationFormalization.H1053.QuadBoolean
