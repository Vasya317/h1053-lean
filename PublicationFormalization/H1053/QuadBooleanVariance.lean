module

public import PublicationFormalization.H1053.QuadBooleanAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053.QuadBoolean

open scoped BigOperators

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [DecidableEq α] in
public abbrev layerSet (α : Type*) [Fintype α] (t : Nat) : Finset (Finset α) :=
  (Finset.univ : Finset α).powersetCard t

omit [DecidableEq α] in
public theorem mem_layerSet (t : Nat) (S : Finset α) : S∈layerSet α t ↔ S.card=t := by
  simp [layerSet,Finset.subset_univ]

omit [DecidableEq α] in
private theorem dot_sub_right (f g h : Cube α) : dot f (g-h)=dot f g-dot f h := by
  simp only [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

omit [DecidableEq α] in
private theorem normalized_center (t : Nat) (ht : t≤Fintype.card α) (f : Cube α) (p : ℝ)
    (hf : dot f (layerOne t)=p*((Fintype.card α).choose t : ℝ)) :
    normalizedSq t (f-p • layerOne t)=normalizedSq t f-p^2 := by
  have hn : ((Fintype.card α).choose t : ℝ)≠0 := by exact_mod_cast (Nat.choose_pos ht).ne'
  unfold normalizedSq
  rw [dot_sub_left,dot_sub_right,dot_sub_right,dot_smul_left,dot_smul_left,dot_smul_right,
    dot_smul_right,dot_symm (layerOne t) f,hf,dot_layerOne_self]
  field_simp [hn]
  ring

private theorem avgUp_layerOne (t : Nat) : avgUp t (layerOne t : Cube α)=layerOne (t+1) := by
  rw [avgUp,up_layerOne,smul_smul,div_mul_cancel₀ _ (by positivity),one_smul]

private theorem avgIter_layerOne (a k : Nat) : avgIter a k (layerOne a : Cube α)=layerOne (a+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [avgIter,ih,avgUp_layerOne,Nat.add_assoc]

private theorem avgIter_smul (a k : Nat) (p : ℝ) (f : Cube α) : avgIter a k (p • f)=p • avgIter a k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [avgIter,ih,avgUp,map_smul,smul_smul]
    rw [mul_comm p _]

private theorem avgIter_sub (a k : Nat) (f g : Cube α) : avgIter a k (f-g)=avgIter a k f-avgIter a k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [avgIter,ih,avgUp,map_sub,smul_sub]

omit [DecidableEq α] in
public theorem normalizedSq_eq_expect {t : Nat} {f : Cube α} (hf : f∈grade t) :
    normalizedSq t f = 𝔼 S ∈ layerSet α t, f S^2 := by
  classical
  unfold normalizedSq
  rw [Finset.expect_eq_sum_div_card,Finset.card_powersetCard,Finset.card_univ]
  congr 1
  unfold dot
  simp_rw [show ∀ S : Finset α, f S*f S = if S.card=t then f S^2 else 0 by
    intro S; by_cases h : S.card=t <;> simp [h,sq,hf S]]
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp [Finset.subset_univ]

/-- The exact first moment on any admissible pair of layers, including
the endpoint layers, follows from the adjoint relation. -/
public theorem subset_family_mean {a k : Nat} (hk : a+k≤Fintype.card α)
    (L : Finset (Finset α)) (hL : L⊆layerSet α a) :
    (𝔼 S ∈ layerSet α (a+k), (((S.powersetCard a).filter (fun T => T∈L)).card : ℝ)/
      (S.card.choose a : ℝ)) = (L.card : ℝ)/((Fintype.card α).choose a : ℝ) := by
  classical
  let p : ℝ := (L.card : ℝ)/((Fintype.card α).choose a : ℝ)
  let F : Cube α := fun S => if S∈L then 1 else 0
  have hc : ((Fintype.card α).choose a : ℝ)≠0 := by
    exact_mod_cast (Nat.choose_pos (show a≤Fintype.card α by omega)).ne'
  have hFm : dot F (layerOne a)=p*((Fintype.card α).choose a : ℝ) := by
    rw [dot_layerOne]
    change (∑ S ∈ layerSet α a, if S∈L then (1:ℝ) else 0)=_
    rw [Finset.sum_boole,show (layerSet α a).filter (fun S=>S∈L)=L by
      ext S; simp only [Finset.mem_filter]; exact ⟨And.right,fun hm => ⟨hL hm,hm⟩⟩]
    exact (div_mul_cancel₀ _ hc).symm
  have hm : dot (F-p • layerOne a) (layerOne a)=0 := by
    rw [dot_sub_left,dot_smul_left,dot_layerOne_self,hFm,sub_self]
  have hv := avgIter_centered hm k
  rw [avgIter_sub,avgIter_smul,avgIter_layerOne,dot_sub_left,dot_smul_left,dot_layerOne_self,
    sub_eq_zero] at hv
  calc
    _ = 𝔼 S ∈ layerSet α (a+k), avgIter a k F S := by
      apply Finset.expect_congr rfl
      intro S hS
      rw [avgIter_apply_layer a k F S ((mem_layerSet _ _).mp hS)]
      have h : S.powersetCard a ∩ L=(S.powersetCard a).filter (fun T=>T∈L) := by
        ext T
        simp
      simp [F,h]
    _ = p := by
      rw [Finset.expect_eq_sum_div_card,← dot_layerOne,hv]
      change p*((Fintype.card α).choose (a+k) : ℝ)/((layerSet α (a+k)).card : ℝ)=p
      rw [Finset.card_powersetCard,Finset.card_univ]
      exact mul_div_cancel_right₀ _ (by exact_mod_cast (Nat.choose_pos hk).ne')

/-- For a family of `a`-sets, the operator from the manuscript has mean
`p` and second moment at most `p²+θ p(1-p)` on `a+k`-sets. Neither the
spectral contract nor the exact meaning of averaging are axioms. -/
public theorem subset_family_moments {a k : Nat} (ha₀ : 0<a) (ha : a<Fintype.card α)
    (hk : a+k≤Fintype.card α) (L : Finset (Finset α)) (hL : L⊆layerSet α a) :
    let p : ℝ := (L.card : ℝ)/((Fintype.card α).choose a : ℝ)
    let theta : ℝ := ((a : ℝ)/(a+k : Nat))*(((Fintype.card α : ℝ)-(a+k : Nat))/((Fintype.card α : ℝ)-a))
    let X (S : Finset α) : ℝ := (((S.powersetCard a).filter (fun T => T∈L)).card : ℝ)/(S.card.choose a : ℝ)
    (𝔼 S ∈ layerSet α (a+k), X S)=p ∧ (𝔼 S ∈ layerSet α (a+k), X S^2)≤p^2+theta*p*(1-p) := by
  classical
  dsimp only
  let n := Fintype.card α
  let p : ℝ := (L.card : ℝ)/(n.choose a : ℝ)
  let F : Cube α := fun S => if S∈L then 1 else 0
  let G := F-p • layerOne a
  let Y := avgIter a k F
  have hF : F∈grade a := by
    intro S hS
    have h : S∉L := fun hm => hS ((mem_layerSet a S).mp (hL hm))
    simp [F,h]
  have hG : G∈grade a := (grade a).sub_mem hF ((grade a).smul_mem _ (layerOne_grade a))
  have hY := avgIter_grade hF k
  have hLC : (n.choose a : ℝ)≠0 := by exact_mod_cast (Nat.choose_pos ha.le).ne'
  have hFm : dot F (layerOne a)=L.card := by
    rw [dot_layerOne]
    change (∑ S ∈ layerSet α a, if S∈L then (1:ℝ) else 0)=L.card
    rw [Finset.sum_boole]
    rw [show (layerSet α a).filter (fun S=>S∈L)=L by
      ext S
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun hm => ⟨hL hm,hm⟩⟩]
  have hFmc : dot F (layerOne a)=p*(n.choose a : ℝ) := by
    rw [hFm]
    exact (div_mul_cancel₀ _ hLC).symm
  have hFs : dot F F=L.card := by
    have h : (∑ S : Finset α, F S*F S)=∑ S : Finset α, if S∈L then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases hs : S∈L <;> simp [F,hs]
    rw [dot,h,Finset.sum_boole]
    rw [show (Finset.univ.filter (fun S : Finset α=>S∈L))=L by ext S; simp]
  have hGc : dot G (layerOne a)=0 := by
    change dot (F-p • layerOne a) (layerOne a)=0
    rw [dot_sub_left,dot_smul_left,dot_layerOne_self,hFmc,sub_self]
  have hGnorm : normalizedSq a G=p*(1-p) := by
    change normalizedSq a (F-p • layerOne a)=_
    rw [normalized_center a ha.le F p hFmc,normalizedSq,hFs]
    change p-p^2=p*(1-p)
    ring
  have he : avgIter a k G=Y-p • layerOne (a+k) := by
    rw [show G=F-p • layerOne a from rfl,avgIter_sub,avgIter_smul,avgIter_layerOne]
  have hYm := avgIter_centered hGc k
  rw [he,dot_sub_left,dot_smul_left,dot_layerOne_self,sub_eq_zero] at hYm
  have hb := avgIter_centered_sq_bound ha₀ ha hk hG hGc
  rw [he,normalized_center _ hk Y p hYm,hGnorm] at hb
  have hX (S : Finset α) (hS : S∈layerSet α (a+k)) : Y S=
      (((S.powersetCard a).filter (fun T=>T∈L)).card : ℝ)/(S.card.choose a : ℝ) := by
    change avgIter a k F S = _
    rw [avgIter_apply_layer a k F S ((mem_layerSet _ _).mp hS)]
    have h : S.powersetCard a ∩ L=(S.powersetCard a).filter (fun T=>T∈L) := by
      ext T
      simp
    simp [F,h]
  have h2 : normalizedSq (a+k) Y ≤ p^2+(((a : ℝ)/(a+k : Nat))*
      (((n : ℝ)-(a+k : Nat))/((n : ℝ)-a)))*p*(1-p) := by
    linarith only [hb]
  rw [normalizedSq_eq_expect hY] at h2
  constructor
  · exact subset_family_mean hk L hL
  · exact (Finset.expect_congr rfl (fun S hS=>congrArg (fun x : ℝ=>x^2) (hX S hS).symm)).trans_le h2

#print axioms normalizedSq_eq_expect
#print axioms subset_family_mean
#print axioms subset_family_moments

end PublicationFormalization.H1053.QuadBoolean
