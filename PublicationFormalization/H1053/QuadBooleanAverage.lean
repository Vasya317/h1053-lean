module

public import PublicationFormalization.H1053.QuadBooleanContraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053.QuadBoolean

open scoped BigOperators

variable {α : Type*} [DecidableEq α] [Fintype α]

@[expose] public noncomputable def avgIter (a : Nat) : Nat → Cube α → Cube α
  | 0,f => f
  | k+1,f => avgUp (a+k) (avgIter a k f)

public theorem avgIter_grade {a : Nat} {f : Cube α} (hf : f∈grade a) (k : Nat) : avgIter a k f∈grade (a+k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact (grade _).smul_mem _ (up_grade ih)

public theorem avgIter_centered {a : Nat} {f : Cube α} (hf : dot f (layerOne a)=0) (k : Nat) :
    dot (avgIter a k f) (layerOne (a+k))=0 := by
  induction k with
  | zero => exact hf
  | succ k ih => exact avgUp_preserves_centered ih

private theorem firstFactor_nonneg {n t : Nat} (ht : t<n) : 0≤firstHarmonicFactor n t := by
  have hc : (t : ℝ)+1≤n := by exact_mod_cast Nat.succ_le_of_lt ht
  have hd : 0≤(n : ℝ)-t-1 := by linarith
  have hn : 0≤(n : ℝ)-(t : ℝ) := by linarith
  unfold firstHarmonicFactor
  exact mul_nonneg (by positivity) (div_nonneg hd hn)

/-- Exact iterated contraction in the counting norm normalised by the
layer cardinality. All intermediate centered functions are the actual
successive averages, not a succession of separately chosen functions. -/
public theorem avgIter_centered_sq_bound {a k : Nat} {f : Cube α} (ha₀ : 0<a) (ha : a<Fintype.card α)
    (hk : a+k≤Fintype.card α) (hf : f∈grade a) (hcentered : dot f (layerOne a)=0) :
    normalizedSq (a+k) (avgIter a k f) ≤ (((a : ℝ)/(a+k : Nat))*
      (((Fintype.card α : ℝ)-(a+k : Nat))/((Fintype.card α : ℝ)-a))) * normalizedSq a f := by
  rw [← firstHarmonicProduct_eq ha₀ ha hk]
  induction k with
  | zero => simp [avgIter,firstHarmonicProduct]
  | succ k ih =>
    have ht : a+k<Fintype.card α := by omega
    have hs := avgUp_centered_sq_bound ht (avgIter_grade hf k) (avgIter_centered hcentered k)
    change normalizedSq (a+k+1) (avgUp (a+k) (avgIter a k f)) ≤ _
    refine hs.trans ?_
    calc
      _ ≤ firstHarmonicFactor (Fintype.card α) (a+k)*
          (firstHarmonicProduct (Fintype.card α) a k*normalizedSq a f) :=
        mul_le_mul_of_nonneg_left (ih ht.le) (firstFactor_nonneg ht)
      _ = _ := by rw [firstHarmonicProduct]; ring

omit [Fintype α] in
private theorem sums_over_deletions (S : Finset α) (a : Nat) (f : Cube α) :
    (∑ i ∈ S, ∑ T ∈ (S.erase i).powersetCard a, f T) =
      ((S.card-a : Nat) : ℝ)*(∑ T ∈ S.powersetCard a, f T) := by
  have hInner (i : α) : (∑ T ∈ (S.erase i).powersetCard a, f T) =
      ∑ T ∈ S.powersetCard a, if i∉T then f T else 0 := by
    rw [← Finset.sum_filter]
    have hin : (S.erase i).powersetCard a = (S.powersetCard a).filter (fun T=>i∉T) := by
      ext T
      simp only [Finset.mem_powersetCard,Finset.mem_filter]
      constructor
      · intro h
        exact ⟨⟨h.1.trans (Finset.erase_subset i S),h.2⟩,fun hi =>
          (Finset.mem_erase.mp (h.1 hi)).1 rfl⟩
      · intro h
        exact ⟨fun j hj => Finset.mem_erase.mpr ⟨fun he => h.2 (he ▸ hj),h.1.1 hj⟩,h.1.2⟩
    rw [hin]
  simp only [hInner]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have hsub := (Finset.mem_powersetCard.mp hT).1
  have hcard := (Finset.mem_powersetCard.mp hT).2
  rw [← Finset.sum_filter]
  have hf : S.filter (fun i => i∉T) = S\T := by ext i; simp
  rw [hf,Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset hsub,hcard]

/-- On any subset of size `a+k` the iterated operator is the exact
uniform average over all its `a`-subsets. Counting deletions proves the
normalisation without presupposing the formula from the manuscript. -/
public theorem avgIter_apply_layer (a k : Nat) (f : Cube α) (S : Finset α) (hS : S.card=a+k) :
    avgIter a k f S = (∑ T ∈ S.powersetCard a, f T)/(S.card.choose a : ℝ) := by
  induction k generalizing S with
  | zero =>
    change f S = _
    change S.card=a at hS
    rw [← hS,Finset.powersetCard_self,Nat.choose_self]
    simp
  | succ k ih =>
    let t := a+k
    have hS' : S.card=t+1 := hS
    have ht : a≤t := by dsimp [t]; omega
    have hcoeff (i : α) (hi : i∈S) : (S.erase i).card=t := by
      rw [Finset.card_erase_of_mem hi,hS']
      omega
    have hu : avgIter a (k+1) f S = (1/((t : ℝ)+1))*(∑ i ∈ S, avgIter a k f (S.erase i)) := by
      change ((1/((t : ℝ)+1)) • up (avgIter a k f)) S = _
      rw [Pi.smul_apply,smul_eq_mul,up_apply,← Finset.sum_filter]
      rw [show (Finset.univ.filter (fun i : α => i∈S))=S by ext i; simp]
    have hh : (∑ i ∈ S, avgIter a k f (S.erase i)) =
        ∑ i ∈ S, ((∑ T ∈ (S.erase i).powersetCard a,f T)/(t.choose a : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih (S.erase i) (hcoeff i hi),hcoeff i hi]
    have hsum : (∑ i ∈ S, (∑ T ∈ (S.erase i).powersetCard a,f T)/(t.choose a : ℝ)) =
        ((∑ i ∈ S, ∑ T ∈ (S.erase i).powersetCard a,f T)/(t.choose a : ℝ)) := by
      simp only [div_eq_mul_inv,Finset.sum_mul]
    rw [hu,hh,hsum,sums_over_deletions,hS']
    have hc : (t.choose a : ℝ)*((t : ℝ)+1) = ((t+1).choose a : ℝ)*((t+1-a : Nat) : ℝ) := by
      exact_mod_cast Nat.choose_mul_succ_eq t a
    have h₁ : (t.choose a : ℝ)≠0 := by exact_mod_cast (Nat.choose_pos ht).ne'
    have h₂ : ((t+1).choose a : ℝ)≠0 := by exact_mod_cast (Nat.choose_pos (ht.trans (Nat.le_succ t))).ne'
    have h₃ : ((t+1-a : Nat) : ℝ)≠0 := by exact_mod_cast (show 0<t+1-a by omega).ne'
    let U : ℝ := ∑ T ∈ S.powersetCard a,f T
    change (1/((t : ℝ)+1))*((((t+1-a : Nat) : ℝ)*U)/(t.choose a : ℝ))=U/((t+1).choose a : ℝ)
    calc
      _ = U*((t+1-a : Nat) : ℝ)/((t.choose a : ℝ)*((t : ℝ)+1)) := by
        field_simp [h₁]
      _ = _ := by
        rw [hc]
        field_simp [h₂,h₃]

#print axioms avgIter_centered_sq_bound
#print axioms avgIter_apply_layer

end PublicationFormalization.H1053.QuadBoolean
