module

public import PublicationFormalization.H1053.QuadLinearBoundaryBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

/-- The incidence and second-moment thresholds overlap on the entire
unbounded boundary region `u+a≥4`. -/
public theorem quadLinearOverlap_threshold {a u : Nat} (ha : 1≤a) (hau : a<u) (hB : 4≤u+a) :
    2*quadLinearQ a u/(1-quadLinearLambda a u) ≤ quadLinearR a u*quadLinearGamma a u := by
  obtain ⟨hq,hw⟩ := quadLinearQ_W_bounds ha hau hB
  have hg : (23/42 : ℚ) ≤ quadLinearGamma a u := by
    unfold quadLinearGamma
    linarith [quadLinearMOverH_le hau]
  have hl : (8/9 : ℚ) ≤ 1-quadLinearLambda a u := by linarith [quadLinearLambda_le a u]
  have h : (2 : ℚ) ≤ quadLinearW a u*quadLinearGamma a u*(1-quadLinearLambda a u) := by
    calc
      (2 : ℚ) ≤ (1176/275)*(23/42)*(8/9) := by norm_num
      _ ≤ _ := by gcongr
  apply (div_le_iff₀ (show 0<1-quadLinearLambda a u by linarith)).mpr
  calc
    _ ≤ (quadLinearW a u*quadLinearGamma a u*(1-quadLinearLambda a u))*quadLinearQ a u :=
      mul_le_mul_of_nonneg_right h (quadLinearQ_pos a u).le
    _ = _ := by
      unfold quadLinearW
      field_simp [(quadLinearQ_pos a u).ne']

/-- Every integral deficiency fraction belongs to at least one range.
The lattice at `(a,u)=(1,2)` closes the sole apparent gap, without asserting
real-threshold overlap in that exceptional case. -/
public theorem quadLinearOverlap_cover {a u : Nat} (ha : 1≤a) (hau : a<u) (k : Nat) :
    let p := (k : ℚ)/(quadLinearN a u).choose a
    p ≤ quadLinearR a u*quadLinearGamma a u ∨
      2*quadLinearQ a u/(1-quadLinearLambda a u) ≤ p := by
  dsimp only
  by_cases hB : 4≤u+a
  · by_cases h : (k : ℚ)/(quadLinearN a u).choose a ≤ quadLinearR a u*quadLinearGamma a u
    · exact Or.inl h
    · exact Or.inr ((quadLinearOverlap_threshold ha hau hB).trans (le_of_lt (lt_of_not_ge h)))
  · have ha' : a=1 := by omega
    have hu' : u=2 := by omega
    subst a
    subst u
    have hsmall : quadLinearR 1 2*quadLinearGamma 1 2 = 1/3 := by decide +kernel
    have hlarge : 2*quadLinearQ 1 2/(1-quadLinearLambda 1 2) = 3/7 := by decide +kernel
    have hM : (quadLinearN 1 2).choose 1 = 7 := by decide +kernel
    rw [hsmall,hlarge,hM]
    by_cases hk : k≤2
    · have hk' : (k : ℚ)≤2 := by exact_mod_cast hk
      exact Or.inl (by linarith)
    · have hk' : (3 : ℚ)≤k := by exact_mod_cast (show 3≤k by omega)
      exact Or.inr (by linarith)

/-- Algebraic step from the second-moment lower bound to a codimension
of at least the deficiency fraction. The spectrum is a separate lemma. -/
public theorem quadLinear_secondMoment_threshold {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p q ell : F} (hp : 0<p) (hp₁ : p≤1) (hq : 0≤q) (hell : 0≤ell) (hell₁ : ell<1)
    (hlarge : 2*q/(1-ell) ≤ p) :
    0 ≤ p-(1-p)*q ∧ p ≤ (p-(1-p)*q)^2/(p^2+ell*p*(1-p)) := by
  have h₀ : 0≤1-p := sub_nonneg.mpr hp₁
  have hL : 0<1-ell := sub_pos.mpr hell₁
  have hpq : 2*q≤p*(1-ell) := (div_le_iff₀ hL).mp hlarge
  have hlin : q≤p := by
    have hh : p*(1-ell)≤p*1 := mul_le_mul_of_nonneg_left (by linarith) hp.le
    linarith [hpq.trans hh]
  have hnd : 0<p^2+ell*p*(1-p) := add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (mul_nonneg hell hp.le) h₀)
  constructor
  · apply sub_nonneg.mpr
    exact (mul_le_of_le_one_left hq (by linarith)).trans hlin
  · apply (le_div_iff₀ hnd).mpr
    have hpterm : 0≤p^2*(1-ell)-2*p*q := by
      have hmul := mul_le_mul_of_nonneg_left hpq hp.le
      apply sub_nonneg.mpr
      calc
        2*p*q = p*(2*q) := by ring
        _ ≤ p*(p*(1-ell)) := hmul
        _ = p^2*(1-ell) := by ring
    have hh := mul_nonneg h₀ (add_nonneg hpterm (mul_nonneg h₀ (sq_nonneg q)))
    apply sub_nonneg.mp
    calc
      0 ≤ (1-p)*(p^2*(1-ell)-2*p*q+(1-p)*q^2) := hh
      _ = (p-(1-p)*q)^2-p*(p^2+ell*p*(1-p)) := by ring

#print axioms quadLinearOverlap_cover
#print axioms quadLinear_secondMoment_threshold

end PublicationFormalization.H1053
