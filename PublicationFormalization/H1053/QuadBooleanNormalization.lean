module

public import PublicationFormalization.H1053.QuadBooleanHarmonic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053.QuadBoolean

open scoped BigOperators

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [DecidableEq α] in
public theorem dot_smul_left (f g : Cube α) (a : ℝ) : dot (a • f) g=a*dot f g := by
  rw [dot_symm,dot_smul_right,dot_symm g f]

omit [DecidableEq α] in
@[expose] public noncomputable def normalizedSq (t : Nat) (f : Cube α) : ℝ :=
  dot f f / ((Fintype.card α).choose t : ℝ)

@[expose] public noncomputable def avgUp (t : Nat) (f : Cube α) : Cube α :=
  ((1 : ℝ)/((t : ℝ)+1)) • up f

/-- The exact normalized square-norm multiplier of one averaging step
on a harmonic chain, including both binomial normalization factors. -/
public theorem harmonic_normalized_step {j r : Nat} {f : Cube α} (hf : f∈grade j) (hD : down f=0)
    (ht : j+r < Fintype.card α) :
    normalizedSq (j+r+1) (avgUp (j+r) (upIter r f)) =
      ((((j+r : Nat) : ℝ)+1-j)*((Fintype.card α : ℝ)-(j+r : Nat)-j)/
        ((((j+r : Nat) : ℝ)+1)*((Fintype.card α : ℝ)-(j+r : Nat)))) *
        normalizedSq (j+r) (upIter r f) := by
  let n := Fintype.card α
  let t := j+r
  change t<n at ht
  have hchoose : ((n.choose (t+1) : ℕ) : ℝ)*((t : ℝ)+1) =
      (n.choose t : ℝ)*((n : ℝ)-t) := by
    have h := congrArg (fun k : Nat => (k : ℝ)) (Nat.choose_succ_right_eq n t)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub ht.le] using h
  have hc : (n.choose (t+1) : ℝ) = (n.choose t : ℝ)*((n : ℝ)-t)/((t : ℝ)+1) :=
    (eq_div_iff_mul_eq (by positivity)).mpr hchoose
  have hbase : 0 < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht.le
  have hgap : 0 < (n : ℝ)-t := sub_pos.mpr (by exact_mod_cast ht)
  unfold normalizedSq avgUp
  rw [dot_smul_left,dot_smul_right]
  change ((1/((t : ℝ)+1)) * ((1/((t : ℝ)+1)) *
      dot (upIter (r+1) f) (upIter (r+1) f))) / (n.choose (t+1) : ℝ) = _
  rw [harmonic_sqNorm_step hf hD r,hc]
  change _ = (((((t : ℝ)+1-j)*((n : ℝ)-t-j))/(((t : ℝ)+1)*((n : ℝ)-t)))) *
      (dot (upIter r f) (upIter r f)/(n.choose t : ℝ))
  have htr : (t : ℝ)=(j : ℝ)+(r : ℝ) := by rw [show t=j+r from rfl,Nat.cast_add]
  field_simp [hbase.ne',hgap.ne']
  rw [htr]
  ring

@[expose] public noncomputable def firstHarmonicFactor (n t : Nat) : ℝ :=
  ((t : ℝ)/((t : ℝ)+1))*(((n : ℝ)-t-1)/((n : ℝ)-t))

@[expose] public noncomputable def firstHarmonicProduct (n a : Nat) : Nat → ℝ
  | 0 => 1
  | k+1 => firstHarmonicProduct n a k * firstHarmonicFactor n (a+k)

/-- Telescoping exact multipliers for the first nonconstant chain. This
includes `a+k=n`, where the last multiplier and the product are zero. -/
public theorem firstHarmonicProduct_eq {n a k : Nat} (ha₁ : 0<a) (ha : a<n) (hk : a+k≤n) :
    firstHarmonicProduct n a k = ((a : ℝ)/(a+k : Nat))*(((n : ℝ)-(a+k : Nat))/((n : ℝ)-a)) := by
  induction k with
  | zero =>
    have hz : (a : ℝ)≠0 := by exact_mod_cast ha₁.ne'
    have hn : (n : ℝ)-(a : ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast Nat.ne_of_gt ha)
    simp [firstHarmonicProduct,hz,hn]
  | succ k ih =>
    have hbefore : a+k<n := by omega
    have hgap : (n : ℝ)-((a+k : Nat) : ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast Nat.ne_of_gt hbefore)
    have ha₀ : a+k≠0 := by omega
    have hz : ((a+k : Nat) : ℝ)≠0 := by exact_mod_cast ha₀
    have hn : (n : ℝ)-(a : ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast Nat.ne_of_gt ha)
    rw [firstHarmonicProduct,ih (by omega),firstHarmonicFactor]
    simp only [Nat.cast_add,Nat.cast_one] at hgap hz ⊢
    field_simp [hgap,hz,hn]
    ring

#print axioms harmonic_normalized_step
#print axioms firstHarmonicProduct_eq

end PublicationFormalization.H1053.QuadBoolean
