module

public import PublicationFormalization.H1053.QuadLinearBoundaryRatios
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

public theorem quadLinearQ_vertical_le (a u : Nat) : quadLinearQ a (u+1) ≤ quadLinearQ a u := by
  rw [quadLinearQ_vertical_ratio]
  apply mul_le_of_le_one_right (quadLinearQ_pos a u).le
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  apply mul_le_mul <;> linarith [show 0≤(u : ℚ) by positivity, show 0≤(a : ℚ) by positivity]

public theorem quadLinearW_vertical_le (a u : Nat) (hu : a+1≤u) : quadLinearW a u ≤ quadLinearW a (u+1) := by
  rw [quadLinearW_vertical_ratio]
  apply le_mul_of_one_le_right (quadLinearW_pos a u).le
  have hu' : (a : ℚ)+1≤u := by exact_mod_cast hu
  have r₁ : (3/2 : ℚ) ≤ (2*(u : ℚ)+a+2)/((u : ℚ)+a+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have r₂ : (3/2 : ℚ) ≤ (2*(u : ℚ)+a+3)/((u : ℚ)+a+2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have r₃ : (1/4 : ℚ) ≤ ((u : ℚ)+2*a+2)/(2*(2*(u : ℚ)+2*a+3)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [show 0≤(a : ℚ) by positivity]
  calc
    (1 : ℚ) ≤ (3/2)^2*(3/2)^2*(1/4) := by norm_num
    _ ≤ _ := by gcongr

public theorem quadLinearQ_diagonal_le (a : Nat) : quadLinearQ (a+1) (a+2) ≤ quadLinearQ a (a+1) := by
  rw [quadLinearQ_diagonal_ratio]
  apply mul_le_of_le_one_right (quadLinearQ_pos a (a+1)).le
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [sq_nonneg (a : ℚ),show 0≤(a : ℚ) by positivity]

public theorem quadLinearW_diagonal_le (a : Nat) : quadLinearW a (a+1) ≤ quadLinearW (a+1) (a+2) := by
  rw [quadLinearW_diagonal_ratio]
  apply le_mul_of_one_le_right (quadLinearW_pos a (a+1)).le
  apply (le_div_iff₀ (by positivity)).mpr
  rw [one_mul]
  let x : ℚ := a
  change 64*(2*x+3)^4*(4*x+5)*(4*x+7) ≤ 27*(3*x+4)^3*(3*x+5)^3
  let remainder := 3299*x^6+29691*x^5+110725*x^4+218985*x^3+242244*x^2+142128*x+34560
  have hx : 0≤x := by dsimp [x]; positivity
  have hr : 0≤remainder := by dsimp only [remainder]; positivity
  calc
    _ ≤ 64*(2*x+3)^4*(4*x+5)*(4*x+7)+remainder := le_add_of_nonneg_right hr
    _ = _ := by dsimp only [remainder]; ring

private theorem quadQ_mono_vertical (a : Nat) {u v : Nat} (h : u≤v) :
    quadLinearQ a v ≤ quadLinearQ a u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih => exact (quadLinearQ_vertical_le a (u+k)).trans ih

private theorem quadW_mono_vertical (a : Nat) {u v : Nat} (h₀ : a+1≤u) (h : u≤v) :
    quadLinearW a u ≤ quadLinearW a v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih => exact ih.trans (quadLinearW_vertical_le a (u+k) (by omega))

private theorem quadQ_mono_diagonal {a b : Nat} (h : a≤b) :
    quadLinearQ b (b+1) ≤ quadLinearQ a (a+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih => exact (quadLinearQ_diagonal_le (a+k)).trans ih

private theorem quadW_mono_diagonal {a b : Nat} (h : a≤b) :
    quadLinearW a (a+1) ≤ quadLinearW b (b+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih => exact ih.trans (quadLinearW_diagonal_le (a+k))

/-- The extremal rational values really apply on the infinite two-parameter
boundary. In particular, the proof does not stop at a bounded table of degrees. -/
public theorem quadLinearQ_W_bounds {a u : Nat} (ha : 1≤a) (hau : a<u) (hB : 4≤u+a) :
    quadLinearQ a u ≤ 5/42 ∧ (1176/275 : ℚ) ≤ quadLinearW a u := by
  by_cases h : a=1
  · subst a
    have hu : 3≤u := by omega
    have h₁ : quadLinearQ 1 3 ≤ 5/42 := by decide +kernel
    have h₂ : (1176/275 : ℚ) ≤ quadLinearW 1 3 := by decide +kernel
    exact ⟨(quadQ_mono_vertical 1 hu).trans h₁,h₂.trans (quadW_mono_vertical 1 (by decide) hu)⟩
  · have h₂a : 2≤a := by omega
    have h₁ : quadLinearQ 2 3 = 5/42 := by decide +kernel
    have h₂ : (1176/275 : ℚ) = quadLinearW 2 3 := by decide +kernel
    exact ⟨(quadQ_mono_vertical a hau).trans ((quadQ_mono_diagonal h₂a).trans_eq h₁),
      h₂.trans_le ((quadW_mono_diagonal h₂a).trans (quadW_mono_vertical a le_rfl hau))⟩

private theorem choose_window_mono (n l r : Nat) (h : l≤r) (hr : r≤n/2) :
    n.choose l ≤ n.choose r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

public theorem quadLinearMOverH_le {a u : Nat} (hau : a<u) : quadLinearMOverH a u ≤ 1/3 := by
  let n := quadLinearN a u
  have hn (j : Nat) (hj : j≤n) : 0 < (n.choose j : ℚ) := by exact_mod_cast Nat.choose_pos hj
  have hu : u≤n/2 := by dsimp [n,quadLinearN]; omega
  have ha : a≤n := by dsimp [n,quadLinearN]; omega
  have hs : (n.choose (a+1) : ℚ)*((a : ℚ)+1) = (n.choose a : ℚ)*((n : ℚ)-a) := by
    have h := congrArg (fun t : Nat => (t : ℚ)) (Nat.choose_succ_right_eq n a)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub ha] using h
  have h3 : 3*((a : ℚ)+1)≤(n : ℚ)-a := by
    have h : 3*(a+1)≤n-a := by dsimp [n,quadLinearN]; omega
    exact_mod_cast h
  have hr : (n.choose a : ℚ)*3≤(n.choose (a+1) : ℚ) := by
    apply le_of_mul_le_mul_right ?_ (show 0<((a : ℚ)+1) by positivity)
    rw [mul_assoc,hs]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hh : (n.choose (a+1) : ℚ)≤(n.choose u : ℚ) := by
    exact_mod_cast choose_window_mono n (a+1) u hau hu
  change (n.choose a : ℚ)/(n.choose u : ℚ)≤1/3
  apply (div_le_iff₀ (hn u (by omega))).mpr
  linarith [hr.trans hh]

public theorem quadLinearLambda_le (a u : Nat) : quadLinearLambda a u≤1/9 := by
  unfold quadLinearLambda quadLinearN
  push_cast
  have h₁ : 0 < (2*((u : ℚ)+a)+1)-u := by linarith [show 0≤(u : ℚ) by positivity,show 0≤(a : ℚ) by positivity]
  have h₂ : 0 < (2*((u : ℚ)+a)+1)-a := by linarith [show 0≤(u : ℚ) by positivity,show 0≤(a : ℚ) by positivity]
  apply (div_le_iff₀ (mul_pos h₁ h₂)).mpr
  nlinarith [sq_nonneg ((u : ℚ)-a),show 0≤(u : ℚ) by positivity,show 0≤(a : ℚ) by positivity]

#print axioms quadLinearQ_W_bounds
#print axioms quadLinearMOverH_le
#print axioms quadLinearLambda_le

end PublicationFormalization.H1053
