module

public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

@[expose] public def quadLinearN (a u : Nat) : Nat := 2*(u+a)+1

@[expose] public def quadLinearQ (a u : Nat) : ℚ :=
  ((quadLinearN a u).choose a : ℚ) / (quadLinearN a u).choose (u+a)

@[expose] public def quadLinearR (a u : Nat) : ℚ :=
  (((quadLinearN a u)-a).choose u : ℚ) / (quadLinearN a u).choose u

@[expose] public def quadLinearW (a u : Nat) : ℚ := quadLinearR a u / quadLinearQ a u

@[expose] public def quadLinearMOverH (a u : Nat) : ℚ :=
  ((quadLinearN a u).choose a : ℚ) / (quadLinearN a u).choose u

@[expose] public def quadLinearGamma (a u : Nat) : ℚ := 1-quadLinearMOverH a u-quadLinearQ a u

@[expose] public def quadLinearLambda (a u : Nat) : ℚ :=
  (a : ℚ)*u / (((quadLinearN a u : ℚ)-u)*((quadLinearN a u : ℚ)-a))

local notation "F[" n "]" => (Nat.factorial n : ℚ)

private theorem fac_ne (n : Nat) : F[n] ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private theorem fac_succ (n : Nat) : F[n+1] = ((n : ℚ)+1)*F[n] := by
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

public theorem quadLinearQ_pos (a u : Nat) : 0 < quadLinearQ a u := by
  apply div_pos
  · exact_mod_cast Nat.choose_pos (show a≤quadLinearN a u by unfold quadLinearN; omega)
  · exact_mod_cast Nat.choose_pos (show u+a≤quadLinearN a u by unfold quadLinearN; omega)

public theorem quadLinearR_pos (a u : Nat) : 0 < quadLinearR a u := by
  apply div_pos
  · exact_mod_cast Nat.choose_pos (show u≤quadLinearN a u-a by unfold quadLinearN; omega)
  · exact_mod_cast Nat.choose_pos (show u≤quadLinearN a u by unfold quadLinearN; omega)

public theorem quadLinearW_pos (a u : Nat) : 0 < quadLinearW a u :=
  div_pos (quadLinearR_pos a u) (quadLinearQ_pos a u)

private theorem quadQ_factorials (a u : Nat) : quadLinearQ a u =
    F[u+a]*F[u+a+1] / (F[a]*F[2*u+a+1]) := by
  unfold quadLinearQ quadLinearN
  rw [Nat.cast_choose ℚ (show a≤2*(u+a)+1 by omega),
    Nat.cast_choose ℚ (show u+a≤2*(u+a)+1 by omega),
    show 2*(u+a)+1-a=2*u+a+1 by omega, show 2*(u+a)+1-(u+a)=u+a+1 by omega]
  field_simp [fac_ne]

private theorem quadR_factorials (a u : Nat) : quadLinearR a u =
    F[2*u+a+1]*F[u+2*a+1] / (F[2*(u+a)+1]*F[u+a+1]) := by
  unfold quadLinearR quadLinearN
  rw [Nat.cast_choose ℚ (show u≤2*(u+a)+1-a by omega),
    Nat.cast_choose ℚ (show u≤2*(u+a)+1 by omega),
    show 2*(u+a)+1-a=2*u+a+1 by omega,
    show 2*u+a+1-u=u+a+1 by omega, show 2*(u+a)+1-u=u+2*a+1 by omega]
  field_simp [fac_ne]

private theorem quadW_factorials (a u : Nat) : quadLinearW a u =
    F[a]*F[2*u+a+1]^2*F[u+2*a+1] / (F[2*(u+a)+1]*F[u+a]*F[u+a+1]^2) := by
  rw [quadLinearW,quadR_factorials,quadQ_factorials]
  field_simp [fac_ne]

/-- Exact consecutive boundary ratios, verified as factorial identities.
These are vertical steps at fixed smaller degree. -/
public theorem quadLinearQ_vertical_ratio (a u : Nat) : quadLinearQ a (u+1) = quadLinearQ a u *
    (((u : ℚ)+a+1)*((u : ℚ)+a+2)/((2*(u : ℚ)+a+2)*(2*(u : ℚ)+a+3))) := by
  rw [quadQ_factorials,quadQ_factorials,
    show u+1+a=u+a+1 by omega,
    show 2*(u+1)+a+1=(2*u+a+1)+1+1 by omega,
    fac_succ (u+a+1),fac_succ (2*u+a+1+1),fac_succ (2*u+a+1),fac_succ (u+a)]
  push_cast
  field_simp [fac_ne]
  ring

public theorem quadLinearW_vertical_ratio (a u : Nat) : quadLinearW a (u+1) = quadLinearW a u *
    (((2*(u : ℚ)+a+2)/((u : ℚ)+a+1))^2 * ((2*(u : ℚ)+a+3)/((u : ℚ)+a+2))^2 *
      (((u : ℚ)+2*a+2)/(2*(2*(u : ℚ)+2*a+3)))) := by
  rw [quadW_factorials,quadW_factorials,
    show u+1+a=u+a+1 by omega,
    show 2*(u+1)+a+1=(2*u+a+1)+1+1 by omega,
    show u+1+2*a+1=(u+2*a+1)+1 by omega,
    show 2*(u+a+1)+1=(2*(u+a)+1)+1+1 by omega,
    fac_succ (2*u+a+1+1),fac_succ (2*u+a+1),fac_succ (u+2*a+1),
    fac_succ (2*(u+a)+1+1),fac_succ (2*(u+a)+1),fac_succ (u+a+1),fac_succ (u+a)]
  push_cast
  field_simp [fac_ne]
  ring

private theorem fac_two (n : Nat) : F[n+2]=((n : ℚ)+2)*((n : ℚ)+1)*F[n] := by
  rw [show n+2=(n+1)+1 by omega, fac_succ (n+1),fac_succ n]
  push_cast
  ring

private theorem fac_three (n : Nat) : F[n+3]=((n : ℚ)+3)*((n : ℚ)+2)*((n : ℚ)+1)*F[n] := by
  rw [show n+3=(n+2)+1 by omega,fac_succ (n+2),fac_two n]
  push_cast
  ring

private theorem fac_four (n : Nat) : F[n+4]=((n : ℚ)+4)*((n : ℚ)+3)*((n : ℚ)+2)*((n : ℚ)+1)*F[n] := by
  rw [show n+4=(n+3)+1 by omega,fac_succ (n+3),fac_three n]
  push_cast
  ring

private theorem quadQ_diag_factorials (a : Nat) : quadLinearQ a (a+1) =
    F[2*a+1]*F[2*a+2]/(F[a]*F[3*a+3]) := by
  rw [quadQ_factorials,show a+1+a=2*a+1 by omega,
    show 2*a+1+1=2*a+2 by omega,show 2*(a+1)+a+1=3*a+3 by omega]

private theorem quadW_diag_factorials (a : Nat) : quadLinearW a (a+1) =
    F[a]*F[3*a+3]^2*F[3*a+2]/(F[4*a+3]*F[2*a+1]*F[2*a+2]^2) := by
  rw [quadW_factorials,show a+1+a=2*a+1 by omega,show 2*a+1+1=2*a+2 by omega,
    show 2*(a+1)+a+1=3*a+3 by omega,show a+1+2*a+1=3*a+2 by omega,
    show 2*(2*a+1)+1=4*a+3 by omega]

/-- The adjacent points on the smallest diagonal `u=a+1` give the
other two exact ratios used to bound the entire infinite region. -/
public theorem quadLinearQ_diagonal_ratio (a : Nat) :
    quadLinearQ (a+1) (a+2) = quadLinearQ a (a+1) *
      (4*(2*(a : ℚ)+3)^2/(3*(3*(a : ℚ)+4)*(3*(a : ℚ)+5))) := by
  rw [show a+2=(a+1)+1 by omega,quadQ_diag_factorials,quadQ_diag_factorials,
    show 2*(a+1)+1=(2*a+1)+2 by omega,show 2*(a+1)+2=(2*a+2)+2 by omega,
    show 3*(a+1)+3=(3*a+3)+3 by omega,
    fac_two (2*a+1),fac_two (2*a+2),fac_succ a,fac_three (3*a+3)]
  push_cast
  field_simp [fac_ne]
  ring

set_option maxHeartbeats 1000000 in
public theorem quadLinearW_diagonal_ratio (a : Nat) :
    quadLinearW (a+1) (a+2) = quadLinearW a (a+1) *
      (27*(3*(a : ℚ)+4)^3*(3*(a : ℚ)+5)^3/
        (64*(2*(a : ℚ)+3)^4*(4*(a : ℚ)+5)*(4*(a : ℚ)+7))) := by
  rw [show a+2=(a+1)+1 by omega,quadW_diag_factorials,quadW_diag_factorials,
    show 3*(a+1)+3=(3*a+3)+3 by omega, show 3*(a+1)+2=(3*a+2)+3 by omega,
    show 4*(a+1)+3=(4*a+3)+4 by omega,
    show 2*(a+1)+1=(2*a+1)+2 by omega,show 2*(a+1)+2=(2*a+2)+2 by omega,
    fac_succ a,fac_three (3*a+3),fac_three (3*a+2),fac_four (4*a+3),
    fac_two (2*a+1),fac_two (2*a+2)]
  push_cast
  field_simp [fac_ne]
  ring

#print axioms quadLinearQ_vertical_ratio
#print axioms quadLinearW_vertical_ratio
#print axioms quadLinearQ_diagonal_ratio
#print axioms quadLinearW_diagonal_ratio

end PublicationFormalization.H1053
