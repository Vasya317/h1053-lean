module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

namespace PublicationFormalization.H1053

/-- The improved dimension threshold from the arbitrary-exponent
monomial theorem implies the precise strict rational margin (7).
This is the numeric inequality only; it does not assert the incidence
rank estimates used to turn that margin into a geometric conclusion. -/
public theorem h1053_monomialImprovedDimensionMargin (n B u a : ℕ)
    (hB : 3 ≤ B) (hlo : 0 < a) (hlt : a < u) (hsum : u+a = B)
    (hn : B^2 + 3*B < 2*n + 1) :
    (a : ℚ)*u / ((n : ℚ)-u+1) + (a : ℚ)*u / ((n : ℚ)-a+1) +
      ((a : ℚ)+1)/((n : ℚ)-a) < 1 := by
  have b3 : (3 : ℚ) ≤ B := by exact_mod_cast hB
  have a1 : (1 : ℚ) ≤ a := by exact_mod_cast (Nat.succ_le_of_lt hlo)
  have au : (a : ℚ)+1 ≤ u := by exact_mod_cast (Nat.succ_le_of_lt hlt)
  have sum : (u : ℚ)+a = B := by exact_mod_cast hsum
  have dim : (B : ℚ)^2 + 3*B < 2*n+1 := by exact_mod_cast hn
  have h2B : (2 : ℚ)*B < n := by
    have hp : 0 ≤ (B : ℚ)*((B : ℚ)-2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have den : (0 : ℚ) < n-B+1 := by linarith
  have ha : (a : ℚ)*u ≥ 0 := mul_nonneg (by linarith) (by linarith)
  have hprod : (4 : ℚ)*a*u ≤ (B : ℚ)^2 := by
    nlinarith [sq_nonneg ((u : ℚ)-a)]
  have strict : (a : ℚ)*u+(a : ℚ)*u+(a+1) < (n : ℚ)-B+1 := by
    nlinarith
  have e₁ : (a : ℚ)*u/((n : ℚ)-u+1) ≤ (a : ℚ)*u/((n : ℚ)-B+1) :=
    div_le_div_of_nonneg_left ha den (by linarith)
  have e₂ : (a : ℚ)*u/((n : ℚ)-a+1) ≤ (a : ℚ)*u/((n : ℚ)-B+1) :=
    div_le_div_of_nonneg_left ha den (by linarith)
  have e₃ : ((a : ℚ)+1)/((n : ℚ)-a) ≤ ((a : ℚ)+1)/((n : ℚ)-B+1) :=
    div_le_div_of_nonneg_left (by linarith) den (by linarith)
  calc
    _ ≤ (a : ℚ)*u/((n : ℚ)-B+1) + (a : ℚ)*u/((n : ℚ)-B+1) +
      ((a : ℚ)+1)/((n : ℚ)-B+1) := add_le_add (add_le_add e₁ e₂) e₃
    _ = ((a : ℚ)*u+(a : ℚ)*u+(a+1))/((n : ℚ)-B+1) := by simp only [add_div]
    _ < 1 := (div_lt_iff₀ den).mpr (by simpa only [one_mul] using strict)

end PublicationFormalization.H1053
