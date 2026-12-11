module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega

open scoped BigOperators

namespace PublicationFormalization.H1053

/-- Section 736: two late degrees cannot contribute at or below the socle. -/
public theorem latePairDegreeAboveSocle {N B b₁ b₂ : ℕ}
    (hsocle : 2 * B < N) (h₁ : b₁ ≤ B) (h₂ : b₂ ≤ B) :
    N < (N - b₁) + (N - b₂) := by
  omega

/-- In degree N-u, an active late form of degree N-b has source degree b-u. -/
public theorem activeSourceDegree {N B b u : ℕ}
    (hsocle : 2 * B < N) (hB : b ≤ B) (hActive : u ≤ b) :
    (N - b) + (b - u) = N - u := by
  omega

/-- Section 736, B=9: the maximal block has source degree at least u up to u=4. -/
public theorem centralSourceAtNine {u : ℕ} (hu : u ≤ 4) :
    u ≤ 9 - u := by
  omega

/-- Section 736, B=9: cardinal bounds on all active source degrees at layers
u=5,6,7,8,9. The inequalities say nothing about multiplication rank. -/
public theorem criticalSourceBounds {b u : ℕ}
    (hb : b ≤ 9) (hActive : u ≤ b) :
    (u = 5 → b - u ≤ 4) ∧
    (u = 6 → b - u ≤ 3) ∧
    (u = 7 → b - u ≤ 2) ∧
    (u = 8 → b - u ≤ 1) ∧
    (u = 9 → b - u = 0) := by
  omega

/-- Section 736, B=9: above u=9 no late block is active. -/
public theorem noActiveSourceAboveNine {b u : ℕ} (hb : b ≤ 9) (hu : 9 < u) :
    ¬ u ≤ b := by
  omega

/-- Section 214, equation (172): a monomial of exponent vector e is visible in
precisely N-a proper chain projections, with one projection for every pair (i,t)
such that e(i) ≤ t < c(i). -/
public theorem capacityProjectionCount {ι : Type*} [Fintype ι]
    (c e : ι → ℕ) (hCap : ∀ i, e i ≤ c i) :
    (Finset.univ.sigma (fun i => Finset.Ico (e i) (c i))).card =
      (∑ i, c i) - ∑ i, e i := by
  rw [Finset.card_sigma]
  simp only [Nat.card_Ico]
  exact Finset.sum_tsub_distrib _ (fun i _ => hCap i)

end PublicationFormalization.H1053
