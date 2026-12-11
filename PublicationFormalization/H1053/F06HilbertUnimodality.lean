module

public import PublicationFormalization.H1053.F06BaseHilbert
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PublicationFormalization.H1053

/-- Complementing every exponent is a count-preserving operation between
opposite layers. The restriction k ≤ N rules out truncated subtraction. -/
public theorem f06PowerCount_symmetric (caps : List Nat) (k : Nat) (hk : k ≤ caps.sum) :
    f06PowerCount caps (caps.sum - k) = f06PowerCount caps k := by
  have hset : (f06Targets caps k).toFinset = (f06Powers caps (caps.sum - k)).toFinset := by
    ext e
    simp only [List.mem_toFinset, f06Targets_mem caps e k hk, f06Powers_mem]
  rw [← f06Powers_count, ← List.toFinset_card_of_nodup (f06Powers_nodup caps (caps.sum - k)),
    ← hset, List.toFinset_card_of_nodup (f06Targets_nodup caps k), f06Targets_count]

private theorem telescopingChain (c : Nat) :
    ((1 : Polynomial Int) - Polynomial.X) *
      (∑ a ∈ Finset.range (c + 1), Polynomial.X ^ a) = 1 - Polynomial.X ^ (c + 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private theorem firstDifference (caps : List Nat) (c k : Nat) :
    (f06PowerCount (c :: caps) (k + 1) : Int) - (f06PowerCount (c :: caps) k : Int) =
      (f06PowerCount caps (k + 1) : Int) -
        if c ≤ k then (f06PowerCount caps (k - c) : Int) else 0 := by
  have hP : ((1 : Polynomial Int) - Polynomial.X) * f06BaselinePolynomial (c :: caps) =
      (1 - Polynomial.X ^ (c + 1)) * f06BaselinePolynomial caps := by
    rw [f06BaselinePolynomial_cons, ← mul_assoc, telescopingChain]
  have hc := congrArg (fun f : Polynomial Int => f.coeff (k + 1)) hP
  rw [sub_mul, sub_mul, one_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_sub,
    Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul',
    show k + 1 - (c + 1) = k - c by omega] at hc
  simpa only [f06BaselinePolynomial_coeff, Nat.add_le_add_iff_right] using hc

/-- Symmetric unimodality in a form that also compares two degrees on
opposite sides of the midpoint. If i ≤ j and i+j ≤ N, the coefficient
at i is no larger than that at j. The caps may be arbitrary. -/
public theorem f06PowerCount_monotoneToMirror (caps : List Nat) {i j : Nat}
    (hij : i ≤ j) (hsum : i + j ≤ caps.sum) : f06PowerCount caps i ≤ f06PowerCount caps j := by
  induction caps generalizing i j with
  | nil =>
    simp only [List.sum_nil] at hsum
    have he : i = j := by omega
    rw [he]
  | cons c caps ih =>
    have hadj (k : Nat) (hk : 2 * (k + 1) ≤ (c :: caps).sum) :
        f06PowerCount (c :: caps) k ≤ f06PowerCount (c :: caps) (k + 1) := by
      have hdiff := firstDifference caps c k
      simp only [List.sum_cons] at hk
      by_cases hkc : c ≤ k
      · rw [ite_eq_left hkc] at hdiff
        have hmono := ih (i := k - c) (j := k + 1) (by omega) (by omega)
        omega
      · rw [ite_eq_right hkc] at hdiff
        omega
    have hhalf (a b : Nat) (hab : a ≤ b) (hb : 2 * b ≤ (c :: caps).sum) :
        f06PowerCount (c :: caps) a ≤ f06PowerCount (c :: caps) b := by
      refine Nat.le_induction ?_ ?_ b hab hb
      · intro _
        exact le_rfl
      · intro k _ hk htop
        exact (hk (by omega)).trans (hadj k htop)
    by_cases hj : 2 * j ≤ (c :: caps).sum
    · exact hhalf i j hij hj
    · let j' := (c :: caps).sum - j
      have htop : j ≤ (c :: caps).sum := by omega
      have heq : f06PowerCount (c :: caps) j' = f06PowerCount (c :: caps) j :=
        f06PowerCount_symmetric (c :: caps) j htop
      rw [← heq]
      simp only [List.sum_cons] at hsum hj
      apply hhalf i j' <;> dsimp only [j'] <;> simp only [List.sum_cons] <;> omega

/-- Exactly the unimodality step used in §22 (2): saturating some cubic
coordinates subtracts additional degree and cannot raise this coefficient
when the larger residual degree is still at or below the midpoint. -/
public theorem f06AnnResidualDegreeBound (remaining : List Nat) (u s j : Nat)
    (hcost : s + j ≤ u) (hmid : 2 * (u - s) ≤ remaining.sum) :
    f06PowerCount remaining (u - (s + j)) ≤ f06PowerCount remaining (u - s) := by
  exact f06PowerCount_monotoneToMirror remaining (by omega) (by omega)

end PublicationFormalization.H1053
