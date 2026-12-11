module

public import PublicationFormalization.H1053.F06HilbertUnimodality
public import PublicationFormalization.H1053.F06MonomialShadow
public import PublicationFormalization.H1053.F06LinearLayerBounds
public import PublicationFormalization.H1053.F06CoordinateAnnihilator
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PublicationFormalization.H1053

private theorem prependOnesConvolution (s : Nat) (remaining : List Nat) (u : Nat) :
    f06PowerCount (List.replicate s 1 ++ remaining) u =
      ∑ j ∈ Finset.range (u + 1), s.choose j * f06PowerCount remaining (u - j) := by
  have hp : f06BaselinePolynomial (List.replicate s 1) = (1 + Polynomial.X) ^ s := by
    simpa using f06BaselinePolynomial_mixedChains 0 s
  have h := f06BaselinePolynomial_coeff (List.replicate s 1 ++ remaining) u
  rw [f06BaselinePolynomial_append, hp, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [Polynomial.coeff_one_add_X_pow, f06BaselinePolynomial_coeff,
    ← Nat.cast_mul, ← Nat.cast_sum] at h
  exact Int.ofNat_inj.mp h.symm

private theorem selectedAtLeastOnes (selected remaining : List Nat)
    (hsel : ∀ d ∈ selected, 1 ≤ d) :
    List.Forall₂ (· ≤ ·) (List.replicate selected.length 1 ++ remaining) (selected ++ remaining) := by
  induction selected with
  | nil =>
    simp only [List.length_nil, List.replicate_zero, List.nil_append]
    exact List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => le_rfl⟩
  | cons a selected ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append]
    exact List.Forall₂.cons (hsel _ (by simp)) (ih (fun d hd => hsel d (by simp [hd])))

private theorem selectedCost_ge_length (selected : List Nat) (hsel : ∀ d ∈ selected, 1 ≤ d) :
    selected.length ≤ selected.sum := by
  induction selected with
  | nil => simp
  | cons a selected ih =>
    have ha := hsel a (by simp)
    have h := ih (fun d hd => hsel d (by simp [hd]))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem vandermondeComparison (s : Nat) (remaining : List Nat) (u : Nat)
    (hrem : ∀ d ∈ remaining, 1 ≤ d) :
    f06PowerCount remaining (u - s) * (s + remaining.length).choose u ≤
      f06PowerCount (List.replicate s 1 ++ remaining) u * remaining.length.choose (u - s) := by
  let m := remaining.length
  let f := f06PowerCount remaining
  change f (u - s) * (s + m).choose u ≤
    f06PowerCount (List.replicate s 1 ++ remaining) u * m.choose (u - s)
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    prependOnesConvolution, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjs : j ≤ s
  · by_cases hjm : u - j ≤ m
    · have hsmall := f06PowerCount_binomialRatio remaining (u - s) (u - j)
        (Nat.sub_le_sub_left hjs _) hjm hrem
      calc
        _ = s.choose j * (f (u - s) * m.choose (u - j)) := by ring
        _ ≤ s.choose j * (f (u - j) * m.choose (u - s)) := Nat.mul_le_mul_left _ hsmall
        _ = _ := by ring
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjm)]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjs)]

/-- Equation (2) of §22 for any partition into selected and remaining
coordinate caps. The numerator is the exact saturated coefficient (zero
if its degree does not exist). All denominators have been cleared. -/
public theorem f06CoordinateAnnihilatorRatio_lists (selected remaining : List Nat) (u : Nat)
    (hsel : ∀ d ∈ selected, 1 ≤ d) (hrem : ∀ d ∈ remaining, 1 ≤ d)
    (hmid : 2 * (u - selected.length) ≤ remaining.sum) :
    (if selected.sum ≤ u then f06PowerCount remaining (u - selected.sum) else 0) *
        (selected.length + remaining.length).choose u ≤
      f06PowerCount (selected ++ remaining) u * remaining.length.choose (u - selected.length) := by
  by_cases hu : selected.sum ≤ u
  · rw [ite_eq_left hu]
    have hdeg : f06PowerCount remaining (u - selected.sum) ≤
        f06PowerCount remaining (u - selected.length) := by
      have hd := Nat.sub_le_sub_left (selectedCost_ge_length selected hsel) u
      exact f06PowerCount_monotoneToMirror remaining hd (by omega)
    exact (Nat.mul_le_mul_right _ hdeg).trans ((vandermondeComparison selected.length remaining u hrem).trans
      (Nat.mul_le_mul_right _ (f06PowerCount_mono_caps (selectedAtLeastOnes selected remaining hsel) u)))
  · rw [ite_eq_right hu, zero_mul]
    exact Nat.zero_le _

private noncomputable def selectedCaps {n : Nat} (cap : F06Exponent n) (S : Finset (Fin n)) : List Nat :=
  List.ofFn (fun i : Fin (Fintype.card {j : Fin n // j ∈ S}) =>
    cap ((Fintype.equivFin {j : Fin n // j ∈ S}).symm i).val)

private theorem selectedCaps_length {n : Nat} (cap : F06Exponent n) (S : Finset (Fin n)) :
    (selectedCaps cap S).length = S.card := by
  simp [selectedCaps, Fintype.card_subtype]

private theorem remainingCaps_length {n : Nat} (cap : F06Exponent n) (S : Finset (Fin n)) :
    (f06RemainingCaps cap S).length = n - S.card := by
  rw [f06RemainingCaps, List.length_ofFn, Fintype.card_subtype_compl (fun i => i ∈ S), Fintype.card_fin]
  simp [Fintype.card_subtype]

private theorem selectedCaps_sum {n : Nat} (cap : F06Exponent n) (S : Finset (Fin n)) :
    (selectedCaps cap S).sum = ∑ i ∈ S, cap i := by
  rw [selectedCaps, List.sum_ofFn,
    Equiv.sum_comp (Fintype.equivFin {i : Fin n // i ∈ S}).symm (fun i => cap i.val)]
  exact (Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => cap i)).symm

private theorem coordinateCapSplit_sum {n : Nat} (cap : F06Exponent n) (S : Finset (Fin n)) :
    f06Weight cap = (∑ i ∈ S, cap i) + (f06RemainingCaps cap S).sum := by
  rw [f06Weight, f06RemainingCaps, List.sum_ofFn,
    Equiv.sum_comp (Fintype.equivFin {i : Fin n // i ∉ S}).symm (fun i => cap i.val),
    Finset.sum_subtype S (fun _ => Iff.rfl)]
  exact (Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ S) (fun i => cap i)).symm

private noncomputable def chainFactor (c : Nat) : Polynomial Int :=
  ∑ a ∈ Finset.range (c + 1), Polynomial.X ^ a

private theorem baselineOfFn {n : Nat} (cap : Fin n → Nat) :
    f06BaselinePolynomial (List.ofFn cap) = ∏ i, chainFactor (cap i) := by
  exact f06BaselinePolynomial_ofFn cap

private theorem coordinateCapSplit_count {n : Nat} (cap : F06Exponent n) (S : Finset (Fin n)) (u : Nat) :
    f06PowerCount (selectedCaps cap S ++ f06RemainingCaps cap S) u =
      f06PowerCount (List.ofFn fun i => cap i) u := by
  have hp : f06BaselinePolynomial (selectedCaps cap S ++ f06RemainingCaps cap S) =
      f06BaselinePolynomial (List.ofFn fun i => cap i) := by
    rw [f06BaselinePolynomial_append, selectedCaps, f06RemainingCaps]
    simp only [baselineOfFn]
    rw [Equiv.prod_comp (Fintype.equivFin {i : Fin n // i ∈ S}).symm (fun i => chainFactor (cap i.val)),
      Equiv.prod_comp (Fintype.equivFin {i : Fin n // i ∉ S}).symm (fun i => chainFactor (cap i.val))]
    have hUni : @Finset.univ ↥S (Finset.Subtype.fintype S) =
        @Finset.univ ↥S (Subtype.fintype (fun i : Fin n => i ∈ S)) := by
      ext a
      simp
    rw [hUni]
    exact Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S) (fun i => chainFactor (cap i))
  have hc := congrArg (fun f : Polynomial Int => f.coeff u) hp
  simp only [f06BaselinePolynomial_coeff] at hc
  exact Int.ofNat_inj.mp hc

/-- Exact (2) for the actual coordinate annihilator, with the midpoint
condition supplied by the bounds 1 ≤ cap_i ≤ 2 and 2u ≤ socle degree. -/
public theorem f06CoordinateAnnihilatorRatio {n : Nat} (cap : F06Exponent n)
    (S : Finset (Fin n)) (u : Nat) (K : Type*) [Field K]
    (hcap : ∀ i, 1 ≤ cap i ∧ cap i ≤ 2) (hsocle : 2 * u ≤ f06Weight cap) :
    Module.finrank K (f06CoordinateAnnihilator (K := K) cap S u) * n.choose u ≤
      f06PowerCount (List.ofFn fun i => cap i) u * (n - S.card).choose (u - S.card) := by
  classical
  have hsel : ∀ d ∈ selectedCaps cap S, 1 ≤ d := by
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact (hcap _).1
  have hrem : ∀ d ∈ f06RemainingCaps cap S, 1 ≤ d := by
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact (hcap _).1
  have hsum : (∑ i ∈ S, cap i) ≤ 2 * S.card := by
    calc
      _ ≤ ∑ i ∈ S, (2 : Nat) := Finset.sum_le_sum (fun i _ => (hcap i).2)
      _ = _ := by simp [mul_comm]
  have hmid : 2 * (u - (selectedCaps cap S).length) ≤ (f06RemainingCaps cap S).sum := by
    rw [selectedCaps_length]
    have hp := coordinateCapSplit_sum cap S
    omega
  have h := f06CoordinateAnnihilatorRatio_lists (selectedCaps cap S) (f06RemainingCaps cap S) u hsel hrem hmid
  rw [selectedCaps_sum, selectedCaps_length, remainingCaps_length, coordinateCapSplit_count,
    Nat.add_sub_of_le (show S.card ≤ n from by simpa using Finset.card_le_univ S)] at h
  rw [f06CoordinateAnnihilatorCount]
  exact h

/-- With p cubic variables and q quadratic variables, the actual
coordinate common annihilators satisfy the strict u=8 numerical margin. -/
public theorem f06CoordinateU8StrictMargin (p q : Nat)
    (S : Finset (Fin (List.replicate p 2 ++ List.replicate q 1).length)) (K : Type*) [Field K]
    (hN : 19 ≤ 2 * p + q) (hS : 1 ≤ S.card) (h8 : S.card ≤ 8) :
    let cs := List.replicate p 2 ++ List.replicate q 1
    let cap := exponentOfList cs.length cs
    (p + q) * (S.card * (p + q - S.card) +
      Module.finrank K (f06CoordinateAnnihilator (K := K) cap S 8) - 1) <
      f06PowerCount cs 8 * (p + q - S.card) := by
  let cs := List.replicate p 2 ++ List.replicate q 1
  let cap := exponentOfList cs.length cs
  have hc (i : Fin cs.length) : 1 ≤ cap i ∧ cap i ≤ 2 := by
    have hi : cap i ∈ List.ofFn (fun j : Fin cs.length => cap j) := List.mem_ofFn.mpr ⟨i, rfl⟩
    rw [listOfExponent rfl] at hi
    change cap i ∈ List.replicate p 2 ++ List.replicate q 1 at hi
    rcases List.mem_append.mp hi with h | h
    · have he := List.eq_of_mem_replicate h
      omega
    · have he := List.eq_of_mem_replicate h
      omega
  have hlen : cs.length = p + q := by simp [cs]
  have hweight : f06Weight cap = 2 * p + q := by
    rw [f06Weight_capsList]
    simp [cs, Nat.mul_comm]
  have hr := f06CoordinateAnnihilatorRatio cap S 8 K hc (by omega)
  rw [listOfExponent rfl] at hr
  let A := Module.finrank K (f06CoordinateAnnihilator (K := K) cap S 8)
  let s := S.card
  change A * cs.length.choose 8 ≤ f06PowerCount cs 8 * (cs.length - s).choose (8 - s) at hr
  rw [hlen] at hr
  exact f06LinearU8StrictMargin p q s A hN hS h8 hr

end PublicationFormalization.H1053
