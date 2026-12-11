module

public import PublicationFormalization.H1053.F06PowerSpecialization

open scoped BigOperators

namespace PublicationFormalization.H1053

private noncomputable def geom (c : Nat) : Polynomial Int :=
  ∑ a ∈ Finset.range (c+1), Polynomial.X ^ a

private theorem geom_coeff (P : Polynomial Int) (c t : Nat) :
    (geom c * P).coeff t = ∑ a ∈ Finset.range (min c t+1), P.coeff (t-a) := by
  classical
  rw [geom,Finset.sum_mul,Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow_mul']
  symm
  calc
    _ = ∑ a ∈ Finset.range (min c t+1), if a ≤ t then P.coeff (t-a) else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [ite_eq_left ((Nat.le_of_lt_succ (Finset.mem_range.mp ha)).trans (min_le_right _ _))]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _)))
      intro a ha hn
      have hc : a ≤ c := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      have ht : ¬ a ≤ t := fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hc h)))
      rw [ite_eq_right ht]

private theorem split_geom_sum (P : Polynomial Int) (d t : Nat) (h : d ≤ t) :
    (∑ a ∈ Finset.range (t+1), P.coeff (t-a)) =
    (∑ a ∈ Finset.range d, P.coeff (t-a)) +
      ∑ a ∈ Finset.range (t-d+1), P.coeff ((t-d)-a) := by
  have he : t+1 = d+(t-d+1) := by omega
  conv_lhs => rw [he,Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  omega

/-- Adding an unused pure power cuts off precisely the monomials in
the shifted layer where that variable was still unconstrained. This is
the required recurrence for the actual fixed prefix profile. -/
public theorem f06PowerSubcap_add_recurrence {n : Nat} (bound T : Nat) (hT : T ≤ bound)
    (d : Fin n → Nat) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) (hd : 0 < d i) :
    let before := List.ofFn (fun j => f06PowerSubcap bound d s j)
    let after := List.ofFn (fun j => f06PowerSubcap bound d (insert i s) j)
    f06PowerCount after T + (if d i ≤ T then f06PowerCount before (T-d i) else 0) =
      f06PowerCount before T := by
  classical
  let A (j : Fin n) := f06PowerSubcap bound d s j
  let C (j : Fin n) := f06PowerSubcap bound d (insert i s) j
  let P := ∏ j ∈ Finset.univ.erase i, geom (A j)
  have hai : A i = bound := by simp only [A,f06PowerSubcap_apply,ite_eq_right hi]
  have hci : C i = d i-1 := by
    simp only [C,f06PowerSubcap_apply,Finset.mem_insert_self,ite_true]
  have he (j : Fin n) (hj : j ≠ i) : C j = A j := by
    simp only [C,A,f06PowerSubcap_apply,Finset.mem_insert,hj,false_or]
  have hBefore : f06BaselinePolynomial (List.ofFn A) = geom bound * P := by
    rw [f06BaselinePolynomial_ofFn]
    change (∏ j : Fin n, geom (A j)) = geom bound * P
    rw [← Finset.mul_prod_erase Finset.univ (fun j => geom (A j)) (Finset.mem_univ i),hai]
  have hAfter : f06BaselinePolynomial (List.ofFn C) = geom (d i-1) * P := by
    rw [f06BaselinePolynomial_ofFn]
    change (∏ j : Fin n, geom (C j)) = geom (d i-1) * P
    rw [← Finset.mul_prod_erase Finset.univ (fun j => geom (C j)) (Finset.mem_univ i),hci]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [he j (Finset.ne_of_mem_erase hj)]
  have hb (t : Nat) (ht : t ≤ bound) : (f06PowerCount (List.ofFn A) t : Int) =
      ∑ a ∈ Finset.range (t+1), P.coeff (t-a) := by
    rw [← f06BaselinePolynomial_coeff,hBefore,geom_coeff,min_eq_right ht]
  have hc : (f06PowerCount (List.ofFn C) T : Int) =
      ∑ a ∈ Finset.range (min (d i-1) T+1), P.coeff (T-a) := by
    rw [← f06BaselinePolynomial_coeff,hAfter,geom_coeff]
  change f06PowerCount (List.ofFn C) T +
    (if d i ≤ T then f06PowerCount (List.ofFn A) (T-d i) else 0) = f06PowerCount (List.ofFn A) T
  by_cases h : d i ≤ T
  · rw [ite_eq_left h]
    have hmin : min (d i-1) T+1 = d i := by omega
    rw [hmin] at hc
    have H := split_geom_sum P (d i) T h
    rw [← hb T hT,← hb (T-d i) ((Nat.sub_le _ _).trans hT),← hc] at H
    omega
  · rw [ite_eq_right h,Nat.add_zero]
    have hmin : min (d i-1) T = T := min_eq_right (by omega)
    rw [hmin,← hb T hT] at hc
    exact_mod_cast hc

public theorem f06PowerSubcap_recurrence {n : Nat} (bound T : Nat) (hT : T ≤ bound)
    (d : Fin n → Nat) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) (hd : 0 < d i) :
    let before := List.ofFn (fun j => f06PowerSubcap bound d s j)
    let after := List.ofFn (fun j => f06PowerSubcap bound d (insert i s) j)
    f06PowerCount after T = f06PowerCount before T -
      (if d i ≤ T then f06PowerCount before (T-d i) else 0) := by
  dsimp only
  have he := f06PowerSubcap_add_recurrence bound T hT d s i hi hd
  dsimp only at he
  omega

end PublicationFormalization.H1053
