module

public import PublicationFormalization.H1053.F06ArchiveRank
public import PublicationFormalization.H1053.F06IdealLayer
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.NatAntidiagonal

open scoped BigOperators

namespace PublicationFormalization.H1053

/-- Hilbert polynomial of the unperturbed monomial complete intersection.
A cap `c` corresponds to the relation `x^(c+1)`. -/
public noncomputable def f06BaselinePolynomial (caps : List Nat) : Polynomial Int :=
  (caps.map (fun c => ∑ a ∈ Finset.range (c + 1), Polynomial.X ^ a)).prod

public theorem f06BaselinePolynomial_cons (cap : Nat) (caps : List Nat) :
    f06BaselinePolynomial (cap :: caps) =
      (∑ a ∈ Finset.range (cap + 1), Polynomial.X ^ a) * f06BaselinePolynomial caps := by
  simp only [f06BaselinePolynomial, List.map_cons, List.prod_cons]

public theorem f06BaselinePolynomial_append (a b : List Nat) :
    f06BaselinePolynomial (a ++ b) = f06BaselinePolynomial a * f06BaselinePolynomial b := by
  simp only [f06BaselinePolynomial, List.map_append, List.prod_append]

public theorem f06BaselinePolynomial_ofFn {n : Nat} (cap : Fin n → Nat) :
    f06BaselinePolynomial (List.ofFn cap) =
      ∏ i : Fin n, ∑ a ∈ Finset.range (cap i + 1), Polynomial.X ^ a := by
  simp only [f06BaselinePolynomial, List.map_ofFn, List.prod_ofFn, Function.comp_apply]

/-- The displayed baseline for `p` cubic and `s` quadratic generators. -/
public theorem f06BaselinePolynomial_mixedChains (p s : Nat) :
    f06BaselinePolynomial (List.replicate p 2 ++ List.replicate s 1) =
      ((1 : Polynomial Int) + Polynomial.X + Polynomial.X ^ 2) ^ p *
        (1 + Polynomial.X) ^ s := by
  simp [f06BaselinePolynomial, Finset.sum_range_succ]

private theorem coeffChain (c t : Nat) :
    (∑ a ∈ Finset.range (c + 1), (Polynomial.X : Polynomial Int) ^ a).coeff t =
      if t ≤ c then 1 else 0 := by
  classical
  rw [Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_X_pow, Finset.mem_range]

private theorem countRangeSum (caps : List Nat) (t m : Nat) :
    (((List.range m).map (fun a => f06PowerCount caps (t - a))).sum : Int) =
      ∑ a ∈ Finset.range m, (f06PowerCount caps (t - a) : Int) := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- Identifies the formal product with the exact same coefficient count as
the verified F06 enumerator, not a second dimension calculation. -/
public theorem f06BaselinePolynomial_coeff (caps : List Nat) (t : Nat) :
    (f06BaselinePolynomial caps).coeff t = (f06PowerCount caps t : Int) := by
  induction caps generalizing t with
  | nil => simp [f06BaselinePolynomial, f06PowerCount, Polynomial.coeff_one]
  | cons c caps ih =>
    unfold f06BaselinePolynomial
    rw [List.map_cons, List.prod_cons, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    change (∑ a ∈ Finset.range (t + 1),
        (∑ i ∈ Finset.range (c + 1), Polynomial.X ^ i).coeff a *
        (f06BaselinePolynomial caps).coeff (t - a)) = _
    rw [f06PowerCount, countRangeSum]
    simp_rw [coeffChain, ih]
    symm
    calc
      _ = (∑ a ∈ Finset.range (min c t + 1),
          (if a ≤ c then 1 else 0 : Int) * (f06PowerCount caps (t - a) : Int)) := by
        apply Finset.sum_congr rfl
        intro a ha
        have hac := (Nat.le_of_lt_succ (Finset.mem_range.mp ha)).trans (min_le_left _ _)
        simp [hac]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right _ _)))
        intro a ha hnot
        have hta := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
        have hac : ¬ a ≤ c := fun h => hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min h hta)))
        simp [hac]

private theorem boundedSums {e caps : List Nat} (h : List.Forall₂ (· ≤ ·) e caps) :
    e.sum ≤ caps.sum ∧ (e.sum = caps.sum → e = caps) := by
  induction h with
  | nil => simp
  | @cons a c es cs hac _ ih =>
    simp only [List.sum_cons, List.cons.injEq]
    refine ⟨by omega, fun he => ?_⟩
    exact ⟨by omega, ih.2 (by omega)⟩

private theorem boundedDegreeExists (caps : List Nat) (t : Nat) (ht : t ≤ caps.sum) :
    ∃ e, List.Forall₂ (· ≤ ·) e caps ∧ e.sum = t := by
  induction caps generalizing t with
  | nil => exact ⟨[], List.Forall₂.nil, by simpa [eq_comm] using ht⟩
  | cons c cs ih =>
    simp only [List.sum_cons] at ht
    have hb : t - min c t ≤ cs.sum := by omega
    obtain ⟨ys, hys, hsum⟩ := ih _ hb
    refine ⟨min c t :: ys, List.Forall₂.cons (min_le_left _ _) hys, ?_⟩
    simp only [List.sum_cons, hsum]
    omega

public theorem f06BaselineCount_positive (caps : List Nat) (t : Nat) (ht : t ≤ caps.sum) :
    0 < f06PowerCount caps t := by
  obtain ⟨e, hb, hs⟩ := boundedDegreeExists caps t ht
  rw [← f06Powers_count]
  exact List.length_pos_of_mem ((f06Powers_mem caps e t).mpr ⟨hb, hs⟩)

public theorem f06BaselineCount_zero_above (caps : List Nat) (t : Nat) (ht : caps.sum < t) :
    f06PowerCount caps t = 0 := by
  rw [← f06Powers_count]
  by_contra hne
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil (f06Powers caps t) (fun h => hne (by simp [h]))
  obtain ⟨hb, hs⟩ := (f06Powers_mem caps e t).mp he
  have hle := (boundedSums hb).1
  omega

public theorem f06BaselineCount_socle (caps : List Nat) : f06PowerCount caps caps.sum = 1 := by
  classical
  have he : (f06Powers caps caps.sum).toFinset = {caps} := by
    ext e
    simp only [List.mem_toFinset, Finset.mem_singleton, f06Powers_mem]
    constructor
    · rintro ⟨hb, hs⟩
      exact (boundedSums hb).2 hs
    · rintro rfl
      exact ⟨List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => le_rfl⟩, rfl⟩
  rw [← f06Powers_count, ← List.toFinset_card_of_nodup (f06Powers_nodup caps caps.sum), he]
  simp

public theorem f06Weight_capsList (caps : List Nat) :
    f06Weight (exponentOfList caps.length caps) = caps.sum := by
  unfold f06Weight
  rw [← List.sum_ofFn, listOfExponent rfl]

/-- The abstract coordinate layer has the enumerated size in the ordinary
grading, including degrees above the socle. -/
public theorem f06BaselineLayer_card (caps : List Nat) (t : Nat) :
    Fintype.card (F06LayerIndex (exponentOfList caps.length caps) t) =
      f06PowerCount caps t := by
  classical
  by_cases ht : t ≤ caps.sum
  · let u := caps.sum - t
    have hu : u ≤ caps.sum := Nat.sub_le ..
    have he : caps.sum - u = t := by dsimp [u]; omega
    have hcard := Fintype.card_congr
      (Equiv.ofBijective (f06TargetPosition caps u hu) (f06TargetPosition_bijective caps u hu))
    rw [he, Fintype.card_fin] at hcard
    rw [← hcard]
    have hsets : (f06Targets caps u).toFinset = (f06Powers caps t).toFinset := by
      ext e
      simp only [List.mem_toFinset, f06Targets_mem caps e u hu, f06Powers_mem, he]
    rw [← List.toFinset_card_of_nodup (f06Targets_nodup caps u), hsets,
      List.toFinset_card_of_nodup (f06Powers_nodup caps t), f06Powers_count]
  · let _ : IsEmpty (F06LayerIndex (exponentOfList caps.length caps) t) := ⟨fun e => by
      obtain ⟨hb, hs⟩ := (f06MemSupport _ _ _).mp e.property
      have hsum : f06Weight e.val ≤ f06Weight (exponentOfList caps.length caps) :=
        Finset.sum_le_sum fun i _ => hb i
      rw [hs, f06Weight_capsList] at hsum
      exact ht hsum⟩
    rw [Fintype.card_eq_zero, f06BaselineCount_zero_above caps t (Nat.lt_of_not_ge ht)]

/-- Baseline counts are dimensions of the actual quotient by the cap ideal.
The empty generator family contributes the zero relation space. -/
public theorem f06BaselineLayer_finrank (caps : List Nat) (t : Nat) (K : Type*) [Field K] :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin caps.length) K t ⧸
      f06IdealDegreeRelations (exponentOfList caps.length caps) t
        (fun i : Empty => i.elim : Empty → MvPolynomial (Fin caps.length) K)) =
      f06PowerCount caps t := by
  let g : Empty → MvPolynomial (Fin caps.length) K := fun i => i.elim
  let cap := exponentOfList caps.length caps
  rw [(f06IdealDegreeEquiv cap t g (fun i : Empty => i.elim) (fun i => i.elim)).finrank_eq]
  have hrel : f06LayerRelations cap t g (fun i : Empty => i.elim) = ⊥ := by
    unfold f06LayerRelations
    have he : {v : F06LayerIndex cap t → K | ∃ (i : Empty) (a : F06Exponent caps.length),
        a ∈ f06Support cap (t - i.elim) ∧
        v = f06LayerProjection cap t (MvPolynomial.monomial a 1 * g i)} = ∅ := by
      ext v
      simp
    rw [he, Submodule.span_empty]
  rw [((f06LayerRelations cap t g (fun i : Empty => i.elim)).quotEquivOfEqBot hrel).finrank_eq,
    Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_univ]
  exact f06BaselineLayer_card caps t

end PublicationFormalization.H1053
