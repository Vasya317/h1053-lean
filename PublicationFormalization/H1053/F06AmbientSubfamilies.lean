module

public import PublicationFormalization.H1053.F06WideCap
import Mathlib.Algebra.MvPolynomial.Rename

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {n : Nat} {K ι : Type*} [Field K]

@[expose] public def f06CoefficientReindex {κ : Type*} (cap : F06Exponent n)
    (d : ι → Nat) (f : κ → ι) :
    F06CoefficientIndex cap (d ∘ f) → F06CoefficientIndex cap d :=
  fun e => ⟨f e.1,e.2⟩

/-- Coefficient restriction and actual polynomial-family restriction
commute, retaining all monomials of each declared degree. -/
public theorem f06SharedFamily_reindex {κ : Type*} (bound : Nat) (d : ι → Nat) (hd : ∀ i, d i ≤ bound)
    (x : F06CoefficientIndex (f06WideCap n bound) d → K) (f : κ → ι) (i : κ) :
    let cap := f06WideCap n bound
    f06FamilyFromCoefficients cap (d ∘ f) (x ∘ f06CoefficientReindex cap d f) i =
      f06FamilyFromCoefficients cap d x (f i) := by
  let cap := f06WideCap n bound
  let ds := d ∘ f
  let xs := x ∘ f06CoefficientReindex cap d f
  change f06FamilyFromCoefficients cap ds xs i = f06FamilyFromCoefficients cap d x (f i)
  ext e
  by_cases he : e.degree = d (f i)
  · have hw : f06Weight e = d (f i) := by rw [f06Weight,← Finsupp.degree_eq_sum,he]
    let j : F06LayerIndex cap (d (f i)) := ⟨e,(f06MemSupport cap e _).mpr
      ⟨f06LeWideCap_of_degree e (he ▸ hd (f i)),hw⟩⟩
    have hsub := f06FamilyFromCoefficients_coeff cap ds xs i j
    have hfull := f06FamilyFromCoefficients_coeff cap d x (f i) j
    exact hsub.trans hfull.symm
  · rw [MvPolynomial.IsHomogeneous.coeff_eq_zero
      (f06FamilyFromCoefficients_homogeneous cap ds xs i) he,
      MvPolynomial.IsHomogeneous.coeff_eq_zero
      (f06FamilyFromCoefficients_homogeneous cap d x (f i)) he]

/-- Every homogeneous input of an admitted degree is realized by its
ordinary coefficients, with no projection loss. -/
public theorem f06SharedFamily_of_fullCoeffs (bound : Nat) (d : ι → Nat) (hd : ∀ i, d i ≤ bound)
    (g : ι → MvPolynomial (Fin n) K) (hg : ∀ i, (g i).IsHomogeneous (d i)) (i : ι) :
    let cap := f06WideCap n bound
    f06FamilyFromCoefficients cap d (fun e => (g e.1).coeff e.2.val) i = g i := by
  let cap := f06WideCap n bound
  let x : F06CoefficientIndex cap d → K := fun e => (g e.1).coeff e.2.val
  change f06FamilyFromCoefficients cap d x i = g i
  ext e
  by_cases he : e.degree = d i
  · have hw : f06Weight e = d i := by rw [f06Weight,← Finsupp.degree_eq_sum,he]
    let j : F06LayerIndex cap (d i) := ⟨e,(f06MemSupport cap e _).mpr
      ⟨f06LeWideCap_of_degree e (he ▸ hd i),hw⟩⟩
    exact f06FamilyFromCoefficients_coeff cap d x i j
  · rw [MvPolynomial.IsHomogeneous.coeff_eq_zero (f06FamilyFromCoefficients_homogeneous cap d x i) he,
      MvPolynomial.IsHomogeneous.coeff_eq_zero (hg i) he]

/-- Finitely many actual subfamilies, for example all prefixes and the
full list, satisfy their ambient upper bounds on a single open set
containing the chosen specialization. No independent choices of the
common coefficients are made for different subfamilies or degrees. -/
public theorem f06AmbientSubfamilies_upper_open (bound : Nat) (d : ι → Nat)
    (hd : ∀ i, d i ≤ bound) (x : F06CoefficientIndex (f06WideCap n bound) d → K)
    (subfamilies : Finset (Finset ι)) :
    let cap := f06WideCap n bound
    ∃ p : MvPolynomial (F06CoefficientIndex cap d) K, MvPolynomial.eval x p ≠ 0 ∧
      ∀ y, MvPolynomial.eval y p ≠ 0 → ∀ s ∈ subfamilies, ∀ T ≤ bound,
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K T ⧸
          f06UncappedDegreeRelations T (fun i : s => f06FamilyFromCoefficients cap d y i.val)) ≤
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K T ⧸
          f06UncappedDegreeRelations T (fun i : s => f06FamilyFromCoefficients cap d x i.val)) := by
  classical
  let cap := f06WideCap n bound
  let incl (s : Finset ι) := f06CoefficientReindex cap d (fun i : s => i.val)
  choose p hp hcontrol using fun s : Finset ι => f06AmbientDimensionUpper_open bound
    (fun i : s => d i.val) (x ∘ incl s)
  let q (s : Finset ι) := MvPolynomial.rename (incl s) (p s)
  refine ⟨∏ s ∈ subfamilies, q s, (evalProductNeZeroIff subfamilies q x).mpr ?_, ?_⟩
  · intro s _
    simpa only [q,MvPolynomial.eval_rename] using hp s
  · intro y hy s hs T hT
    have hy' : MvPolynomial.eval (y ∘ incl s) (p s) ≠ 0 := by
      simpa only [q,MvPolynomial.eval_rename] using (evalProductNeZeroIff subfamilies q y).mp hy s hs
    have h := hcontrol s (y ∘ incl s) hy' T hT
    have F (z : F06CoefficientIndex cap d → K) :
        f06FamilyFromCoefficients cap (fun i : s => d i.val) (z ∘ incl s) =
          (fun i : s => f06FamilyFromCoefficients cap d z i.val) :=
      funext (f06SharedFamily_reindex bound d hd z (fun i : s => i.val))
    rw [F y,F x] at h
    exact h

end PublicationFormalization.H1053
