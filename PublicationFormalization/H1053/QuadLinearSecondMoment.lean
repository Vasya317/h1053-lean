module

public import PublicationFormalization.H1053.QuadLinearOverlap
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace PublicationFormalization.H1053

open scoped BigOperators

/-- Cauchy-Schwarz applied to `1_{X>Y} X`. It is essential that the event
is `X>Y`, not positivity of the second random variable. -/
public theorem quadLinear_positiveEvent_bound {ι : Type*} (Ω : Finset ι) (X Y : ι → ℝ) {D : ℝ}
    (hy : ∀ i ∈ Ω, 0≤Y i) (hmean : 0≤(𝔼 i ∈ Ω, X i)-(𝔼 i ∈ Ω, Y i))
    (hD : 0<D) (hMoment : (𝔼 i ∈ Ω, X i^2)≤D) :
    (letI := Classical.decPred (fun i => Y i<X i)
     (((𝔼 i ∈ Ω, X i)-(𝔼 i ∈ Ω, Y i))^2)/D ≤ ((Ω.filter (fun i => Y i<X i)).card : ℝ)/Ω.card) := by
  classical
  let I (i : ι) : ℝ := if Y i<X i then 1 else 0
  have hE : (𝔼 i ∈ Ω, X i)-(𝔼 i ∈ Ω, Y i) ≤ 𝔼 i ∈ Ω, I i*X i := by
    rw [← Finset.expect_sub_distrib]
    apply Finset.expect_le_expect
    intro i hi
    by_cases he : Y i<X i
    · simp only [I,ite_eq_left he,one_mul]
      exact sub_le_self _ (hy i hi)
    · simp only [I,ite_eq_right he,zero_mul]
      exact sub_nonpos.mpr (le_of_not_gt he)
  have hsq : ((𝔼 i ∈ Ω, X i)-(𝔼 i ∈ Ω, Y i))^2 ≤ (𝔼 i ∈ Ω, I i*X i)^2 := by
    gcongr
  have hId : (𝔼 i ∈ Ω, I i^2) = 𝔼 i ∈ Ω, I i := by
    apply Finset.expect_congr rfl
    intro i _
    by_cases h : Y i<X i <;> simp [I,h]
  have hI : 0≤𝔼 i ∈ Ω, I i := by
    apply Finset.expect_nonneg
    intro i _
    by_cases h : Y i<X i <;> simp [I,h]
  have hbound := Finset.expect_mul_sq_le_sq_mul_sq Ω I X
  rw [hId] at hbound
  have hmul : ((𝔼 i ∈ Ω, X i)-(𝔼 i ∈ Ω, Y i))^2 ≤ (𝔼 i ∈ Ω, I i)*D :=
    hsq.trans (hbound.trans (mul_le_mul_of_nonneg_left hMoment hI))
  have hi : (𝔼 i ∈ Ω,I i) = ((Ω.filter (fun i=>Y i<X i)).card : ℝ)/Ω.card := by
    rw [Finset.expect_eq_sum_div_card]
    simp [I]
  change ((𝔼 i ∈ Ω, X i)-(𝔼 i ∈ Ω, Y i))^2/D ≤ _
  rw [← hi]
  exact (div_le_iff₀ hD).mpr hmul

/-- Given the two first moments and the spectral upper bound on `E X²`,
the large-deficiency threshold forces the event to occupy a fraction at
least `p`. This conclusion is uniform in the finite sample space. -/
public theorem quadLinear_secondMoment_event {ι : Type*} (Ω : Finset ι) (X Y : ι → ℝ)
    {p q ell : ℝ} (hp : 0<p) (hp₁ : p≤1) (hq : 0≤q) (hell : 0≤ell) (hell₁ : ell<1)
    (hlarge : 2*q/(1-ell) ≤ p) (hy : ∀ i ∈ Ω, 0≤Y i)
    (hex : (𝔼 i ∈ Ω, X i) = p) (hey : (𝔼 i ∈ Ω, Y i) = (1-p)*q)
    (hMoment : (𝔼 i ∈ Ω, X i^2) ≤ p^2+ell*p*(1-p)) :
    (letI := Classical.decPred (fun i => Y i<X i)
     p ≤ ((Ω.filter (fun i => Y i<X i)).card : ℝ)/Ω.card) := by
  classical
  obtain ⟨h₁,h₂⟩ := quadLinear_secondMoment_threshold hp hp₁ hq hell hell₁ hlarge
  have hD : 0<p^2+ell*p*(1-p) := add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (mul_nonneg hell hp.le) (sub_nonneg.mpr hp₁))
  have he : 0≤(𝔼 i ∈ Ω, X i)-(𝔼 i ∈ Ω,Y i) := by rwa [hex,hey]
  have hf := quadLinear_positiveEvent_bound Ω X Y hy he hD hMoment
  rw [hex,hey] at hf
  exact h₂.trans hf

#print axioms quadLinear_positiveEvent_bound
#print axioms quadLinear_secondMoment_event

end PublicationFormalization.H1053
