module

public import PublicationFormalization.H1053.ConditionalTwoCanonicalMiddle
public import PublicationFormalization.H1053.ConditionalTwoSecondOpen
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

noncomputable section

variable {K : Type} [Field K]
local notation "P" => MvPolynomial (Fin 21) K
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin 21) K
local notation "A(" J ")" => h1053ImageLayer (Ideal.Quotient.mkₐ K J)
local notation "q(" J "," d ")" => Module.finrank K (F06IdealLayerQuotient J d)
local notation "i(" J "," d ")" => Module.finrank K
  (Submodule.restrictScalars K J ⊓ H d : Submodule K P)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- When a late group is inactive its capacity is zero, not the
dimension of degree zero. This encodes the negative-index convention. -/
@[expose] public def h1053LateGroupWidth (J : Ideal P) (v u : Nat) : Nat :=
  if u ≤ v then q(J,v-u) else 0

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
/-- Conditional maximal mixed rank for the two late degrees in the
stated 21-variable Gorenstein profile, expressed as the actual
coefficient on a nonempty open. The separate second-group assumption
is imposed in exactly this layer. Nothing is asserted about an
entire Hilbert series based on that single-layer assumption. -/
public theorem h1053TwoLateManuscript_coefficient [Infinite K] {a b s u : Nat}
    (J : Ideal P) (hJ : J.IsHomogeneous H) [FiniteDimensional K (P ⧸ J)]
    (hs : 19 ≤ s) (hu : u ≤ s) (hb : 1 ≤ b)
    (htop : Module.finrank K (A(J) s) = 1)
    (hann : ∀ x : P ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) → x ∈ A(J) s)
    (hsmall : ∀ d < 5, i(J,d) = 0)
    (h5 : i(J,5) = 3) (h6 : i(J,6) = 63) (h7 : i(J,7) = 693) (h8 : i(J,8) = 5313)
    (hsecond : H1053HasSecondAdjunctionOpen J b (s-9) (s-u)
      (min (b*h1053LateGroupWidth J 9 u) q(J,u))) :
    H1053HasTwoLateCoefficientOpen J a b (s-8) (s-9) (s-u)
      (q(J,u)-(a*h1053LateGroupWidth J 8 u+b*h1053LateGroupWidth J 9 u)) := by
  obtain ⟨top, _, _, one, hSocle, _⟩ := h1053HomogeneousQuotient_socleData J hJ s htop hann
  let Q := h1053HomogeneousQuotient_basis J u rfl
  have hc := h1053ComplementaryHilbertDimension J (show s-u+u=s by omega) one top hSocle Q
  have ht : 0 < Module.finrank K (A(J) s) := by rw [htop]; decide
  by_cases hlo : u ≤ 4
  · have h₈ : u ≤ 8 := by omega
    have h₉ : u ≤ 9 := by omega
    simp only [h1053LateGroupWidth,ite_eq_left h₈,ite_eq_left h₉] at hsecond ⊢
    have hw := h1053TwoLateLower_sourceWidth J hs hlo ht hsmall h5 h6 h7 h8
    have hb' : q(J,9-u) ≤ b*q(J,9-u) := by simpa only [one_mul] using Nat.mul_le_mul_right q(J,9-u) hb
    have hle := (hw.trans hb').trans (Nat.le_add_left (b*q(J,9-u)) (a*q(J,8-u)))
    rw [Nat.sub_eq_zero_of_le hle]
    apply h1053CoefficientOpen_of_secondOnly J hsecond
    intro g₁ g₂ hg₁ hg₂ hr
    apply h1053TwoLateHilbert_lower J hJ hs hlo hb one top hSocle hsmall h5 h6 h7 h8 g₁ g₂ hg₁ hg₂
    rwa [hc]
  by_cases hmid : u ≤ 8
  · have h₉ : u ≤ 9 := by omega
    simp only [h1053LateGroupWidth,ite_eq_left hmid,ite_eq_left h₉] at hsecond ⊢
    apply h1053TwoLateManuscript_middle J hJ hs (by omega) hmid htop hann hsmall h5 h6 h7 h8
    rw [hc]
    exact h1053SecondAdjunctionOpen_witness J hsecond
  by_cases hnine : u = 9
  · subst u
    have hq0 : q(J,0) = 1 := by
      have he := h1053HomogeneousQuotient_dimension J 0
      rw [hsmall 0 (by decide), add_zero] at he
      exact he.trans (by decide)
    simp [h1053LateGroupWidth, hq0] at hsecond ⊢
    apply h1053CoefficientOpen_of_secondOnly J hsecond
    intro g₁ g₂ hg₁ hg₂ hr
    rw [← hc]
    apply h1053TwoLateHilbert_layer9 J hJ hs g₁ g₂ hg₁ hg₂
    rwa [hc]
  · have hh : 9 < u := by omega
    simp [h1053LateGroupWidth,show ¬u≤8 by omega,show ¬u≤9 by omega]
    apply h1053CoefficientOpen_of_forall J
    intro g₁ g₂ hg₁ hg₂
    exact (h1053TwoLateHilbert_above9 J hJ hs hh g₁ g₂ hg₁ hg₂).trans hc

/-- The same coefficient open gives the exact rank of the actual
mixed adjunction map. There is no new genericity assumption. -/
public theorem h1053TwoLateManuscript_rank_of_coefficient {a b s u : Nat}
    (J : Ideal P) (hJ : J.IsHomogeneous H) (hu : u ≤ s)
    (htop : Module.finrank K (A(J) s) = 1)
    (hann : ∀ x : P ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) → x ∈ A(J) s)
    (g₁ : Fin a → P) (g₂ : Fin b → P)
    (hg₁ : ∀ i, (g₁ i).IsHomogeneous (s-8)) (hg₂ : ∀ i, (g₂ i).IsHomogeneous (s-9))
    (hcoeff : q(J ⊔ Ideal.span (Set.range (Sum.elim g₁ g₂)),s-u) =
      q(J,u)-(a*h1053LateGroupWidth J 8 u+b*h1053LateGroupWidth J 9 u)) :
    Module.finrank K (f06AdjunctionMap J (Sum.elim g₁ g₂) (h1053TwoDegreeProfile (s-8) (s-9))
      (h1053TwoDegreeHomogeneous g₁ g₂ (s-8) (s-9) hg₁ hg₂) (s-u)).range =
        min (a*h1053LateGroupWidth J 8 u+b*h1053LateGroupWidth J 9 u) q(J,u) := by
  obtain ⟨top, _, _, one, hSocle, _⟩ := h1053HomogeneousQuotient_socleData J hJ s htop hann
  let Q := h1053HomogeneousQuotient_basis J u rfl
  have hc := h1053ComplementaryHilbertDimension J (show s-u+u=s by omega) one top hSocle Q
  have hd := f06AmbientAdjunction_exactDimension J hJ (Sum.elim g₁ g₂)
    (h1053TwoDegreeProfile (s-8) (s-9)) (h1053TwoDegreeHomogeneous g₁ g₂ (s-8) (s-9) hg₁ hg₂) (s-u)
  rw [hcoeff,hc] at hd
  omega

/-- On the two coefficient opens supplied by the preceding theorem, two
bases with the same Hilbert function have the same actual mixed rank.
The points on the two opens need not be related, and no equality is
asserted in a layer where the second-group premise was not verified. -/
public theorem h1053TwoLateManuscript_paired_rank {a b s u : Nat}
    (J J' : Ideal P) (hJ : J.IsHomogeneous H) (hJ' : J'.IsHomogeneous H) (hu : u ≤ s)
    (htop : Module.finrank K (A(J) s) = 1)
    (htop' : Module.finrank K (A(J') s) = 1)
    (hann : ∀ x : P ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) → x ∈ A(J) s)
    (hann' : ∀ x : P ⧸ J', (∀ j, x * Ideal.Quotient.mk J' (MvPolynomial.X j) = 0) → x ∈ A(J') s)
    (hHilbert : ∀ d, q(J,d) = q(J',d))
    (g₁ g₁' : Fin a → P) (g₂ g₂' : Fin b → P)
    (hg₁ : ∀ i, (g₁ i).IsHomogeneous (s-8)) (hg₂ : ∀ i, (g₂ i).IsHomogeneous (s-9))
    (hg₁' : ∀ i, (g₁' i).IsHomogeneous (s-8)) (hg₂' : ∀ i, (g₂' i).IsHomogeneous (s-9))
    (hc : q(J ⊔ Ideal.span (Set.range (Sum.elim g₁ g₂)),s-u) =
      q(J,u)-(a*h1053LateGroupWidth J 8 u+b*h1053LateGroupWidth J 9 u))
    (hc' : q(J' ⊔ Ideal.span (Set.range (Sum.elim g₁' g₂')),s-u) =
      q(J',u)-(a*h1053LateGroupWidth J' 8 u+b*h1053LateGroupWidth J' 9 u)) :
    Module.finrank K (f06AdjunctionMap J (Sum.elim g₁ g₂) (h1053TwoDegreeProfile (s-8) (s-9))
      (h1053TwoDegreeHomogeneous g₁ g₂ (s-8) (s-9) hg₁ hg₂) (s-u)).range =
    Module.finrank K (f06AdjunctionMap J' (Sum.elim g₁' g₂') (h1053TwoDegreeProfile (s-8) (s-9))
      (h1053TwoDegreeHomogeneous g₁' g₂' (s-8) (s-9) hg₁' hg₂') (s-u)).range := by
  have hwidth (v : Nat) : h1053LateGroupWidth J v u = h1053LateGroupWidth J' v u := by
    by_cases h : u ≤ v
    · simpa only [h1053LateGroupWidth, ite_eq_left h] using hHilbert (v-u)
    · simp only [h1053LateGroupWidth, ite_eq_right h]
  have h₁ := h1053TwoLateManuscript_rank_of_coefficient J hJ hu htop hann g₁ g₂ hg₁ hg₂ hc
  have h₂ := h1053TwoLateManuscript_rank_of_coefficient J' hJ' hu htop' hann' g₁' g₂' hg₁' hg₂' hc'
  rw [hwidth 8, hwidth 9, hHilbert u] at h₁
  exact h₁.trans h₂.symm

#print axioms h1053TwoLateManuscript_coefficient
#print axioms h1053TwoLateManuscript_rank_of_coefficient
#print axioms h1053TwoLateManuscript_paired_rank

end

end PublicationFormalization.H1053
