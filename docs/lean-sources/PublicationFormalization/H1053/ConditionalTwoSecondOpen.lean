module

public import PublicationFormalization.H1053.ConditionalTwoCanonicalOpen
import Mathlib.Algebra.MvPolynomial.Rename

open scoped BigOperators

namespace PublicationFormalization.H1053

noncomputable section

variable {K : Type} [Field K] {n : Nat}
local notation "P" => MvPolynomial (Fin n) K
local notation "A(" J ")" => h1053ImageLayer (Ideal.Quotient.mkₐ K J)
local notation "q(" J "," d ")" => Module.finrank K (F06IdealLayerQuotient J d)

/-- The second group's expected rank is a property of general actual
forms in one stated layer, rather than of a numerical test matrix. -/
@[expose] public def H1053HasSecondAdjunctionOpen (J : Ideal P) (b d L r : Nat) : Prop :=
  ∃ (m : Nat) (Y : Module.Basis (Fin m) K (A(J) d))
    (p : MvPolynomial (Fin b × Fin m) K),
    (∃ z, MvPolynomial.eval z p ≠ 0) ∧
    ∀ z, MvPolynomial.eval z p ≠ 0 →
      ∀ (g : Fin b → P) (hg : ∀ i, (g i).IsHomogeneous d),
        (∀ i, Ideal.Quotient.mk J (g i) = ((∑ k, z (i,k) • Y k : A(J) d)).val) →
        Module.finrank K (f06AdjunctionMap J g (fun _ => d) hg L).range = r

/-- The nonempty open of actual forms supplies a single actual
homogeneous tuple with the specified rank. No genericity assumption
on any other layer occurs in this extraction. -/
public theorem h1053SecondAdjunctionOpen_witness {b d L r : Nat} (J : Ideal P)
    (h : H1053HasSecondAdjunctionOpen J b d L r) :
    ∃ (g : Fin b → P) (hg : ∀ i, (g i).IsHomogeneous d),
      Module.finrank K (f06AdjunctionMap J g (fun _ => d) hg L).range = r := by
  obtain ⟨m,Y,p,⟨z,hz⟩,hr⟩ := h
  choose g hhom hrep using fun i : Fin b =>
    h1053LateHomogeneousLift J (∑ k, z (i,k) • Y k : A(J) d)
  exact ⟨g,hhom,hr z hz g hhom hrep⟩

/-- Pull back a second-only open along the coordinate projection from
both full form spaces. The first group is entirely free. -/
public theorem h1053CoefficientOpen_of_secondOnly {a b d₁ d₂ L r c : Nat} (J : Ideal P)
    (h : H1053HasSecondAdjunctionOpen J b d₂ L r)
    (hc : ∀ (g₁ : Fin a → P) (g₂ : Fin b → P),
      (∀ i, (g₁ i).IsHomogeneous d₁) → ∀ (hg₂ : ∀ i, (g₂ i).IsHomogeneous d₂),
      Module.finrank K (f06AdjunctionMap J g₂ (fun _ => d₂) hg₂ L).range = r →
        q(J ⊔ Ideal.span (Set.range (Sum.elim g₁ g₂)),L) = c) :
    H1053HasTwoLateCoefficientOpen J a b d₁ d₂ L c := by
  classical
  obtain ⟨n₂,Y₂,p,⟨z,hz⟩,hr⟩ := h
  let C := h1053HomogeneousQuotient_basis J d₁ rfl
  let Y₁ := C.map (h1053IdealLayerEquiv J d₁)
  let z' : H1053TrueGroupParameters a b (q(J,d₁)) n₂ → K := Sum.elim (fun _ => 0) z
  let p' : MvPolynomial (H1053TrueGroupParameters a b (q(J,d₁)) n₂) K :=
    MvPolynomial.rename Sum.inr p
  have hp' : MvPolynomial.eval z' p' ≠ 0 := by
    have hpull : z' ∘ Sum.inr = z := rfl
    dsimp only [p']
    rwa [MvPolynomial.eval_rename,hpull]
  refine ⟨_,_,Y₁,Y₂,p',fun he => hp' (by simp [he]),⟨z',hp'⟩,?_⟩
  intro y hy g₁ g₂ hf₁ hf₂
  have hy₂ : MvPolynomial.eval (y ∘ Sum.inr) p ≠ 0 := by
    simpa only [p',MvPolynomial.eval_rename] using hy
  exact hc g₁ g₂ (fun i => (hf₁ i).1) (fun i => (hf₂ i).1)
    (hr (y ∘ Sum.inr) hy₂ g₂ (fun i => (hf₂ i).1) (fun i => (hf₂ i).2))

/-- An unconditional coefficient holds on both entire form spaces. -/
public theorem h1053CoefficientOpen_of_forall {a b d₁ d₂ L c : Nat} (J : Ideal P)
    (hc : ∀ (g₁ : Fin a → P) (g₂ : Fin b → P),
      (∀ i, (g₁ i).IsHomogeneous d₁) → (∀ i, (g₂ i).IsHomogeneous d₂) →
        q(J ⊔ Ideal.span (Set.range (Sum.elim g₁ g₂)),L) = c) :
    H1053HasTwoLateCoefficientOpen J a b d₁ d₂ L c := by
  let Y₁ := (h1053HomogeneousQuotient_basis J d₁ rfl).map (h1053IdealLayerEquiv J d₁)
  let Y₂ := (h1053HomogeneousQuotient_basis J d₂ rfl).map (h1053IdealLayerEquiv J d₂)
  exact ⟨_,_,Y₁,Y₂,1,one_ne_zero,⟨fun _ => 0,by simp⟩,
    fun _ _ g₁ g₂ hf₁ hf₂ => hc g₁ g₂ (fun i => (hf₁ i).1) (fun i => (hf₂ i).1)⟩

#print axioms h1053SecondAdjunctionOpen_witness
#print axioms h1053CoefficientOpen_of_secondOnly
#print axioms h1053CoefficientOpen_of_forall

end

end PublicationFormalization.H1053
