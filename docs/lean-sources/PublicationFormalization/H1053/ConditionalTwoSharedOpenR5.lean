module

public import PublicationFormalization.H1053.ConditionalTwoPairedManuscript
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Funext

open scoped BigOperators

namespace PublicationFormalization.H1053

noncomputable section

variable {K : Type} [Field K]
local notation "P" => MvPolynomial (Fin 21) K
local notation "A(" J ")" => h1053ImageLayer (Ideal.Quotient.mkₐ K J)
local notation "q(" J "," d ")" => Module.finrank K (F06IdealLayerQuotient J d)

private theorem h1053_shared_polynomial [Infinite K] {α β : Type}
    (p : MvPolynomial α K) (hp : ∃ z, MvPolynomial.eval z p ≠ 0)
    (l : β → MvPolynomial α K) (r : MvPolynomial β K)
    (hr : ∃ z, MvPolynomial.eval (fun i => MvPolynomial.eval z (l i)) r ≠ 0) :
    ∃ t : MvPolynomial α K, (∃ z, MvPolynomial.eval z t ≠ 0) ∧
      ∀ z, MvPolynomial.eval z t ≠ 0 →
        MvPolynomial.eval z p ≠ 0 ∧
        MvPolynomial.eval (fun i => MvPolynomial.eval z (l i)) r ≠ 0 := by
  have he (z : α → K) :
      MvPolynomial.eval z (MvPolynomial.bind₁ l r) =
        MvPolynomial.eval (fun i => MvPolynomial.eval z (l i)) r := by
    change MvPolynomial.aeval z (MvPolynomial.bind₁ l r) = _
    rw [MvPolynomial.aeval_bind₁]; rfl
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hr
  have hp0 : p ≠ 0 := fun h => hx (by rw [h,map_zero])
  have hq0 : MvPolynomial.bind₁ l r ≠ 0 := by
    intro h
    apply hy
    rw [← he,h,map_zero]
  refine ⟨p * MvPolynomial.bind₁ l r,?_,?_⟩
  · by_contra h
    apply (mul_ne_zero hp0 hq0)
    apply MvPolynomial.funext
    intro z
    rw [map_zero]
    exact Classical.not_not.mp (fun hz => h ⟨z,hz⟩)
  · intro z hz
    rw [map_mul,he] at hz
    exact ⟨fun h => hz (by rw [h,zero_mul]),fun h => hz (by rw [h,mul_zero])⟩

private theorem h1053_change_coordinates {M : Type} [AddCommGroup M] [Module K M]
    {a b n₁ n₂ m : Nat} (X : Module.Basis (Fin n₂) K M) (Y : Module.Basis (Fin m) K M) :
    ∃ l : (Fin b × Fin m) → MvPolynomial (H1053TrueGroupParameters a b n₁ n₂) K,
      (∀ w : (Fin b × Fin m) → K, ∃ z, (fun i => MvPolynomial.eval z (l i)) = w) ∧
      ∀ (z : H1053TrueGroupParameters a b n₁ n₂ → K) (i : Fin b),
        (∑ k, MvPolynomial.eval z (l (i,k)) • Y k) = ∑ j, z (.inr (i,j)) • X j := by
  classical
  let l (i : Fin b × Fin m) : MvPolynomial (H1053TrueGroupParameters a b n₁ n₂) K :=
    ∑ j, MvPolynomial.C (Y.coord i.2 (X j)) * MvPolynomial.X (.inr (i.1,j))
  have he (z : H1053TrueGroupParameters a b n₁ n₂ → K) (i : Fin b × Fin m) :
      MvPolynomial.eval z (l i) = Y.coord i.2 (∑ j, z (.inr (i.1,j)) • X j) := by
    simp only [l,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul,mul_comm]
  refine ⟨l,?_,?_⟩
  · intro w
    let z : H1053TrueGroupParameters a b n₁ n₂ → K :=
      Sum.elim (fun _ => 0) (fun ij => X.repr (∑ k, w (ij.1,k) • Y k) ij.2)
    refine ⟨z,?_⟩
    funext i
    rw [he]
    change Y.repr (∑ j, (X.repr (∑ k, w (i.1,k) • Y k) j) • X j) i.2 = w i
    rw [X.sum_repr]
    exact congrFun (Y.repr_sum_self (fun k => w (i.1,k))) i.2
  · intro z i
    simp only [he,Module.Basis.coord_apply,Y.sum_repr]

/-- Both multiplication ranks and the quotient coefficient hold on one
nonempty open of the two full coefficient spaces in the stated layer. -/
@[expose] public def H1053HasTwoLateSharedOpen
    (J : Ideal P) (a b s u r₀ r c : Nat) : Prop :=
  ∃ (n₁ n₂ : Nat) (Y₁ : Module.Basis (Fin n₁) K (A(J) (s-8)))
    (Y₂ : Module.Basis (Fin n₂) K (A(J) (s-9)))
    (p : MvPolynomial (H1053TrueGroupParameters a b n₁ n₂) K),
    (∃ z, MvPolynomial.eval z p ≠ 0) ∧
    ∀ z, MvPolynomial.eval z p ≠ 0 →
      ∀ (g₁ : Fin a → P) (g₂ : Fin b → P)
        (hg₁ : ∀ i, (g₁ i).IsHomogeneous (s-8)) (hg₂ : ∀ i, (g₂ i).IsHomogeneous (s-9)),
        (∀ i, Ideal.Quotient.mk J (g₁ i) =
          ((∑ k, z (.inl (i,k)) • Y₁ k : A(J) (s-8))).val) →
        (∀ i, Ideal.Quotient.mk J (g₂ i) =
          ((∑ k, z (.inr (i,k)) • Y₂ k : A(J) (s-9))).val) →
        Module.finrank K (f06AdjunctionMap J g₂ (fun _ => s-9) hg₂ (s-u)).range = r₀ ∧
        Module.finrank K (f06AdjunctionMap J (Sum.elim g₁ g₂) (h1053TwoDegreeProfile (s-8) (s-9))
          (h1053TwoDegreeHomogeneous g₁ g₂ (s-8) (s-9) hg₁ hg₂) (s-u)).range = r ∧
        q(J ⊔ Ideal.span (Set.range (Sum.elim g₁ g₂)),s-u) = c

private theorem h1053_shared_from_independent [Infinite K] {a b s u r₀ r c : Nat} (J : Ideal P)
    (hpaired : H1053HasTwoLateRankCoefficientOpen J a b s u r c)
    (hfirst : H1053HasSecondAdjunctionOpen J b (s-9) (s-u) r₀) :
    H1053HasTwoLateSharedOpen J a b s u r₀ r c := by
  classical
  obtain ⟨n₁,n₂,Y₁,Y₂,p,hp,hpaired'⟩ := hpaired
  obtain ⟨m,Y,f,⟨w,hw⟩,hfirst'⟩ := hfirst
  obtain ⟨l,hl,hr⟩ := h1053_change_coordinates (a := a) (b := b) (n₁ := n₁) Y₂ Y
  obtain ⟨z,hz⟩ := hl w
  have hf : MvPolynomial.eval (fun i => MvPolynomial.eval z (l i)) f ≠ 0 := by
    rw [hz]
    exact hw
  obtain ⟨t,ht,ht'⟩ := h1053_shared_polynomial p hp l f ⟨z,hf⟩
  refine ⟨n₁,n₂,Y₁,Y₂,t,ht,?_⟩
  intro v hv g₁ g₂ hg₁ hg₂ hv₁ hv₂
  obtain ⟨hvP,hvF⟩ := ht' v hv
  have hv₂' (i : Fin b) : Ideal.Quotient.mk J (g₂ i) =
      ((∑ k, MvPolynomial.eval v (l (i,k)) • Y k : A(J) (s-9))).val :=
    (hv₂ i).trans (congrArg (fun x : A(J) (s-9) => x.val) (hr v i)).symm
  exact ⟨hfirst' _ hvF g₂ hg₂ hv₂',hpaired' v hvP g₁ g₂ hg₁ hg₂ hv₁ hv₂⟩

/-- Both ranks and the coefficient on the same open, without an extra
hypothesis on the degree-(s-8) group. -/
public theorem h1053TwoLateManuscript_both_ranks_coefficient_open [Infinite K] {a b s u : Nat}
    (J : Ideal P) [FiniteDimensional K (P ⧸ J)] (profile : H1053TwoLateProfile J s)
    (hs : 19 ≤ s) (hu : u ≤ s) (hb : 1 ≤ b)
    (hfirst : H1053HasSecondAdjunctionOpen J b (s-9) (s-u)
      (min (b*h1053LateGroupWidth J 9 u) q(J,u))) :
    H1053HasTwoLateSharedOpen J a b s u
      (min (b*h1053LateGroupWidth J 9 u) q(J,u))
      (min (a*h1053LateGroupWidth J 8 u+b*h1053LateGroupWidth J 9 u) q(J,u))
      (q(J,u)-(a*h1053LateGroupWidth J 8 u+b*h1053LateGroupWidth J 9 u)) :=
  h1053_shared_from_independent J
    (h1053TwoLateManuscript_rank_coefficient_open (a := a) J profile hs hu hb hfirst) hfirst

#print axioms h1053TwoLateManuscript_both_ranks_coefficient_open

end

end PublicationFormalization.H1053
