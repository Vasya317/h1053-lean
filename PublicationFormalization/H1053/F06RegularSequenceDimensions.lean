module

public import PublicationFormalization.H1053.F06AmbientLower
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The exact one-generator recurrence includes the kernel contribution.
No injectivity assumption is needed for this identity. -/
public theorem f06AppendOne_exactDimension (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K))
    (g : MvPolynomial (Fin n) K) (d T : Nat) (hg : g.IsHomogeneous d) (h : d ≤ T) :
    Module.finrank K (F06IdealLayerQuotient (I ⊔ Ideal.span {g}) T) +
        Module.finrank K (F06IdealLayerQuotient I (T-d)) =
      Module.finrank K (F06IdealLayerQuotient I T) +
        Module.finrank K (f06QuotientLayerMul I h g hg).ker := by
  classical
  let A := {i : Unit // d ≤ T}
  let V := F06IdealLayerQuotient I (T-d)
  let a : A := ⟨(),h⟩
  let M := f06QuotientLayerMul I h g hg
  let F := f06AdjunctionMap I (fun _ : Unit => g) (fun _ => d) (fun _ => hg) T
  have eqApply (v : A → V) : F v = M (v a) := by
    have hv : v = Pi.single a (v a) := by
      funext i
      have hi : i = a := Subtype.ext (Subsingleton.elim _ _)
      rw [hi,Pi.single_eq_same]
    calc
      F v = F (Pi.single a (v a)) := congrArg F hv
      _ = M (v a) := by
        change LinearMap.lsum K (fun _ : A => V) K (fun j => f06QuotientLayerMul I j.property g hg) _ = _
        rw [LinearMap.lsum_piSingle]
  have eqRange : F.range = M.range := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact ⟨v a,(eqApply v).symm⟩
    · rintro _ ⟨v,rfl⟩
      refine ⟨Pi.single a v,?_⟩
      rw [eqApply,Pi.single_eq_same]
  have hd := f06AmbientAdjunction_exactDimension I hI (fun _ : Unit => g) (fun _ => d) (fun _ => hg) T
  have hi : Set.range (fun _ : Unit => g) = {g} := by ext x; simp [eq_comm]
  change _ + Module.finrank K F.range = _ at hd
  rw [hi,eqRange] at hd
  let : Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin n) K (T-d)) :=
    (Submodule.fg_iff_finiteDimensional _).mp (MvPolynomial.homogeneousSubmodule_fg (Fin n) K (T-d))
  have he := M.finrank_range_add_finrank_ker
  change Module.finrank K M.range + Module.finrank K (f06QuotientLayerMul I h g hg).ker =
    Module.finrank K (F06IdealLayerQuotient I (T-d)) at he
  omega

/-- If the terminal profile is exact, no earlier prefix can have a hidden
excess. In the first possible defective degree, positive generator degrees
make all shifted terms already exact, so discrepancies can only increase
along the list. They start and end at zero. -/
public theorem f06PrefixProfile_exact_from_last (length : Nat)
    (I : Nat → Ideal (MvPolynomial (Fin n) K)) (g : Nat → MvPolynomial (Fin n) K)
    (d : Nat → Nat) (profile : Nat → Nat → Nat)
    (hI : ∀ k ≤ length, (I k).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K))
    (hg : ∀ k < length, (g k).IsHomogeneous (d k)) (hpos : ∀ k < length, 0 < d k)
    (hStep : ∀ k < length, I (k+1) = I k ⊔ Ideal.span {g k})
    (hFirst : ∀ T, Module.finrank K (F06IdealLayerQuotient (I 0) T) = profile 0 T)
    (hLast : ∀ T, Module.finrank K (F06IdealLayerQuotient (I length) T) = profile length T)
    (hRec : ∀ k < length, ∀ T, profile (k+1) T + (if d k ≤ T then profile k (T-d k) else 0) = profile k T) :
    ∀ T k, k ≤ length → Module.finrank K (F06IdealLayerQuotient (I k) T) = profile k T := by
  let h (k T : Nat) := Module.finrank K (F06IdealLayerQuotient (I k) T)
  change ∀ T k, k ≤ length → h k T = profile k T
  intro T
  induction T using Nat.strongRecOn with
  | ind T ih =>
    have step (k : Nat) (hk : k < length) :
        h k T + profile (k+1) T ≤ h (k+1) T + profile k T := by
      have hlo := f06AppendOne_lower (I k) (hI k hk.le) (g k) (d k) T (hg k hk)
      rw [← hStep k hk] at hlo
      change h k T - (if d k ≤ T then h k (T-d k) else 0) ≤ h (k+1) T at hlo
      have hshift : (if d k ≤ T then h k (T-d k) else 0) =
          (if d k ≤ T then profile k (T-d k) else 0) := by
        by_cases ha : d k ≤ T
        · rw [ite_eq_left ha,ite_eq_left ha]
          have hd := hpos k hk
          exact ih (T-d k) (by omega) k hk.le
        · rw [ite_eq_right ha,ite_eq_right ha]
      rw [hshift] at hlo
      have hr := hRec k hk T
      omega
    have between (j : Nat) (hj : j ≤ length) : ∀ i ≤ j, h i T + profile j T ≤ h j T + profile i T := by
      induction j with
      | zero => intro i hi; obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; exact le_rfl
      | succ j ihj =>
        intro i hi
        rcases lt_or_eq_of_le hi with hlt | rfl
        · have hb := ihj (by omega) i (by omega)
          have hn := step j (by omega)
          omega
        · exact le_rfl
    intro k hk
    have lb := between k hk 0 (Nat.zero_le k)
    have ub := between length le_rfl k hk
    have he0 : h 0 T = profile 0 T := hFirst T
    have he1 : h length T = profile length T := hLast T
    omega

/-- Equality with the expected prefix profiles forces every homogeneous
multiplication map in the sequence to be injective. -/
public theorem f06AppendOne_injective_of_profile (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K))
    (g : MvPolynomial (Fin n) K) (d T : Nat) (hg : g.IsHomogeneous d) (h : d ≤ T)
    (hexact : Module.finrank K (F06IdealLayerQuotient (I ⊔ Ideal.span {g}) T) +
        Module.finrank K (F06IdealLayerQuotient I (T-d)) =
      Module.finrank K (F06IdealLayerQuotient I T)) :
    Function.Injective (f06QuotientLayerMul I h g hg) := by
  let M := f06QuotientLayerMul I h g hg
  have he := f06AppendOne_exactDimension I hI g d T hg h
  change _ + _ = _ + Module.finrank K M.ker at he
  rw [hexact] at he
  have hzero : Module.finrank K M.ker = 0 := by omega
  let : Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin n) K (T-d)) :=
    (Submodule.fg_iff_finiteDimensional _).mp (MvPolynomial.homogeneousSubmodule_fg (Fin n) K (T-d))
  let : Module.Finite K (F06IdealLayerQuotient I (T-d)) := inferInstance
  exact LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp (Module.finrank_zero_iff.mp hzero))

end PublicationFormalization.H1053
