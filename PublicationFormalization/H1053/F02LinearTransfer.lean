module

public import Mathlib.Algebra.DirectSum.Module

namespace PublicationFormalization.H1053

open scoped DirectSum

variable {K I J V : Type*} [Field K] [DecidableEq I] [DecidableEq J]
  [AddCommGroup V] [Module K V]
variable {S : I → Type*} {L : J → Type*}
  [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
  [∀ j, AddCommGroup (L j)] [∀ j, Module K (L j)]

/-- Insert smaller summands into distinct larger positions. Each summand
has its own domain injection. -/
public def f02Insert (e : I ↪ J) (a : ∀ i, S i →ₗ[K] L (e i)) :
    (⨁ i, S i) →ₗ[K] ⨁ j, L j :=
  DirectSum.toModule K I _ fun i => (DirectSum.lof K J L (e i)).comp (a i)

private theorem component_insert (e : I ↪ J) (a : ∀ i, S i →ₗ[K] L (e i)) (i : I) :
    (DirectSum.component K J L (e i)).comp (f02Insert e a) =
      (a i).comp (DirectSum.component K I S i) := by
  apply DirectSum.linearMap_ext
  intro j
  ext x
  simp only [LinearMap.comp_apply, f02Insert, DirectSum.toModule_lof]
  by_cases hj : j = i
  · subst j
    simp
  · have hje : e j ≠ e i := fun h => hj (e.injective h)
    simp [DirectSum.component.of, hj, hje]

public theorem f02Insert_injective (e : I ↪ J) (a : ∀ i, S i →ₗ[K] L (e i))
    (ha : ∀ i, Function.Injective (a i)) : Function.Injective (f02Insert e a) := by
  intro x y hxy
  apply DirectSum.ext_component K
  intro i
  apply ha i
  have h := congrArg (fun z => DirectSum.component K J L (e i) z) hxy
  change ((DirectSum.component K J L (e i)).comp (f02Insert e a)) x =
    ((DirectSum.component K J L (e i)).comp (f02Insert e a)) y at h
  rw [component_insert] at h
  exact h

public theorem f02Assembly_factors (e : I ↪ J) (a : ∀ i, S i →ₗ[K] L (e i))
    (p : ∀ i, S i →ₗ[K] V) (q : ∀ j, L j →ₗ[K] V)
    (h : ∀ i, p i = (q (e i)).comp (a i)) :
    DirectSum.toModule K I V p = (DirectSum.toModule K J V q).comp (f02Insert e a) := by
  apply DirectSum.linearMap_ext
  intro i
  ext x
  simp [f02Insert, h i]

variable {P : I → Type*} {Q : J → Type*} [∀ j, Zero (Q j)]

private noncomputable def extendParameters (e : I ↪ J) (x : ∀ i, Q (e i)) (j : J) : Q j := by
  classical
  exact if h : ∃ i, e i = j then h.choose_spec ▸ x h.choose else 0

omit [DecidableEq I] [DecidableEq J] in
private theorem extendParameters_at (e : I ↪ J) (x : ∀ i, Q (e i)) (i : I) :
    extendParameters e x (e i) = x i := by
  classical
  unfold extendParameters
  have h : ∃ k, e k = e i := ⟨i, rfl⟩
  rw [dite_eq_left h]
  have he : h.choose = i := e.injective h.choose_spec
  have dependent (k i : I) (hk : k = i) : (congrArg e hk ▸ x k) = x i := by
    cases hk
    rfl
  exact dependent _ _ he

/-- A small surjective witness lifts to a large surjective witness,
provided each coefficient lift is surjective and the block identity is
valid. Extra unmatched coefficients can be set to zero. -/
public theorem f02LiftSurjectiveWitness (e : I ↪ J) (a : ∀ i, S i →ₗ[K] L (e i))
    (p : ∀ i, P i → S i →ₗ[K] V) (q : ∀ j, Q j → L j →ₗ[K] V)
    (b : ∀ i, Q (e i) → P i)
    (hb : ∀ i, Function.Surjective (b i))
    (hblock : ∀ i c, p i (b i c) = (q (e i) c).comp (a i))
    (small : ∀ i, P i)
    (hsmall : Function.Surjective (DirectSum.toModule K I V (fun i => p i (small i)))) :
    ∃ large : ∀ j, Q j,
      (∀ i, b i (large (e i)) = small i) ∧
      Function.Surjective (DirectSum.toModule K J V (fun j => q j (large j))) := by
  classical
  choose lift hlift using fun i => hb i (small i)
  let large := extendParameters e lift
  have he (i : I) : b i (large (e i)) = small i :=
    (congrArg (b i) (extendParameters_at e lift i)).trans (hlift i)
  refine ⟨large, he, ?_⟩
  have hfact := f02Assembly_factors e a (fun i => p i (small i))
    (fun j => q j (large j)) (fun i => (congrArg (p i) (he i)).symm.trans (hblock i _))
  intro v
  obtain ⟨x, hx⟩ := hsmall v
  rw [hfact] at hx
  exact ⟨f02Insert e a x, hx⟩

omit [∀ j, Zero (Q j)] in
/-- A large injective witness restricts to a small injective witness. This
direction needs injective domain maps but not surjective coefficient lifts. -/
public theorem f02RestrictInjectiveWitness (e : I ↪ J) (a : ∀ i, S i →ₗ[K] L (e i))
    (ha : ∀ i, Function.Injective (a i))
    (p : ∀ i, P i → S i →ₗ[K] V) (q : ∀ j, Q j → L j →ₗ[K] V)
    (b : ∀ i, Q (e i) → P i)
    (hblock : ∀ i c, p i (b i c) = (q (e i) c).comp (a i))
    (large : ∀ j, Q j)
    (hlarge : Function.Injective (DirectSum.toModule K J V (fun j => q j (large j)))) :
    Function.Injective (DirectSum.toModule K I V (fun i => p i (b i (large (e i))))) := by
  rw [f02Assembly_factors e a _ (fun j => q j (large j)) (fun i => hblock i _)]
  exact hlarge.comp (f02Insert_injective e a ha)

end PublicationFormalization.H1053
