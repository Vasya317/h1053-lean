module

public import PublicationFormalization.H1053.FixedCokernelGradedIdeal
public import PublicationFormalization.H1053.FixedCokernelJointAnnihilator
import all PublicationFormalization.H1053.FixedCokernelJointAnnihilator
public import Mathlib.LinearAlgebra.TensorProduct.Basic

open scoped TensorProduct

namespace PublicationFormalization.H1053

variable {K R ι κ : Type*} [Field K] [CommRing R] [Algebra K R]

/-- Embed a tuple of given homogeneous degrees into tuples in the algebra. -/
public def h1053FixedCokernel_tupleInclusion (A : ℕ → Submodule K R) (a : ι → ℕ) :
    (∀ i, A (a i)) →ₗ[K] (ι → R) :=
  LinearMap.pi fun i => (A (a i)).subtype.comp (LinearMap.proj i)

/-- On pure tensors this map is `q ⊗ z ↦ (q_i z)_i`. -/
public def h1053FixedCokernel_productTensor (A : ℕ → Submodule K R)
    (hA : F02GradedMultiplication A) (a : ι → ℕ) (u : ℕ)
    (Q : Submodule K (∀ i, A (a i))) : Q ⊗[K] A u →ₗ[K] (∀ i, A (a i+u)) :=
  TensorProduct.lift (LinearMap.mk₂ K (fun q z i => h1053GradedMultiply A hA (a i) u z (q.val i))
    (fun q q' z => by
      funext i; apply Subtype.ext
      simp only [Pi.add_apply, h1053GradedMultiply_val, AddMemClass.coe_add, mul_add])
    (fun c q z => by
      funext i; apply Subtype.ext
      simp only [Pi.smul_apply, h1053GradedMultiply_val, SetLike.val_smul, mul_smul_comm])
    (fun q z z' => by
      funext i; apply Subtype.ext
      simp only [Pi.add_apply, h1053GradedMultiply_val, AddMemClass.coe_add, add_mul])
    (fun c q z => by
      funext i; apply Subtype.ext
      simp only [Pi.smul_apply, h1053GradedMultiply_val, SetLike.val_smul, smul_mul_assoc]))

private theorem productTensor_tmul (A : ℕ → Submodule K R) (hA : F02GradedMultiplication A)
    (a : ι → ℕ) (u : ℕ) (Q : Submodule K (∀ i, A (a i))) (q : Q) (z : A u) :
    h1053FixedCokernel_productTensor A hA a u Q (q ⊗ₜ[K] z) =
      fun i => h1053GradedMultiply A hA (a i) u z (q.val i) := by
  rw [h1053FixedCokernel_productTensor, TensorProduct.lift.tmul]
  rfl

public def h1053FixedCokernel_gradedRelations (A : ℕ → Submodule K R)
    (hA : F02GradedMultiplication A) (a : ι → ℕ) (u : ℕ) (W : Submodule K (A u)) :
    Submodule K (∀ i, A (a i+u)) :=
  Submodule.pi Set.univ (fun i => Submodule.span K (Set.range fun x : A (a i) × W =>
    h1053GradedMultiply A hA (a i) u x.2.val x.1))

/-- Componentwise multiplication returns the manuscript's actual output
degrees when the multipliers are homogeneous. -/
public def h1053FixedCokernel_gradedJoint (A : ℕ → Submodule K R)
    (hA : F02GradedMultiplication A) (a : ι → ℕ) (u : ℕ) (b : κ → ℕ)
    (h : ∀ j, A (b j)) : (∀ i, A (a i+u)) →ₗ[K] (∀ i j, A (a i+u+b j)) :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    (h1053GradedMultiply A hA (a i+u) (b j) (h j)).comp (LinearMap.proj i)

private theorem ambientProductRange (A : ℕ → Submodule K R) (hA : F02GradedMultiplication A)
    (a : ι → ℕ) (u : ℕ) (Q : Submodule K (∀ i, A (a i))) :
    let L := h1053FixedCokernel_tupleInclusion A a
    let Q₀ := Q.map L
    let G := h1053FixedCokernel_productTensor A hA a u Q
    G.range.map (h1053FixedCokernel_tupleInclusion A (fun i => a i+u)) =
      Submodule.span K (Set.range fun x : Q₀ × A u => fun i => x.1.val i * x.2.val) := by
  dsimp only
  let L := h1053FixedCokernel_tupleInclusion A a
  let F := h1053FixedCokernel_tupleInclusion A (fun i => a i+u)
  let Q₀ := Q.map L
  let G := h1053FixedCokernel_productTensor A hA a u Q
  change G.range.map F = _
  rw [← Submodule.map_top, ← TensorProduct.span_tmul_eq_top, Submodule.map_span, Submodule.map_span]
  apply congrArg (Submodule.span K)
  ext v
  constructor
  · rintro ⟨_, ⟨_, ⟨q, z, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(⟨L q.val, Submodule.mem_map_of_mem q.property⟩, z), ?_⟩
    funext i
    rw [productTensor_tmul]
    change (q.val i).val * z.val = (h1053GradedMultiply A hA (a i) u z (q.val i)).val
    rw [h1053GradedMultiply_val, mul_comm]
  · rintro ⟨⟨q, z⟩, rfl⟩
    obtain ⟨x, hx, hxq⟩ := q.property
    let x' : Q := ⟨x, hx⟩
    refine ⟨_, ⟨x' ⊗ₜ[K] z, ⟨x', z, rfl⟩, rfl⟩, ?_⟩
    rw [productTensor_tmul]
    funext i
    have hq := congrFun hxq i
    change (x i).val = q.val i at hq
    change (h1053GradedMultiply A hA (a i) u z (x i)).val = q.val i * z.val
    rw [h1053GradedMultiply_val, hq, mul_comm]

/-- The joint multiplication proposition on the exact graded quotient.
It applies to any `Q`, hence in particular the kernel of the chosen tuple.
For `Q = K q`, the rank is `H - dim Ann(I(q))_u`. -/
public theorem h1053FixedCokernel_jointProposition [FiniteDimensional K R] [Finite ι] [Finite κ]
    (A : ℕ → Submodule K R) [GradedRing A] (hA : F02GradedMultiplication A)
    (one : (1 : R) ∈ A 0) (finite : ∀ j, FiniteDimensional K (A j))
    {N : ℕ} (top : A N ≃ₗ[K] K) (step : H1053NoLowerSocle A N)
    (above : ∀ j, N < j → A j = ⊥) (a : ι → ℕ) (u : ℕ) (W : Submodule K (A u))
    (Q : Submodule K (∀ i, A (a i))) (b : κ → ℕ) (h : ∀ j, A (b j))
    (ann : ∀ j, (h j).val ∈ (Ideal.span ((A u).subtype '' (W : Set (A u)))).annihilator) :
    let I := Ideal.span ((A u).subtype '' (W : Set (A u)))
    let F := h1053FixedCokernel_productTensor A hA a u Q
    let J := h1053FixedCokernel_gradedRelations A hA a u W
    let τ := Module.finrank K (F.range.map J.mkQ)
    let M := h1053FixedCokernel_gradedJoint A hA a u b h
    (∀ q : Q, Module.finrank K ((M.comp F).comp (TensorProduct.mk K Q (A u) q)).range ≤ τ) ∧
      (Ideal.span (Set.range fun j => (h j).val) = I.annihilator →
       Module.finrank K (M.comp F).range = τ ∧
       ∀ q : (∀ i, A (a i)), Q = Submodule.span K {q} →
         let Iq := Ideal.span (Set.range fun ij : ι × κ => (q ij.1).val * (h ij.2).val)
         τ = Module.finrank K (A u) -
           Module.finrank K ((Iq.annihilator.restrictScalars K).comap (A u).subtype)) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  let I := Ideal.span ((A u).subtype '' (W : Set (A u)))
  let X := h1053FixedCokernel_productTensor A hA a u Q
  let M := h1053FixedCokernel_gradedJoint A hA a u b h
  let F := h1053FixedCokernel_tupleInclusion A (fun i => a i+u)
  let L := h1053FixedCokernel_tupleInclusion A a
  let J := h1053FixedCokernel_gradedRelations A hA a u W
  let J₀ := Submodule.pi Set.univ (fun _ : ι => I.restrictScalars K)
  let M₀ := h1053FixedCokernel_jointMultiply (K := K) (ι := ι) (fun j => (h j).val)
  let E : (∀ i j, A (a i+u+b j)) →ₗ[K] (ι → κ → R) := LinearMap.pi fun i =>
    (LinearMap.pi fun j => (A (a i+u+b j)).subtype.comp (LinearMap.proj j)).comp (LinearMap.proj i)
  let p := h1053FixedCokernel_frobeniusEquiv A hA one finite top step above
  let eps := h1053FixedCokernel_socleFunctional A top
  have pair : ∀ x y, p x y = eps (x*y) := h1053FixedCokernel_frobeniusEquiv_apply A hA one finite top step above
  have hJ : J₀.comap F = J := by
    ext v
    simp only [J₀, J, h1053FixedCokernel_gradedRelations, Submodule.mem_comap,
      Submodule.mem_pi, Set.mem_univ, true_implies]
    apply forall_congr'
    intro i
    rw [← h1053FixedCokernel_idealComponent_eq A hA (a i) u W]
    rfl
  have hinj : Function.Injective E := by
    intro x y he
    funext i j
    exact Subtype.ext (congrFun (congrFun he i) j)
  let _ : FiniteDimensional K (∀ i j, A (a i+u+b j)) := FiniteDimensional.of_injective E hinj
  have hcomp : E.comp M = M₀.comp F := by
    ext1 x
    funext i j
    change (h1053GradedMultiply A hA (a i+u) (b j) (h j) (x i)).val = (h j).val * (x i).val
    rw [h1053GradedMultiply_val]
  have hrank : Module.finrank K (M.comp X).range = Module.finrank K ((X.range.map F).map M₀) := by
    have he := (Submodule.equivMapOfInjective E hinj (M.comp X).range).finrank_eq
    rw [LinearMap.range_comp, ← Submodule.map_comp, hcomp, Submodule.map_comp] at he
    rw [LinearMap.range_comp]
    exact he
  have hτ : Module.finrank K (X.range.map J.mkQ) = Module.finrank K ((X.range.map F).map J₀.mkQ) := by
    rw [← hJ]
    exact h1053FixedCokernel_quotientRank_comap F J₀ X.range
  have hb := h1053FixedCokernel_jointAnnihilatorRank p eps pair I (X.range.map F)
    (fun j => (h j).val) ann
  dsimp only at hb ⊢
  refine ⟨?_, ?_⟩
  · intro q
    change Module.finrank K ((M.comp X).comp (TensorProduct.mk K Q (A u) q)).range ≤ _
    exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
      (hrank.trans_le (hb.1.trans_eq hτ.symm))
  · intro full
    refine ⟨hrank.trans ((hb.2 full).trans hτ.symm), ?_⟩
    intro q hq
    let Q₀ := Q.map L
    have hQ : Q₀ = Submodule.span K ({L q} : Set (ι → R)) := by
      change Q.map L = _
      rw [hq, Submodule.map_span, Set.image_singleton]
    have hX := ambientProductRange A hA a u Q
    dsimp only at hX
    change X.range.map F = Submodule.span K (Set.range fun x : Q₀ × A u => fun i => x.1.val i * x.2.val) at hX
    have ht := h1053FixedCokernel_jointAnnihilatorLine p eps pair I (A u) (L q) (fun j => (h j).val) full
    dsimp only at ht ⊢
    rw [hτ, hX, hQ]
    exact ht

#print axioms h1053FixedCokernel_jointProposition

end PublicationFormalization.H1053
